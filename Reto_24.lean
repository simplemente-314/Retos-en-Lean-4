-- Reto_24.lean
-- La sucesión 1, -1, 1, -1,... no es convergente (2ª versión)
-- Sevilla, 19-octubre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Usando el Reto 22 (que afirma que si una sucesión tiene dos
-- subsucesiones que convergen a límites distintos, entonces la
-- sucesión no es convergente) demostrar que la sucesión definida
-- por 1, -1, 1, -1, ... no es convergente.
--
-- Para ello, completar la siguiente teoría:
--    import Mathlib.Tactic
--
--    -- a converge a L
--    def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
--      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε
--
--    -- La sucesión a es convergente
--    def SeqConv (a : ℕ → ℝ) : Prop :=
--      ∃ L, SeqLim a L
--
--    -- φ es una función de extracción.
--    def IsExtraction (φ : ℕ → ℕ) : Prop :=
--      StrictMono φ
--
--    -- b es una subsucesión de a.
--    def Subseq (b a : ℕ → ℝ) : Prop :=
--      ∃ φ, IsExtraction φ ∧ b = a ∘ φ
--
--    variable {a : ℕ → ℝ}
--
--    example
--      (ha : ∀ n, a n = (-1)^n)
--      : ¬SeqConv a :=
--    by sorry
-- ---------------------------------------------------------------

module

import Mathlib.Tactic
public import RetosLean4.Defs -- SeqLim, SeqConv, IsExtraction, Subseq
import RetosLean4.Reto_9  -- seqLim_unique
import RetosLean4.Reto_21 -- seqLim_of_subseq
import RetosLean4.Reto_22 -- not_seqConv_of_subseq_seqLim_ne
import RetosLean4.Reto_23 -- SeqLim_const

variable {a : ℕ → ℝ}

-- Solución C1
-- ===========

example
  (ha : ∀ n, a n = (-1)^n)
  : ¬SeqConv a :=
by
  rintro ⟨L, hL⟩
  -- L : ℝ
  -- hL : SeqLim a L
  obtain ⟨k, hk⟩ := hL 1 one_pos
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < 1
  have h1 : |a (2 * k) - L| < 1 := hk (2 * k) (by omega)
  have h2 : |a (2 * k + 1) - L| < 1 := hk (2 * k + 1) (by omega)
  have e1 : a (2 * k) = 1 := by
    rw [ha]; simp
  have e2 : a (2 * k + 1) = -1 := by
    rw [ha]; simp [pow_succ]
  rw [e1, abs_lt] at h1
  -- h1 : -1 < 1 - L ∧ 1 - L < 1
  rw [e2, abs_lt] at h2
  -- h2 : -1 < -1 - L ∧ -1 - L < 1
  linarith [h1.1, h1.2, h2.1, h2.2]
