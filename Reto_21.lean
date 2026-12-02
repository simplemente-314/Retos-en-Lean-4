-- Reto_21.lean
-- Las subsucesiones tienen el mismo límite que la sucesión.
-- Sevilla, 28-septiembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Una subsucesión se obtiene aplicando a la sucesión original una
-- función de extracción; es decir, una función φ : ℕ → ℕ
-- estrictamente creciente. Por ejemplo, la subsucesión
--    u₀, u₂, u₄, u₆, ...
-- se obtiene con la función de extracción φ definida por
-- φ(n) = 2n.
--
-- Las definiciones anteriores se formalizan en Lean 4 como:
--
--    -- φ es una función de extracción.
--    def IsExtraction (φ : ℕ → ℕ) :=
--      StrictMono φ
--
--    -- v es una subsucesión de u.
--    def Subseq (v u : ℕ → ℝ) :=
--      ∃ φ, IsExtraction φ ∧ v = u ∘ φ
--
--    -- a es el límite de u.
--    def SeqLim (u : ℕ → ℝ) (a : ℝ) :=
--      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |u n - a| < ε
--
-- El reto de esta semana consiste en demostrar en Lean 4 que toda
-- subsucesión de una sucesión convergente converge al mismo
-- límite que la sucesión. Para ello, completar la siguiente
-- teoría de Lean 4:
--    import Mathlib.Data.Real.Basic
--
--    variable {u v : ℕ → ℝ}
--    variable {a : ℝ}
--
--    def IsExtraction (φ : ℕ → ℕ):=
--      StrictMono φ
--
--    def Subseq (v u : ℕ → ℝ) :=
--      ∃ φ, IsExtraction φ ∧ v = u ∘ φ
--
--    def SeqLim (u : ℕ → ℝ) (a : ℝ) :=
--      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |u n - a| < ε
--
--    example
--      (hv : Subseq v u)
--      (ha : SeqLim u a)
--      : SeqLim v a :=
--    by sorry
-- ---------------------------------------------------------------

module

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

-- v es una subsucesión de u.
def Subseq (v u : ℕ → ℝ) : Prop :=
  ∃ φ, IsExtraction φ ∧ v = u ∘ φ

variable {u v : ℕ → ℝ}
variable {a : ℝ}

-- 1ª demostración
-- ===============

lemma seqLim_iff_tendsto :
  SeqLim u a ↔ Filter.Tendsto u Filter.atTop (nhds a) :=
by
  rw [Metric.tendsto_atTop]
  -- ⊢ SeqLim u a ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε
  simp only [SeqLim, Real.dist_eq]

example
  (hv : Subseq v u)
  (ha : SeqLim u a)
  : SeqLim v a :=
by
  obtain ⟨φ, hφ, rfl⟩ := hv
  -- φ : ℕ → ℕ
  -- hφ : IsExtraction φ
  -- ⊢ SeqLim (u ∘ φ) a
  rw [seqLim_iff_tendsto] at ha ⊢
  -- ha : Filter.Tendsto u Filter.atTop (nhds a)
  -- ⊢ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a)
  exact ha.comp (StrictMono.tendsto_atTop hφ)
