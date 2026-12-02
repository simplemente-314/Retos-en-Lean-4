-- Reto_20.lean
-- Si aₙ → L y M es una cota superior de aₙ, entonces L ≤ M.
-- Sevilla, 21-septiembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que si la sucesión aₙ converge a L y M es una cota
-- superior de aₙ (es decir, aₙ ≤ M para todo n), entonces L ≤ M.
-- ---------------------------------------------------------------

module

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

def IsUB (a : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ n, a n ≤ M

variable {a : ℕ → ℝ}
variable {L M : ℝ}

-- 1ª solución
-- ===========

example
  (ha : SeqLim a L)
  (hM : IsUB a M)
  : L ≤ M :=
by
  apply le_of_forall_pos_le_add
  -- ⊢ ∀ (ε : ℝ), 0 < ε → L ≤ M + ε
  intro ε hε
  -- ε : ℝ
  -- hε : 0 < ε
  -- ⊢ L ≤ M + ε
  obtain ⟨k, hk⟩ := ha ε hε
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < ε
  have h1 : |a k - L| < ε := hk k (le_refl k)
  have h2 : -ε < a k - L := (abs_lt.mp h1).1
  calc L
       ≤ a k + ε := le_of_lt (neg_lt_sub_iff_lt_add'.mp h2)
     _ ≤ M + ε   := add_le_add_left (hM k) ε

-- 2ª solución
-- ===========

example
  (ha : SeqLim a L)
  (hM : IsUB a M)
  : L ≤ M :=
by
  have h : Filter.Tendsto a Filter.atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    -- ⊢ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) L < ε
    intro ε hε
    -- ε : ℝ
    -- hε : ε > 0
    -- ⊢ ∃ N, ∀ n ≥ N, dist (a n) L < ε
    obtain ⟨k, hk⟩ := ha ε hε
    -- k : ℕ
    -- hk : ∀ n ≥ k, |a n - L| < ε
    use k
    -- ⊢ ∀ n ≥ k, dist (a n) L < ε
    intro n hn
    -- n : ℕ
    -- hn : n ≥ k
    -- ⊢ dist (a n) L < ε
    rw [Real.dist_eq]
    -- ⊢ |a n - L| < ε
    exact hk n hn
  exact le_of_tendsto' h hM
