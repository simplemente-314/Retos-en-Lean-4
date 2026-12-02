-- Reto_22.lean
-- Subsucesiones con límites distintos implican no convergencia.
-- Sevilla, 5-octubre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- El reto de esta semana consiste en demostrar en Lean 4 que si
-- una sucesión tiene dos subsucesiones con límites distintos,
-- entonces la sucesión no es convergente. Para ello, completar la
-- siguiente teoría:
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
--    variable {a b₁ b₂ : ℕ → ℝ}
--    variable {L L₁ L₂ : ℝ}
--
--    example
--      (hb₁ : Subseq b₁ a)
--      (hL₁ : SeqLim b₁ L₁)
--      (hb₂ : Subseq b₂ a)
--      (hL₂ : SeqLim b₂ L₂)
--      (h : L₁ ≠ L₂)
--      : ¬SeqConv a :=
--    by sorry
-- ---------------------------------------------------------------

module

import Mathlib.Tactic

-- a converge a L
def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

-- La sucesión a es convergente
def SeqConv (a : ℕ → ℝ) : Prop :=
  ∃ L, SeqLim a L

-- φ es una función de extracción.
def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

-- b es una subsucesión de a.
def Subseq (b a : ℕ → ℝ) : Prop :=
  ∃ φ, IsExtraction φ ∧ b = a ∘ φ

variable {a b₁ b₂ : ℕ → ℝ}
variable {L L₁ L₂ : ℝ}


-- 1ª demostración
-- ===============

-- 4ª demostración (directa, con ε-δ y sin lemas auxiliares)
-- ==========================================================
-- Sea d = |L₁ - L₂| > 0 y ε = d/4. Para un n suficientemente grande,
-- los cuatro términos
--    b₁ n - L₁,  b₁ n - L,  b₂ n - L,  b₂ n - L₂
-- tienen valor absoluto menor que ε (recuérdese que b₁ n = a (φ₁ n) y
-- que φ₁ n ≥ n). Entonces
--    |L₁ - L₂| ≤ |L₁ - b₁ n| + |b₁ n - L| + |L - b₂ n| + |b₂ n - L₂| < 4ε = d,
-- lo que es una contradicción.

example
  (hb₁ : Subseq b₁ a)
  (hL₁ : SeqLim b₁ L₁)
  (hb₂ : Subseq b₂ a)
  (hL₂ : SeqLim b₂ L₂)
  (h : L₁ ≠ L₂)
  : ¬SeqConv a :=
by
  rintro ⟨L, hL⟩
  -- L : ℝ
  -- hL : SeqLim a L
  -- ⊢ False
  obtain ⟨φ₁, hφ₁, rfl⟩ := hb₁
  -- φ₁ : ℕ → ℕ
  -- hφ₁ : IsExtraction φ₁
  -- hL₁ : SeqLim (a ∘ φ₁) L₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := hb₂
  -- φ₂ : ℕ → ℕ
  -- hφ₂ : IsExtraction φ₂
  -- hL₂ : SeqLim (a ∘ φ₂) L₂
  have hd : 0 < |L₁ - L₂| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,  hk⟩  := hL  (|L₁ - L₂| / 4) (by linarith)
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < |L₁ - L₂| / 4
  obtain ⟨k₁, hk₁⟩ := hL₁ (|L₁ - L₂| / 4) (by linarith)
  -- k₁ : ℕ
  -- hk₁ : ∀ n ≥ k₁, |(a ∘ φ₁) n - L₁| < |L₁ - L₂| / 4
  obtain ⟨k₂, hk₂⟩ := hL₂ (|L₁ - L₂| / 4) (by linarith)
  -- k₂ : ℕ
  -- hk₂ : ∀ n ≥ k₂, |(a ∘ φ₂) n - L₂| < |L₁ - L₂| / 4
  obtain ⟨n, hn, hn₁, hn₂⟩ : ∃ n, k ≤ n ∧ k₁ ≤ n ∧ k₂ ≤ n :=
    ⟨k + k₁ + k₂, by omega, by omega, by omega⟩
  -- n : ℕ
  -- hn : k ≤ n
  -- hn₁ : k₁ ≤ n
  -- hn₂ : k₂ ≤ n
  have h1 : |a (φ₁ n) - L| < |L₁ - L₂| / 4 := hk  (φ₁ n) (le_trans hn  (StrictMono.le_apply hφ₁))
  have h2 : |(a ∘ φ₁) n - L₁| < |L₁ - L₂| / 4 := hk₁ n hn₁
  have h3 : |a (φ₂ n) - L| < |L₁ - L₂| / 4 := hk (φ₂ n) (le_trans hn  (StrictMono.le_apply hφ₂))
  have h4 : |(a ∘ φ₂) n - L₂| < |L₁ - L₂| / 4 := hk₂ n hn₂
  simp only [Function.comp] at h2 h4
  -- h2 : |a (φ₁ n) - L₁| < |L₁ - L₂| / 4
  -- h4 : |a (φ₂ n) - L₂| < |L₁ - L₂| / 4
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  -- h1a : -(|L₁ - L₂| / 4) < a (φ₁ n) - L
  -- h1b : a (φ₁ n) - L < |L₁ - L₂| / 4
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  -- h2a : -(|L₁ - L₂| / 4) < a (φ₁ n) - L₁
  -- h2b : a (φ₁ n) - L₁ < |L₁ - L₂| / 4
  obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
  -- h3a : -(|L₁ - L₂| / 4) < a (φ₂ n) - L
  -- h3b : a (φ₂ n) - L < |L₁ - L₂| / 4
  obtain ⟨h4a, h4b⟩ := abs_lt.mp h4
  -- h4a : -(|L₁ - L₂| / 4) < a (φ₂ n) - L₂
  -- h4b : a (φ₂ n) - L₂ < |L₁ - L₂| / 4
  have h5 : |L₁ - L₂| < |L₁ - L₂| := by
    calc |L₁ - L₂|
         < 4 * (|L₁ - L₂| / 4) := abs_lt.mpr ⟨by linarith, by linarith⟩
       _ = |L₁ - L₂|           := by ring
  exact (lt_self_iff_false |L₁ - L₂|).mp h5

-- 5ª demostración (con la topología de Mathlib)
-- =============================================
-- Se identifica SeqLim con Filter.Tendsto y se usan la unicidad del
-- límite (tendsto_nhds_unique) y la composición con una extracción,
-- que tiende a infinito (StrictMono.tendsto_atTop).

lemma SeqLim_iff_tendsto :
  SeqLim a L ↔ Filter.Tendsto a Filter.atTop (nhds L) :=
by
  rw [Metric.tendsto_atTop]
  -- ⊢ SeqLim a L ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) L < ε
  simp only [SeqLim, Real.dist_eq]

example
  (hb₁ : Subseq b₁ a)
  (hL₁ : SeqLim b₁ L₁)
  (hb₂ : Subseq b₂ a)
  (hL₂ : SeqLim b₂ L₂)
  (h : L₁ ≠ L₂)
  : ¬SeqConv a :=
by
  rintro ⟨L, hL⟩
  -- L : ℝ
  -- hL : SeqLim a L
  -- ⊢ False
  obtain ⟨φ₁, hφ₁, rfl⟩ := hb₁
  -- φ₁ : ℕ → ℕ
  -- hφ₁ : IsExtraction φ₁
  -- hL₁ : SeqLim (a ∘ φ₁) L₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := hb₂
  -- φ₂ : ℕ → ℕ
  -- hφ₂ : IsExtraction φ₂
  -- hL₂ : SeqLim (a ∘ φ₂) L₂
  have hL' : Filter.Tendsto a Filter.atTop (nhds L) :=
    SeqLim_iff_tendsto.mp hL
  have t₁ : Filter.Tendsto (a ∘ φ₁) Filter.atTop (nhds L) :=
    hL'.comp (StrictMono.tendsto_atTop hφ₁)
  have t₂ : Filter.Tendsto (a ∘ φ₂) Filter.atTop (nhds L) :=
    hL'.comp (StrictMono.tendsto_atTop hφ₂)
  exact h ((tendsto_nhds_unique (SeqLim_iff_tendsto.mp hL₁) t₁).trans
           (tendsto_nhds_unique (SeqLim_iff_tendsto.mp hL₂) t₂).symm)
