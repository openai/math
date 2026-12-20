module
public import OAI.NumberTheory.HeckeWeil.Flats.Balance
public import OAI.NumberTheory.HeckeWeil.Flats.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical

@[oom_inline] abbrev Ticks := Bool → ℕ
/-- All four counters (phase × low/high). -/
@[oom_inline] abbrev Meter := Bool → Ticks

/-- Second-stage Balance with first-stage counters as side information
the test may depend on. -/
structure Side (L H m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter) (f : ι → ℚ) : Prop where
  low (t : Ticks → ℕ → ℚ) (c : ℤ) :
    (∀ k l, |t k l| ≤ 2 ^ (c + ↑(L * l))) →
      |∑ i, f i * t (μ i false) (μ i true false)| ≤ 2 ^ (c + m)
  high (t : Ticks → ℕ → ℕ → ℚ) (c : ℤ) :
    (∀ k l h, Ent (c - ↑(H * h)) (t k l h)) →
      Ent (c - ↑(L * m)) (∑ i, f i * t (μ i false) (μ i true false) (μ i true true))

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {μ : ι → Meter} {ν : κ → Meter} {f : ι → ℚ} {g : κ → ℚ}

namespace Side

variable {L H : ℕ}

theorem mono (h : Side L H m μ f) (le : m ≤ n) :
    Side L H n μ f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

theorem transfer (h : Side L H m μ f)
    (eq : ∀ t : Meter → ℚ,
      ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Side L H m ν g where
  low t c r := by
    rw [eq (fun a => t (a false) (a true false))]
    exact h.low t c r
  high t c r := by
    rw [eq (fun a => t (a false) (a true false) (a true true))]
    exact h.high t c r

theorem fixed (h : Balance L H m (fun i => μ i true false) (fun i => μ i true true) f)
    (k : Ticks) (cst : ∀ i, μ i false = k) : Side L H m μ f where
  low t c r := by simp only [cst]; exact h.low _ _ (r k)
  high t c r := by simp only [cst]; exact h.high _ _ (r k)

/-- Thus we can filter first by earlier counters, then by the new ones. -/
theorem filter (h : Side L H m μ f) (P : Ticks → Prop) [DecidablePred P] :
    Balance L H m (fun i => μ i true false) (fun i => μ i true true)
      (fun i => if P (μ i false) then f i else 0) where
  low t c r := by
    simpa [mul_ite, ite_mul] using h.low
      (fun k l => if P k then t l else 0) c
      (by
        intro k l
        split
        · exact r _
        · rw [abs_zero]; positivity)
  high t c r := by
    simpa [mul_ite, ite_mul] using h.high
      (fun k l u => if P k then t l u else 0) c
      (by
        intro k l u
        split
        · exact r _ _
        · exact Ent.zero)

theorem pair (hf : Side L H m μ f) (hg : Side L H n ν g) :
    Side L H (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' k l := ∑ j, g j * t (k + ν j false) (l + ν j true false)
    have hu k l : |t' k l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun z b => t (k + z) (l + b))
      intro z b; simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (k + z) (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' k l u :=
      ∑ j, g j * t (k + ν j false) (l + ν j true false) (u + ν j true true)
    have hu k l u : Ent (c - ↑(L * n) - ↑(H * u)) (t' k l u) := by
      rw [sub_right_comm]
      apply hg.high (fun z a b => t (k + z) (l + a) (u + b))
      intro z a b
      simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (k + z) (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Side L H m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Side L H n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) := by
  constructor
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact abs_sum_bits_int (fun i => (h i).low r c hr) (by omega)
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact Ent.sum fun i => ((h i).mono (show m ≤ n by omega)).high r c hr

end Side

section
variable (c : Scale)
@[oom_hint] def L1 := c.r0 ^ ⌜1000000000⌝
@[oom_hint] def H1 := c.r0 ^ ⌜3000000000⌝
@[oom_hint] def L2 := c.r ^ ⌜1000000000⌝
@[oom_hint] def H2 := c.r ^ ⌜3000000000⌝
@[oom_hint] def boost := c.r ^ ⌜100000⌝
end

/-- Two Balance conditions, with larger allowed loss in the second.
(Larger, for example, because stage-two bounds are calculated with
stage-one keys fixed, before summing these bounds.) -/
structure Twin (c : Scale) (m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter)
    (f : ι → ℚ) : Prop where
  first : Balance (L1 c) (H1 c) m (fun i => μ i false false) (fun i => μ i false true) f
  second : Side (L2 c) (H2 c) (boost c * m) μ f

namespace Twin
variable {c : Scale}

theorem transfer (h : Twin c m μ f)
    (eq : ∀ t : Meter → ℚ, ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Twin c m ν g :=
  ⟨h.first.transfer (fun t => eq (fun a => t (a false false) (a false true))),
    h.second.transfer eq⟩

theorem zero : Twin c m μ (fun _ => 0) where
  first := Balance.zero
  second := {
    low _ _ _ := by
      simp only [zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
    high _ _ _ := by simp [Ent.zero]
  }

theorem pair (hf : Twin c m μ f) (hg : Twin c n ν g) :
    Twin c (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) where
  first := hf.first.pair hg.first
  second := by rw [mul_add]; exact hf.second.pair hg.second

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : Ent (-↑m) x) :
    Twin c m (fun _ : ι => 0) (fun _ => x) where
  first := Balance.unit b (e.mono (by gcongr; oom))
  second := by
    apply Side.fixed _ 0 fun _ => rfl
    apply Balance.mono _ (show m ≤ _ by oom)
    exact Balance.unit b (e.mono (by gcongr; oom))

theorem scalar (h : Twin c m μ f) {x : ℚ}
    (b : |x| ≤ 2 ^ n) (e : Ent (-↑n) x) :
    Twin c (n + m) μ (fun i => x * f i) := by
  apply ((unit (ι := Unit) b e).pair h).transfer
  intro t; simp [Fintype.sum_prod_type]

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Twin c m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Twin c n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) where
  first := Balance.sigma (fun i => (h i).first) le
  second := by
    apply Side.sigma (fun i => (h i).second)
    refine le_trans ?_ (Nat.mul_le_mul_left (boost c) le)
    rw [mul_add]
    gcongr
    oom

theorem sum {f : κ → ι → ℚ} (h : ∀ j, Twin c m μ (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n) :
    Twin c n μ (fun i => ∑ j, f j i) := by
  apply (sigma h le).transfer
  intro t
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (μ i))]
  simp [Finset.sum_mul]

theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {μ : ∀ i, J i → Meter}
    (h : ∀ i, Twin c (mass i) (μ i) (f i))
    [Fintype (∀ i, J i)] :
    Twin c (∑ i, mass i) (fun x : ∀ i, J i => ∑ i, μ i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using Ent.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    apply ((h i).pair tail).transfer
    intro t
    apply Fintype.sum_equiv (Equiv.piSplitAt i J)
    intro x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => μ j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp)

/-- Truncate high aggregate counters (of any of the four kinds). -/
theorem cut (h : Twin c m μ f) (b : ℕ) {z : ℕ}
    (le : z + m ≤ c.r0 ^ ⌜500000000⌝ * (b + 1)) :
    Near z (∑ i, f i) (∑ i, if ∀ p q, μ i p q ≤ b then f i else 0) := by
  have h₀ := h.first.cut (z := z + 1) b (by oom [le]) (by oom [le])
  have h₁ := (h.second.filter (fun t => t false ≤ b ∧ t true ≤ b)).cut (z := z + 1) b
    (by oom [le]) (by oom [le])
  simpa [← ite_and, Bool.forall_bool, and_comm, and_left_comm, and_assoc]
    using h₀.trans (r := z) h₁ (by omega)

end Twin

end OAI.NumberTheory.HeckeWeil.Flats.Speed
