module
public import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A slope inequality for monotone functions concave in some directions

If a direction `u` is dominated by a positive combination of other directions,
a slope along `u` is bounded above by the combination of *backward* slopes
along the other directions. This uses monotonicity and concavity only in the
given directions (plus monotonicity in the slack direction).
-/

public section
open Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {D : Set V} {F : V → ℝ} {w x : V}

/-- Invariance of a domain and monotonicity along a ray. -/
@[expose] def Asc (D : Set V) (F : V → ℝ) (w : V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃t : ℚ⦄, 0 ≤ t → x + t • w ∈ D ∧ F x ≤ F (x + t • w)

/-- Also with concavity. -/
structure Along (D : Set V) (F : V → ℝ) (w : V) : Prop where
  asc : Asc D F w
  twice ⦃x : V⦄ : x ∈ D → ∀ ⦃t : ℚ⦄, 0 < t →
    F x + F (x + t • w + t • w) ≤ F (x + t • w) + F (x + t • w)

theorem Along.secant (h : Along D F w) (hx : x ∈ D)
    {s t : ℚ} (hs : 0 ≤ s) (ht : s ≤ t) :
    s * (F (x + t • w) - F x) ≤ (t : ℝ) * (F (x + s • w) - F x) := by
  have mid : MidConvex 0 (fun z : ℚ => -F (x + z • w)) := by
    intro z a hz ha
    simp only [add_smul, ← add_assoc]
    linear_combination h.twice (h.asc hx hz).1 ha
  have m := mid.chord le_rfl hs ht
  simp only [zero_smul, add_zero, Rat.cast_zero, sub_zero] at m
  linear_combination m

theorem Asc.sum {ι : Type*} (s : Finset ι) (v : ι → V)
    (h : ∀ i ∈ s, Asc D F (v i)) :
    Asc D F (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx t ht
    simpa using hx
  | @insert i s hi ih =>
    intro x hx t ht
    rw [Finset.sum_insert hi, smul_add, ← add_assoc]
    obtain ⟨hy,h₁⟩ := h i (Finset.mem_insert_self ..) hx ht
    obtain ⟨hz,h₂⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hy ht
    exact ⟨hz,h₁.trans h₂⟩

private theorem Along.prev (h : Along D F w) {d t : ℚ}
    (hd : 0 < d) (hx : x - d • w ∈ D) (ht : 0 ≤ t) :
    F (x + t • w) - F x ≤ t * ((F x - F (x - d • w)) / (d : ℝ)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have g := h.secant hx hd.le (le_add_of_nonneg_right ht)
  rw [add_smul, ← add_assoc, sub_add_cancel, Rat.cast_add] at g
  linear_combination g

private theorem telescope {ι : Type*} (s : Finset ι) (v : ι → V)
    (δ : ι → ℚ) (hx : x ∈ D)
    (h : ∀ i ∈ s, Along D F (v i))
    (hd : ∀ i ∈ s, 0 < δ i ∧ x - δ i • v i ∈ D)
    {t : ℚ} (ht : 0 ≤ t) {M : ℝ}
    (hM : F (x + t • ∑ i ∈ s, v i) ≤ M) :
    F (x + t • ∑ i ∈ s, v i) - F x ≤
      t * ∑ i ∈ s, (M - F (x - δ i • v i)) / δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z := ∑ j ∈ s, v j
    have e : x + t • ∑ j ∈ insert i s, v j = (x + t • z) + t • v i := by
      rw [Finset.sum_insert hi, add_comm (v i), smul_add, ← add_assoc]
    rw [e] at hM ⊢
    have hs (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hz : Asc D F z := .sum s v fun j hj => (hs j hj).asc
    have hv := h i (Finset.mem_insert_self ..)
    have hzM := ((hv.asc (hz hx ht).1 ht).2).trans hM
    obtain ⟨hd', hx'⟩ := hd i (Finset.mem_insert_self ..)
    obtain ⟨hy, hxy⟩ := hz hx' ht
    rw [sub_add_eq_add_sub] at hy hxy
    rw [Finset.sum_insert hi, mul_add,
      ← sub_add_sub_cancel _ (F (x + t • z)) (F x)]
    refine add_le_add ((hv.prev hd' hy ht).trans ?_)
      (ih hs (fun j hj => hd j (Finset.mem_insert_of_mem hj)) hzM)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub hzM hxy) (by positivity)) (by positivity)

private theorem solved {ι : Type*} (s : Finset ι) (δ : ι → ℚ) (p : ι → ℝ)
    (M c t : ℝ) (h : M-c ≤ t * ∑ i ∈ s, (M - p i) / δ i) :
    (1 - t * ∑ i ∈ s, (δ i : ℝ)⁻¹) * (M-c) ≤
      t * ∑ i ∈ s, (c - p i) / δ i := by
  have e : ∑ i ∈ s, (M - p i) / δ i =
      (M-c) * ∑ i ∈ s, (δ i : ℝ)⁻¹ + ∑ i ∈ s, (c - p i) / δ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h
  linear_combination h

/-- Forward slope in one direction, charged by backward slopes in many directions. -/
theorem bound {ι : Type*} (s : Finset ι) (v : ι → V)
    (δ : ι → ℚ) {u : V} {b : ℚ} (hb : 0 ≤ b) (hx : x ∈ D)
    (hu : Along D F u)
    (hv : ∀ i ∈ s, Along D F (v i))
    (hd : ∀ i ∈ s, 0 < δ i ∧ x - δ i • v i ∈ D)
    (hs : Asc D F (b • ∑ i ∈ s, v i - u))
    {t : ℚ} (ht : 0 < t) :
    F (x + t • u) - F x ≤
      (t : ℝ) * b * ∑ i ∈ s, (F x - F (x - δ i • v i)) / (δ i : ℝ) := by
  let k (e : ℚ) : ℝ := 1 - ((e * b : ℚ) : ℝ) * ∑ i ∈ s, (δ i : ℝ)⁻¹
  have hk : Tendsto k (𝓝[>] 0) (𝓝 1) := by
    simp only [k, Rat.cast_mul]
    have he : Tendsto (fun e : ℚ => (e : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Rat.continuous_coe_real.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((he.mul_const (b:ℝ)).mul_const (∑ i ∈ s, (δ i : ℝ)⁻¹))
  rw [← one_mul (F _ - _)]
  refine le_of_tendsto (hk.mul_const _) ?_
  filter_upwards [hk.eventually_const_le (show (0:ℝ) < 1 by exact zero_lt_one),
    Ioc_mem_nhdsGT ht] with e hke ⟨he, het⟩
  have h₁ := hu.secant hx he.le het
  have h₂ := (hs (hu.asc hx he.le).1 he.le).2
  rw [smul_sub, ← mul_smul, add_assoc, add_comm (e • u),
    sub_add_cancel] at h₂
  have h₃ := solved s δ _ _ _ _ (telescope s v δ hx hv hd
    (mul_nonneg he.le hb) le_rfl)
  apply le_of_mul_le_mul_left _ (show 0 < (e : ℝ) by positivity)
  change k e * _ ≤ _ at h₃
  rw [Rat.cast_mul] at h₃
  linear_combination (k e) * h₁ + (k e) * (t : ℝ) * h₂ + (t : ℝ) * h₃

/-- Aggregate bound when each index `i` sees directions indexed by
the incidences `e ∈ σ i`, and aggregate slopes for each direction are capped. -/
theorem budget {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (σ : I → Finset E) (r : I → V → ℝ) (u : V) (v : E → V) (cap : E → ℝ)
    {b : ℚ} (hb : 0 ≤ b) (hx : x ∈ D)
    (hu : ∀ i, Along D (r i) u)
    (hv : ∀ i e, Along D (r i) (v e))
    (hs : ∀ i, Asc D (r i) (b • ∑ e ∈ σ i, v e - u))
    (pay : ∀ e, ∃ d : ℚ, (0 < d ∧ x - d • v e ∈ D) ∧
      (∑ i with e ∈ σ i, (r i x - r i (x - d • v e))) ≤ (d : ℝ) * cap e)
    {t : ℚ} (ht : 0 < t) :
    (∑ i, (r i (x + t • u) - r i x)) ≤ (t : ℝ) * b * ∑ e, cap e := by
  choose δ hδ hpay using pay
  have hf (i) := bound (σ i) v δ hb hx (hu i)
    (fun e _ => hv i e) (fun e _ => hδ e) (hs i) ht
  refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e => {i | e ∈ σ i})
      (by simp)]
  refine Finset.sum_le_sum fun e _ => ?_
  have he : 0 < (δ e : ℝ) := by exact_mod_cast (hδ e).1
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ he, mul_comm]
  exact hpay e

/-- Doubling rigidifies midpoint concavity on a ray of zero intercept. -/
theorem proportional (f : ℚ → ℝ)
    (mid : ∀ x t, 0 < x → 0 < t → f x + f (x+t+t) ≤ f (x+t) + f (x+t))
    (dbl : ∀ x, 0 < x → f (x+x) = f x + f x)
    (q : ℚ) (hq : 0 < q) : f q = q * f 1 := by
  let g (x : ℚ) := if 0 < x then -(f x) else 0
  have mc : MidConvex 0 g := by
    intro x t hx ht
    rcases eq_or_lt_of_le hx with h|h
    · subst x
      simp only [g, lt_self_iff_false, ite_false, zero_add, ite_eq_left ht, ite_eq_left (add_pos ht ht),
        dbl _ ht]
      exact le_of_eq (by ring)
    · simp only [g, ite_eq_left h, ite_eq_left (add_pos h ht), ite_eq_left (add_pos (add_pos h ht) ht)]
      linear_combination mid x t h ht
  have mono {x y : ℚ} (hx : 0 < x) (hy : x ≤ y) :
      x * f y ≤ y * f x := by
    have e := mc.chord le_rfl hx.le hy
    simp only [g, lt_self_iff_false, ite_false, ite_eq_left hx, ite_eq_left (hx.trans_le hy),
      Rat.cast_zero, sub_zero] at e
    linear_combination e
  have all {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
      x * f y ≤ y * f x := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, x ≤ 2 ^ n * y := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x/y) (show (1 : ℚ) < 2 by simp)
      exact ⟨n, ((div_lt_iff₀ hy).mp hn).le⟩
    induction n generalizing y with
    | zero => exact mono hx (by simpa using hn)
    | succ n ih =>
      have e := ih (add_pos hy hy) (by simpa only [pow_succ, mul_assoc,
        two_mul] using hn)
      rw [dbl _ hy, Rat.cast_add] at e
      linear_combination e / 2
  exact le_antisymm (by simpa using all zero_lt_one hq) (by simpa using all hq zero_lt_one)

end OAI.NumberTheory.BSD.RADCOM.RankVar
