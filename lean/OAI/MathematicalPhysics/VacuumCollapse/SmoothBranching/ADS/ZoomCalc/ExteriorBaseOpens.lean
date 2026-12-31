module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Quantitative openness from an inverse Lipschitz estimate

The open mapping property `open_ball` for an analytic map in K, given
a lower bound on expansion. We work on size-balls; in addition to local
analyticity we require a lift on the closed ball. We get a quantitative
image neighborhood, not just in prices.

Proof: a small target has a nearest point in the image (by compactness
in the zoom sense, using lifts), and this minimizer is interior in the
source. Inverse Lipschitz implies a nonsingular differential, hence
any nonzero residual can be shrunk by moving infinitesimally there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Cart Filter

variable [Zoom] [GenericTheory]
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

namespace Opens

/-- A price limit is also a size limit. -/
theorem small {ι : Type} {l : Filter ι} {g : ι → A} {x : A}
    (h : LimZ l g x) {r : K} (hr : 0 < r) :
    ∀ᶠ t in l, size (g t - x) < r := by
  obtain ⟨p,hp⟩ := exists_low hr.ne'
  filter_upwards [h.high p] with t ht
  exact (le_abs_self _).trans_lt ((high_size.mpr ht).abs_lt hp |>.trans_eq (abs_of_pos hr))

theorem inside {x c : A} {r : K} (hx : size (x-c) < r) :
    ∀ᶠ y in nhdsZ x, size (y-c) < r := by
  filter_upwards [small LimZ.id (sub_pos.mpr hx)] with y hy
  have h := (size_add_le (y-x) (x-c)).trans_lt (lt_sub_iff_add_lt.mp hy)
  rwa [sub_add_sub_cancel] at h

omit [GenericTheory] in
private theorem line {x v : A} :
    Tendsto (fun t : K => x + t • v) (puncturedZ 0) (nhdsZ x) := by
  simpa using ((LimZ.const x).add ((LimZ.punctured (x := (0:K))).smul (.const v))).tendsto

variable {f : A → B} {x v : A} {L : K}

/-- An expansion bound near `x` implies one at the differential. -/
theorem expansion (pos : 0 < L)
    (h : ∀ᶠ y in nhdsZ x, size (y-x) ≤ L * size (f y - f x))
    {w : B} (hw : HasDifZ f x v w) :
    size v ≤ L * size w := by
  rw [← div_le_iff₀' pos]
  by_contra! bad
  obtain ⟨t,hn,hl,ht⟩ :=
    (eventually_ne_puncturedZ.and (((line (v := v)).eventually h).and
      (small hw.limZ (sub_pos.mpr bad)))).exists
  have tri := size_add_le (t⁻¹ • (f (x + t • v) - f x) - w) w
  have ub := tri.trans_lt (lt_sub_iff_add_lt.mp ht)
  rw [sub_add_cancel, size_smul, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr hn),
    ← mul_div_assoc, lt_div_iff₀' pos] at ub
  rw [add_sub_cancel_left, size_smul] at hl
  exact ub.not_ge hl

omit [GenericTheory] in
private theorem step {P : K → Prop} (h : ∀ᶠ t in puncturedZ 0, P t) :
    ∃ t, 0 < t ∧ P t := by
  obtain ⟨p,hp⟩ := eventually_puncturedZ_zero_iff.mp h
  obtain ⟨t,hn,ht⟩ := (eventually_ne_puncturedZ.and
    ((LimZ.punctured (x := (0:K))).high p)).exists
  rw [sub_zero] at ht
  exact ⟨|t|, abs_pos.mpr hn, hp _ ht.price.abs (abs_ne_zero.mpr hn)⟩

/-- No nonzero residual at an interior minimum if a suitable direction
exists. -/
theorem no_residual {b : B}
    (m : ∀ᶠ y in nhdsZ x, size (f x - b) ≤ size (f y - b))
    (h : HasDifZ f x v (-(f x - b))) : f x = b := by
  by_contra n
  have s : 0 < size (f x - b) :=
    lt_of_le_of_ne (size_nonneg _) (Ne.symm (mt size_eq_zero.mp (sub_ne_zero.mpr n)))
  obtain ⟨t,ht,hu,hm,herr⟩ := step ((small LimZ.punctured zero_lt_one).and
    (((line (v := v)).eventually m).and (small h.limZ s)))
  rw [size_k, sub_zero, abs_of_pos ht] at hu
  let a := f x - b
  let c := f (x + t • v) - f x
  have e : t • (t⁻¹ • c - -a) + (1-t) • a = f (x + t • v) - b := by
    rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ ht.ne', sub_smul, one_smul]
    unfold a c
    abel
  rw [← e] at hm
  apply hm.not_gt
  refine (size_add_le _ _).trans_lt ?_
  rw [size_smul, size_smul, abs_of_pos ht, abs_of_pos (sub_pos.mpr hu),
    sub_mul, one_mul, add_comm, sub_add, sub_lt_self_iff]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left herr ht)

theorem onto [ArcTheory] (dim : Module.finrank K A = Module.finrank K B)
    (pos : 0 < L) (ana : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, size (y-x) ≤ L * size (f y - f x)) :
    Function.Surjective (difZ f x) := by
  have : FiniteDimensional K A :=
    .of_injective coord.toLinearMap coord.injective
  have : FiniteDimensional K B :=
    .of_injective coord.toLinearMap coord.injective
  change Function.Surjective ana.difZLinear
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hle := expansion pos h (ana.hasDifZ u)
  rw [ana.difZLinear_apply] at hu
  rw [hu, size_zero, mul_zero] at hle
  exact size_eq_zero.mp (hle.antisymm (size_nonneg _))

end Opens

variable [IntegrationTheory]
  {R S : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem Opens.compact (c : A) {r : K} (hr : 0 ≤ r) :
    CompactZ {x | size (x-c) ≤ r} := by
  let a : A := r • Cart.one
  have ha (i) : coord a i = r := by simp [a]
  suffices h : {x | size (x-c) ≤ r} = (boxZ (c-a) (c+a)).set by
    rw [h]
    exact MeasureZ.Finite.compact_set
  rw [boxZ_set]
  ext x
  rw [Set.mem_ofPred_eq, size_le_iff, and_iff_right hr, Cart.uIcc, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, ha]
  rw [Set.uIcc_of_le ((sub_le_self _ hr).trans (le_add_of_nonneg_right hr)), abs_le,
    Set.mem_Icc, neg_le_sub_iff_le_add, sub_le_iff_le_add, sub_le_iff_le_add, add_comm r]

/-- The image of a size ball contains an open ball of radius `r / (2*L)`. -/
theorem open_ball [ArcTheory] {f : A → B} {c : A} {r L : K}
    (dim : Module.finrank K A = Module.finrank K B)
    (pos : 0 < L) (lift : LiftsOn f {x | size (x-c) ≤ r})
    (ana : ∀ x, size (x-c) < r → HolAt f x)
    (bd : ∀ x y, size (x-c) ≤ r → size (y-c) ≤ r →
      size (x-y) ≤ L * size (f x - f y))
    (b : B) (small : 2 * L * size (b - f c) < r) :
    ∃ x, f x = b ∧ size (x-c) ≤ L * size (b - f c) := by
  have hr := lt_of_le_of_lt (mul_nonneg
    (mul_nonneg (by norm_num) pos.le) (size_nonneg _)) small
  have hc : size (c-c) ≤ r := by simpa only [sub_self, size_zero] using hr.le
  obtain ⟨x, hx, m⟩ := (Opens.compact c hr.le).exists_isMinOn ⟨c, hc⟩
    ((lift.sub (.const b)).post lifts_size)
  have inner : size (x-c) < r := by
    refine (bd x c hx hc).trans_lt (lt_of_le_of_lt ?_ small)
    rw [mul_comm 2, mul_assoc, two_mul]
    apply mul_le_mul_of_nonneg_left _ pos.le
    have mx : size (f x - b) ≤ size (f c - b) := m hc
    rw [← neg_sub b (f c), size_neg] at mx
    have h := size_add_le (f x - b) (b - f c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add_left mx _)
  have hol := ana x inner
  have near := Opens.inside inner
  obtain ⟨v, hv⟩ := Opens.onto dim pos hol (near.mono fun y hy => bd y x hy.le hx)
    (-(f x - b))
  have hit := Opens.no_residual (near.mono fun _ hy => m hy.le)
    ((hol.hasDifZ v).congr_value hv)
  exact ⟨x, hit, hit ▸ bd x c hx hc⟩

/-- Another ingredient that can be useful with openness: a Lipschitz
upper bound, here in terms of directional derivatives along just the
segment. -/
theorem Opens.segment {f : A → B} {s : Set A} {L : K} {x y : A}
    (lift : LiftsOn f s)
    (seg : ∀ t : K, t ∈ Set.Icc 0 1 → x + t • (y-x) ∈ s)
    (hL : 0 ≤ L)
    (bd : ∀ z ∈ s, ∃ v, HasDifZ f z (y-x) v ∧ size v ≤ L) :
    size (f y - f x) ≤ L := by
  let g (t : K) := f (x + t • (y-x))
  have lift' : LiftsOn g (Set.Icc 0 1) :=
    lift.comp ((LiftsOn.const x).add (.smul .id (.const _))) (fun _ ht => seg _ ht)
  have diff (t : K) (ht : t ∈ Set.Ioo 0 1) :
      HasDifZ g t 1 (difZ g t 1) ∧ size (difZ g t 1) ≤ L := by
    obtain ⟨v,hv,k⟩ := bd _ (seg t (Set.Ioo_subset_Icc_self ht))
    have d : HasDifZ g t 1 v := by
      refine hv.congr_line (.of_forall (fun u => ?_))
      simp only [g, smul_eq_mul, mul_one, add_smul, add_assoc]
    rw [d.difZ]
    exact ⟨d,k⟩
  refine size_le_iff.mpr ⟨hL, fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := mean_valueZ (f' := fun u => coord (difZ g u 1) i) zero_lt_one
    (lift'.coord.apply i) (fun u hu => ((diff u hu).1.linear coord.toLinearMap).apply i)
  have gy : g 1 = f y := by unfold g; rw [one_smul, add_sub_cancel]
  have gx : g 0 = f x := by simp [g]
  rw [gy, gx, sub_zero, mul_one] at e
  rw [map_sub, Pi.sub_apply, e]
  exact (abs_coord_le_size _ i).trans (diff t ht).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
