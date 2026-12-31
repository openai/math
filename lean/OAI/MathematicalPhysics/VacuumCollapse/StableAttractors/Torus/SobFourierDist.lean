module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass

/-!
# Rapid decay and polynomial growth

The elementary distribution theory on the lattice:

* `HasOrder u s` means O(bracket^s). In particular, convolving with
  a rapidly decaying sequence preserves such bounds (`HasOrder.mulD`).
* `Slow` distributions satisfy such a bound for some s; `Fast`
  (the test functions on the Fourier side) for all s.

See also `Sobolev` for the quantitative Hilbert-scale viewpoint (and
the correspondences with `(tor d).Reg` and `(tor d).Fast`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ} {R : Type*} [NormedField R] [NormedAlgebra R ℂ]
  {u v w : D d} {s t : ℝ}

namespace HasOrder

theorem zero : HasOrder (0 : D d) s :=
  ⟨0, le_rfl, by simp⟩

theorem mono (hu : HasOrder u s) (hv : ∀ k, ‖v k‖ ≤ ‖u k‖) : HasOrder v s := by
  obtain ⟨C, hC, h⟩ := hu
  exact ⟨C, hC, fun k => (hv k).trans (h k)⟩

theorem of_finite (hu : (Function.support u).Finite) : HasOrder u s := by
  obtain ⟨C, hC⟩ := (hu.image (fun k => ‖u k‖ / wt k ^ s)).bddAbove
  refine ⟨max 0 C, by positivity, fun k => ?_⟩
  by_cases hk : u k = 0
  · rw [hk, norm_zero]; positivity
  exact (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (hC ⟨k, hk, rfl⟩))

theorem single (k : Z d) (z : ℂ) : HasOrder (Pi.single k z) s :=
  of_finite ((Set.finite_singleton k).subset Pi.support_single_subset)

theorem add (hu : HasOrder u s) (hv : HasOrder v s) : HasOrder (u+v) s := by
  obtain ⟨A, hA, hu⟩ := hu
  obtain ⟨B, hB, hv⟩ := hv
  refine ⟨A+B, by positivity, fun k => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hu k) (hv k))

theorem neg (hu : HasOrder u s) : HasOrder (-u) s :=
  hu.mono fun _ => by simp

theorem sub (hu : HasOrder u s) (hv : HasOrder v s) : HasOrder (u-v) s := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem smul (hu : HasOrder u s) (c : R) : HasOrder (c • u) s := by
  obtain ⟨A, hA, hu⟩ := hu
  refine ⟨‖c‖*A, by positivity, fun k => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)

theorem sum {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, HasOrder (u i) s) :
    HasOrder (∑ i ∈ t, u i) s :=
  Finset.sum_induction u (fun x => HasOrder x s) (fun _ _ => add) zero h

theorem reflect (hu : HasOrder u s) : HasOrder (fun k => u (-k)) s := by
  obtain ⟨A, hA, hu⟩ := hu
  exact ⟨A, hA, fun k => by simpa [wt_neg] using hu (-k)⟩

theorem conjD (hu : HasOrder u s) : HasOrder (conjD u) s :=
  hu.reflect.mono fun _ => by simp [Torus.conjD]

theorem transD (hu : HasOrder u s) (a : X d) : HasOrder (transD a u) s :=
  hu.mono fun _ => by simp

theorem dp (hu : HasOrder u s) (i : Fin d) : HasOrder (dp i u) (s+1) := by
  obtain ⟨A, hA, hu⟩ := hu
  refine ⟨A, hA, fun k => (norm_dp_le i u k).trans ?_⟩
  rw [Real.rpow_add (wt_pos _), Real.rpow_one, ← mul_assoc, mul_comm _ (wt k)]
  exact mul_le_mul_of_nonneg_left (hu k) (wt_nonneg k)

theorem dps (hu : HasOrder u s) (w : List (Fin d)) : HasOrder (dps w u) (s+w.length) := by
  induction w with
  | nil => simpa using hu
  | cons i w ih => simpa [dps_cons, ← add_assoc] using ih.dp i

theorem weaken (hu : HasOrder u s) (hst : s ≤ t) : HasOrder u t := by
  obtain ⟨A, hA, hu⟩ := hu
  refine ⟨A, hA, fun k => (hu k).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_wt k) hst) hA

theorem slow (hu : HasOrder u s) : Slow u :=
  ⟨_, hu⟩

theorem mul (hu : HasOrder u s) (hv : HasOrder v t) : HasOrder (u*v) (s+t) := by
  obtain ⟨A, hA, hu⟩ := hu
  obtain ⟨B, hB, hv⟩ := hv
  refine ⟨A*B, by positivity, fun k => ?_⟩
  rw [Pi.mul_apply, norm_mul, Real.rpow_add (wt_pos _), mul_mul_mul_comm A]
  exact mul_le_mul (hu k) (hv k) (norm_nonneg _) (by positivity)

theorem summable (hu : HasOrder u s) (hs : s < -(d : ℝ)) : Summable u := by
  obtain ⟨A, _, hu⟩ := hu
  exact ((summable_wt hs).mul_left A).of_norm_bounded hu

end HasOrder

theorem Fast.summable_wt (hu : Fast u) (s : ℝ) : Summable fun k => wt k ^ s * ‖u k‖ := by
  obtain ⟨a, ha⟩ := exists_lt (-(d : ℝ))
  obtain ⟨C, hC, h⟩ := hu (a-s)
  refine ((Torus.summable_wt ha).mul_left C).of_norm_bounded fun k => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (h k) (by positivity))
  rw [mul_left_comm, ← Real.rpow_add (wt_pos k), add_sub_cancel]

namespace HasOrder

private theorem conv_bound (hu : HasOrder u s) (hv : Fast v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, SumBd (fun l => v l * u (k-l)) (C * wt k ^ s) := by
  obtain ⟨A, hA, h⟩ := hu
  obtain ⟨B, hb⟩ : ∃ B, SumBd (fun l => wt l ^ |s| * ‖v l‖) B :=
    ⟨_, SumBd.of_abs (hv.summable_wt _).norm⟩
  have := hb.nonneg
  refine ⟨A * 2^|s| * B, by positivity, fun k => ?_⟩
  rw [mul_right_comm]
  refine hb.scale (by positivity) fun l => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖v l‖ * (A * wt (k-l) ^ s) := by gcongr; exact h _
    _ ≤ ‖v l‖ * (A * (2^|s| * wt l ^ |s| * wt k ^ s)) := by
      gcongr
      simpa only [← sub_eq_neg_add, wt_neg] using wt_mul (-l) k s
    _ = _ := by ring

theorem mulD (hu : HasOrder u s) (hv : Fast v) : HasOrder (mulD u v) s := by
  rw [mulD_comm]
  obtain ⟨C, hC, h⟩ := hu.conv_bound hv
  exact ⟨C, hC, fun k => (h k).le⟩

end HasOrder

theorem slow_of_summable (h : Summable u) : Slow u := by
  have hb := SumBd.of_abs h.norm
  exact ⟨0, _, hb.nonneg, fun k => by simpa using hb.each k⟩

namespace Slow

theorem zero : Slow (0 : D d) :=
  ⟨0, HasOrder.zero⟩

theorem mono (hu : Slow u) (hv : ∀ k, ‖v k‖ ≤ ‖u k‖) : Slow v :=
  hu.elim fun _ h => (h.mono hv).slow

theorem of_finite (hu : (Function.support u).Finite) : Slow u :=
  ⟨0, HasOrder.of_finite hu⟩

theorem single (k : Z d) (z : ℂ) : Slow (Pi.single k z) :=
  ⟨0, HasOrder.single ..⟩

theorem add (hu : Slow u) (hv : Slow v) : Slow (u+v) := by
  obtain ⟨a, hu⟩ := hu
  obtain ⟨b, hv⟩ := hv
  exact ⟨max a b, (hu.weaken (le_max_left ..)).add (hv.weaken (le_max_right ..))⟩

theorem neg (hu : Slow u) : Slow (-u) :=
  hu.elim fun _ h => h.neg.slow

theorem sub (hu : Slow u) (hv : Slow v) : Slow (u-v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem smul (hu : Slow u) (c : R) : Slow (c • u) :=
  hu.elim fun _ h => (h.smul c).slow

theorem sum {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, Slow (u i)) :
    Slow (∑ i ∈ t, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem reflect (hu : Slow u) : Slow (fun k => u (-k)) :=
  hu.elim fun _ h => h.reflect.slow

theorem conjD (hu : Slow u) : Slow (conjD u) :=
  hu.elim fun _ h => h.conjD.slow

theorem transD (hu : Slow u) (a : X d) : Slow (transD a u) :=
  hu.elim fun _ h => (h.transD a).slow

theorem dp (hu : Slow u) (i : Fin d) : Slow (dp i u) :=
  hu.elim fun _ h => (h.dp i).slow

theorem dps (hu : Slow u) (w : List (Fin d)) : Slow (dps w u) :=
  hu.elim fun _ h => (h.dps w).slow

theorem one : Slow (1 : D d) :=
  ⟨0, 1, zero_le_one, by simp⟩

theorem mul (hu : Slow u) (hv : Slow v) : Slow (u*v) := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  exact ⟨_, hu.mul hv⟩

theorem compat (hu : Slow u) (hv : Fast v) : Compat u v := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, _, h⟩ := hu.conv_bound hv
  exact Compat.symm fun k => (h k).summable

theorem mulD (hu : Slow u) (hv : Fast v) : Slow (mulD u v) :=
  hu.elim fun _ h => (h.mulD hv).slow

end Slow

namespace Fast

theorem zero : Fast (0 : D d) :=
  fun _ => HasOrder.zero

theorem mono (hu : Fast u) (hv : ∀ k, ‖v k‖ ≤ ‖u k‖) : Fast v :=
  fun s => (hu s).mono hv

theorem of_finite (hu : (Function.support u).Finite) : Fast u :=
  fun _ => HasOrder.of_finite hu

theorem single (k : Z d) (z : ℂ) : Fast (Pi.single k z) :=
  fun _ => HasOrder.single ..

theorem add (hu : Fast u) (hv : Fast v) : Fast (u+v) :=
  fun s => (hu s).add (hv s)

theorem neg (hu : Fast u) : Fast (-u) :=
  fun s => (hu s).neg

theorem sub (hu : Fast u) (hv : Fast v) : Fast (u-v) :=
  fun s => (hu s).sub (hv s)

theorem smul (hu : Fast u) (c : R) : Fast (c • u) :=
  fun s => (hu s).smul c

theorem sum {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, Fast (u i)) :
    Fast (∑ i ∈ t, u i) :=
  fun s => HasOrder.sum t (fun i hi => h i hi s)

theorem reflect (hu : Fast u) : Fast (fun k => u (-k)) :=
  fun s => (hu s).reflect

theorem conjD (hu : Fast u) : Fast (conjD u) :=
  fun s => (hu s).conjD

theorem transD (hu : Fast u) (a : X d) : Fast (transD a u) :=
  fun s => (hu s).transD a

theorem dp (hu : Fast u) (i : Fin d) : Fast (dp i u) := by
  intro s; simpa using (hu (s-1)).dp i

theorem dps (hu : Fast u) (w : List (Fin d)) : Fast (dps w u) := by
  intro s; simpa using (hu (s-w.length)).dps w

theorem slow (hu : Fast u) : Slow u :=
  ⟨0, hu 0⟩

theorem mul (hu : Fast u) (hv : Slow v) : Fast (u*v) := by
  obtain ⟨s, hv⟩ := hv
  intro t
  simpa using (hu (t-s)).mul hv

theorem compat (hu : Fast u) (hv : Slow v) : Compat u v :=
  (hv.compat hu).symm

theorem mulD (hu : Fast u) (hv : Fast v) : Fast (mulD u v) :=
  fun s => (hu s).mulD hv

theorem summable (hu : Fast u) : Summable u := by
  obtain ⟨s, hs⟩ := exists_lt (-(d : ℝ))
  exact (hu s).summable hs

theorem of_nat (h : ∀ n : ℕ, HasOrder u (-(n : ℝ))) : Fast u := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt (-s)
  exact (h n).weaken (neg_lt.mp hn).le

end Fast

theorem Slow.compat₃ (hu : Slow u) (hv : Fast v) (hw : Fast w) : Compat₃ u v w := by
  apply (hv.compat hw.slow).compat₃
  exact hu.compat ((hv.mono fun _ => by simp).mulD (hw.mono fun _ => by simp))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
