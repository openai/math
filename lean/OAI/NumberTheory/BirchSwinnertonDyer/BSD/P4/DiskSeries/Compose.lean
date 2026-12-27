module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Subst
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-! # Composition of disk maps, shifting the center -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset PowerSeries

namespace BSD.P4.DiskSeries

variable {K : Type*} [NormedField K]

variable {r s t A : ℝ}

lemma eq_constant_add (f : DiskSeries K r) :
    ∃ a g, f = algebraMap K _ a + X * g := by
  let a := constantCoeff f.val
  have h := X_dvd_iff.mpr (show constantCoeff (f.val - C a) = 0 by simp [a])
  obtain ⟨g,hg⟩ := h
  have hconv : Converges g r := by
    apply converges_of_sparse_bound
    intro s hs hs'
    obtain ⟨t,hst,htr⟩ := exists_between hs'
    have ht := hs.trans_lt hst
    obtain ⟨B,hB⟩ := f.converges.exists_bound ht.le htr
    have := hB.sub (bound_C a t)
    rw [hg, ← pow_one PowerSeries.X] at this
    exact ⟨_, ((this.cancel_pow ht).mono hst.le).norm_coeff_le_mul hs⟩
  refine ⟨a, ⟨g,hconv⟩, ext _ _ ?_⟩
  rw [map_add, AlgHom.commutes, algebraMap_eq, map_mul]
  exact (sub_eq_iff_eq_add'.mp hg)

lemma hom_fixed (φ : DiskSeries K r →ₐ[K] K⟦X⟧) (h : φ X = PowerSeries.X) (f : DiskSeries K r) :
    φ f = f.val := by
  ext i
  induction i generalizing f with
  | zero => obtain ⟨a,g,rfl⟩ := eq_constant_add f; simp [h]
  | succ i ih => obtain ⟨a,g,rfl⟩ := eq_constant_add f; simp [h, ih]

open PowerSeries.WithPiTopology

lemma size_continuous (r : ℝ) (n : ℕ) : Continuous fun f : K⟦X⟧ => size f r n := by
  unfold size
  split
  · exact Continuous.finset_sup'_apply
      (f := fun i f => ‖coeff i f‖ * max 0 r ^ i) _
      (fun _ _ => (continuous_coeff K _).norm.mul continuous_const)
  · exact continuous_finsetSum _ (fun _ _ => (continuous_coeff K _).norm.mul continuous_const)

variable [CompleteSpace K]

lemma summable_of_bound {ι : Type*} {f : ι → K⟦X⟧} {a : ι → ℝ}
    (hs : 0 < s) (ha : Summable a) (hf : ∀ i, Bound (f i) s (a i)) : Summable f := by
  rw [summable_iff_summable_coeff]
  intro n
  exact (ha.div_const (s^n)).of_norm_bounded fun i =>
    (le_div_iff₀ (pow_pos hs n)).mpr ((hf i).norm_coeff_le_mul hs.le n)

/-- A disk map into the open disk of radius r. -/
structure Lands (u : K⟦X⟧) (s t r : ℝ) : Prop where
  pos : 0 < s
  bound : Bound u s t
  lt : t < r

namespace Lands

variable {u : K⟦X⟧} (h : Lands u s t r)

include h in
lemma summable (f : DiskSeries K r) : Summable fun i => C (f.val.coeff i) * u^i :=
  summable_of_bound h.pos (f.converges h.bound.nonneg h.lt) fun i =>
    (bound_C _ _).mul (h.bound.pow i)

include h in
private lemma summable_mul (f g : DiskSeries K r) :
    Summable fun p : ℕ × ℕ =>
      (C (f.val.coeff p.1) * u^p.1) * (C (g.val.coeff p.2) * u^p.2) := by
  have ht := h.bound.nonneg
  exact summable_of_bound h.pos
    ((f.converges ht h.lt).mul_of_nonneg (g.converges ht h.lt)
      (fun _ => by positivity) (fun _ => by positivity)) fun p =>
    ((bound_C _ _).mul (h.bound.pow p.1)).mul ((bound_C _ _).mul (h.bound.pow p.2))

def arc (h : Lands u s t r) : DiskSeries K r →ₐ[K] K⟦X⟧ where
  toFun f := ∑' i, C (f.val.coeff i) * u^i
  map_zero' := by simp
  map_one' := by
    rw [tsum_eq_single 0]
    · simp
    intro i hi; simp [coeff_one, hi]
  map_add' f g := by
    simpa only [map_add,add_mul] using (h.summable f).tsum_add (h.summable g)
  map_mul' f g := by
    rw [(h.summable f).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (h.summable g) (h.summable_mul f g)]
    apply tsum_congr
    intro i
    rw [map_mul, coeff_mul, map_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [map_mul, ← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]
  commutes' a := by
    rw [AlgHom.commutes, algebraMap_eq, tsum_eq_single 0]
    · simp
    intro i hi; simp [coeff_C, hi]

@[simp] lemma arc_X : h.arc X = u := by
  change ∑' i, C (coeff i PowerSeries.X) * u^i = u
  rw [tsum_eq_single 1]
  · simp
  intro i hi; simp [coeff_X, hi]

lemma constant_arc (f : DiskSeries K r) (z : K) (huz : constantCoeff u = z) (hz : ‖z‖ < r) :
    constantCoeff (h.arc f) = eval z hz f := by
  have := (h.summable f).hasSum.map constantCoeff (continuous_constantCoeff K)
  apply this.unique
  simpa [Function.comp_def, huz] using f.hasSum_eval z hz

lemma bound_arc {f : DiskSeries K r} (hf : Bound f.val t A) :
    Bound (h.arc f) s A := by
  intro n
  apply le_of_tendsto' ((size_continuous s n).continuousAt.tendsto.comp
    (h.summable f).hasSum.tendsto_sum_nat)
  intro m
  obtain _|m := m
  · simpa using hf.nonneg
  exact (size_full_subst f.val (h.bound n) m).trans (hf m)

def disk (h : Lands u s t r) : DiskSeries K r →ₐ[K] DiskSeries K s :=
  h.arc.codRestrict (algebra K s) fun f => by
    obtain ⟨A,hA⟩ := f.converges.exists_bound h.bound.nonneg h.lt
    exact (h.bound_arc hA).converges

@[simp] lemma val_disk (f : DiskSeries K r) : (h.disk f).val = h.arc f := rfl

end Lands

open Real

/-- Shift by z, read at the new center. If a series vanishes to
order D there, bound the series at the starting center on the small disk. -/
lemma shift_arc (b H : ℝ) (hb : 0 < b) (ha : ¬ IsUltrametricDist K → 2 ≤ exp b)
    (hr : exp (-b) < r) (hH : 3*b < H)
    (z : K) (hz : ‖z‖ < r) (hz' : ‖z‖ ≤ exp (-H)) :
    ∃ φ : DiskSeries K r →ₐ[K] K⟦X⟧,
      (∀ f, constantCoeff (φ f) = eval z hz f) ∧
      ∀ f A, Bound f.val (exp (-b)) A →
        ∀ D : ℕ, (∀ i < D, (φ f).coeff i = 0) →
        Bound f.val (exp (-H)) (exp ((-H + 3*b)*D) * A) := by
  have h1 := one_le_exp hb.le
  have hl : Lands (C z + PowerSeries.X) (exp (-(2*b))) (exp (-b)) r := by
    refine ⟨exp_pos _, fun n => ?_, hr⟩
    have hc : size (C z) (exp (-(2*b))) n ≤ exp (-(2*b)) := by
      rw [size_C]; exact hz'.trans (exp_le_exp.mpr (by linarith))
    apply (size_add h1 ha hc (size_X_le (exp_pos _).le n)).trans
    rw [← exp_add, exp_le_exp]; linarith
  refine ⟨hl.arc, fun f => hl.constant_arc f _ (by simp) hz, ?_⟩
  have hk : Lands (PowerSeries.X - C z) (exp (-H)) (exp (b-H)) (exp (-(2*b))) := by
    refine ⟨exp_pos _, fun n => ?_, exp_lt_exp.mpr (by linarith)⟩
    rw [sub_eq_add_neg b, exp_add]
    exact size_sub h1 ha (size_X_le (exp_pos _).le n) (by simpa)
  have hx : hl.disk X = algebraMap K _ z + X := ext _ _ (by simp [algebraMap_eq])
  intro f A hf D hD
  rw [← hom_fixed (hk.arc.comp hl.disk) (by simp [hx, algebraMap_eq]) f]
  apply hk.bound_arc (f := hl.disk f)
  rw [Lands.val_disk, mul_comm _ (D:ℝ), Real.exp_nat_mul]
  convert (hl.bound_arc hf).smul_radius_pow (exp_pos _).le (exp_pos (-H + 3*b)).le
    (exp_le_one_iff.mpr (by linarith)) hD using 1
  rw [← exp_add]
  congr 1; ring

end BSD.P4.DiskSeries

end OAI.NumberTheory.BirchSwinnertonDyer
