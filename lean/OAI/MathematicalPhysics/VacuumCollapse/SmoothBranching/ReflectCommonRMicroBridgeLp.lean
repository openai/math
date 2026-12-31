module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughHPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Outer L² gauges on the cylinder

This file bridges the L² formulations used in the cylinder argument.
Given spectral-array control in `OBall`, use `.ltoFn` to get physical L²
(`f ≲g[b, L2 μ] r`, no measurability obligation).
Go back via `.lcoeff` assuming ae strong measurability.
Also `.llpNorm` and `GBound.lof_lpNorm` bridge this with Mathlib `lpNorm`.
See also Gauge.Major: reduce L² to pointwise at a generic point (`majorize`).
Lastly, we record Fubini and gauge bounds for the linearized integral
`hintegral`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

open Filter MeasureTheory Ultra Gauge Micro ADS ADS.RM

/-! ## Complex linearized integral -/

namespace ADS.RM
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f g : α → ℂ}

theorem hintegral_congr_ae (h : f =ᵐ[μ] g) :
    hintegral μ f = hintegral μ g := by
  have hs : f - g =ᵐ[μ] 0 := h.mono fun x hx => sub_eq_zero.mpr hx
  rw [← sub_eq_zero, ← map_sub, hintegral_eq _ (integrable_zero _ _ _ |>.congr hs.symm)]
  exact (integral_congr_ae hs).trans (integral_zero _ _)

section
variable (μ)
theorem hintegral_add (f g : α → ℂ) :
    hintegral μ (fun x => f x + g x) = hintegral μ f + hintegral μ g :=
  map_add (hintegral μ) f g

theorem hintegral_sub (f g : α → ℂ) :
    hintegral μ (fun x => f x - g x) = hintegral μ f - hintegral μ g :=
  map_sub (hintegral μ) f g

theorem hintegral_const_mul (c : ℂ) (f : α → ℂ) :
    hintegral μ (fun x => c * f x) = c * hintegral μ f :=
  map_smul (hintegral μ) c f

theorem hintegral_mul_const (f : α → ℂ) (c : ℂ) :
    hintegral μ (fun x => f x * c) = hintegral μ f * c := by
  simp only [mul_comm _ c]
  exact hintegral_const_mul ..

theorem hintegral_rsmul (t : ℝ) (f : α → ℂ) :
    hintegral μ (fun x => t • f x) = t • hintegral μ f :=
  (hintegral μ).map_smul_of_tower t f

theorem hintegral_finsetSum {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) :
    hintegral μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, hintegral μ (f i) := by
  rw [← map_sum]
  simp only [← Finset.sum_apply]
end

variable [SFinite μ] [SFinite ν]

theorem hintegral_prod {f : α × β → ℂ} (hf : Integrable f (μ.prod ν)) :
    hintegral (μ.prod ν) f =
      hintegral μ (fun x => hintegral ν (fun y => f (x,y))) := by
  rw [hintegral_eq _ hf, integral_prod f hf, ← hintegral_eq _ hf.integral_prod_left]
  exact hintegral_congr_ae (hf.prod_right_ae.mono fun x hx => (hintegral_eq _ hx).symm)

theorem hintegral_comm {f : α → β → ℂ}
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    hintegral μ (fun x => hintegral ν (fun y => f x y)) =
      hintegral ν (fun y => hintegral μ (fun x => f x y)) := by
  refine (hintegral_prod hf).symm.trans (Eq.trans ?_ (hintegral_prod hf.swap))
  rw [hintegral_eq _ hf, hintegral_eq _ hf.swap]
  exact (integral_prod_swap _).symm

end ADS.RM

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b] {r : Hy ℝ}

include rel in
theorem Ultra.GBound.lhintegral {α : Type} [MeasurableSpace α] {μ : Hy (Measure α)}
    {f : Hy (α → ℂ)} (hf : GBound R (L1 μ) f r)
    (m : Ev (AEStronglyMeasurable f μ)) :
    R ‖hintegral μ f‖ r :=
  GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _))
    ((hf.lintegrable m).mono fun h => (congrArg _ (hintegral_eq _ h)).le))) hf.lintegral

/-! ## Real-norm formulation -/

section
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
  {f : α → E} {a : ℝ}

theorem ADS.RM.lpNorm_two_sq_integral (m : AEStronglyMeasurable f μ) :
    (lpNorm f 2 μ)^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) m]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

theorem Gauge.ball.llpNorm (h : L2 μ f a) : lpNorm f 2 μ ≤ a := by
  by_cases m : MemLp f 2 μ
  · apply le_of_sq_le_sq _ h.1
    rw [ADS.RM.lpNorm_two_sq_integral m.aestronglyMeasurable]
    exact h.lintegral_sq
  · rw [lpNorm_of_not_memLp m]
    exact h.1

theorem Gauge.ball.lof_lpNorm (m : MemLp f 2 μ) : L2 μ f (lpNorm f 2 μ) :=
  ⟨lpNorm_nonneg, (fun x => ‖f x‖^2), MemLp.integrable_norm_pow
    (by simpa using m) (by decide), ae_of_all _ fun _ => le_rfl, (ADS.RM.lpNorm_two_sq_integral m.aestronglyMeasurable).ge⟩

variable {μ : Hy (Measure α)} {f : Hy (α → E)}

include rel in
theorem Ultra.GBound.llpNorm (h : GBound R (L2 μ) f r) :
    R (lpNorm f 2 μ) r :=
  let ⟨_, hx, ht⟩ := h
  GRel.pre (b.of_bound (.of_le (.of_forall lpNorm_nonneg) (hx.mono fun x => x.llpNorm))) ht

theorem Ultra.GBound.lof_lpNorm (m : Ev (MemLp f 2 μ)) (h : R (lpNorm f 2 μ) r) :
    GBound R (L2 μ) f r :=
  ⟨_, m.mono (fun x => Gauge.ball.lof_lpNorm x), h⟩

end

/-! ## Cylinder Plancherel -/

section
variable [BaseAPI] [HPeriod] {I : Type} [Fintype I]
include rel

variable {x : Hy (CField I)} {f : Hy (ESU → Arr I)}

theorem Ultra.GBound.lcoeff (hf : GBound R (L2 cylVol) f r)
    (m : Ev (AEStronglyMeasurable f cylVol)) : RBall R 1 (coeff f) r := by
  have h := hf.lmemLp m
  refine RBall.iff.mpr ⟨h.mono (fun h => fits_coeff h), GRel.pre (b.of_bound ?_) hf.llpNorm⟩
  apply Bound.of_at √(Fintype.card I)
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (wnorm_nonneg ..), abs_of_nonneg lpNorm_nonneg]
  exact wnorm_coeff_le hi

theorem ADS.RM.gbound_iff_rep (h : Ev (CRep x f)) :
    GBound R (L2 cylVol) f r ↔ RBall R 1 x r := by
  refine ⟨fun hf => (hf.lcoeff (h.mono fun g => g.memLp.aestronglyMeasurable)).congr
    (h.mono fun g => g.coeff_eq), fun hx => ?_⟩
  apply GBound.lof_lpNorm (h.mono fun g => g.memLp)
  refine GRel.pre (b.of_bound (.of_le (.of_forall lpNorm_nonneg) ?_)) hx.norm
  filter_upwards [h] with i hi
  rw [← hi.coeff_eq]
  exact lpNorm_le_wnorm_coeff hi.memLp

theorem Micro.RBall.ltoFn (hx : RBall R 1 x r) :
    GBound R (L2 cylVol) (toFn x) r :=
  (gbound_iff_rep (hx.fits.mono fun h => CRep.to_fn h)).mpr hx

end

section
variable [BaseAPI] {I : Type} [Fintype I]
include rel

variable {x : Hy (SField I)} {f : Hy (S3 → Arr I)}

theorem Ultra.GBound.lscoeff (hf : GBound R (L2 area3) f r)
    (m : Ev (AEStronglyMeasurable f area3)) : RBall R 1 (scoeff f) r := by
  have h := hf.lmemLp m
  refine RBall.iff.mpr ⟨h.mono (fun h => fits_scoeff h), GRel.pre (b.of_bound ?_) hf.llpNorm⟩
  apply Bound.of_at √(Fintype.card I)
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (wnorm_nonneg ..), abs_of_nonneg lpNorm_nonneg]
  exact wnorm_scoeff_le hi

theorem ADS.RM.gbound_iff_srep (h : Ev (SRep x f)) :
    GBound R (L2 area3) f r ↔ RBall R 1 x r := by
  refine ⟨fun hf => (hf.lscoeff (h.mono fun g => g.memLp.aestronglyMeasurable)).congr
    (h.mono fun g => g.coeff_eq), fun hx => ?_⟩
  apply GBound.lof_lpNorm (h.mono fun g => g.memLp)
  refine GRel.pre (b.of_bound (.of_le (.of_forall lpNorm_nonneg) ?_)) hx.norm
  filter_upwards [h] with i hi
  rw [← hi.coeff_eq]
  exact lpNorm_le_wnorm_scoeff hi.memLp

theorem Micro.RBall.lstoFn (hx : RBall R 1 x r) :
    GBound R (L2 area3) (stoFn x) r :=
  (gbound_iff_srep (hx.fits.mono fun h => SRep.to_fn h)).mpr hx

end

section
variable [BaseAPI] [HPeriod] {E : Type} [NormedAddCommGroup E] {p : OneTwo}
variable {f : Hy (ESU → E)}

theorem Ultra.GBound.lcell (hf : GBound R (L p cylVol) f r)
    (hp : Ev (Per f)) (s : Hy ℝ) :
    GBound R (L p (cellVol s)) f r :=
  (hf.lmp (.of_forall (mp_cylWrap s))).congr (hp.mono fun h => funext h.wrap)

theorem Ultra.GBound.lshift (hf : GBound R (L p cylVol) f r)
    (hp : Ev (Per f)) (s : Hy ℝ) :
    GBound R (L p cylVol) (fun x => f (ESU.shift s x)) r :=
  (hf.lcell hp s).lmp (.of_forall (mp_shift_cell s))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
