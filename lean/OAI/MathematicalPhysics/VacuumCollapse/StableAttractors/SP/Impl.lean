module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD

/-!
# Exact integration by parts

An exact `osc_step` moves one partial derivative from the phase to
the compactly supported amplitude (regularity only needed on support).
The iteration and estimates are in `Gain`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Impl

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory Filter Topology

variable {E F ι : Type}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {φ : E → ℝ}

theorem cat_cis {k : ℕ∞} {x : E} (h : CAt k φ x) :
    CAt k (fun y => cis (φ y)) x :=
  ((CAt.const Complex.I).mul (h.clm Complex.ofRealCLM)).cexp

variable [Axes E ι]

private theorem pd_cis (i : ι) {x : E} (h : DifferentiableAt ℝ φ x) :
    pd i (fun y => cis (φ y)) x = cis (φ x) * (Complex.I * pd i φ x) := by
  let L := Complex.I • Complex.ofRealCLM
  change pd i (fun y => Complex.exp (L (φ y))) x = _
  rw [pd_scalar i (a := fun y => L (φ y)) (Complex.hasDerivAt_exp _) (L.differentiableAt.comp x h),
    pd_clm i L h]
  rfl

variable [NormedAddCommGroup F] [NormedSpace ℂ F] {a : E → F}

/-- Amplitude corresponding to a pure divergence. -/
def defect (φ : E → ℝ) (i : ι) (a : E → F) (x : E) : F :=
  Complex.I • pd i a x - pd i φ x • a x

section
variable [Fintype ι] {q : E → ℝ} {w : ι → E → ℝ}

/-- Integrate by parts where `q + w ⋅ grd φ = 1`. -/
def step (q : E → ℝ) (w : ι → E → ℝ) (a : E → F) (x : E) : F :=
  q x • a x + ∑ i, Complex.I • pd i (fun y => w i y • a y) x

theorem tsupport_step : tsupport (step q w a) ⊆ tsupport a := by
  refine closure_minimal (fun x h => ?_) (isClosed_tsupport _)
  by_contra hx
  have hz (i) : pd i (fun y => w i y • a y) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_smul_subset_right _ _ (tsupport_fderiv_apply_subset ℝ _ h))
  exact h (by simp [step, image_eq_zero_of_notMem_tsupport hx, hz])

end

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Measure.IsAddHaarMeasure (volume (α := E))]

theorem osc_defect (cp : HasCompactSupport a) (ca : COn 1 a (tsupport a))
    (hp : COn 1 φ (tsupport a)) (i : ι) (f : E → F) :
    osc φ (fun x => f x + defect φ i a x) = osc φ f := by
  let b x := (cis (φ x) * Complex.I) • a x
  have hb (x) : CAt 1 b x ∧ cis (φ x) • defect φ i a x = pd i b x := by
    unfold defect
    by_cases hx : x ∈ tsupport a
    · have he := cat_cis (hp x hx)
      have hm := he.mul (CAt.const Complex.I)
      refine ⟨hm.smul (ca x hx), ?_⟩
      unfold b
      rw [pd_smul i (CAt.diff1 hm) (ca x hx).diff1,
        pd_mul i he.diff1 (differentiableAt_const _),
        pd_const, mul_zero, add_zero, pd_cis i (hp x hx).diff1]
      simp only [smul_sub, ← Complex.coe_smul]
      match_scalars <;> ring_nf
      simp
    · have h : a =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have k : b =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ h => by simp [b, h]
      refine ⟨(CAt.const 0).congr k, ?_⟩
      simp only [pd_const, (pd_congr_ev i k).eq_of_nhds, (pd_congr_ev i h).eq_of_nhds,
        h.eq_of_nhds, smul_zero, sub_self]
  unfold osc
  simp_rw [smul_add, fun x => (hb x).2]
  exact integral_add_pd cp.smul_left (fun x => (hb x).1) i _

variable [Fintype ι] {q : E → ℝ} {w : ι → E → ℝ}

theorem osc_step (cp : HasCompactSupport a) (ca : COn 1 a (tsupport a))
    (hp : COn 1 φ (tsupport a)) (hw : ∀ i, COn 1 (w i) (tsupport a))
    (h : ∀ x ∈ tsupport a, q x + ∑ i, w i x * pd i φ x = 1) :
    osc φ (step q w a) = osc φ a := by
  let d i := defect φ i (fun y => w i y • a y)
  have id : step q w a = fun x => a x + ∑ i, d i x := by
    funext x
    simp only [step, d, defect, smul_smul, Finset.sum_sub_distrib,
      mul_comm (pd _ _ _), ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport a
    · rw [eq_sub_of_add_eq (h x hx), sub_smul, one_smul]
      abel
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [id]
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, add_comm (d i _), ← add_assoc]
    have hs := tsupport_smul_subset_right (w i) a
    exact (osc_defect cp.smul_left
      (fun x hx => (hw i x (hs hx)).smul (ca x (hs hx)))
      (fun x hx => hp x (hs hx)) i _).trans ih

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Impl
