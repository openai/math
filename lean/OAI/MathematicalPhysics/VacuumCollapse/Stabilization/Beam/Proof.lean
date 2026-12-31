module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.RigMCoreLeg
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Chart
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Scattering
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Jacobi
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Detect
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Gauge transition and construction of the raw beams

The physical packet with suitable event polarization is imported into
the chamber. It satisfies actual linearized vacuum to high accuracy,
with amplitude decaying twice as fast as needed.

* By the Ward identity, its reduced wave defect records (the image
  under B of) the constraint. Here the constraint need not be tiny,
  since the beam hasn't been put into chamber gauge yet.
* The wave defect is a whole order better than the crude scaling, by
  eikonal. Since the B symbol is injective, the constraint itself has
  good estimates. To get decay even far in the tail, where vacuum
  error could dominate, combine this with the crude bound.
* Solve forward for a gauge correction (phase unchanged) entering
  across the gates. Thus we have a chamber packet; since this only
  adds symbol gauge at leading order, it's aimed at the same target.
  Apply the scattering result to it.
* This chamber packet is matched with the physical beam. The
  gauge change maintains the physical vacuum residual identically
  on the overlap.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Gauge identities for packets

Linearizing around a vacuum background with zero constraint gives
the Ward identity

    normE L(A) = E(A) + B(C(A)),

also after stripping off the phase throughout. Adding a pure gauge
does not affect E and changes C through a hyperbolic operator.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open Matrix
open Complex (I)

local notation "reC" => Gaussian.realPart
local notation "imC" => Gaussian.imagPart

section
variable {ι κ : Type}

lemma re_complexify (L : (V 4 → ι → ℝ) → V 4 → κ → ℝ) (A : CF ι) (x) :
    reC (complexify L A x) = L (fun y => reC (A y)) x := rfl

lemma im_complexify (L : (V 4 → ι → ℝ) → V 4 → κ → ℝ) (A : CF ι) (x) :
    imC (complexify L A x) = L (fun y => imC (A y)) x := rfl

lemma osc_apply (r : ℝ) (φ : V 4 → ℂ) (A : CF ι) (x) :
    osc r φ A x = carrier r φ x • A x := rfl

lemma osc_inv (r : ℝ) (φ : V 4 → ℂ) (A : CF ι) :
    osc r φ (osc r (-φ) A) = A := by
  funext x
  rw [osc_apply, osc_apply, carrier_neg, smul_inv_smul₀ (carrier_ne _ _ _)]

variable [Fintype ι] [Fintype κ]

lemma re_cd {A : CF ι} {x : V 4} {n : ℕ∞ω} (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => reC (A y)) x :=
  (Gaussian.realPart (ι := ι)).contDiff.contDiffAt.comp x ha

lemma im_cd {A : CF ι} {x : V 4} {n : ℕ∞ω} (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => imC (A y)) x :=
  (Gaussian.imagPart (ι := ι)).contDiff.contDiffAt.comp x ha

lemma cx_inv {A : Matrix ι ι ℝ} [DecidableEq ι] (h : A.det ≠ 0) (u) :
    cx A⁻¹ *ᵥ cx A *ᵥ u = u := by
  rw [mulVec_mulVec, ← cx_mul, inv_mul_mat h, cx_one, one_mulVec]

lemma cx_inv' {A : Matrix ι ι ℝ} [DecidableEq ι] (h : A.det ≠ 0) (u) :
    cx A *ᵥ cx A⁻¹ *ᵥ u = u := by
  rw [mulVec_mulVec, ← cx_mul, mul_inv_mat h, cx_one, one_mulVec]

lemma osc_cd {φ : V 4 → ℂ} {A : CF ι} {n : ℕ∞ω} {x : V 4} (r : ℝ)
    (hp : ContDiffAt ℝ n φ x) (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (osc r φ A) x := (carrier_cd r hp).smul ha

lemma re_smul (c : ℂ) (v : ι → ℂ) :
    reC (c • v) = c.re • reC v - c.im • imC v := by ext; simp

lemma im_smul (c : ℂ) (v : ι → ℂ) :
    imC (c • v) = c.re • imC v + c.im • reC v := by ext; simp

/-! ### First order operators -/

abbrev Fiber (ι κ : Type) [Fintype ι] [Fintype κ] :=
  Jet1 (ι → ℝ) →L[ℝ] (κ → ℝ)

abbrev First (ι κ : Type) [Fintype ι] [Fintype κ] := V 4 → Fiber ι κ

namespace Fiber

variable (p : Fiber ι κ)

def eval (z : Jet1 (ι → ℂ)) :=
  packC (p (reC z.1, fun i => reC (z.2 i)), p (imC z.1, fun i => imC (z.2 i)))

lemma re (z) : reC (eval p z) = p (reC z.1, fun i => reC (z.2 i)) := rfl
lemma im (z) : imC (eval p z) = p (imC z.1, fun i => imC (z.2 i)) := rfl

lemma add (z w) : eval p (z+w) = eval p z + eval p w := by
  apply parts_ext
  · rw [map_add, re, re, re, ← map_add]; rfl
  · rw [map_add, im, im, im, ← map_add]; rfl

lemma smul (c : ℂ) (z) : eval p (c • z) = c • eval p z := by
  apply parts_ext
  · rw [re_smul, re, re, im, ← map_smul, ← map_smul, ← map_sub]
    exact congrArg _ (Prod.ext (re_smul ..) (funext fun _ => re_smul ..))
  · rw [im_smul, im, im, re, ← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Prod.ext (im_smul ..) (funext fun _ => im_smul ..))

end Fiber

namespace First

variable (p : First ι κ)

def act (a : V 4 → ι → ℝ) (x) := p x (j1 a x)
def run : CF ι → CF κ := complexify (act p)

def demod (r : ℝ) (φ : V 4 → ℂ) (A : CF ι) := osc r (-φ) (p.run (osc r φ A))

def symbol (φ : V 4 → ℂ) (A : CF ι) (x) :=
  (p x).eval (0, fun i => pd i φ x • A x)

variable {x : V 4} {φ : V 4 → ℂ} {A : CF ι}

lemma run_eq (ha : DifferentiableAt ℝ A x) : p.run A x = (p x).eval (j1 A x) := by
  apply parts_ext
  · exact congrArg (p x) (Prod.ext rfl (funext fun i =>
      pd_clm_comp (i := i) (Gaussian.realPart (ι := ι)) ha))
  · exact congrArg (p x) (Prod.ext rfl (funext fun i =>
      pd_clm_comp (i := i) (Gaussian.imagPart (ι := ι)) ha))

lemma demod_eq {r : ℝ} (hr : r ≠ 0) (hp : DifferentiableAt ℝ φ x)
    (ha : DifferentiableAt ℝ A x) :
    r • p.demod r φ A x = I • p.symbol φ A x + r • p.run A x := by
  have h : DifferentiableAt ℝ (osc r φ A) x := by
    unfold osc; simp only [div_eq_mul_inv]
    exact (((differentiableAt_const I).mul hp).mul (differentiableAt_const _)).cexp.smul ha
  have he : (diffJet r φ A x).1 =
      (I / (r : ℂ)) • ((0, fun i => pd i φ x • A x) : Jet1 (ι → ℂ)) + j1 A x :=
    Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add]; exact diffJet_zero r)
      (funext (diffJet_first r hp ha))
  rw [demod, osc_apply, run_eq p h, ← Fiber.smul, run_eq p ha]
  change r • (p x).eval (diffJet r φ A x).1 = _
  rw [he, Fiber.add, Fiber.smul, smul_add, ← smul_assoc, Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr)]
  rfl

lemma zero {r : ℝ} (h : A =ᶠ[𝓝 x] 0) :
    p.demod r φ A x = 0 := by
  have ho : osc r φ A =ᶠ[𝓝 x] 0 := by
    filter_upwards [h] with y hy
    rw [osc_apply, hy, Pi.zero_apply, smul_zero]
  have d : DifferentiableAt ℝ _ x := (differentiableAt_const _).congr_of_eventuallyEq ho
  have e : j1 (osc r φ A) x = 0 :=
    (j1_congr ho).trans (Prod.ext rfl (funext fun _ => pd_zero))
  rw [demod, osc_apply, run_eq _ d, e]
  have z : (p x).eval 0 = 0 := by simpa using (p x).smul 0 0
  rw [z, smul_zero]

end First
end

namespace BackgroundE

variable (b : BackgroundE)

def varied (k : V 4 → Ten ℝ) (x) := vary (scaleE x) (b.u x) (k x)

def linear (k : V 4 → Ten ℝ) (x) :=
  fderiv ℝ (ein 0) (j2 b.tensor x) (j2 (b.varied k) x)

def gravity (r : ℝ) (φ : V 4 → ℂ) (A : CField) :=
  osc r (-φ) (complexify b.linear (osc r φ A))

def wardB : First Ix SymIx := fun x => B (b.p x, b.u x)

def wardJ : First Ix SymIx := fun x => J (b.jet x)

def wardC : First SymIx Ix := fun x =>
  (fderiv ℝ C (b.jet x)).comp (ContinuousLinearMap.inr ..)

def vacuum (x : V 4) : Prop := ein 0 (j2 b.tensor x) = 0

structure Local (b : BackgroundE) (x : V 4) : Prop where
  u : ContDiffAt ℝ 4 b.u x
  p : ContDiffAt ℝ 4 b.p x
  point : ∀ᶠ y in 𝓝 x, b.Point y
  vac : ∀ᶠ y in 𝓝 x, b.vacuum y

namespace Local

variable {b} {x : V 4} (h : b.Local x)
include h

lemma good : Good (b.u x) := h.point.self_of_nhds.good

lemma params_eq : b.p =ᶠ[𝓝 x] params b.settings scaleE 0 0 :=
  h.point.mono fun _ a => a.params_eq

lemma constraint_eq : constraint b.p b.u =ᶠ[𝓝 x] 0 := h.point.mono fun _ a => a.gauge

lemma zero : j1 (constraint b.p b.u) x = 0 :=
  (j1_congr h.constraint_eq).trans (Prod.ext rfl (funext fun _ => pd_zero))

lemma s : ContDiffAt ℝ 1 b.settings x := h.p.fst.fst.of_le (by decide)
lemma u₂ : ContDiffAt ℝ 2 b.u x := h.u.of_le (by decide)

omit h in lemma σ : ContDiffAt ℝ 2 scaleE x :=
  (scaleE_cd.of_le (by decide)).contDiffAt

lemma resid [ReducedAPI] : form.resid (b.p x, j2 b.u x) = 0 := by
  apply mv_inj h.good.normE_det
  rw [ward h.params_eq h.s σ h.u₂ h.good, h.zero, map_zero, Pi.zero_apply,
    map_zero, add_zero, sub_zero, mulVec_zero]
  exact h.vac.self_of_nhds

variable {k : V 4 → Ten ℝ} {A : CField} {φ : V 4 → ℂ} {v : V 4 → V 4} {W : CF Ix}

lemma linear_ward [ReducedAPI] (hk : ContDiffAt ℝ 2 k x) :
    normE (b.u x) *ᵥ (b.L x).resid (j2 k x) =
      b.linear k x + b.wardB.act (b.wardC.act k) x := by
  have hz : 0 =ᶠ[𝓝 x] params 0 0 0 0 := by rw [params_zero]
  have e := dWard h.params_eq h.s σ h.u₂ h.good hz contDiffAt_const hk
  rw [h.resid, mulVec_zero, zero_add, h.zero, map_zero, zero_add, Pi.zero_apply,
    Pi.zero_apply, map_zero, map_zero, zero_add, sub_zero] at e
  rw [L, lin_resid (z := (b.p x, _)) h.good]
  exact e

lemma complex_ward [ReducedAPI] (ha : ContDiffAt ℝ 2 A x) :
    cx (normE (b.u x)) *ᵥ runC b.L A x =
      complexify b.linear A x + b.wardB.run (b.wardC.run A) x := by
  apply parts_ext
  · rw [realPart_mulVec, map_add]
    exact h.linear_ward (re_cd ha)
  · rw [imagPart_mulVec, map_add]
    exact h.linear_ward (im_cd ha)

lemma stripped [ReducedAPI] (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) (r : ℝ) :
    cx (normE (b.u x)) *ᵥ Wave.scaled r φ b.L A x =
      r • b.gravity r φ A x + r • b.wardB.demod r φ (b.wardC.demod r φ A) x := by
  rw [Wave.scaled, conjugated, Pi.smul_apply, osc_apply, mulVec_smul, mulVec_smul,
    h.complex_ward (osc_cd _ hp ha), smul_add, smul_add,
    First.demod, First.demod, osc_inv]
  rfl

lemma gauge_cd (hv : ContDiffAt ℝ 4 v x) :
    ContDiffAt ℝ 2 (b.wardJ.act v) x := by
  have hz : ContDiffAt ℝ 2 b.jet x :=
    (h.p.of_le (by decide)).prodMk (j1_cd h.u (by decide))
  exact (J_cd hz h.good).clm_apply (j1_cd hv (by decide))

lemma gauge_ein [GeometryAPI] (hv : ContDiffAt ℝ 4 v x) :
    b.linear (b.wardJ.act v) x = 0 := by
  have he : b.varied (b.wardJ.act v) =ᶠ[𝓝 x]
      fun y => lie (j1 b.tensor y) (j1 v y) := by
    filter_upwards [h.point, h.u.eventually (by decide)] with y hy hdy
    have hp : (b.p y).2.1.1 = grad scaleE y := by rw [hy.params_eq]; rfl
    exact J_phys (hdy.differentiableAt (by decide))
      (σ.differentiableAt (by decide)) hp hy.good _
  have hg : ContDiffAt ℝ 4 b.tensor x :=
    phys_cd (scaleE_cd.contDiffAt.of_le (by decide)) h.u
  rw [linear, Wave.j2_congr he]
  exact fderiv_ein_lie hg hv (h.good.phys_det _) h.vac

lemma gauge_c [ReducedAPI] (hv : ContDiffAt ℝ 4 v x) :
    b.wardC.act (b.wardJ.act v) x =
      normX (b.u x) *ᵥ (xw (b.jet x)).resid (j2 v x) := by
  have e := CJ h.params_eq h.s σ h.u₂ h.good (hv.of_le (by decide))
  rw [h.constraint_eq.fderiv_eq, fderiv_zero, Pi.zero_apply, _root_.zero_apply, add_zero] at e
  exact e

lemma pure_ein [GeometryAPI] (r : ℝ) (hk : ContDiffAt ℝ 2 k x) (hv : ContDiffAt ℝ 4 v x) :
    b.linear (k + r • b.wardJ.act v) x = b.linear k x := by
  have he : b.varied (k + r • b.wardJ.act v) =
      b.varied k + r • b.varied (b.wardJ.act v) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, varied, vary]
    rw [mulVec_add, mulVec_smul, smul_add, smul_comm _ r]
  have h₁ : ContDiffAt ℝ 2 (b.varied k) x := vary_cd σ h.u₂ hk
  have h₂ : ContDiffAt ℝ 2 (r • b.varied (b.wardJ.act v)) x :=
    (vary_cd σ h.u₂ (h.gauge_cd hv)).const_smul r
  rw [linear, he, Wave.j2_add h₁ h₂, Wave.j2_smul, map_add, map_smul]
  change _ + r • b.linear _ x = _
  rw [h.gauge_ein hv, smul_zero, add_zero]; rfl

lemma pure_c [ReducedAPI] (r : ℝ) (hk : ContDiffAt ℝ 2 k x) (hv : ContDiffAt ℝ 4 v x) :
    b.wardC.act (k + r • b.wardJ.act v) x =
      b.wardC.act k x + r • (normX (b.u x) *ᵥ (xw (b.jet x)).resid (j2 v x)) := by
  have hd : ContDiffAt ℝ 2 (r • b.wardJ.act v) x := (h.gauge_cd hv).const_smul r
  rw [First.act, j1_add (hk.differentiableAt (by decide))
    (hd.differentiableAt (by decide)), j1_smul, map_add, map_smul, ← h.gauge_c hv]
  rfl

lemma pure_complex [ReducedAPI] [GeometryAPI] (r : ℝ)
    (ha : ContDiffAt ℝ 2 A x) (hv : ContDiffAt ℝ 4 W x) :
    complexify b.linear (A + r • b.wardJ.run W) x = complexify b.linear A x ∧
    b.wardC.run (A + r • b.wardJ.run W) x =
      b.wardC.run A x + r •
        (cx (normX (b.u x)) *ᵥ runC (fun y => xw (b.jet y)) W x) := by
  refine ⟨parts_ext ?_ ?_, parts_ext ?_ ?_⟩
  all_goals simp only [First.run, map_add, map_smul, realPart_mulVec, imagPart_mulVec,
    re_complexify, im_complexify, Pi.add_apply, Pi.smul_apply]
  · exact h.pure_ein r (re_cd ha) (re_cd hv)
  · exact h.pure_ein r (im_cd ha) (im_cd hv)
  · exact h.pure_c r (re_cd ha) (re_cd hv)
  · exact h.pure_c r (im_cd ha) (im_cd hv)

end Local

def alter (r : ℝ) (φ : V 4 → ℂ) (A : CField) (W : CF Ix) : CField :=
  A + r • b.wardJ.demod r φ W

lemma Local.alter_eq [ReducedAPI] [GeometryAPI]
    {b} {x} (h : Local b x) {φ : V 4 → ℂ} {A : CField} {W : CF Ix}
    (hp : ContDiffAt ℝ 4 φ x) (ha : ContDiffAt ℝ 2 A x)
    (hv : ContDiffAt ℝ 4 W x) (r : ℝ) :
    b.gravity r φ (b.alter r φ A W) x = b.gravity r φ A x ∧
    b.wardC.demod r φ (b.alter r φ A W) x =
      b.wardC.demod r φ A x +
        cx (normX (b.u x)) *ᵥ Wave.scaled r φ (fun y => xw (b.jet y)) W x := by
  have e : osc r φ (b.alter r φ A W) =
      osc r φ A + r • b.wardJ.run (osc r φ W) := by
    funext y
    simp only [alter, First.demod, osc_apply, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm _ r, carrier_neg, smul_inv_smul₀ (carrier_ne _ _ _)]
  obtain ⟨g,c⟩ := h.pure_complex r (osc_cd r (hp.of_le (by decide)) ha) (osc_cd r hp hv)
  unfold gravity First.demod Wave.scaled conjugated
  rw [e]
  simp only [Pi.smul_apply, osc_apply, g, c, smul_add, mulVec_smul, true_and]
  rw [smul_comm _ r]

/-! ### Symbol computations -/

lemma wardJ_symbol {x : V 4} {φ : V 4 → ℂ} {ξ : V 4}
    (h : ∀ i, pd i φ x = ξ i) (W : CF Ix) :
    b.wardJ.symbol φ W x = cx (sJ (b.u x) ξ) *ᵥ W x := by
  unfold First.symbol
  apply parts_ext
  · rw [Fiber.re, realPart_mulVec]
    simp only [h, Complex.coe_smul, map_smul, map_zero]
    exact J_symbol _ _ _
  · rw [Fiber.im, imagPart_mulVec]
    simp only [h, Complex.coe_smul, map_smul, map_zero]
    exact J_symbol _ _ _

def undo (x) := (dewitt (body (b.u x)))⁻¹

lemma undo_B {x} (h : Good (b.u x)) (d : Ix → V 4) (i j) :
    mat (b.undo x *ᵥ b.wardB x (0,d)) i j = -(d i j + d j i) := by
  simp only [wardB, B_apply, Bfun, (PDE.Ein.feed_linear _ _).map_zero, sub_zero]
  rw [mulVec_smul, undo, mulVec_mulVec, inv_mul_mat (dewitt_det h.det_ne),
    one_mulVec, map_smul]
  simp only [mat_ten, PDE.Ein.symGrad, symmMat_apply, Matrix.smul_apply, Matrix.add_apply,
    transpose_apply, of_apply, smul_eq_mul]
  ring

def entry (v : Ten ℂ) (i j : Ix) : ℂ := mat (reC v) i j + I * (mat (imC v) i j)

lemma wardB_symbol {x} (h : Good (b.u x)) (φ : V 4 → ℂ) (W : CF Ix) (i j) :
    pd i φ x * W x j + pd j φ x * W x i =
      -entry (cx (b.undo x) *ᵥ b.wardB.symbol φ W x) i j := by
  rw [entry, realPart_mulVec, imagPart_mulVec, First.symbol, Fiber.re, Fiber.im]
  simp only [map_zero, undo_B _ h]
  apply Complex.ext <;> simp

end BackgroundE

end

/-!
## Correcting the gauge

We start with a packet solving the true vacuum equations. Its constraint
error is better than the naive first-order bound; this follows from the
Ward identity, the eikonal equation and injectivity of the B symbol.
This allows us to invert for a gauge correction of the right size.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open Matrix
open Complex (I)

variable [Zoom] {b : Hy BackgroundE} {l : Hy Lane}
  {φ : Hy (V 4 → ℂ)} {w : Hy Labels} {x : Hy (V 4)} {a : Hy ℝ}

namespace First

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : Hy (First ι κ)} {A : Hy (CF ι)}
  (hm : AllJetAt subp 1 m x) (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x)
include hm ha

lemma run_jet : AllJetAt subp a (m.run A) x := by
  have f (L : (ι → ℂ) →L[ℝ] (ι → ℝ)) :
      AllJetAt subp a (m.act (fun y => L (A y))) x := by
    unfold act
    exact (hm.clm_apply (Wave.j2_jet (ha.map L)).fst).mono (by ugrow [])
  exact ((f Gaussian.realPart).prodMk (f Gaussian.imagPart)).map packC

include hp

lemma symbol_jet : AllJetAt subp a (m.symbol φ A) x := by
  unfold symbol Fiber.eval
  dsimp only
  apply AllJetAt.map
  apply AllJetAt.prodMk
  all_goals
    refine (hm.clm_apply (B := a) (.prodMk ?_ (.pi fun i => ?_))).mono (by ugrow [])
    · simp only [map_zero]; bjet []
    · bjet [hp.pd i, ha]

variable [Depth] [Early] [Slow]

lemma scaled_jet : AllJetAt subp a (fun y => r • m.demod r φ A y) x := by
  have g : AllJetAt subp a (fun y => I • m.symbol φ A y + r • m.run A y) x := by
    bjet [symbol_jet hm hp ha, run_jet hm ha, (show r ≲[subp] 1 by tempoR [])]
  refine g.congr ?_
  filter_upwards [r_pos, (hp 1).cd, (ha 1).cd] with _ rp p h
  filter_upwards [p.eventually (by decide), h.eventually (by decide)] with y p h
  exact demod_eq _ rp.ne' (p.differentiableAt (by decide)) (h.differentiableAt (by decide))

lemma crude : AllJetAt subp (r⁻¹ * a) (m.demod r φ A) x := by
  refine ((scaled_jet hm hp ha).const_smul (Budget.Bound.refl r⁻¹)).congr ?_
  filter_upwards [r_pos] with _ rp using .of_forall fun _ => (inv_smul_smul₀ rp.ne' _).symm

end First

variable [Depth] [Early]

namespace Base
open SmoothBranching.Extensions

variable (h : Base b l)
include h

lemma wardB : OnTube l 1 b.wardB :=
  h.coeff (f := fun z => B (z.1, z.2.1)) fun _ hz =>
    B_cd (contDiffAt_fst.prodMk contDiffAt_snd.fst) hz

lemma wardJ : OnTube l 1 b.wardJ :=
  h.coeff (f := J) fun _ hz => J_cd contDiffAt_id hz

lemma wardC : OnTube l 1 b.wardC := by
  apply h.coeff (f := fun z => (fderiv ℝ C z).comp (ContinuousLinearMap.inr ..))
  intro z hz
  exact ((C_cd (n := ∞) contDiffAt_id hz).fderiv_right (by decide)).clm_comp contDiffAt_const

lemma undo : OnTube l 1 b.undo :=
  h.state (f := fun u => (dewitt (body u))⁻¹) fun _ hg =>
    (dewitt_cd (body_cd contDiffAt_id) hg.det_ne).matrix_inv (dewitt_det hg.det_ne)

lemma nX : OnTube l 1 (fun y => normX (b.u y)) :=
  h.state (f := normX) fun _ hg => normX_cd contDiffAt_id hg

lemma iX : OnTube l 1 (fun y => (normX (b.u y))⁻¹) :=
  h.state (f := fun u => (normX u)⁻¹) fun _ hg =>
    (normX_cd contDiffAt_id hg).matrix_inv hg.normX_det

lemma nE : OnTube l 1 (fun y => normE (b.u y)) :=
  h.state (f := normE) fun _ hg => normE_cd contDiffAt_id hg

lemma iE : OnTube l 1 (fun y => (normE (b.u y))⁻¹) :=
  h.state (f := fun u => (normE u)⁻¹) fun _ hg =>
    (normE_cd contDiffAt_id hg).matrix_inv hg.normE_det

variable [Slow]

lemma component (p : Phase b l φ) (hx : Ev (x ∈ l.tube r)) :
    ∃ i, ‖pd i φ x‖ ≐[subp] 1 := by
  obtain ⟨i,hi⟩ : ∃ i, Ev (‖sp (Gaussian.realPart (j1 φ x).2)‖ ≤ ‖pd i φ x‖) := by
    apply Ultrafilter.eventually_exists_iff.mp
    refine .of_forall fun _ => ?_
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖pd i φ x‖) Finset.univ_nonempty
    refine ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_⟩
    exact (Complex.abs_re_le_norm (pd j.succ φ x)).trans (hi _ (Finset.mem_univ _))
  exact ⟨i, by tempoR [hi, p.space h hx, ((p.slow hx).pd i).val]⟩

lemma recover (p : Phase b l φ) (hx : Ev (x ∈ l.tube r)) {W : Hy (CF Ix)}
    (hs : AllJetAt subp a (b.wardB.symbol φ W) x) :
    AllJetAt subp a W x := by
  obtain ⟨i, hi⟩ := h.component p hx
  let K : Hy (Ix → V 4 → ℂ) := fun j y =>
    pd i φ y * W y j + pd j φ y * W y i
  have jk (j) : AllJetAt subp a (K j) x := by
    have f : AllJetAt subp a (fun y => -BackgroundE.entry
        (cx (b.undo y) *ᵥ b.wardB.symbol φ W y) i j) x := by
      unfold BackgroundE.entry
      bjet [hs, h.undo hx]
    refine f.congr ?_
    filter_upwards [h.point, h.isOpen, hx] with _ pt op mem using
      (op.eventually_mem mem).mono fun _ hy => b.wardB_symbol (pt _ hy).good _ _ _ _

  refine AllJetAt.pi fun j => ?_
  have d (j) := (p.slow hx).pd j
  have jv : AllJetAt subp a
      (fun y => (K j y - pd j φ y * ((2:ℂ)⁻¹ * K i y * (pd i φ y)⁻¹)) * (pd i φ y)⁻¹) x := by
    bjet [jk j, jk i, d j, d i, hi]
  refine jv.congr ?_
  have nz : Ev (pd i φ x ≠ 0) := (show Ev (0 < ‖pd i φ x‖) by tempoR [hi]).mono norm_pos_iff.mp
  filter_upwards [nz, (d i 0).cd] with _ nz cd
  filter_upwards [cd.continuousAt.eventually_ne nz] with y hy
  dsimp only [K]
  field_simp
  ring

end Base

variable {A : Hy CField} {k : Hy (Ten ℂ)} {W : Hy (CF Ix)}

structure VacBase (b : Hy BackgroundE) (l : Hy Lane) : Prop extends Base b l where
  vac : Ev (∀ x ∈ l.tube r, b.vacuum x)

omit [Zoom.Early] in
lemma VacBase.regular (h : VacBase b l) : Ev (∀ x ∈ l.tube r, b.Local x) := by
  filter_upwards [h.point, h.vac, h.isOpen, h.p.cd 4, h.u.cd 4] with _ pt vac op p u x hx
  norm_cast at p u
  exact ⟨u x hx, p x hx, (op.eventually_mem hx).mono pt, (op.eventually_mem hx).mono vac⟩

def Aims (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (A : Hy CField) : Prop :=
  ∃ v : Hy (Ix → ℂ), ‖A (l.z l.event) - seed b l k 0 v‖ ≲[subp] r

/-- An arriving vacuum beam, not yet in our gauge. It enjoys stronger decay. -/
structure Arrives (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (φ : Hy (V 4 → ℂ))
    (A : Hy CField) : Prop where
  fast {x : Hy (V 4)} : Ev (x ∈ l.tube r) → AllJetAt subp (decay (x 0) ^ 2) A x
  residual {x : Hy (V 4)} : Ev (x ∈ l.tube r) → NullJet (b.gravity r φ A) x
  aimed : Aims b l k A

variable [Slow]

open Wave (scaled)

lemma VacBase.ward [ReducedAPI] (h : VacBase b l) (p : Phase b l φ)
    (hx : Ev (x ∈ l.tube r)) (ha : Decays l A)
    (hg : AllJetAt subp a (b.gravity r φ A) x) :
    AllJetAt subp a (scaled r φ b.L A) x ↔
    AllJetAt subp a (fun y => r • b.wardB.demod r φ (b.wardC.demod r φ A) y) x := by
  let U : Hy CField := scaled r φ b.L A
  let F : Hy CField := fun y => cx (normE (b.u y)) *ᵥ U y
  let S : Hy CField := fun y => r • b.gravity r φ A y
  have js : AllJetAt subp a S x :=
    (hg.const_smul (Budget.Bound.refl r)).mono (by tempoR [])
  let H : Hy CField := fun y => r • b.wardB.demod r φ (b.wardC.demod r φ A) y
  have e : Ev (F =ᶠ[𝓝 x] fun y => S y + H y) := by
    filter_upwards [h.regular, p.slow.cd 2, (ha.slow h.toTiming).cd 2, h.isOpen, hx]
      with _ r p a op hx
    norm_cast at p a
    filter_upwards [op.mem_nhds hx] with y hy
    exact (r y hy).stripped (p _ hy) (a _ hy) _
  change AllJetAt _ _ U _ ↔ AllJetAt _ _ H _
  constructor
  · intro ju
    have jf : AllJetAt subp a F x := by dsimp only [F]; bjet [ju, h.nE hx]
    exact (jf.sub js).congr (e.mono fun he => he.mono fun y hy => by simp [hy])
  · intro jh
    have j : AllJetAt subp a (fun y => cx (normE (b.u y))⁻¹ *ᵥ F y) x := by
      bjet [(js.add jh).congr e, h.iE hx]
    refine j.congr ?_
    filter_upwards [h.point, h.isOpen, hx] with _ pt op hx
    filter_upwards [op.mem_nhds hx] with y hy
    exact (cx_inv (pt y hy).good.normE_det _).symm

namespace Arrives

variable (ha : Arrives b l k φ A) (h : VacBase b l)
include ha h

omit [Zoom.Slow] in
lemma decay_amp : Decays l A := fun _ hx =>
  (ha.fast hx).mono (by ugrow [h.decay_bound (hx.mono And.left)])

variable (p : Labeled b l φ w)
include p

lemma constraint [ReducedAPI] : Decays l (b.wardC.demod r φ A) := by
  intro x hx
  let W : Hy (CF Ix) := b.wardC.demod r φ A
  let d : Hy ℝ := decay (x 0)
  have jc : AllJetAt subp (r⁻¹ * d ^ 2) W x :=
    First.crude (h.wardC hx) (p.slow hx) (ha.fast hx)
  change AllJetAt subp d W x
  rcases ev_or.mp (show Ev (d ≤ r ∨ r ≤ d) from .of_forall (le_total ..)) with small | big
  · exact jc.mono (by tempoR [small, (show Ev (0 < d) from .of_forall (Real.exp_pos _))])
  have m := shift_base.model h.toBase
  have g := m.scaled_jet h.toBase p hx (ha.decay_amp h hx)
  have j : AllJetAt subp d (fun y => r • b.wardB.demod r φ W y) x :=
    (h.ward p.toPhase hx (ha.decay_amp h)
      ((ha.residual hx 1).mono (by tempoR [big]))).mp g
  have sm : d ≲[subp] 1 := h.decay_bound (hx.mono And.left)
  apply h.recover p.toPhase hx
  have js : AllJetAt subp d (fun y =>
      I⁻¹ • (r • b.wardB.demod r φ W y - r • b.wardB.run W y)) x := by
    bjet [j, First.run_jet (h.wardB hx) jc, sm, r_pos]
  refine js.congr ?_
  filter_upwards [r_pos, (jc 1).cd, (p.slow hx 1).cd] with _ rp v ph
  filter_upwards [v.eventually (by decide), ph.eventually (by decide)] with y v ph
  rw [First.demod_eq _ rp.ne' (ph.differentiableAt (by decide))
    (v.differentiableAt (by decide)), add_sub_cancel_right, inv_smul_smul₀ Complex.I_ne_zero]

lemma alter_amp (hv : Decays l W) : Decays l (b.alter r φ A W) :=
  fun _ hx => (ha.decay_amp h hx).add (First.scaled_jet (h.wardJ hx) (p.slow hx) (hv hx))

lemma alter_aims (hv : Decays l W) : Aims b l k (b.alter r φ A W) := by
  let x : Hy (V 4) := l.z l.event
  have hx := h.mem h.event_mem
  have jv := hv.slow h.toTiming hx
  obtain ⟨v, e⟩ := ha.aimed
  have eq : Ev (b.alter r φ A W x - seed b l k 0 (v + I • W x) =
      (A x - seed b l k 0 v) + r • b.wardJ.run W x) := by
    filter_upwards [r_pos, (p.slow hx 1).cd, (jv 1).cd, p.ray, h.event_mem]
      with _ rp hp hv ray ev
    rw [BackgroundE.alter, Pi.add_apply, Pi.smul_apply,
      First.demod_eq _ rp.ne' (hp.differentiableAt (by decide))
        (hv.differentiableAt (by decide)),
      b.wardJ_symbol (ray _ ev).2, seed, seed, mulVec_add, mulVec_smul]
    abel
  refine ⟨v + I • W x, ?_⟩
  vgrow [eq, e, (First.run_jet (h.wardJ hx) jv).val]

variable [ReducedAPI] [RateAPI]

/-- Solve for a gauge vector field (after scaling and pointwise normalization). -/
lemma solve :
    ∃ W : Hy (CF Ix), Fades l (Way.forward.mute l.gate₁) W ∧
      ∀ x : Hy (V 4), Ev (x ∈ l.tube r ∧ l.gate₂ ≤ x 0) →
        NullJet (fun y => b.wardC.demod r φ A y +
          cx (normX (b.u y)) *ᵥ scaled r φ b.Xop W y) x := by
  have pos : Ev (0 < l.gate₂ - l.gate₁) := h.order.mono fun e => sub_pos.mpr e.2.1
  have mem : Ev (l.gate₁ ∈ l.interval) :=
    (h.order.and h.gate_mem).mono fun ⟨⟨a,b,_⟩,_,e⟩ => ⟨a, b.trans e⟩
  let z : Hy (V 4 → ℝ) := fun y => 2 * (y 0 - l.gate₁) / (l.gate₂ - l.gate₁)
  let C : Hy (CF Ix) := b.wardC.demod r φ A
  let f : Hy (CF Ix) := fun y =>
    Real.smoothTransition (z y) • (-(cx (normX (b.u y))⁻¹ *ᵥ C y))
  have hf : Fades l (Way.forward.mute l.gate₁) f := by
    constructor
    · intro x hx
      have j : AllJetAt subp 1 z x := by
        unfold z
        bjet [h.tube_bound hx, h.gap, h.time_bound mem]
      unfold f C
      bjet [j.comp_left (transition_jet _), h.iX hx, ha.constraint h p hx]
    · filter_upwards [pos] with _ hp x _ hx
      have g : z x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_of_lt hx))) hp.le
      simp [f, Real.smoothTransition.zero_of_nonpos g]
  obtain ⟨W, fv, err⟩ := (h.vector p).invert mem hf
  refine ⟨W, fv, fun x hx n => ?_⟩
  have s := hx.mono And.left
  have j : AllJetAt subp (r ^ n) (fun y =>
      cx (normX (b.u y)) *ᵥ (scaled r φ b.Xop W y - f y)) x := by
    bjet [h.nX s, err x s n]
  refine j.congr ?_
  filter_upwards [hx, pos, h.isOpen, h.point] with _ hx hp op pt
  have ht : (l.gate₁ + l.gate₂) / 2 < x 0 := by linarith only [hx.2,hp]
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht),
    op.mem_nhds hx.1] with y hy s
  have g : 1 ≤ z y := (le_div_iff₀ hp).mpr (by linarith only [hy])
  dsimp only [f,C]
  rw [Real.smoothTransition.one_of_one_le g, one_smul, sub_neg_eq_add, mulVec_add,
    cx_inv' (pt _ s).good.normX_det, add_comm]

/-- Put the beam in gauge, then apply the chamber scattering result. -/
theorem corrected [GeometryAPI] (hk : Target b l k) :
    ∃ H : Hy CField, Raw b l k φ H ∧
      Ev (∀ x ∈ l.tube r, x 0 < l.gate₁ → H x = A x) ∧
      Ev (∀ x ∈ l.tube r, b.gravity r φ H x = b.gravity r φ A x) := by
  obtain ⟨W, fv, sol⟩ := ha.solve h p
  let H : Hy CField := b.alter r φ A W
  have eq : Ev (∀ x ∈ l.tube r,
      b.gravity r φ H x = b.gravity r φ A x ∧
      b.wardC.demod r φ H x = b.wardC.demod r φ A x +
        cx (normX (b.u x)) *ᵥ scaled r φ b.Xop W x) := by
    filter_upwards [h.regular, p.slow.cd 4, ((ha.decay_amp h).slow h.toTiming).cd 2,
      (fv.decay.slow h.toTiming).cd 4] with _ reg p a v x hx
    norm_cast at p a v
    exact (reg x hx).alter_eq (p _ hx) (a _ hx) (v _ hx) _
  have c (x : Hy (V 4)) (hx : Ev (x ∈ l.tube r ∧ l.gate₂ ≤ x 0)) :
      NullJet (b.wardC.demod r φ H) x := by
    refine (sol x hx).congr ?_
    filter_upwards [hx, eq, h.isOpen] with _ hx eq op using
      (op.eventually_mem hx.1).mono fun y hy => (eq _ hy).2
  have aim : Aimed b l k φ b.L 0 H := by
    have d := ha.alter_amp h p fv.decay
    refine ⟨⟨d, fun {x} hx n => ?_⟩, ha.alter_aims h p fv.decay⟩
    have s := hx.mono And.left
    have g : NullJet (b.gravity r φ H) x := by
      refine (ha.residual s).congr ?_
      filter_upwards [s, eq, h.isOpen] with _ hx eq op using
        (op.eventually_mem hx).mono fun y hy => (eq _ hy).1
    exact (h.ward p.toPhase s d (g n)).mpr
      (First.scaled_jet (h.wardB s) (p.slow s) (c _ hx n))
  refine ⟨H, aim.raw h.toBase p hk ?_, ?_, eq.mono fun e x hx => (e x hx).1⟩
  · exact fun x hx => c _ (hx.mono fun z => ⟨z.1, z.2.le⟩)
  · filter_upwards [fv.germ h.isOpen] with _ g x hx ht
    dsimp only [H, BackgroundE.alter, Pi.add_apply, Pi.smul_apply]
    rw [First.zero _ (g x hx ht), smul_zero, add_zero]

end Arrives

end

/-!
## Chamber beams from Cartesian beams

Covariance, and proof of `Beam.RawAPI`.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open Matrix
local notation "N" => Mat 10 10

/-! ### Vacuum transfer -/

def weight (x : V 4) : N :=
  (rad (ofF x) ^ 2)⁻¹ • weigh (jacmat ofF x)

lemma weight_eq :
    weight = fun x => shrink x ^ 2 • weigh (frameF x) := by
  funext x
  rw [weight, BackgroundE.jac]
  simp only [weigh, mat_inv_real_smul, BackgroundE.pull_smul, det_smul, transpose_smul,
    smul_smul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), shrink]
  congr 1
  change _ * (Real.exp (x 0) ^ 4 * _ * _) = _
  field_simp

lemma weight_det (x) : (weight x).det ≠ 0 := by
  rw [weight, det_smul]
  have := radF_pos x
  exact mul_ne_zero (by positivity) (weigh_det (ofF_det x))

def demodG (r : ℝ) (g : Fabric) (ψ : V 4 → ℂ) (H : CField) :=
  osc r (-ψ) (gravC g (osc r ψ H))

structure Patch (b : BackgroundE) (g : Fabric) (x : V 4) : Prop where
  met : b.tensor =ᶠ[𝓝 x] (fun y => pullMat (jacmat ofF y) *ᵥ g (ofF y))
  cd : ContDiffAt ℝ 2 g (ofF x)
  det : (mat (g (ofF x))).det ≠ 0

namespace Patch

variable {b : BackgroundE} {g : Fabric} {x : V 4}
  (p : Patch b g x)

lemma chart (x) : ContDiffAt ℝ 3 ofF x := contDiff_ofF.contDiffAt.of_le (by decide)

variable [CovarianceAPI]
include p

lemma vacuum (hv : Render.grav g = 0) : b.vacuum x := by
  have z := congrFun hv (ofF x)
  rw [Render.grav_physical (ofF_ne x), Pi.zero_apply, smul_eq_zero] at z
  rw [BackgroundE.vacuum, j2_congr p.met,
    ein_pullMat (chart x) (ofF_det x) p.cd p.det,
    z.resolve_left (pow_ne_zero _ (radF_pos x).ne'), mulVec_zero]

lemma linear {U W : V 4 → Ten ℝ}
    (h : ∀ᶠ y in 𝓝 x, W (ofF y) = b.decodeP y *ᵥ U y)
    (hc : ContDiffAt ℝ 2 W (ofF x)) :
    b.linear U x = weight x *ᵥ Render.gravLin g W (ofF x) := by
  have e : b.varied U =ᶠ[𝓝 x] (fun y => pullMat (jacmat ofF y) *ᵥ W (ofF y)) :=
    h.mono fun _ hy => by dsimp only; rw [hy, b.decode_vary]; rfl
  rw [BackgroundE.linear, j2_congr p.met, j2_congr e,
    Render.gravLin_physical (ofF_ne x) p.det, weight, smul_mulVec, mulVec_smul,
    inv_smul_smul₀ (pow_ne_zero _ (radF_pos x).ne')]
  exact ein_lin_overlap (s := univ) (chart x) (ofF_det x) p.cd
    (pullMat_jac_cd (chart x) p.cd) p.det (by simp) (fun _ _ => rfl)
    hc (pullMat_jac_cd (chart x) hc) (fun _ _ => rfl) _

lemma complex {U W : CField}
    (h : ∀ᶠ y in 𝓝 x, W (ofF y) = cx (b.decodeP y) *ᵥ U y)
    (hc : ContDiffAt ℝ 2 W (ofF x)) :
    complexify b.linear U x = cx (weight x) *ᵥ gravC g W (ofF x) := by
  refine parts_ext ?_ ?_
  · rw [realPart_mulVec]
    exact p.linear (U := fun y => Gaussian.realPart (U y))
      (h.mono fun y hy => by rw [hy, realPart_mulVec])
      (Gaussian.realPart.contDiff.contDiffAt.fun_comp _ hc)
  · rw [imagPart_mulVec]
    exact p.linear (U := fun y => imagPart (U y))
      (h.mono fun y hy => by rw [hy, imagPart_mulVec])
      (imagPart.contDiff.contDiffAt.fun_comp _ hc)

lemma gravity (r : ℝ) {ψ : V 4 → ℂ} {A H : CField}
    (h : ∀ᶠ y in 𝓝 x, H (ofF y) = b.here y (A y))
    (hp : ContDiffAt ℝ 2 ψ (ofF x))
    (hc : ContDiffAt ℝ 2 H (ofF x)) :
    b.gravity r (ψ ∘ ofF) A x = cx (weight x) *ᵥ demodG r g ψ H (ofF x) := by
  rw [BackgroundE.gravity, demodG, osc]
  rw [p.complex _ (osc_cd r hp hc), ← mulVec_smul]
  · rfl
  · exact h.mono fun y hy => by simp [osc, hy, b.here_eq, mulVec_smul]

end Patch

def inward (b : BackgroundE) (H : CField) : CField :=
  fun x => cx (b.encodeP x) *ᵥ H (ofF x)

lemma here_inward (b : BackgroundE) (H : CField) (x) (h : b.Point x) :
    b.here x (inward b H x) = H (ofF x) :=
  b.here_there h.good _

lemma away_here (b : BackgroundE) (A : CField) (x) :
    b.away A (ofF x) = b.here x (A x) := by
  rw [BackgroundE.away, toF_ofF]

section
variable [Zoom] [Depth] [Early] [Slow]
  {b : Hy BackgroundE} {l : Hy Lane} {k : Hy (Ten ℂ)} {d : Hy BeamPath}
  {ψ : Hy (V 4 → ℂ)} {A H : Hy CField} {x : Hy (V 4)}

lemma Base.weight (h : Base b l) : OnTube l 1 weight := by
  rw [weight_eq]
  intro x hx
  bjet [h.shrink_jet hx, h.frame_comp hx (F := weigh) (fun _ => weigh_cd contDiffAt_id)]

lemma Decays.away (h : Base b l) (a : Decays l A) (hx : Ev (x ∈ l.tube r)) :
    Grade 1 (decay (x 0)) (b.away A) (ofF x) := by
  refine h.push_jet hx (f := fun y => b.here y (A y)) ?_
  simp only [BackgroundE.here_eq]
  bjet [h.decode hx, a hx]

namespace Chart

variable (c : Chart b l d) (h : Base b l)
include c h

section
omit [Zoom.Slow]
variable (p : Background d.g)
include p

lemma patch : Ev (∀ x ∈ l.tube r, Patch b d.g x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have sc := Scale.one (imgX (x := x))
  filter_upwards [c.metric, h.isOpen, hx, (p.grade sc).cd sc 2, (p.kept (imgX (x := x))).mem]
    with _ m op hx cd hs
  norm_cast at cd
  exact ⟨(op.eventually_mem hx).mono fun _ hy => b.tensor_eq (m _ hy), cd, hs.det_ne⟩

variable [CovarianceAPI]

lemma vacBase (hv : Ev (Render.grav d.g = 0)) : VacBase b l :=
  ⟨h, ((c.patch h p).and hv).mono fun e x hx => (e.1 x hx).vacuum e.2⟩

lemma gravity (f : PhaseSpec d ψ)
    (eq : Ev (∀ x ∈ l.tube r, H (ofF x) = b.here x (A x)))
    (cd : Ev (∀ x ∈ l.tube r, ContDiffAt ℝ 2 H (ofF x))) :
    Ev (∀ x ∈ l.tube r, b.gravity r (ψ ∘ ofF) A x =
      cx (weight x) *ᵥ demodG r d.g ψ H (ofF x)) := by
  filter_upwards [c.patch h p, eq, cd, h.isOpen, c.cd f 2]
    with _ patch eq cd op f x hx
  norm_cast at f
  exact (patch _ hx).gravity _ ((op.eventually_mem hx).mono eq) (f _ hx) (cd _ hx)

end

/-! ### Import a Cartesian beam -/

variable (p : Prepared b l k d) (f : BeamSpec d ψ H)
include p f

lemma aims : Aims b l k (inward b H) := by
  obtain ⟨v,e⟩ := ev_exists.mp p.aimed
  let x : Hy (V 4) := l.z l.event
  have eq : Ev (inward b H x - seed b l k 0 v =
      cx (b.encodeP x) *ᵥ (H d.x - d.H)) := by
    filter_upwards [c.event, e] with _ z e
    rw [inward, seed, rotation_zero, one_smul, mulVec_sub, e, z]
  refine ⟨v, ?_⟩
  have j : AllJetAt subp r (fun y => cx (b.encodeP y) *ᵥ (H d.x - d.H)) x := by
    bjet [f.amp.event, h.encode (h.mem h.event_mem)]
  vgrow [eq, j.val]

variable [CovarianceAPI]

omit [Zoom.Slow] in
lemma inward_gravity :
    Ev (∀ x ∈ l.tube r, b.gravity r (ψ ∘ ofF) (inward b H) x =
      cx (weight x) *ᵥ demodG r d.g ψ H (ofF x)) := by
  apply c.gravity h p.bg f.phase
  · exact h.point.mono fun pt x hx => (here_inward b H x (pt x hx)).symm
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  exact_mod_cast (f.amp.slow (c.maps hx)).cd (.one imgX) 2

variable [GeometryAPI] (v : Ev (Render.grav d.g = 0))
include v

omit c h [CovarianceAPI] in
lemma tiny {y : Hy (V 4)} (hy : Ev (y ∈ d.tube (width r))) :
    TinyJet (demodG r d.g ψ H) y := by
  have t : Gaussian.OnTube d y := ⟨p.toInput, hy⟩
  exact fun n => (f.source_jet t (f.charge_improve t
    (v.mono fun e => by rw [e]) (n + 2))).mono (by simp only [pow_add]; ugrow [])

lemma arrives : Arrives b l k (ψ ∘ ofF) (inward b H) where
  aimed := c.aims h p f
  fast {x} hx := by
    have je : AllJetAt subp (rad (ofF x))⁻¹ (inward b H) x := by
      change AllJetAt _ _ (fun y => cx (b.encodeP y) *ᵥ (H ∘ ofF) y) x
      bjet [h.encode hx, h.pull_jet hx (f.amp.slow (c.maps hx))]
    refine je.mono ?_
    simp only [decay, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show ∀ x : ℝ, 2 * (-x / 2) = -x by intros; ring, Real.exp_neg]
    ugrow [h.radius hx]
  residual {x} hx n := by
    have j : AllJetAt subp (r ^ n)
        (fun y => cx (weight y) *ᵥ (demodG r d.g ψ H ∘ ofF) y) x := by
      bjet [h.weight hx, h.pull_jet hx (tiny p f v (c.maps hx) n)]
    refine j.congr ?_
    filter_upwards [c.inward_gravity h p f, h.isOpen, hx] with _ eq op hx using
      (op.eventually_mem hx).mono eq

variable [ReducedAPI] [RateAPI]

theorem finish (hk : Target b l k) {w : Hy Labels}
    (lab : Labeled b l (ψ ∘ ofF) w) :
    ∃ A : Hy CField, Raw b l k (ψ ∘ ofF) A ∧ Bridge b l d (ψ ∘ ofF) A ψ H := by
  obtain ⟨A, raw, early, same⟩ := (c.arrives h p f v).corrected (c.vacBase h p.bg v) lab hk
  refine ⟨A, raw,
    { phase := f.phase, amp := fun s => f.amp.slow s
      vacuum := fun s => tiny p f v s
      related := .of_forall rfl
      early := ?_
      away_amp := fun s => raw.base.amp.away h s
      away_vacuum := ?_ }⟩
  · filter_upwards [early, h.point] with _ e pt x hx t
    rw [away_here, e _ hx t, here_inward _ _ _ (pt x hx)]
  · have cd : Ev (∀ x ∈ l.tube r, ContDiffAt ℝ 2 (b.away A) (ofF x)) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      exact_mod_cast (raw.base.amp.away h hx).cd (.one imgX) 2
    filter_upwards [same, c.inward_gravity h p f,
      c.gravity h p.bg f.phase (.of_forall fun _ _ => away_here ..) cd] with _ eq g₀ g₁ x hx
    have e := congrArg (cx (weight x)⁻¹ *ᵥ ·)
      ((g₁ x hx).symm.trans ((eq x hx).trans (g₀ x hx)))
    simp only [cx_inv (weight_det x)] at e
    exact smul_right_injective _ (Complex.exp_ne_zero _) e

end Chart
end

public theorem provide [ReducedAPI] [RateAPI] [CovarianceAPI] [GeometryAPI]
    [CurvatureAPI] [Flight.TrailTheory] [Render.Gravity.API] : RawAPI where
  make {_ _ _ _ b l d k} h physical c hk := by
    have p := c.prepared h physical hk
    have c' : Chart b l (shot b l k d) :=
      ⟨c.metric, c.mapsTo, c.center, c.covector, c.event, fun s => c.lower s⟩
    obtain ⟨ψ,j,flat⟩ := p.lens.improve p.eik_jet
    obtain ⟨H,f⟩ := FocusedBeam.beam ⟨j, flat⟩
    obtain ⟨A, raw, g⟩ := c'.finish h p f physical.vacuum hk (c'.labeled h j f)
    exact ⟨_, A, ψ, H, raw,
      { phase := ⟨fun s => g.phase.slow s, g.phase.ray, g.phase.hess, g.phase.pos,
          fun s => g.phase.lower s⟩
        amp := fun s => g.amp s, vacuum := fun s => g.vacuum s
        related := g.related, early := g.early
        away_amp := fun s => g.away_amp s, away_vacuum := g.away_vacuum }⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Beam.provide

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
