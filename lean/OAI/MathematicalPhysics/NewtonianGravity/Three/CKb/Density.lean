module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Solution
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear

/-!
# Section aperture, both in phase and in pair volume (§CK.6)

The condition numbers and exponents involved can be calculated
without tracking the leading coefficients. We first package a little
calculus of (families of) linear maps and derivatives, composing
uniformly conditioned factors and scaling factors.

Two germ identities follow from solving the terminal equations
(`Factorization`). After taking derivatives:
* For dz (label to processor offset), the factors are: label
  rescaling by inverse δ and inverse tilt, well-conditioned leg to
  w (the second inversion variable), block scaling (compression on
  the way out to the seam variable), well-conditioned leg by
  the first inverse. See the accounting at § Section density.
* Scaling the input for the realized-label map in label units, output
  in δ units, gives a well-conditioned derivative, by both matrices
  in the normalized equations (`Inside.W`, `Inside.H`).
  In the final column only the phase varies; the full result is
  `phase_eq`, giving aperture order of the absolute phase derivative.

Finally `Bench.Good.buffered` collects all physical results so far
to use with the uniqueness theorem.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

open Two Final Filter NC Asymptotics Terminal
open scoped Topology FastNormed FastBox FastBoxCLM FastCenter
variable {D : Dim}

open Rates Module

variable {ι : Type} {l : Filter ι}

/-! ## Accounting for conditioning and Jacobians -/

section Linear
open ContinuousLinearMap

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ι → E →L[ℝ] F} {g : ι → F →L[ℝ] G}
  {L u v : ι → ℝ} {p q : ℝ}

theorem Regular.inverse (hm : Regular l m) : Regular l (fun i => (m i).inverse) :=
  ⟨hm.invertible.mono fun _ hi => hi.inverse, hm.bound_inv,
    hm.bound.congr' (hm.invertible.mono fun _ hi => hi.inverse_inverse.symm) .rfl⟩

theorem op_le (l : Filter ι) (m : ι → E →L[ℝ] F) (g : ι → F →L[ℝ] G) :
    ∀ᶠ i in l, ‖g i ∘L m i‖ ≤ ‖g i‖ * ‖m i‖ :=
  .of_forall fun _ => opNorm_comp_le ..

theorem comp_inv_bound (hg : ∀ᶠ i in l, (g i).IsInvertible)
    (hm : (fun i => (m i).inverse) =O[l] u)
    (hg' : (fun i => (g i).inverse) =O[l] v) :
    (fun i => (g i ∘L m i).inverse) =O[l] (fun i => v i * u i) := by
  have he : (fun i => (g i ∘L m i).inverse) =ᶠ[l]
      (fun i => (m i).inverse ∘L (g i).inverse) :=
    hg.mono fun i hi => hi.inverse_comp_of_left
  exact he.trans_isBigO (by growth [hm, hg', op_le l (fun i => (g i).inverse) (fun i => (m i).inverse)])

theorem Regular.comp (hg : Regular l g) (hm : Regular l m) :
    Regular l (fun i => g i ∘L m i) :=
  ⟨(hg.invertible.and hm.invertible).mono fun _ h => h.1.comp h.2,
   by growth [hg.bound, hm.bound, op_le l m g],
   (comp_inv_bound hg.invertible hm.bound_inv hg.bound_inv).trans (by growth)⟩

theorem Regular.vector (hm : Regular l m) {x : E} (hx : x ≠ 0) :
    (fun i => m i x) =Θ[l] (1 : ι → ℝ) := by
  have he := hm.invertible.mono fun i hi => hi.inverse_apply_self x
  growth [hm.bound, hm.bound_inv, hx, he]

theorem Regular.fixed (l : Filter ι) (e : E ≃L[ℝ] F) :
    Regular l (fun _ => (e : E →L[ℝ] F)) :=
  ⟨.of_forall fun _ => ⟨e, rfl⟩, by growth, by growth⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Regular.close {m' : ι → E →L[ℝ] F} (hm : Regular l m)
    (h : (fun i => m' i - m i) =o[l] (1 : ι → ℝ)) : Regular l m' := by
  obtain ⟨c, hc⟩ := (isBigO_one_iff ℝ).mp hm.bound_inv
  have hc' : ∀ᶠ i in l, ‖(m i).inverse‖ ≤ |c| :=
    (show ∀ᶠ i in l, ‖(m i).inverse‖ ≤ c from hc).mono fun _ hi => hi.trans (le_abs_self _)
  have he : ∀ᶠ i in l, |c| * ‖m' i - m i‖ ≤ 1 / 2 := by growth [h]
  have hi : ∀ᶠ i in l, (m' i).IsInvertible ∧ ‖(m' i).inverse‖ ≤ 2 * |c| := by
    filter_upwards [hc', he, hm.invertible] with i hc he hi
    have hd : finrank ℝ E = finrank ℝ F :=
      (clEquivOfBijective (m i) hi.bijective).toLinearEquiv.finrank_eq
    apply inverse_bound_of_lower_bound hd (by est)
    intro x
    have hp : ‖x‖ ≤ |c| * ‖m i x‖ :=
      (congrArg norm (hi.inverse_apply_self x).symm).trans_le
        (((m i).inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    have ht := (m' i - m i).le_opNorm x
    rw [sub_apply] at ht
    have ht' : |c| * ‖m' i x - m i x‖ ≤ 1 / 2 * ‖x‖ :=
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    have hn := norm_le_insert' (m i x) (m' i x)
    est [hp, ht', hn]
  exact ⟨hi.mono fun _ hi => hi.1, by growth [h, hm.bound],
    (isBigO_one_iff ℝ).mpr ⟨_, hi.mono fun _ hi => hi.2⟩⟩

/-- Well-conditioned derivative at a sequence of base points. -/
def Healthy (l : Filter ι) (x : ι → E) (f : ι → E → F) : Prop :=
  (∀ᶠ i in l, DifferentiableAt ℝ (f i) (x i)) ∧
    Regular l (fun i => fderiv ℝ (f i) (x i))

variable {x : ι → E} {f : ι → E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem regular_congr (hm : Regular l m) {m' : ι → E →L[ℝ] F}
    (e : m' =ᶠ[l] m) : Regular l m' :=
  ⟨(e.and hm.invertible).mono fun _ h => h.1.symm ▸ h.2, e.trans_isBigO hm.bound,
   (e.fun_comp ContinuousLinearMap.inverse).trans_isBigO hm.bound_inv⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Regular.healthy (hm : Regular l m) :
    Healthy l x (fun i y => m i y) :=
  ⟨.of_forall fun i => (m i).hasFDerivAt.differentiableAt,
   regular_congr hm (.of_forall fun i => (m i).hasFDerivAt.fderiv)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Healthy.post (h : Healthy l x f) (hg : Regular l g) :
    Healthy l x (fun i y => g i (f i y)) := by
  have he := h.1.mono fun i hi => (g i).hasFDerivAt.comp (x i) hi.hasFDerivAt
  exact ⟨he.mono fun _ hi => hi.differentiableAt,
    regular_congr (hg.comp h.2) (he.mono fun _ hi => hi.fderiv)⟩

theorem Healthy.neighbor (h : Healthy l x f) {f' : ι → E → F}
    (he : AEst l x 1 (fun i y => f' i y - f i y) u)
    (hu : u =o[l] (1 : ι → ℝ)) : Healthy l x f' ∧
      (fun i => fderiv ℝ (f' i) (x i) - fderiv ℝ (f i) (x i)) =O[l] u := by
  have hd : ∀ᶠ i in l, DifferentiableAt ℝ (f' i) (x i) := by
    filter_upwards [h.1, (tendsto_center_near he.pos).eventually he.analyticAt] with i hi he'
    exact (he'.differentiableAt.add hi).congr_of_eventuallyEq
      (.of_forall fun _ => (sub_add_cancel ..).symm)
  have he' : (fun i => fderiv ℝ (f' i) (x i) - fderiv ℝ (f i) (x i)) =ᶠ[l]
      (fun i => fderiv ℝ (fun y => f' i y - f i y) (x i)) :=
    (hd.and h.1).mono fun _ a =>
      (a.1.hasFDerivAt.sub a.2.hasFDerivAt).fderiv.symm
  have bound := he'.trans_isBigO (he.fderiv.isBigO.trans (show _ =O[l] u by growth))
  exact ⟨⟨hd, h.2.close (bound.trans_isLittleO hu)⟩, bound⟩

theorem Healthy.close (h : Healthy l x f) {f' : ι → E → F}
    (he : AEst l x 1 (fun i y => f' i y - f i y) u)
    (hu : u =o[l] (1 : ι → ℝ)) : Healthy l x f' :=
  (h.neighbor he hu).1

/-- For prediction we'll use the derivative as directly measurable linear part
of a normalized near-linear equation. -/
public theorem Regular.linearization (hm : Regular l m)
    (he : AEst l 0 1 (fun i y => f i y - m i y) u)
    (hu : u =o[l] (1 : ι → ℝ)) :
    let D := fun i => fderiv ℝ (f i) 0
    Regular l D ∧ AEst l 0 1 f 1 ∧
      AEst l 0 1 (fun i y => y - (D i).inverse (f i y)) u := by
  intro D
  obtain ⟨⟨-, hr⟩, bound⟩ := hm.healthy.neighbor he hu
  refine ⟨hr, (apply_linear hm.bound (identity l E)).sub_in (he.mono hu.isBigO), ?_⟩
  have h : (fun i => D i - m i) =O[l] u := by
    refine bound.congr' (.of_forall fun i => ?_) .rfl
    exact congrArg (D i - ·) (m i).hasFDerivAt.fderiv
  have aux := ((AEst.const (pos_one l) h).clm_apply (identity l E)).mono (show _ =O[l] u by growth)
  refine (apply_linear hr.bound_inv (aux.sub he)).congr ?_
  refine (tendsto_fst_near.eventually hr.invertible).mono fun p hi => ?_
  change p.2 - (D p.1).inverse (f p.1 p.2) =
    (D p.1).inverse (D p.1 p.2 - m p.1 p.2 - (f p.1 p.2 - m p.1 p.2))
  change (D p.1).IsInvertible at hi
  rw [sub_sub_sub_cancel_right, map_sub, hi.inverse_apply_self]

open MeasureTheory
variable [MeasureSpace E] [MeasureSpace F] [MeasureSpace G]

/-- Bookkeeping for a linear factor, including loss in the inverse. -/
structure Calibrated (l : Filter ι) (L : ι → ℝ) (m : ι → E →L[ℝ] F)
    (p : ℝ) (u : ι → ℝ) : Prop where
  weight : Weight l L (fun i => jac (m i)) p
  inv : (fun i => (m i).inverse) =O[l] u

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Calibrated.congr (hm : Calibrated l L m p u) {m' : ι → E →L[ℝ] F}
    (e : m' =ᶠ[l] m) : Calibrated l L m' p u :=
  ⟨hm.weight.congr (e.symm.fun_comp jac),
   (e.fun_comp ContinuousLinearMap.inverse).trans_isBigO hm.inv⟩

variable [FiniteDimensional ℝ G] [BorelSpace E] [BorelSpace F] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Measure.IsAddHaarMeasure (volume : Measure F)]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

theorem Calibrated.bij (hm : Calibrated l L m p u) :
    ∀ᶠ i in l, Function.Bijective (m i) :=
  hm.weight.pos.mono fun _ hi => jac_pos.mp hi

theorem Calibrated.comp (hL : Tendsto L l atTop)
    (hg : Calibrated l L g q v) (hm : Calibrated l L m p u) :
    Calibrated l L (fun i => g i ∘L m i) (q + p) (fun i => v i * u i) :=
  ⟨(hg.weight.mul hL hm.weight).congr
    (hm.weight.pos.mono fun _ hi => (jac_comp (jac_finrank hi) ..).symm),
   comp_inv_bound (hg.bij.mono fun _ hi => ⟨clEquivOfBijective _ hi, rfl⟩) hm.inv hg.inv⟩

theorem Regular.jac_bound (hm : Regular l m) :
    (fun i => jac (m i)) =O[l] (1 : ι → ℝ) := by
  obtain ⟨c, hc⟩ := (isBigO_one_iff ℝ).mp hm.bound
  change ∀ᶠ i in l, ‖m i‖ ≤ c at hc
  exact (isBigO_one_iff ℝ).mpr ⟨_, hc.mono fun _ hi =>
    (Real.norm_of_nonneg (jac_nonneg _)).trans_le (jac_le _ hi)⟩

theorem Regular.calibrated (L) (hm : Regular l m) : Calibrated l L m 0 1 := by
  have he : ∀ᶠ i in l, jac ((m i).inverse) * jac (m i) = 1 := by
    filter_upwards [hm.invertible] with i hi
    rw [← jac_comp (jac_finrank (jac_pos.mpr hi.bijective)), hi.inverse_comp_self, jac_id]
  refine ⟨⟨hm.invertible.mono (fun _ hi => jac_pos.mpr hi.bijective), ?_⟩, hm.bound_inv⟩
  exact IsTheta.trans (g := (1 : ι → ℝ))
    ⟨hm.jac_bound, by growth [hm.inverse.jac_bound, he]⟩ (weight_one l L).theta

def block (a b : ℝ) : (E × F) →L[ℝ] E × F :=
  (a • ContinuousLinearMap.id ℝ E).prodMap (b • ContinuousLinearMap.id ℝ F)

theorem block_calibrated (hL : Tendsto L l atTop)
    (hu : Weight l L u p) (hv : Weight l L v q) :
    Calibrated l L (fun i => block (E := E) (F := F) (u i) (v i))
      (p * finrank ℝ E + q * finrank ℝ F)
      (fun i => max (u i)⁻¹ (v i)⁻¹) := by
  refine ⟨((hu.abs.pow hL _).mul hL (hv.abs.pow hL _)).congr (.of_forall fun i => ?_),
          .of_bound' ?_⟩
  · dsimp only
    rw [block, jac_prodMap, jac_smul, jac_smul, jac_id, jac_id, mul_one, mul_one]
  filter_upwards [hu.pos, hv.pos] with i hu hv
  refine le_trans ?_ (le_abs_self _)
  refine (inverse_bound_of_lower_bound rfl (by est [hu]) ?_).2
  intro x
  change ‖x‖ ≤ _ * ‖(u i • x.1, v i • x.2)‖
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · refine le_trans ?_ (mul_le_mul (le_max_left ..) (le_max_left ..)
      (norm_nonneg _) (by est [hu]))
    rw [norm_smul, Real.norm_of_nonneg hu.le, inv_mul_cancel_left₀ hu.ne']
  · refine le_trans ?_ (mul_le_mul (le_max_right ..) (le_max_right ..)
      (norm_nonneg _) (by est [hv]))
    rw [norm_smul, Real.norm_of_nonneg hv.le, inv_mul_cancel_left₀ hv.ne']

end Linear

/-! ## Factorizations at the trial center -/

variable {b : Bench D}

namespace Trial
variable (t : Trial b)

/-- W, H: relative solution coordinate and relative (orbital label, phase), as
functions of the label perturbation in scaled units. Both have conditioned
derivatives. -/
def W (v : HyperLabel D.d) :=
  (t.probe (0, v)).root

def H (v : HyperLabel D.d) :=
  (b.delta t.n)⁻¹ • (((t.probe (0, v)).read (t.W v)).2 - t.label)

/-- First inverse, in uncompressed seam-offset parameters. -/
def Z (p : PC D.d) := b.path.inv t.n t.s (t.x.1, t.x.2.1, p)

/-- Label units to scaled units; compressed to uncompressed offset parameters
(the linear part). -/
def blocksIn : HyperLabel D.d →L[ℝ] HyperLabel D.d :=
  block (b.delta t.n)⁻¹ (b.tilt t.n)⁻¹

def blocksOut : PC D.d →L[ℝ] PC D.d :=
  block 1 (b.thin t.n * b.delta t.n)

def rel (y) := t.blocksIn (y - t.x.2.2)
def input (y : HyperLabel D.d) : Terminal.Args D := (t.x.1, t.x.2.1, y)

theorem probe_rel {y} (hd : 0 < b.delta t.n) (ht : 0 < b.tilt t.n) :
    t.probe (0, t.rel y) = t.vary (t.input y) := by
  apply congrArg t.vary
  unfold input
  change t.x + t.radius • 0 +
    (0, 0, b.delta t.n • ((b.delta t.n)⁻¹ • (y - t.x.2.2).1),
      b.tilt t.n * ((b.tilt t.n)⁻¹ * (y - t.x.2.2).2)) = _
  vector [hd, ht]

theorem pc_deriv (w : PC D.d) : HasFDerivAt t.pc t.blocksOut w := by
  have e : t.pc = fun w => (0, b.thin t.n • t.X) + t.blocksOut w := by
    funext z
    change (z.1, b.thin t.n • (t.X + b.delta t.n • z.2)) =
      _ + ((1 : ℝ) • z.1, (b.thin t.n * b.delta t.n) • z.2)
    vector
  rw [e]
  exact t.blocksOut.hasFDerivAt.const_add _

@[simp] theorem W_zero : t.W 0 = t.root :=
  congrArg Trial.root t.probe_zero

@[simp] theorem rel_self : t.rel t.x.2.2 = 0 := by rw [rel, sub_self, map_zero]

def labelPair (y : HyperLabel D.d) : HyperLabel D.d :=
  (y.1, (t.term (t.input y)).2.2)

/-- Both germ identities needed for the density calculation. -/
structure Factorization : Prop where
  proc : (fun y => (t.term (t.input y)).1) =ᶠ[𝓝 (t.x.2.2)]
    t.Z ∘ t.pc ∘ t.W ∘ t.rel
  labelPair : t.labelPair =ᶠ[𝓝 (t.x.2.2)]
    (fun y => t.label + b.delta t.n • t.H (t.rel y))

def seamJac := fderiv ℝ t.Z (t.pc t.root)
abbrev dz := b.result.dz b.a t.n t.s t.x
abbrev dPhase := b.result.dPhase b.a t.n t.s t.x

theorem rel_deriv : HasFDerivAt t.rel t.blocksIn (t.x.2.2) :=
  t.blocksIn.hasFDerivAt.comp _ ((hasFDerivAt_id ..).sub_const _)

theorem dz_eq (h : t.Factorization)
    (hw : DifferentiableAt ℝ t.W 0) (hz : DifferentiableAt ℝ t.Z (t.pc t.root)) :
    t.dz = t.seamJac ∘L t.blocksOut ∘L (fderiv ℝ t.W 0) ∘L t.blocksIn := by
  have hwr : HasFDerivAt t.W (fderiv ℝ t.W 0) (t.rel t.x.2.2) := by
    rw [t.rel_self]
    exact hw.hasFDerivAt
  have hp := (t.pc_deriv _).comp _ (hwr.comp _ t.rel_deriv)
  have hz' : HasFDerivAt t.Z t.seamJac ((t.pc ∘ t.W ∘ t.rel) t.x.2.2) := by
    rw [Function.comp_apply, Function.comp_apply, t.rel_self, t.W_zero]
    exact hz.hasFDerivAt
  exact ((hz'.comp _ hp).congr_of_eventuallyEq h.proc).fderiv

theorem phase_eq (h : t.Factorization) (hh : DifferentiableAt ℝ t.H 0) :
    (0, t.dPhase) = (b.delta t.n / b.tilt t.n) • fderiv ℝ t.H 0 (0, 1) := by
  let θ := t.x.2.2.2
  let y := fun a : ℝ => (t.x.2.2.1, a)
  have hy : HasFDerivAt y (ContinuousLinearMap.inr ℝ _ _) θ :=
    (hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..)
  have hv : HasFDerivAt t.H (fderiv ℝ t.H 0) (t.rel t.x.2.2) := by
    rw [t.rel_self]
    exact hh.hasFDerivAt
  let m := b.delta t.n • (fderiv ℝ t.H 0 ∘L t.blocksIn)
  have he : HasFDerivAt t.labelPair m (y θ) :=
    (((hv.comp _ t.rel_deriv).const_smul _).const_add _).congr_of_eventuallyEq h.labelPair
  have hc := he.comp _ hy
  have hz : (m (0, 1)).1 = 0 :=
    hc.fst.hasDerivAt.unique (hasDerivAt_const θ t.x.2.2.1)
  have hs : t.dPhase = (m (0, 1)).2 := hc.snd.hasDerivAt.deriv
  calc
    _ = m (0, 1) := Prod.ext hz.symm hs
    _ = _ := by
      change b.delta t.n • fderiv ℝ t.H 0
        ((b.delta t.n)⁻¹ • 0, (b.tilt t.n)⁻¹ * 1) = _
      vector

end Trial

theorem Trial.factor (t : Trial b)
    (hloc : ∀ᶠ y in 𝓝 t.x,
      t.term y = (t.vary y).answer ∧ (t.vary y).Matches (t.vary y).root)
    (hd : 0 < b.delta t.n) (ht : 0 < b.tilt t.n) :
    t.Factorization := by
  have hc : Tendsto t.input (𝓝 t.x.2.2) (𝓝 t.x) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  constructor
  · filter_upwards [hc.eventually hloc] with y hy
    rw [hy.1]
    dsimp only [Function.comp_apply, Trial.W]
    rw [t.probe_rel hd ht]
    rfl
  · filter_upwards [hc.eventually hloc] with y hy
    rw [Trial.labelPair, hy.1, Trial.H, Trial.W, t.probe_rel hd ht, smul_inv_smul₀ hd.ne',
      add_sub_cancel]
    exact Prod.ext hy.2.1.symm rfl

namespace Inside

variable [b.k.Strong] {K : D.Env} {t : ι → Trial b} (h : Inside K l t)

include h

theorem factor : ∀ᶠ i in l, (t i).Factorization := by
  obtain ⟨_, he⟩ := h.expand
  obtain ⟨_, _, _, _, _, _, hs⟩ := he.snapshot
  filter_upwards [(tendsto_center_near h.pos).eventually (eventually_near_nhds hs),
    h.delta_pos, h.tilt_pos] with i hi
  exact (t i).factor (hi.mono fun _ s => ⟨s.term, s.match_root⟩)

theorem W : Healthy l 0 (fun i => (t i).W) := by
  obtain ⟨_, _, e⟩ := h.estimates
  exact e.regN.inverse.healthy.close (restrict_right (h.root_approx e)) h.error_small

theorem H : Healthy l 0 (fun i => (t i).H) := by
  obtain ⟨_, _, e⟩ := h.estimates
  exact (h.W.post e.regM).close (restrict_right (h.label_approx e)) h.error_small

theorem Z : Healthy l (fun i => (t i).pc (t i).root) (fun i => (t i).Z) := by
  have hz := (h.good.path.estimates h.env).inv
    (p := fun i y => ((t i).x.1, (t i).x.2.1, y))
    (x := fun i => (t i).pc (t i).root)
    h.tendsto h.seam_valid
    (AMov.const (pos_one l) (fun i => ((t i).x.1, (t i).x.2.1))) (AMov.id (pos_one l))
  exact (Regular.fixed l (pairsPC D.d).symm.toContinuousLinearEquiv).healthy.close hz h.zError_small

/-! ## The phase derivative -/

theorem phase :
    (fun i => |(t i).dPhase|) =Θ[l] (fun i => b.result.aperture b.k (t i).n) := by
  let r := fun i => b.delta (t i).n / b.tilt (t i).n
  have hr : r =Θ[l] (fun i => b.result.aperture b.k (t i).n) := by
    rates h.L [h.tau, h.mag]
  have hx : ((0, 1) : HyperLabel D.d) ≠ 0 :=
    fun he => one_ne_zero (congrArg Prod.snd he)
  have he : ∀ᶠ i in l,
      (0, (t i).dPhase) = r i • fderiv ℝ (t i).H 0 (0, 1) :=
    (h.factor.and h.H.1).mono fun i a => (t i).phase_eq a.1 a.2
  growth [hr, he, h.H.2.vector hx]

/-! ## Section density

The exponents are:
* δ: `-3b - 2.005001 A`;
* tilt (angle unit): `-0.981001 A`;
* thin × δ (compression of seam offsets): `-4b - 2.01 A`;
* action unit: `-2b - 2.000002 A`.

So in the section density the d-th powers of (thin × δ) and the action
unit cancel the `δ^(2d)` divisor one would have if using unit δ throughout the
labels. This leaves just a factor δ / tilt, hence aperture order.
-/

def ratio (t : Trial b) := b.thin t.n * b.delta t.n

def jacExp (b : Bench D) :=
  (-4 * b.k.b - 2.01 * b.k.A) * D.d +
    ((3 * b.k.b + 2.005001 * b.k.A) * (D.d + (D.d : ℝ) - 1) + 0.981001 * b.k.A)

set_option synthInstance.maxSize 512 in
theorem dz :
    Calibrated l (fun i => scaleL (t i).n) (fun i => (t i).dz) (jacExp b)
      (fun i => scaleL (t i).n ^ (5 * b.k.A)) := by
  let L := fun i => scaleL (t i).n
  have di : Weight l L (fun i => (b.delta (t i).n)⁻¹)
      (3 * b.k.b + 2.005001 * b.k.A) := by rates h.L [h.tau, h.mag]
  have ti : Weight l L (fun i => (b.tilt (t i).n)⁻¹) (0.981001 * b.k.A) := by rates h.L
  have rwgt : Weight l L (fun i => ratio (t i)) (-4 * b.k.b - 2.01 * b.k.A) := by
    rates h.L [h.tau, h.mag]
  have blIn := block_calibrated (E := OrbitLabel D.d) (F := ℝ) h.L di ti
  have blOut := block_calibrated (E := Rn D.d) (F := Rn D.d) h.L (weight_one _ _) rwgt
  have e := (h.factor.and (h.W.1.and h.Z.1)).mono fun i a =>
    (t i).dz_eq a.1 a.2.1 a.2.2
  have cm := ((h.Z.2.calibrated L).comp h.L
      (blOut.comp h.L ((h.W.2.calibrated L).comp h.L blIn))).congr
        (m' := fun i => (t i).dz) e
  refine ⟨cm.weight.adjust _ ?_, cm.inv.trans ?_⟩
  · have hr : finrank ℝ (Rn D.d) = D.d := (finrank_pi _).trans (Fintype.card_fin _)
    have ho : (finrank ℝ (OrbitLabel D.d) : ℝ) = D.d + (D.d : ℝ) - 1 := by
      have hdim : finrank ℝ (OrbitLabel D.d) + 1 = D.d + D.d := by
        simpa only [HyperLabel, PC, finrank_prod, finrank_self, hr] using finrank_hyperLabel D.hd
      apply eq_sub_of_add_eq
      exact_mod_cast hdim
    simp only [hr, ho, finrank_self, Nat.cast_one, mul_one, zero_mul, zero_add, jacExp]
  · rates h.L [di, ti, rwgt]

def action (t : Trial b) :=
  (b.ch t.n t.s).S t.x.1.1 t.x.1.2 t.x.2.1

theorem action_weight :
    Weight l (fun i => scaleL (t i).n) (fun i => action (t i))
      (-2 * b.k.b - 2.000002 * b.k.A) := by
  let u := fun i => Plug.normal b.k (t i).n
  have wu : Weight l (fun i => scaleL (t i).n) u
      (-2 * b.k.b - 2.000002 * b.k.A) := by rates h.L
  obtain ⟨_, _, _, C, hC, _, hs⟩ := h.snapshot
  have lb : ∀ᶠ i in l, C⁻¹ * u i ≤ action (t i) := hs.mono fun _ s => s.path.unit.1
  have ub : ∀ᶠ i in l, action (t i) ≤ C * u i := hs.mono fun _ s => s.path.unit.2
  exact ⟨by growth [lb, wu.pos, hC], IsTheta.trans
    (by growth [lb, ub, wu.pos, hC]) wu.theta⟩

theorem density_weight :
    Weight l (fun i => scaleL (t i).n)
      (fun i => b.result.density b.a (t i).n (t i).s (t i).x)
      (-3 * b.k.b - 1.024 * b.k.A) :=
  ((h.action_weight.pow h.L D.d).mul h.L h.dz.weight).adjust _ (by unfold jacExp; est)

end Inside

/-! ## Collect the results on all buffers -/

theorem comparable_bounds {u v : ι → ℝ} (h : u =Θ[l] v)
    (hu : ∀ᶠ i in l, 0 ≤ u i) (hv : ∀ᶠ i in l, 0 ≤ v i) :
    ∀ᶠ B in atTop, ∀ᶠ i in l, u i ∈ Set.Icc (B⁻¹ * v i) (B * v i) := by
  obtain ⟨c, hc, h₁⟩ := h.1.exists_pos
  obtain ⟨d, _, h₂⟩ := h.2.exists_pos
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop d] with B hcB hdB
  filter_upwards [h₁.bound, h₂.bound, hu, hv] with i h₁ h₂ p q
  rw [Real.norm_of_nonneg p, Real.norm_of_nonneg q] at h₁ h₂
  exact ⟨(inv_mul_le_iff₀ (hc.trans_le hcB)).mpr
    (h₂.trans (mul_le_mul_of_nonneg_right hdB p)),
    h₁.trans (mul_le_mul_of_nonneg_right hcB q)⟩

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ι → E → F} {x : ι → E} {u v r s : ι → ℝ}

theorem slack (h : AEst l x r f u) (hs : s =o[l] r) (hu : u =o[l] v)
    (hv : ∀ᶠ i in l, 0 < v i) :
    ∀ᶠ i in l, ABound (s i) (f i) (x i) (v i) := by
  obtain ⟨d, hd, c, _, he⟩ := h.bound
  have hr : ∀ᶠ i in l, s i ≤ d * r i := by growth [hd, h.pos, hs]
  have hw : ∀ᶠ i in l, c * |u i| ≤ v i := by growth [hu, hv]
  filter_upwards [he, hr, hw] with i hi ri wi
  exact (hi.shrink ri).mono wi

theorem bounded (h : AEst l x r f 1) (hs : s =o[l] r) :
    ∀ᶠ B in atTop, ∀ᶠ i in l, ABound (s i) (f i) (x i) B := by
  obtain ⟨d, hd, c, _, he⟩ := h.bound
  have hr : ∀ᶠ i in l, s i ≤ d * r i := by growth [hd, h.pos, hs]
  filter_upwards [eventually_ge_atTop (c * |1|)] with B hB
  filter_upwards [he, hr] with i hi ri
  exact (hi.shrink ri).mono hB

end

variable [b.k.Strong] {K : D.Env} {t : ι → Trial b}

set_option synthInstance.maxSize 512 in
theorem Inside.goodAt (h : Inside K l t) :
    ∀ᶠ B in atTop, ∀ᶠ i in l,
      b.result.GoodAt b.S b.k b.a (t i).n (t i).s B (t i).x := by
  have ap : Weight l (fun i => scaleL (t i).n) (fun i => b.result.aperture b.k (t i).n)
      (-3 * b.k.b - 1.024 * b.k.A) := by rates h.L [h.tau]
  have hd := comparable_bounds (h.density_weight.isTheta ap rfl)
    h.density_weight.nonneg ap.nonneg
  have hp := comparable_bounds h.phase (.of_forall fun _ => abs_nonneg _) ap.nonneg
  have hs : (fun i => scaleL (t i).n ^ (-8 * b.k.A)) =o[l] (fun i => (t i).radius) :=
    by rates h.L
  have hz := slack (v := fun i => scaleL (t i).n ^ (-b.k.A / 8000))
    h.z_est hs (by rates h.L) (by rates h.L)
  have hb := slack (v := fun i => scaleL (t i).n ^ (-1 + 100 * b.k.A))
    h.base_est hs (by rates h.L) (by rates h.L)
  have hi : ∀ᶠ i in l, ‖(t i).dz.inverse‖ ≤ scaleL (t i).n ^ (100 * b.k.A) := by
    have sm : (fun i => (t i).dz.inverse) =o[l] (fun i => scaleL (t i).n ^ (100 * b.k.A)) :=
      h.dz.inv.trans_isLittleO (by rates h.L)
    growth [sm, h.L]
  filter_upwards [hd, hp, bounded h.term_est hs] with B hd hp he
  filter_upwards [h.realizes, hz, hb, he, h.dz.bij, hi, hd, hp] with i r z base e bij inv dens ph
  exact ⟨r, z, base, e, bij, inv, dens, ph⟩

/-- All local physical terminal results, on buffer domains. -/
public theorem Bench.Good.buffered (hg : b.Good) : b.result.Buffered b.S b.k b.a := by
  intro K hK
  have h := hg.inside hK
  obtain ⟨J, hJ, hj, C, _, d, hs⟩ := h.snapshot
  obtain ⟨B, hB, hg'⟩ := ((eventually_gt_atTop (0 : ℝ)).and h.goodAt).exists
  refine ⟨B, hB, J, hJ, hj, ?_⟩
  filter_upwards [Bench.eventually_trail.mp hs, Bench.eventually_trail.mp hg', hg.overlap hK]
    with n s₀ p o s
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, o s⟩
  · rintro x ⟨X, hx⟩
    exact p s x X hx
  · rintro x ⟨X, hx⟩
    exact (s₀ s x X hx).cut.1
  · rintro g hg x ⟨X, hx⟩ ⟨Y, hy⟩
    exact (s₀ s x X hx).symm g hg (s₀ s (g.coords x) X
      ⟨hy.config, hy.axis, hy.near, hx.window⟩)
  · rintro m x ⟨X, hx⟩
    let t : Trial b := ⟨n, s, x, X⟩
    exact (s₀ s x X hx).shift_solution m (s₀ s _ X (t.shift_zone hx m))
  · rintro x y ⟨X, hx⟩ ⟨Y, hy⟩ hp he
    exact (s₀ s x X hx).box_inj (s₀ s y Y hy) hp he

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb
