module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Point
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.Y.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

/-!
# Comparison and yaw fields on the normalized base

As in §CF.1, write `I` for spin magnitude, `j=I/s_c`, `B=H_o-e`.
In the ordinary base (parameters fixed):

* `ham(I)` induces yaw, a frame rotation;
* `ham(B)` is exterior propagation (including the factor λ);
* `d(s_c) = −time dB`.

Here these identities are expressed in the full normalized variables.
`propField` keeps exterior force and omits the factor λ; at λ=0 it
becomes normalized straight propagation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3
open Filter Topology Symp
-- Avoid unnecessary unfoldings when assembling derivative proofs.
attribute [local irreducible] HasDerivAt

variable {D : Dim}

namespace Dim.NB

open ContinuousLinearMap
open scoped RealInnerProductSpace

private theorem deriv_spin (w : Spinor D.d) :
    HasDerivAt (fun t => Spinor.yaw t w)
      ((2 : ℝ)⁻¹ • Spinor.halfTurnGen w) 0 := by
  have h := Spinor.hasDerivAt_yaw w 0
  rw [Spinor.yaw_zero, Spinor.ham_I] at h
  exact h

private theorem deriv_axes (v : V D.d) :
    HasDerivAt (fun t => azimuth D.d (-t) v) (-OAI.MathematicalPhysics.NewtonianGravity.spin
      (north D.d) v) 0 := by
  have h := hasDerivAt_turn D.hd (norm_north D.hd) 0
  rw [turn_zero, mul_one] at h
  have hv := (apply ℝ _ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hn := hv.scomp_of_eq (0 : ℝ) (hasDerivAt_id' _).neg (neg_zero.symm)
  rw [neg_one_smul] at hn
  exact hn

theorem yaw_zero (p : D.NB) : yaw 0 p = p := by
  unfold yaw
  rw [neg_zero, azimuth_zero, Spinor.yaw_zero]
  rfl

theorem deriv_yaw (p : D.NB) :
    HasDerivAt (fun t ↦ yaw t p) p.yawField 0 := by
  have ha (X : Config D.Ext D.d) :
      HasDerivAt (fun t i => azimuth D.d (-t) (X i))
        (fun i => -OAI.MathematicalPhysics.NewtonianGravity.spin (north D.d) (X i)) 0 :=
    hasDerivAt_pi.mpr fun i => deriv_axes _
  have hc := (hasDerivAt_const (0 : ℝ) p.q).prodMk
    ((hasDerivAt_const _ p.alpha).prodMk
      ((hasDerivAt_const _ p.beta).prodMk ((ha p.X).prodMk (ha p.T))))
  exact hc.prodMk (deriv_spin _)

open Prony Harmonic

lemma node_yaw (p : D.NB) (t : ℝ) (i : D.Ext) :
    (yaw t p).node i = Complex.exp (t * Complex.I) * p.node i := by
  change minus (azimuth D.d (-t) (p.X i)) / (↑(‖azimuth D.d (-t) (p.X i)‖ ^ 2 : ℝ) : ℂ) = _
  rw [minus_azimuth D.two_le, Complex.ofReal_neg, neg_mul_neg, mul_comm Complex.I,
    (isRot_azimuth D.hd _).norm_map, mul_div_assoc]
  rfl

lemma moment_yaw (p : D.NB) (t : ℝ) (m : ℕ) :
    (yaw t p).moment m = Complex.exp (t * Complex.I) ^ m * p.moment m := by
  unfold moment Scene.moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (↑(p.beta i / ‖azimuth D.d (-t) (p.X i)‖) : ℂ) * (yaw t p).node i ^ m = _
  rw [node_yaw, (isRot_azimuth D.hd _).norm_map, mul_pow, mul_left_comm]
  rfl

lemma analytic_moment (p : D.NB) (hp : ∀ i, p.X i ≠ 0) (m : ℕ) :
    AnalyticAt ℝ (fun p : D.NB => p.moment m) p :=
  (Scene.smooth_moment (x := p.data.scene) hp m).analyticAt.comp_of_eq
    (AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngFst (analyticAt_id (z := p))))) rfl

theorem deriv_moment (p : D.NB) (hp : ∀ i, p.X i ≠ 0) (m : ℕ) :
    fderiv ℝ (fun p : D.NB ↦ p.moment m) p p.yawField =
      (Complex.I * m) * p.moment m := by
  have h := (p.analytic_moment hp m).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 p.deriv_yaw p.yaw_zero.symm
  have d := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.pow m).mul_const
    (p.moment m)
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, mul_one, one_mul,
    Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at d
  exact h.unique (d.congr_of_eventuallyEq (Eventually.of_forall fun t => p.moment_yaw t m))

lemma analytic_I (p : D.NB) :
    AnalyticAt ℝ (fun z : D.NB => z.spin.I) p :=
  (Spinor.analyticAt_I p.spin).comp_of_eq analyticAt_snd rfl

end Dim.NB

open NC

namespace NBScale

variable {s : NBScale D} {p : D.NB}

theorem yaw_pack {r : D.NBPar} {b : D.Base} (t : ℝ) :
    Dim.NB.yaw t (s.pack r b) = s.pack r (D.yaw t b) := by
  unfold pack
  rw [Dim.Inputs.cf_yaw]
  rfl

/-! ## Hamiltonians on a fixed fiber -/

open ContinuousLinearMap

section
variable {E F : Type} [FastBox E] [FastBox F]

private theorem push_scalar {f : E → F} {x : E} {y : F} {g : F → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (he : f x = y) (P : Bivec E) :
    Sharp.push P (fderiv ℝ f x) (fderiv ℝ g y) =
      fderiv ℝ f x (P (fderiv ℝ (g ∘ f) x)) := by
  subst y
  rw [fderiv_comp x hg hf, Sharp.push_apply]

variable {G : Type} [FastBox G]

private theorem push_spin {f : E × F → G} {x : E × F} {y : G} {g : G → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (he : f x = y) (P : Bivec E) (Q : Bivec F)
    {h : F → ℝ} (hh : g ∘ f = fun z => h z.2) {v : F}
    (hv : Q (fderiv ℝ h x.2) = v) :
    Sharp.push (Sharp.prod P Q) (fderiv ℝ f x) (fderiv ℝ g y) =
      fderiv ℝ f x (0, v) := by
  subst y
  rcases x with ⟨x₁, x₂⟩
  have hd := hg.comp _ hf
  rw [push_scalar hf hg rfl, Sharp.prod_apply,
    ← fderiv_slice_left hd, ← fderiv_slice_right hd, hh]
  dsimp only at hv ⊢
  rw [fderiv_const_apply, map_zero, hv]

private theorem push_scale {f : E × F → G} {x : E × F} {y : G} {g : G → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (he : f x = y) (P : Bivec E) (Q : Bivec F)
    {h : E → ℝ} (hh : g ∘ f =ᶠ[𝓝 x] fun z => h z.1)
    {u : E →L[ℝ] ℝ} {t : ℝ} (hu : fderiv ℝ h x.1 = -(t • u)) (r : ℝ) :
    Sharp.push (Sharp.prod (r • P) Q) (fderiv ℝ f x) (fderiv ℝ g y) =
      -(r • t • fderiv ℝ f x (P u, 0)) := by
  subst y
  rcases x with ⟨x₁, x₂⟩
  have hd := (hg.comp _ hf).congr_of_eventuallyEq hh.symm
  rw [push_scalar hf hg rfl, hh.fderiv_eq, Sharp.prod_apply,
    ← fderiv_slice_left hd, ← fderiv_slice_right hd]
  dsimp only at hu ⊢
  rw [hu, fderiv_const_apply, map_zero, map_neg, smul_apply, map_smul]
  symm
  rw [← map_smul, ← map_smul, ← map_neg]
  simp only [Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero]

private theorem push_par {f : E → F} {x : E} {y : F} {g : F → G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (he : f x = y) {u} (hu : g ∘ f =ᶠ[𝓝 x] fun _ => u)
    (P : Bivec E) (v : F →L[ℝ] ℝ) :
    fderiv ℝ g y (Sharp.push P (fderiv ℝ f x) v) = 0 := by
  subst y
  rw [Sharp.push_apply, ← comp_apply, ← fderiv_comp x hg hf,
    hu.fderiv_eq, fderiv_const_apply, zero_apply]

end

lemma Pos.sc_pack {r : D.NBPar} {b : D.Base} (hs : s.Pos)
    (hb : (s.phys r).Good s.idx b) :
    s.sc (s.pack r b) = (s.phys r).sc s.idx b.1 := by
  rw [← (hs.good_pack hb).sc_inputs, hs.inputs_pack hb, hs.base_pack hb]

namespace Good
variable (h : s.Good p) (hs : s.Pos)
include h hs

theorem tensor_par (f : D.NB →L[ℝ] ℝ) :
    fderiv ℝ s.par p (s.tensor p f) = 0 :=
  push_par (analytic_pack h.inputs).differentiableAt h.analytic_par.differentiableAt
    (h.pack_base hs) ((fiber_eventually h.inputs).mono fun _ hy => hs.par_pack hy) _ f

private lemma yaw_curve (t : ℝ) :
    s.pack (s.par p) (D.yaw t (s.base p)) = Dim.NB.yaw t p := by
  rw [← yaw_pack, h.pack_base hs]

theorem pack_yawField :
    fderiv ℝ (s.pack (s.par p)) (s.base p)
      (0, (2 : ℝ)⁻¹ • Spinor.halfTurnGen p.spin) = p.yawField := by
  have hd := (analytic_pack h.inputs).differentiableAt
  have hb : HasDerivAt (fun t => D.yaw t (s.base p)) _ 0 :=
    (hasDerivAt_const ..).prodMk (Dim.NB.deriv_spin _)

  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by rw [D.yaw_zero]; rfl)).unique
    (p.deriv_yaw.congr_of_eventuallyEq (Eventually.of_forall (h.yaw_curve hs)))

theorem tensor_I : s.tensor p (fderiv ℝ (fun p : D.NB ↦ p.spin.I) p) = p.yawField :=
  (push_spin (analytic_pack h.inputs).differentiableAt p.analytic_I.differentiableAt
    (h.pack_base hs) _ _ (h := Spinor.I) rfl (Spinor.ham_I _)).trans (h.pack_yawField hs)

theorem yaw_sc : fderiv ℝ s.sc p p.yawField = 0 := by
  have he (t : ℝ) : s.sc (Dim.NB.yaw t p) = s.sc p := by
    rw [← h.yaw_curve hs, hs.sc_pack (h.inputs.yaw t)]
    exact h.sc_inputs
  have hd := h.analytic_sc.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 p.deriv_yaw p.yaw_zero.symm
  exact hd.unique ((hasDerivAt_const ..).congr_of_eventuallyEq (Eventually.of_forall he))

theorem tensor_sc : s.tensor p (fderiv ℝ s.sc p) = -(s.lam p • s.propField p) := by
  have ht : (s.inputs p).time s.idx (s.base p).1 = s.time p := by
    rw [Dim.Inputs.time, h.c_inputs]
    rfl
  have hd := h.inputs.fderiv_sc
  unfold Dim.Inputs.B at hd
  rw [ht, fderiv_sub_const] at hd
  exact push_scale (analytic_pack h.inputs).differentiableAt h.analytic_sc.differentiableAt
    (h.pack_base hs) _ _
    ((fiber_eventually h.inputs).mono fun _ hy => hs.sc_pack hy) hd _

end Good

/-! ## Covectors along the leaf and the spin ratio -/

section
variable {E F : Type} [FastBox E] [FastBox F]

private lemma leaf {P : Bivec E} (hp : Sharp.IsSkew P)
    {A : E →L[ℝ] F} (ha : ∀ g, A (P g) = 0)
    {I s : E →L[ℝ] ℝ} {y u : E} {l : ℝ} (hi : P I = y) (hs : P s = -(l • u))
    {f : E →L[ℝ] ℝ} {Y T : ℝ}
    (hf : ∀ v, A v = 0 → f v = Y * I v - T * s v) :
    P f = Y • y + (l * T) • u := by
  have h : P f = P (Y • I - T • s) := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun g => ?_
    rw [hp g f, hp g, hf _ (ha g)]
    rfl
  rw [h, map_sub, map_smul, map_smul, hi, hs, smul_neg, sub_neg_eq_add,
    smul_smul, mul_comm T]

/-- At fixed parameters, `sc d(j) = dI - j d(sc)`. Apply the chain rule,
then linearity of the leaf tensor. -/
private lemma ratio {P : Bivec E} (hp : Sharp.IsSkew P)
    {q : E → F} {p : E} (hq : DifferentiableAt ℝ q p)
    (ha : ∀ g, fderiv ℝ q p (P g) = 0)
    {I s j : E → ℝ} (sd : DifferentiableAt ℝ s p) (jd : DifferentiableAt ℝ j p)
    (he : I =ᶠ[𝓝 p] fun x => j x * s x)

    {y u : E} {l : ℝ} (hi : P (fderiv ℝ I p) = y)
    (hs : P (fderiv ℝ s p) = -(l • u))
    {b : F → ℝ × ℝ} (hb : DifferentiableAt ℝ b (q p))
    {a : E → Alpha} {c w : ℝ} (ea : a = fun x => ((j x - c) / w, b (q x)))
    {f : Alpha → ℝ} (hf : DifferentiableAt ℝ f (a p)) :
    s p • P (fderiv ℝ (f ∘ a) p) =
      fderiv ℝ f (a p) (w⁻¹, 0) • (y + (j p * l) • u) := by
  let D := fderiv ℝ f (a p) (w⁻¹, 0)
  have h (v : E) (hv : fderiv ℝ q p v = 0) :
      (s p • fderiv ℝ (f ∘ a) p) v =
        D * fderiv ℝ I p v - D * j p * fderiv ℝ s p v := by
    have da : HasFDerivAt a
        ((w⁻¹ • fderiv ℝ j p).prod ((fderiv ℝ b (q p)).comp (fderiv ℝ q p))) p := by
      rw [ea]
      simp only [div_eq_inv_mul]
      exact ((jd.hasFDerivAt.sub_const c).const_smul w⁻¹).prodMk
        (hb.hasFDerivAt.comp p hq.hasFDerivAt)
    rw [smul_apply, (hf.hasFDerivAt.comp p da).fderiv, comp_apply, prod_apply, comp_apply,
      hv, map_zero, smul_apply, smul_eq_mul, smul_eq_mul]

    have em (z : ℝ) : ((w⁻¹ * z, 0) : Alpha) = z • (w⁻¹, 0) := by
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_comm]
    rw [em, map_smul, smul_eq_mul, he.fderiv_eq, fderiv_fun_mul jd sd,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change s p * (_ * D) = _
    ring
  rw [← map_smul, leaf hp ha hi hs h, smul_add, smul_smul, ← mul_assoc _ _ l,
    mul_comm _ l]

end

namespace Good
variable (h : s.Good p) (hs : s.Pos)
include h hs

theorem tensor_of_leaf {f : D.NB →L[ℝ] ℝ} {Y T : ℝ}
    (hder : ∀ v, fderiv ℝ s.par p v = 0 →
      f v = Y * fderiv ℝ (fun p : D.NB ↦ p.spin.I) p v - T * fderiv ℝ s.sc p v) :
    s.tensor p f = Y • p.yawField + (s.lam p * T) • s.propField p :=
  leaf h.tensor_skew (h.tensor_par hs) (h.tensor_I hs) (h.tensor_sc hs) hder

theorem tensor_alpha {f : Alpha → ℝ} (hf : DifferentiableAt ℝ f p.alpha) :
    s.sc p • s.tensor p (fderiv ℝ (fun p : D.NB ↦ f p.alpha) p) =
      fderiv ℝ f p.alpha (s.ell⁻¹, 0) •
        (p.yawField + (s.j p * s.lam p) • s.propField p) := by
  let b (r : D.NBPar) := s.ellμ⁻¹ • (r.2.1.1 - s.center.2)
  have hb : DifferentiableAt ℝ b (s.par p) :=
    ((differentiableAt_id (𝕜 := ℝ) (x := s.par p)).snd.fst.fst.sub_const
      s.center.2).const_smul s.ellμ⁻¹
  have he : Dim.NB.alpha = fun x => ((s.j x - s.center.1) / s.ell, b (s.par x)) :=
    funext fun x => (hs.offset_raw x.alpha).symm
  have e := ratio h.tensor_skew h.analytic_par.differentiableAt (h.tensor_par hs)
    h.analytic_sc.differentiableAt h.analytic_j.differentiableAt
    (h.eventually.mono fun _ hy => hy.I) (h.tensor_I hs) (h.tensor_sc hs) hb he hf
  exact e

end Good

/-! ## Straight propagation plus kick

To differentiate packing on the exterior vector, take a curve of the exterior flow
itself (with no prefactor λ). This keeps exterior energy and hence all the units
constant. Thus the thin row vanishes identically. Also `X' = T` in triple time,
while `T'` has the coupling prefactor λ from the kick.
-/

namespace Motion

section
variable (θ : D.Inputs) (I : D.Idx) (b : D.Base)

private def vf := Y.vf (d := D.d) (θ.w.site I) θ.lam

private def y (t : ℝ) : D.Stick :=
  (vf θ I).flow (θ.time I b.1 * t) b.1

private def pos (z : D.Stick) : Config D.Ext D.d :=
  fun i => (θ.len I b.1)⁻¹ • b.2.frame.adjoint (Y.relPos I.visit z i)

private def vel (z : D.Stick) : Config D.Ext D.d :=
  fun i => (θ.c I b.1)⁻¹ • b.2.frame.adjoint (Y.relVel (θ.w.site I) I.visit z i)

private def acc := θ.time I b.1 • vel θ I b (Y.kick (θ.w.site I) b.1)

private lemma zero : y θ I b 0 = b.1 := by rw [y, mul_zero, VF.flow_zero]

private lemma cf_const (t : ℝ) :
    θ.cf I (y θ I b t, b.2) =
      (θ.α I b, θ.w.2, pos θ I b (y θ I b t), vel θ I b (y θ I b t)) := by
  have ho : I.Ho (θ.w.mass I) θ.lam (y θ I b t) = I.Ho (θ.w.mass I) θ.lam b.1 :=
    Y.H_flow (θ.w.site I) _ _ _

  have hc : θ.c I (y θ I b t) = θ.c I b.1 := by unfold Dim.Inputs.c Dim.Inputs.B; rw [ho]
  unfold Dim.Inputs.cf Dim.Inputs.α Dim.Inputs.j Dim.Inputs.sc Dim.Inputs.len
  dsimp only
  rw [hc]
  rfl

variable {θ I b} (hb : θ.Good I b)
include hb

private lemma dy :
    HasDerivAt (y θ I b) (θ.time I b.1 • (vf θ I).vec b.1) 0 := by
  have hm : 0 ∈ (vf θ I).times b.1 := (vf θ I).zero_mem_times.mpr hb.dom
  have h := ((vf θ I).hasDerivAt_flow hm).scomp_of_eq (0 : ℝ)
    ((hasDerivAt_id' _).const_mul (θ.time I b.1)) (mul_zero _).symm
  rw [mul_one, VF.flow_zero] at h
  exact h

private lemma ratio : (θ.len I b.1)⁻¹ * θ.time I b.1 = (θ.c I b.1)⁻¹ := by
  have hc := hb.c_pos.ne'
  have hm := hb.pos.M_pos.ne'
  unfold Dim.Inputs.len Dim.Inputs.time
  field_simp

omit hb in
private lemma track {E F : Type} [FastBox E] [FastBox F] {ι : Type} [Fintype ι]
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0)
    (A : E →L[ℝ] ι → F) (R : F →L[ℝ] F) (s : ℝ) (i : ι) :
    HasDerivAt (fun t => s • R (A (f t) i)) (s • R (A v i)) 0 := by
  let L := s • R.comp ((proj i).comp A)
  exact L.hasFDerivAt.comp_hasDerivAt _ hf

private lemma dx :
    HasDerivAt (fun t => pos θ I b (y θ I b t)) (θ.cf I b).T 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := track (dy hb) (Y.relPos I.visit) b.2.frame.adjoint (θ.len I b.1)⁻¹ i
  unfold vf at h
  rw [map_smul, Y.relPos_vec (hb.pos.site_pos I) _ _ hb.dom,
    Pi.smul_apply, map_smul, smul_smul, ratio hb] at h
  exact h

private lemma rel_v :
    Y.relVel (θ.w.site I) I.visit ((vf θ I).vec b.1) =
      θ.lam • Y.relVel (θ.w.site I) I.visit (Y.kick (θ.w.site I) b.1) := by
  have e : Y.relVel (θ.w.site I) I.visit (Y.drift (θ.w.site I) b.1) = 0 := by
    funext i
    rw [Y.relVel_apply, Y.vel_drift, Pi.zero_apply, Pi.zero_apply, sub_self, Pi.zero_apply]
  rw [vf, Y.vec_apply (hb.pos.site_pos I) _ hb.dom, map_add, map_smul, e, zero_add]

private lemma dt :
    HasDerivAt (fun t => vel θ I b (y θ I b t)) (θ.lam • acc θ I b) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := track (dy hb) (Y.relVel (θ.w.site I) I.visit) b.2.frame.adjoint (θ.c I b.1)⁻¹ i
  rw [map_smul, rel_v hb, smul_comm, Pi.smul_apply, Pi.smul_apply,
    map_smul, map_smul, smul_comm _ θ.lam, smul_comm (θ.c I b.1)⁻¹] at h
  exact h

end

private lemma packed {r : D.NBPar} {b : D.Base} (hb : (s.phys r).Good s.idx b) :
    (s.phys r).time s.idx b.1 • fderiv ℝ (s.pack r) b
        ((vf (s.phys r) s.idx).vec b.1, 0) =
      ((0, 0, 0, ((s.phys r).cf s.idx b).T,
          (s.phys r).lam • acc (s.phys r) s.idx b), 0) := by
  let θ := s.phys r
  let f t := (y θ s.idx b t, b.2)
  have ef : b = f 0 := Prod.ext (zero θ s.idx b).symm rfl
  have df := (dy hb).prodMk (hasDerivAt_const _ b.2)
  have h := (analytic_pack hb).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 df ef
  rw [← map_smul, Prod.smul_mk, smul_zero]
  refine h.unique ?_
  have hxy := (hasDerivAt_const (0 : ℝ) (s.offset (θ.α s.idx b))).prodMk
    ((hasDerivAt_const (0 : ℝ) θ.w.2).prodMk ((dx hb).prodMk (dt hb)))
  have hfull := ((hasDerivAt_const (0 : ℝ) r.1).prodMk hxy).prodMk
    (hasDerivAt_const (0 : ℝ) b.2)
  refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  rw [Function.comp_apply, pack, cf_const]
  rfl

private def kick (s : NBScale D) (p : D.NB) :=
  acc (s.inputs p) s.idx (s.base p)

private def correction (s : NBScale D) (p : D.NB) : D.NB :=
  ((0, 0, 0, 0, kick s p), 0)

private lemma prop (h : s.Good p) :
    s.propField p = ((0, 0, 0, p.T, s.lam p • kick s p), 0) := by
  have ht : (s.inputs p).time s.idx (s.base p).1 = s.time p := by
    rw [Dim.Inputs.time, h.c_inputs]
    rfl
  have he := packed h.inputs
  change (s.inputs p).time _ _ • _ =
    ((0, 0, 0, ((s.inputs p).cf _ _).T, _), 0) at he
  rw [ht, h.cf_inputs] at he
  exact he

private lemma nc_acc {θ : D.Inputs} {I : D.Idx} {b : D.Base} (hb : θ.Good I b) :
    NCAt (fun z : D.Inputs × D.Base => acc z.1 I z.2) (θ, b) := by
  have hz := NCAt.id (x := (θ, b))
  have hm := Function.swap NCAt.comp hz.fst.snd.fst (hb.pos.ncAt_site I)
  have hy := hz.snd.fst
  have hf := (hz.snd.snd.Spinor_frame D.hd hb.spin).adjoint
  have hp := hb.pos.site_pos I
  have ht := Function.swap NCAt.comp (hz.fst.pair hy) hb.ncAt_time
  have hc := (Function.swap NCAt.comp (hz.fst.pair hy) hb.ncAt_c).inv hb.c_pos.ne'
  exact ht.smul (.pi fun i => hc.smul (hf.clm_apply
    ((Y.nc_relVel I.visit hm (Y.nc_kick hm hy hp hb.dom) hp).apply i)))

private lemma reg (h : s.Good p) : Regular s p correction :=
  have ha : Regular s p kick :=
    Function.swap NCAt.comp (h.reg_inputs.pair h.reg_base) (nc_acc h.inputs)
  (NCAt.zero.pair (NCAt.zero.pair (NCAt.zero.pair (NCAt.zero.pair ha)))).pair .zero

private lemma add_aux {A B C E F : Type}
    [AddMonoid A] [AddMonoid B] [AddMonoid C] [AddMonoid E] [AddMonoid F]
    [SMulZeroClass ℝ A] [SMulZeroClass ℝ B] [SMulZeroClass ℝ C]
    [SMulZeroClass ℝ E] [SMulZeroClass ℝ F] (x y : C) (z : ℝ) :
    (((0 : A), (0 : B), (0 : F), x, z • y), (0 : E)) =
      ((0, 0, 0, x, 0), 0) + z • ((0, 0, 0, 0, y), 0) := by
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]

end Motion

theorem exists_correction (D : Dim) :
    ∃ R : NBScale D → D.NB → D.NB, ∀ (s : NBScale D) (p : D.NB), s.Good p →
      Regular s p R ∧ s.propField p = p.straight + s.lam p • R s p :=
  ⟨Motion.correction, fun _ _ h =>
    ⟨Motion.reg h, (Motion.prop h).trans (Motion.add_aux ..)⟩⟩

theorem Good.alpha_prop (h : s.Good p) (_hs : s.Pos) : (s.propField p).alpha = 0 := by
  rw [Motion.prop h]

end NBScale
end OAI.MathematicalPhysics.NewtonianGravity.Three
