module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Matching rays by radial jets

A radial graph matching a ray (in position and conormal along the ray)
has zero speed along the ray. Differentiating conormal matching along the
ray and using `hamilton_identity` gives:

* zero first derivatives of the speed residual, restricted to unit angles;
* the ODE for the conormal normalization factor (rate `alpha`).

These are the two applications:

* In the saddle-node argument of Aj, a family of rays gives a *ribbon*
  of radial jets with these properties. Thus we can compute the crucial
  second-order sign without high-jets of an actual center manifold.
* On a true invariant sheet we use the rate identity along every generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter Function _root_.Set Graph Bichar RadGraph
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => ℝ × V 3

def raise (g : Met) (z w : V 4) := (g z)⁻¹ *ᵥ w

def freq (g : Met) (z w : V 4) : V 4 :=
  fun i => -bil (pd i (fun y => (g y)⁻¹) z) w w / (2 * raise g z w 0)

/-- Residual in spacetime, evaluated at the angle. -/
def res (g : Met) (G : RadGraph) := speed g ∘ G.jet ∘ base

/-- Jet matches a Hamilton ray at one time. `r` is **negative**
radial frequency; with our ray momentum convention the radial
frequency is positive and conormal as in `Graph` pairs negatively
with the outward radial vector. -/
structure Hit (g : Met) (G : RadGraph) (z w : ℝ → V 4) (r : ℝ → ℝ) (t : ℝ) : Prop where
  regular : Regular g (z t)
  null : bil (g (z t))⁻¹ (w t) (w t) = 0
  neg : raise g (z t) (w t) 0 < 0
  raise_eq : raise g (z t) (w t) = raise g (z t) (w t) 0 • deriv z t
  path : DifferentiableAt ℝ z t
  momentum : HasDerivAt w (freq g (z t) (w t)) t
  radial : r t < 0
  dr : DifferentiableAt ℝ r t
  off : sp (z t) ≠ 0
  cd : ContDiffAt ℝ 2 G.r (base (z t))
  zero : G.gap (z t) = 0
  match_spatial (v : V 3) :
    w t ⬝ᵥ tx 0 v = r t * -fderiv ℝ G.gap (z t) (tx 0 v)

variable {g : Met} {G : RadGraph} {z w : ℝ → V 4} {r : ℝ → ℝ} {t : ℝ}

lemma cd_gap {k : ℕ∞ω} {p : V 4} (off : sp p ≠ 0)
    (c : ContDiffAt ℝ k G.r (base p)) : ContDiffAt ℝ k G.gap p :=
  ((contDiffAt_rad off).comp (f := sp) p (txCLE 3).symm.contDiff.contDiffAt.snd).sub
    (c.comp p (cd_base off))

private lemma raise_smul (g : Met) (p u : V 4) (a : ℝ) :
    raise g p (a • u) = a • raise g p u := Matrix.mulVec_smul ..

private lemma freq_smul (g : Met) (p u : V 4) {a : ℝ} (ha : a ≠ 0) :
    freq g p (a • u) = a • freq g p u := by
  funext i
  rw [Pi.smul_apply, freq, freq, bil_smul_left, bil_smul_right, raise_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm 2, ← mul_neg,
    mul_div_mul_left _ _ ha, ← mul_neg, mul_div_assoc]

namespace Hit

variable (h : Hit g G z w r t)
include h

lemma place_eq :
    place (base (z t)) (G.r (base (z t))) = z t := by
  rw [← sub_eq_zero.mp h.zero, place_base]

lemma pt_eq : G.pt (base (z t)) = z t := proj_eq h.zero

lemma pos : 0 < G.r (base (z t)) := by
  rw [← sub_eq_zero.mp h.zero]
  exact rad_pos_iff.mpr h.off

lemma dg : DifferentiableAt ℝ G.gap (z t) :=
  (cd_gap h.off h.cd).differentiableAt (by decide)

lemma time : deriv z t 0 = 1 := by
  have e := congrFun h.raise_eq 0
  exact (mul_right_eq_self₀.mp e.symm).resolve_right h.neg.ne

lemma annihilate : w t ⬝ᵥ deriv z t = 0 := by
  have n : w t ⬝ᵥ raise g (z t) (w t) = 0 := h.null
  rw [h.raise_eq, dotProduct_smul, smul_eq_mul] at n
  exact (mul_eq_zero.mp n).resolve_left h.neg.ne

-- If matching persists, we can include the time component.

end Hit

def Along (g : Met) (G : RadGraph) (z w : ℝ → V 4) (r : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, Hit g G z w r s

namespace Along

variable (h : Along g G z w r t)
include h

lemma at_time : Hit g G z w r t := Eventually.self_of_nhds h
lemma eventually : ∀ᶠ s in 𝓝 t, Along g G z w r s := Eventually.eventually_nhds h

lemma conormal_eq : w t = r t • conormal G (z t) := by
  have flat : fderiv ℝ G.gap (z t) (deriv z t) = 0 :=
    (h.at_time.dg.hasFDerivAt.comp_hasDerivAt t h.at_time.path.hasDerivAt).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono h (fun _ hs => hs.zero)))
  have spatial (d : V 4) (hd : d 0 = 0) :
      w t ⬝ᵥ d = r t * -fderiv ℝ G.gap (z t) d := by
    rw [← tx_sp d, hd]
    exact h.at_time.match_spatial _
  have all (v : V 4) : w t ⬝ᵥ v = (r t • conormal G (z t)) ⬝ᵥ v := by
    rw [smul_dotProduct, conormal_dot]
    have e := spatial (v - v 0 • deriv z t) (by simp [h.at_time.time])
    rwa [dotProduct_sub, dotProduct_smul, h.at_time.annihilate, map_sub, map_smul,
      flat, smul_zero, sub_zero, sub_zero] at e
  funext i
  simpa only [dotProduct_single_one] using all (Pi.single i 1)

lemma positive : 0 < raise g (z t) (conormal G (z t)) 0 := by
  have n := h.at_time.neg
  rw [h.conormal_eq, raise_smul, Pi.smul_apply, smul_eq_mul] at n
  exact pos_of_mul_neg_right n h.at_time.radial.le

lemma transport :
    r t • fderiv ℝ (conormal G) (z t) (deriv z t) +
      deriv r t • conormal G (z t) =
        r t • freq g (z t) (conormal G (z t)) := by
  have d := ((conormal_cd (cd_gap h.at_time.off h.at_time.cd)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t h.at_time.path.hasDerivAt
  have eq : w =ᶠ[𝓝 t] fun s => r s • conormal G (z s) :=
    h.eventually.mono fun _ hs => hs.conormal_eq
  calc
    _ = freq g (z t) (w t) :=
      ((h.at_time.dr.hasDerivAt.smul d).congr_of_eventuallyEq eq).unique h.at_time.momentum
    _ = _ := by rw [h.conormal_eq, freq_smul _ _ _ h.at_time.radial.ne]

variable [SpeedAPI]

lemma null_speed : res g G (z t) = 0 := by
  have n := h.at_time.null
  rw [h.conormal_eq, bil_smul_smul] at n
  refine speed_zero_of_null (q := base (z t)) (rad_angle _) h.at_time.pos
    (h.at_time.cd.differentiableAt (by decide)) ?_ ?_ ?_ <;> rw [h.at_time.pt_eq]
  · exact h.at_time.regular.sliced
  · exact (mul_eq_zero.mp n).resolve_left (pow_ne_zero 2 h.at_time.radial.ne)
  · exact h.positive

lemma ham :
    deriv z t = velocity g (G.jet (base (z t))) ∧
    fderiv ℝ (conormal G) (z t) (deriv z t) =
      freq g (z t) (conormal G (z t)) +
        alpha g (G.jet (base (z t))) • conormal G (z t) +
        grad (res g G) (z t) := by
  obtain ⟨-, -, e, id⟩ := hamilton_identity (g := g) (q := base (z t))
    (rad_angle _) h.at_time.pos h.at_time.cd
    (by rw [h.at_time.pt_eq]; exact h.at_time.regular.cd.of_le (by decide))
    (by rw [h.at_time.pt_eq]; exact h.at_time.regular.sliced_near) h.null_speed
  rw [h.at_time.pt_eq] at e id
  have v : deriv z t = velocity g (G.jet (base (z t))) := by
    apply smul_right_injective _ h.at_time.neg.ne
    dsimp only
    rw [← h.at_time.raise_eq, h.conormal_eq, raise_smul, Pi.smul_apply, smul_eq_mul,
      mul_smul]
    exact congrArg (r t • ·) e
  refine ⟨v, ?_⟩
  rw [v]
  exact funext id

lemma diff_res : DifferentiableAt ℝ (res g G) (z t) := by
  have hc : ContDiffAt ℝ 1 (speed g) (G.jet (base (z t))) :=
    speed_cd (by decide)
      (rad_pos_iff.mp (by change 0 < rad (angle _); rw [rad_angle]; exact zero_lt_one))
      h.at_time.pos
      (by rw [h.at_time.place_eq]; exact h.at_time.regular.cd.of_le (by decide))
      (by rw [h.at_time.place_eq]; exact h.at_time.regular.sliced) _
  exact ((hc.comp _ (jet_cd h.at_time.cd le_rfl)).comp (z t)
    (cd_base h.at_time.off)).differentiableAt one_ne_zero

lemma radial_res : fderiv ℝ (res g G) (z t) (tx 0 (angle (sp (z t)))) = 0 := by
  let f (x : ℝ) := tx (z t 0) (x • angle (sp (z t)))
  let a := rad (sp (z t))
  have d : HasDerivAt f (tx 0 (angle (sp (z t)))) a := by
    apply (hasDerivAt_const a (z t 0)).tx
    simpa only [one_smul] using (hasDerivAt_id' a).smul_const (angle (sp (z t)))
  have eq : f a = z t := by simp only [f, a, rad_smul_angle, tx_sp]
  have hd : HasFDerivAt (res g G) (fderiv ℝ (res g G) (z t)) (f a) := by
    rw [eq]; exact h.diff_res.hasFDerivAt
  apply (hd.comp_hasDerivAt a d).unique
  refine (hasDerivAt_const a (res g G (z t))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (rad_pos_iff.mpr h.at_time.off)] with x hx
  have b : base (f x) = base (z t) := by
    simp only [base, f, tx_zero, sp_tx, angle_smul hx, angle_angle]
  exact congrArg (speed g ∘ G.jet) b

lemma balance (v : V 4) :
    r t * fderiv ℝ (res g G) (z t) v =
      (r t * alpha g (G.jet (base (z t))) + deriv r t) * fderiv ℝ G.gap (z t) v := by
  have e := congrArg (fun x => x ⬝ᵥ v) h.transport
  simp only [h.ham.2, add_dotProduct, smul_dotProduct, conormal_dot, grad_dot,
    smul_eq_mul] at e
  rarith [e]

lemma log_rate :
    r t * alpha g (G.jet (base (z t))) + deriv r t = 0 := by
  have e := h.balance (tx 0 (angle (sp (z t))))
  rwa [h.radial_res, mul_zero, fderiv_gap_ray h.at_time.off h.at_time.dg, mul_one, eq_comm] at e

lemma jet_zero :
    Aj.jet (res g G) (z t) = 0 := by
  refine Prod.ext h.null_speed (ContinuousLinearMap.ext fun v => ?_)
  have e := h.balance v
  rw [h.log_rate, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left h.at_time.radial.ne

lemma jet_angle_zero :
    Aj.jet (fun q => speed g (G.jet (Aj.proj q))) (base (z t)) = 0 := by
  let y (q : X) := place q (G.r (base (z t)))
  have eq (q : X) : base (y q) = Aj.proj q := by
    exact Prod.ext rfl (angle_place q h.at_time.pos)
  have ne : (base (z t)).2 ≠ 0 :=
    rad_pos_iff.mp (by change 0 < rad (angle _); rw [rad_angle]; exact zero_lt_one)
  have dy : ContDiffAt ℝ 1 y (base (z t)) :=
    (place_cd ne (G.r (base (z t)))).comp (f := fun q => (q, G.r (base (z t))))
      (base (z t)) (contDiffAt_id.prodMk contDiffAt_const)
  have at_y : y (base (z t)) = z t := h.at_time.place_eq
  have e : (fun q => speed g (G.jet (Aj.proj q))) = res g G ∘ y :=
    funext fun q => congrArg (speed g ∘ G.jet) (eq q).symm
  rw [e, Aj.jet, comp_apply, fderiv_comp _ (by rw [at_y]; exact h.diff_res)
    (dy.differentiableAt one_ne_zero), at_y, h.null_speed,
    show fderiv ℝ (res g G) (z t) = 0 from congrArg Prod.snd h.jet_zero]
  rfl

lemma angle_velocity :
    HasDerivAt (fun s => (base (z s)).2) (angular g (G.jet (base (z t)))) t := by
  have d := (((cd_base h.at_time.off).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    t h.at_time.path.hasDerivAt).snd
  have eq := fderiv_base_place (base (z t)) h.at_time.pos (deriv z t)
  rw [h.at_time.place_eq] at eq
  rw [eq, h.ham.1] at d
  exact d

end Along

/-! ## Fitting a radial jet to phase

At a fixed time, correct any graph by an affine function of angle,
to pass through a given spatial position and match any facing covector.
The correction vanishes if these jet conditions were already true.
-/

section Plane

/-- Facing factor of a phase (covector need not be normalized). -/
def fac (p : Phase) : ℝ := p.2 ⬝ᵥ angle p.1

/-- Adjust a graph, at `q = (t, x)`, to match phase at that time. -/
def plane (G : RadGraph) (q : X) (p : Phase) : ℝ :=
  G.r q + G.gap (tx q.1 p.1) + rad p.1 *
    (fderiv ℝ G.gap (tx q.1 p.1) (tx 0 q.2) - (fac p)⁻¹ * (p.2 ⬝ᵥ q.2))

def fitted (G : RadGraph) (e : ℝ → Phase) : RadGraph :=
  ⟨fun q => plane G q (e q.1)⟩

variable {k : ℕ∞ω} {p : Phase} {P : ℝ}

lemma cd_fac (off : p.1 ≠ 0) : ContDiffAt ℝ k fac p :=
  contDiffAt_snd.dotProduct ((contDiffAt_angle off).comp _ contDiffAt_fst)

lemma cd_plane (c : ContDiff ℝ (k + 1) G.r) (q : X)
    (off : p.1 ≠ 0) (pos : fac p ≠ 0) :
    ContDiffAt ℝ k (uncurry (plane G)) (q, p) := by
  have cg : ContDiffAt ℝ (k + 1) G.gap (tx q.1 p.1) :=
    cd_gap (by rwa [sp_tx]) c.contDiffAt
  have ct : ContDiffAt ℝ k (fun y : X × Phase => tx y.1.1 y.2.1) (q, p) :=
    contDiffAt_fst.fst.tx contDiffAt_snd.fst
  have ck : k ≤ k + 1 := le_self_add
  have cr : ContDiffAt ℝ k (fun y : X × Phase => rad y.2.1) (q, p) :=
    (contDiffAt_rad off).comp (f := fun y : X × Phase => y.2.1) (q, p) contDiffAt_snd.fst
  have cf : ContDiffAt ℝ k (fun y : X × Phase => (fac y.2)⁻¹) (q, p) :=
    ((cd_fac off).comp (f := Prod.snd) (q, p) contDiffAt_snd).inv pos
  let path := fun y : X × Phase => tx y.1.1 y.2.1
  exact (((c.of_le ck).comp contDiff_fst).contDiffAt.add
      ((cg.of_le ck).comp (f := path) (q, p) ct)).add
    (cr.mul ((((cg.fderiv_right le_rfl).comp (f := path) (q, p) ct).clm_apply
      (contDiffAt_const.tx contDiffAt_fst.snd)).sub
        (cf.mul (contDiffAt_snd.snd.dotProduct contDiffAt_fst.snd))))

lemma period_plane (per : Periodic G.r (P, 0)) : Periodic (plane G) (P, 0) := by
  have pg := Graph.periodic_gap per
  have pd : Periodic (fderiv ℝ G.gap) (tx P 0) := by
    intro y
    rw [← fderiv_comp_add_right, pg.funext]
  intro q
  funext p
  rw [plane, plane, per q]
  have et : tx (q + (P, 0)).1 p.1 = tx q.1 p.1 + tx P 0 := by rw [← tx_add, add_zero]; rfl
  rw [et, pd, pg, Prod.snd_add, add_zero]

variable {e : ℝ → Phase}

lemma fit_zero (off : (e t).1 ≠ 0) (pos : fac (e t) ≠ 0)
    (dg : DifferentiableAt ℝ G.gap (tx t (e t).1)) :
    (fitted G e).gap (tx t (e t).1) = 0 := by
  have d := fderiv_gap_ray (by rwa [sp_tx]) dg
  rw [sp_tx] at d
  rw [gap_tx]
  dsimp only [fitted, plane]
  rw [d, ← fac, inv_mul_cancel₀ pos, sub_self, mul_zero, add_zero, gap_tx]
  rarith

lemma fit_deriv (off : (e t).1 ≠ 0) (pos : fac (e t) ≠ 0)
    (dg : DifferentiableAt ℝ G.gap (tx t (e t).1))
    (df : DifferentiableAt ℝ (fitted G e).gap (tx t (e t).1)) (v : V 3) :
    fderiv ℝ (fitted G e).gap (tx t (e t).1) (tx 0 v) =
      (fac (e t))⁻¹ * ((e t).2 ⬝ᵥ v) := by
  let y := (e t).1
  let a := tx t y
  let T : V 3 →L[ℝ] V 4 :=
    (txCLE 3).toContinuousLinearMap.comp ((0 : V 3 →L[ℝ] ℝ).prod (.id ℝ _))
  let L := (fderiv ℝ G.gap a).comp T - (fac (e t))⁻¹ • dotProductB (e t).2
  have form (w) : L w = fderiv ℝ G.gap a (tx 0 w) - (fac (e t))⁻¹ * ((e t).2 ⬝ᵥ w) := rfl
  have zero : L (angle y) = 0 := by
    have d : fderiv ℝ G.gap a (tx 0 (angle y)) = 1 := by
      simpa only [sp_tx] using fderiv_gap_ray (by rwa [sp_tx]) dg
    rw [form, d, show (e t).2 ⬝ᵥ angle y = fac (e t) from rfl, inv_mul_cancel₀ pos,
      sub_self]
  have txd : HasFDerivAt (tx t) T y :=
    (txCLE 3).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have eq : (fitted G e).gap ∘ tx t =
      fun x => G.gap (tx t x) - G.gap a - rad y * L (angle x) := by
    funext x
    rw [comp_apply, gap_tx, gap_tx, form]
    dsimp only [fitted, plane, y, a]
    rarith
  have da := L.hasFDerivAt.comp y ((contDiffAt_angle off).differentiableAt
    one_ne_zero).hasFDerivAt
  have d := df.hasFDerivAt.comp y txd
  rw [eq] at d
  have eqd := DFunLike.congr_fun (d.unique
    (((dg.hasFDerivAt.comp y txd).sub_const (G.gap a)).sub (da.const_mul (rad y)))) v
  change _ = fderiv ℝ G.gap a (tx 0 v) - rad y * L (fderiv ℝ angle y v) at eqd
  refine eqd.trans ?_
  rw [fderiv_angle off, map_smul, map_sub, map_smul, zero, smul_zero, sub_zero,
    smul_eq_mul, mul_inv_cancel_left₀ (rad_pos_iff.mpr off).ne', form, sub_sub_cancel]

end Plane

/-- A contact-negative variation of rays yields a strictly inward variation
of matching radial jets at fixed angle. -/
lemma transverse {f : ℝ × X → ℝ} {i : ℝ → Phase}
    (off : (i 0).1 ≠ 0)
    (pos : 0 < fac (i 0))
    (fits : ∀ x, f (0, x) = G.r x)
    (spatial : ∀ v, fderiv ℝ G.gap (tx t (i 0).1) (tx 0 v) =
      (fac (i 0))⁻¹ * ((i 0).2 ⬝ᵥ v))
    (zero : ∀ᶠ s in 𝓝 0,
      RadGraph.gap ⟨fun x => f (s, x)⟩ (tx t (i s).1) = 0)
    (cg : ContDiffAt ℝ 1 G.gap (tx t (i 0).1))
    (df : DifferentiableAt ℝ f (0, t, angle (i 0).1))
    (di : DifferentiableAt ℝ i 0)
    (neg : taut (i 0) (deriv i 0) < 0) :
    Aj.ps f (0, t, angle (i 0).1) < 0 := by
  let y (s) : X := (t, angle (i s).1)
  have d : DifferentiableAt ℝ y 0 :=
    (differentiableAt_const t).prodMk (((contDiffAt_angle off).differentiableAt
      one_ne_zero).comp (g := angle) 0 di.fst)
  have d₁ := df.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' 0).prodMk d.hasDerivAt)
  have d₂ := df.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0 : ℝ)).prodMk d.hasDerivAt)
  have dp := (cg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 t).tx di.hasDerivAt.fst)
  have d₃ : HasDerivAt (fun s => G.gap (tx t (i s).1)) (Aj.ps f (0, t, angle (i 0).1)) 0 := by
    have e : ((1 : ℝ), (0 : X)) = (1, deriv y 0) - (0, deriv y 0) := by simp
    rw [Aj.ps_eq df, e, map_sub]
    refine (d₁.sub d₂).congr_of_eventuallyEq ?_
    filter_upwards [zero] with s hs
    change G.gap _ = f (s, y s) - f (0, y s)
    rw [fits, gap_tx, sub_eq_zero.mp (show rad (i s).1 - f (s, y s) = 0 from
      (gap_tx ..).symm.trans hs)]
  rw [d₃.unique dp, spatial]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr pos) neg

/-! ## Center acceleration

We need an input curve at the pin whose return agrees through two jets
with a scalar reparameterization having negative acceleration. This
is just linear algebra on the contact kernel, together with one
differentiation of the contact identity. No center manifold needed.
-/

section Center

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def accel (f : ℝ → E) : E := deriv (deriv f) 0

lemma accel_congr {f g : ℝ → E} (e : f =ᶠ[𝓝 0] g) : accel f = accel g :=
  (show deriv f =ᶠ[𝓝 0] deriv g from e.eventually_nhds.mono fun _ hy => EventuallyEq.deriv_eq hy).deriv_eq

lemma accel_comp {f : ℝ → E} {g : E → F}
    (cf : ContDiffAt ℝ 2 f 0) (cg : ContDiffAt ℝ 2 g (f 0)) :
    accel (g ∘ f) = fderiv ℝ g (f 0) (accel f) +
      fderiv ℝ (fderiv ℝ g) (f 0) (deriv f 0) (deriv f 0) := by
  have eq : deriv (g ∘ f) =ᶠ[𝓝 0] fun t => fderiv ℝ g (f t) (deriv f t) := by
    filter_upwards [cf.eventually (by decide),
      cf.continuousAt.eventually (cg.eventually (by decide))] with t ht hc
    exact ((hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by decide)).hasDerivAt).deriv
  have d := ((cg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt 0 (cf.differentiableAt (by decide)).hasDerivAt
  rw [accel, eq.deriv_eq]
  have cdf : ContDiffAt ℝ 1 (deriv f) 0 := (cf.fderiv_right le_rfl).clm_apply contDiffAt_const
  rw [add_comm]
  exact (d.clm_apply (cdf.differentiableAt one_ne_zero).hasDerivAt).deriv

lemma exists_curve (x v a : E) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ f 0 = x ∧ deriv f 0 = v ∧ accel f = a := by
  let f (t : ℝ) := x + t • v + (t * t / 2) • a
  have d (t : ℝ) : HasDerivAt f (v + t • a) t := by
    have id := hasDerivAt_id' t
    have q := ((id.smul_const v).const_add x).add (((id.mul id).div_const 2).smul_const a)
    rwa [one_smul, one_mul, mul_one, add_self_div_two] at q
  refine ⟨f, (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    (((contDiff_id.mul contDiff_id).div_const 2).smul contDiff_const),
    by simp [f], by rw [(d 0).deriv]; simp, ?_⟩
  rw [accel, show deriv f = _ from funext fun t => (d t).deriv]
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v).deriv

/-- Second-order return `g` of `f` with jump coefficient `c`. -/
structure Return (c : ℝ) (f g : ℝ → E) : Prop where
  base : g 0 = f 0
  loop : deriv g 0 = deriv f 0
  jump : accel g = accel f - c • deriv f 0

lemma Return.congr {c : ℝ} {f g f' g' : ℝ → E} (h : Return c f g)
    (ef : f' =ᶠ[𝓝 0] f) (eg : g' =ᶠ[𝓝 0] g) : Return c f' g' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ef.eq_of_nhds, eg.eq_of_nhds, h.base]
  · rw [ef.deriv_eq, eg.deriv_eq, h.loop]
  · rw [accel_congr ef, accel_congr eg, ef.deriv_eq, h.jump]

lemma Return.map {c : ℝ} {f g : ℝ → E} {p : E → F} (h : Return c f g)
    (cf : ContDiffAt ℝ 2 f 0) (cg : ContDiffAt ℝ 2 g 0)
    (cp : ContDiffAt ℝ 2 p (f 0)) : Return c (p ∘ f) (p ∘ g) := by
  have cp' : ContDiffAt ℝ 2 p (g 0) := by rwa [h.base]
  have df := ((cp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (cf.differentiableAt (by decide)).hasDerivAt).deriv
  have dg := ((cp'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (cg.differentiableAt (by decide)).hasDerivAt).deriv
  refine ⟨congrArg p h.base, ?_, ?_⟩
  · rw [dg, df, h.base, h.loop]
  · rw [accel_comp cg cp', accel_comp cf cp, df, h.base, h.loop, h.jump,
      map_sub, map_smul, sub_add_eq_add_sub]

private lemma solve_center [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (T : E →L[ℝ] ℝ) (v q : E) (c : ℝ)
    (pair : T v = -1) (fixed : ∀ w, T (A w) = T w)
    (simple : ∀ w, A w = w → T w = 0 → w = 0) (sign : T q = c) :
    ∃ a, A a + q = a - c • v := by
  let B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A + T.smulRight v
  have through (w : E) (hw : T (B w) = 0) : B w = w - A w ∧ T w = 0 := by
    change T (w - A w + T w • v) = 0 at hw
    rw [map_add, map_sub, map_smul, fixed, pair, sub_self, zero_add, smul_eq_mul,
      mul_neg_one, neg_eq_zero] at hw
    refine ⟨?_, hw⟩
    change w - A w + T w • v = _
    rw [hw, zero_smul, add_zero]
  have inj : Injective B := by
    refine (injective_iff_map_eq_zero B).mpr ?_
    intro w hw
    obtain ⟨b, zero⟩ := through w (by rw [hw, map_zero])
    exact simple w (sub_eq_zero.mp (b.symm.trans hw)).symm zero
  obtain ⟨a, ea⟩ := LinearMap.surjective_of_injective (f := B.toLinearMap) inj (q + c • v)
  change B a = _ at ea
  have b := (through a (by rw [ea, map_add, map_smul, pair, sign]; simp)).1
  exact ⟨a, by rw [eq_sub_iff_add_eq, add_assoc, ← ea, b, add_sub_cancel]⟩

lemma center_curve [FiniteDimensional ℝ E]
    (F : E → E) (T : E → E →L[ℝ] ℝ) (m : E → ℝ) (x v : E)
    (cf : ContDiffAt ℝ 2 F x) (dt : DifferentiableAt ℝ T x)
    (dm : DifferentiableAt ℝ m x)
    (contact : ∀ᶠ y in 𝓝 x, ∀ w,
      T (F y) (fderiv ℝ F y w) = m y * T y w)
    (base : F x = x) (neutral : m x = 1) (fixed : fderiv ℝ F x v = v)
    (pair : T x v = -1)
    (simple : ∀ w, fderiv ℝ F x w = w → T x w = 0 → w = 0) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ f 0 = x ∧ deriv f 0 = v ∧
      Return (-fderiv ℝ m x v) f (F ∘ f) := by
  have pull (w) : T x (fderiv ℝ F x w) = T x w := by
    have e := contact.self_of_nhds w
    rwa [base, neutral, one_mul] at e
  have dt' : DifferentiableAt ℝ T (F x) := by rwa [base]
  have df := (cf.differentiableAt (by decide)).hasFDerivAt
  have d2f := ((cf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have d₁ := (dt'.hasFDerivAt.comp x df).clm_apply
    (d2f.clm_apply (hasFDerivAt_const v x))
  have d₂ := dm.hasFDerivAt.mul (dt.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have e := DFunLike.congr_fun (d₁.unique (d₂.congr_of_eventuallyEq
    (contact.mono fun _ h => h v))) v
  have sign : T x (fderiv ℝ (fderiv ℝ F) x v v) = -fderiv ℝ m x v := by
    simp [base, fixed, pair, neutral] at e
    rarith [e]
  obtain ⟨a, jump⟩ := solve_center _ _ v _ _ pair pull simple sign
  obtain ⟨f, c, init, dv, da⟩ := exists_curve x v a
  refine ⟨f, c, init, dv, ?_⟩
  have c₂ : ContDiffAt ℝ 2 f 0 := (c.of_le (by decide)).contDiffAt
  have cf' : ContDiffAt ℝ 2 F (f 0) := by rwa [init]
  refine ⟨?_, ?_, ?_⟩
  · rw [comp_apply, init, base]
  · rw [((cf'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
      (c₂.differentiableAt (by decide)).hasDerivAt).deriv, dv, init, fixed]
  · rw [accel_comp c₂ cf', dv, da, init, jump]

end Center

/-! ## Applying to Bichar

The only dynamical facts about ray flow needed at this stage are supplied as
hypotheses. They will be immediate from the bicharacteristic theory.
-/

section Bichar

def loc (g : Met) (s : ℝ) (u : Phase) (t : ℝ) := tx t (pRay g s u t).1
def mom (g : Met) (s : ℝ) (u : Phase) (t : ℝ) := Bichar.cov g t (ray g s u t)
def height (g : Met) (s : ℝ) (u : Phase) (t : ℝ) := -fac (ray g s u t)

structure Photon (g : Met) (s : ℝ) (u : Phase) (t : ℝ) : Prop where
  regular : Regular g (loc g s u t)
  momentum_ne : (ray g s u t).2 ≠ 0
  d_ray : DifferentiableAt ℝ (ray g s u) t
  wav : Wav (g (loc g s u t)) (mom g s u t)
  raise_eq : raise g (loc g s u t) (mom g s u t) =
    raise g (loc g s u t) (mom g s u t) 0 • deriv (loc g s u) t
  momentum : HasDerivAt (mom g s u) (freq g (loc g s u t) (mom g s u t)) t

structure Fits (G : RadGraph) (t : ℝ) (p : Phase) : Prop where
  off : p.1 ≠ 0
  pos : 0 < fac p
  cd : ContDiffAt ℝ 2 G.r (t, angle p.1)
  zero : G.gap (tx t p.1) = 0
  spatial (v : V 3) :
    fderiv ℝ G.gap (tx t p.1) (tx 0 v) = (fac p)⁻¹ * (p.2 ⬝ᵥ v)

variable {s : ℝ} {u p : Phase}

lemma dot_vertical (p : V 4) (v : V 3) : p ⬝ᵥ tx 0 v = sp p ⬝ᵥ v := by
  simp [dotProduct, Fin.sum_univ_succ, sp]

lemma cov_vertical (g : Met) (t : ℝ) (p : Phase) (v : V 3) :
    Bichar.cov g t p ⬝ᵥ tx 0 v = p.2 ⬝ᵥ v := by
  rw [dot_vertical, Bichar.cov, wav, sp_tx]

lemma Photon.norm_pos (h : Photon g s u t) : 0 < rad (ray g s u t).2 :=
  rad_pos_iff.mpr h.momentum_ne

lemma Photon.spatial (h : Photon g s u t) (v : V 3) :
    rad (ray g s u t).2 * ((pRay g s u t).2 ⬝ᵥ v) = (ray g s u t).2 ⬝ᵥ v := by
  simp only [pRay, normed, rescale, smul_dotProduct, smul_eq_mul,
    mul_inv_cancel_left₀ h.norm_pos.ne']

lemma Photon.height_eq (h : Photon g s u t) :
    height g s u t = -(rad (ray g s u t).2 * fac (pRay g s u t)) := by
  rw [fac, h.spatial]
  rfl

lemma Fits.plane_eq (h : Fits G t p) (x : V 3) :
    plane G (t, x) p = G.r (t, x) := by
  simp only [plane, h.zero, h.spatial, sub_self, mul_zero, add_zero]

lemma Photon.hit (h : Photon g s u t) (fit : Fits G t (pRay g s u t)) :
    Hit g G (loc g s u) (mom g s u) (height g s u) t where
  regular := h.regular
  null := h.wav.null
  neg := h.wav.neg
  raise_eq := h.raise_eq
  path := ((hasDerivAt_id' t).tx h.d_ray.hasDerivAt.fst).differentiableAt
  momentum := h.momentum
  radial := by rw [h.height_eq]; exact neg_lt_zero.mpr (mul_pos h.norm_pos fit.pos)
  dr := (((cd_fac (show (ray g s u t).1 ≠ 0 from fit.off)).differentiableAt one_ne_zero).comp
    t h.d_ray).neg
  off := by rw [loc, sp_tx]; exact fit.off
  cd := by rw [base, loc, tx_zero, sp_tx]; exact fit.cd
  zero := fit.zero
  match_spatial v := by
    rw [h.height_eq, neg_mul_neg, loc, fit.spatial, mul_assoc,
      mul_inv_cancel_left₀ fit.pos.ne', h.spatial, mom, cov_vertical]

lemma fits_fitted {e : ℝ → Phase} (cg : ContDiff ℝ 3 G.r)
    (ce : ContDiffAt ℝ 2 e t) (off : (e t).1 ≠ 0) (pos : 0 < fac (e t)) :
    Fits (fitted G e) t (e t) := by
  let q := (t, angle (e t).1)
  have c : ContDiffAt ℝ 2 (fitted G e).r q :=
    (cd_plane (k := 2) cg q off pos.ne').comp
      (f := fun x => (x, e x.1)) q
      (contDiffAt_id.prodMk (ce.comp (f := Prod.fst) q contDiffAt_fst))
  have dg := (cd_gap (p := tx t (e t).1) (by rwa [sp_tx]) cg.contDiffAt).differentiableAt
    (by decide)
  refine ⟨off, pos, c, fit_zero off pos.ne' dg, fit_deriv off pos.ne' dg ?_⟩
  apply (cd_gap (k := 2) (by rwa [sp_tx]) ?_).differentiableAt (by decide)
  rw [base, tx_zero, sp_tx]; exact c

end Bichar

/-! ## Constructing the ribbon -/

section Ribbon

/-- Fitting to a family of rays produces the saddle-node ribbon. -/
lemma ribbon [SpeedAPI] {n : ℕ} {c P : ℝ} {pin : ℝ → V 3} (f : ℝ → Phase)
    (pos : 0 < c)
    (cg : ContDiff ℝ (n + 2 + 1) G.r) (per : Periodic G.r (P, 0))
    (ce : ∀ t, ContDiffAt ℝ (n + 2) (fun x : ℝ × ℝ => pRay g 0 (f x.1) x.2) (0, t))
    (photon : ∀ t, ∀ᶠ x in 𝓝 (0, t), Photon g 0 (f x.1) x.2)
    (fits : ∀ t, Fits G t (pRay g 0 (f 0) t))
    (angle_eq : ∀ t, angle (pRay g 0 (f 0) t).1 = pin t)
    (ret : ∀ t, Return c (fun s => pRay g 0 (f s) t) (fun s => pRay g 0 (f s) (t + P)))
    (neg : ∀ t, taut (pRay g 0 (f 0) t) (deriv (fun s => pRay g 0 (f s) t) 0) < 0) :
    Aj.HasRibbon n P (speed g) G.r pin := by
  let e (s t : ℝ) := pRay g 0 (f s) t
  let F (x : ℝ × X) := plane G x.2 (e x.1 x.2.1)
  let J (s) := fitted G (e s)
  change ∀ t, ContDiffAt ℝ (n + 2) (uncurry e) (0, t) at ce
  change ∀ t, Fits G t (e 0 t) at fits
  have two : 2 ≤ (n : ℕ∞ω) + 2 := le_add_self
  have cg₃ : ContDiff ℝ 3 G.r := cg.of_le (add_le_add_left two 1)
  have cp (q : X) : ContDiffAt ℝ (n + 2) (uncurry (plane G)) (q, e 0 q.1) :=
    cd_plane cg q (fits q.1).off (fits q.1).pos.ne'
  have cd (q : X) : ContDiffAt ℝ (n + 2) F (0, q) := by
    have h : ContDiffAt ℝ (n + 2) (fun x : ℝ × X => e x.1 x.2.1) (0, q) :=
      (ce q.1).comp (f := fun x => (x.1, x.2.1)) (0, q)
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    exact (cp q).comp (f := fun x => (x.2, e x.1 x.2.1)) (0, q) (contDiffAt_snd.prodMk h)
  have base (q : X) : F (0, q) = G.r q := (fits q.1).plane_eq _
  have c₂ t := (ce t).of_le two
  have cs (t) : ContDiffAt ℝ 2 (fun s => e s t) 0 :=
    (c₂ t).comp (f := fun s => (s, t)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have jump (q : X) : Return c (fun s => F (s, q)) (fun s => F (s, q + (P, 0))) := by
    have d : ContDiffAt ℝ 2 (plane G q) (e 0 q.1) :=
      ((cp q).of_le two).comp (f := fun p => (q, p)) (e 0 q.1)
        (contDiffAt_const.prodMk contDiffAt_id)
    simp only [F, period_plane per q]
    exact (ret q.1).map (cs _) (cs _) d
  have ev (t) : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, t),
      Hit g (J x.1) (loc g 0 (f x.1)) (mom g 0 (f x.1)) (height g 0 (f x.1)) x.2 := by
    have off : (uncurry e (0, t)).1 ≠ 0 := (fits t).off
    have df : ContinuousAt (fac ∘ uncurry e) (0, t) :=
      ((cd_fac (k := 2) off).comp (0, t) (c₂ t)).continuousAt
    have pos : 0 < (fac ∘ uncurry e) (0, t) := (fits t).pos
    filter_upwards [photon t, (c₂ t).eventually (by decide),
      (c₂ t).continuousAt.fst.eventually (eventually_ne_nhds off),
      df.eventually (eventually_gt_nhds pos)] with ⟨s, u⟩ h d off pos
    have c : ContDiffAt ℝ 2 (e s) u :=
      d.comp (f := fun x => (s, x)) u (contDiffAt_const.prodMk contDiffAt_id)
    exact h.hit (fits_fitted cg₃ c off pos)
  have at_t (t) : ∀ᶠ s in 𝓝 0,
      Along g (J s) (loc g 0 (f s)) (mom g 0 (f s)) (height g 0 (f s)) t :=
    (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := t))).eventually
      ((ev t).eventually_nhds.mono fun x hx =>
        (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx)
  refine ⟨F, c, cd, base, ?_, ?_, fun q => (jump q).loop, fun q => (jump q).jump, pos⟩
  · intro t
    refine ⟨fun s => (t, angle (e s t).1), Prod.ext rfl (angle_eq t), ?_⟩
    have a : ContDiffAt ℝ 2 (fun s => angle (e s t).1) 0 :=
      (contDiffAt_angle (fits t).off).comp (f := fun s => (e s t).1) 0 (cs t).fst
    filter_upwards [at_t t, a.eventually (by decide)] with s h d
    refine ⟨(differentiableAt_const t).prodMk (d.differentiableAt (by decide)), ?_⟩
    have z := h.jet_angle_zero
    rw [loc, RadGraph.base, tx_zero, sp_tx] at z
    exact z
  · intro t
    rw [← angle_eq t]
    refine transverse (i := fun s => e s t) (G := G)
      (fits t).off (fits t).pos base (fits t).spatial
      ((at_t t).mono fun _ h => h.at_time.zero) ?_ (((cd _).of_le two).differentiableAt
        (by decide)) ((cs t).differentiableAt (by decide)) (neg t)
    exact cd_gap (by rw [sp_tx]; exact (fits t).off) (cg₃.of_le (by decide)).contDiffAt

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Bridge
