module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.ExpansionAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Pin return germs

Locality and contact identities for the two-jet calculation at the
moving pin (Ao1). The pin here is the shot center, not necessarily a
fixed point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

/-! ### Shorthand for combining bounds -/

section
namespace Ultra.Bound
open Ultra
open scoped FastInstances FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {p r s : Hy ℝ}

public lemma vn_in (h : p ≲ r) : ‖p‖ ≲ r := by vgrow [h]

public lemma vn_out (h : ‖p‖ ≲ r) : p ≲ r := by vgrow [h]

lemma vchange (h : ‖x‖ ≲ r) (e : Ev (y = x)) : ‖y‖ ≲ r :=
  (.of_ev_eq (e.mono (congrArg norm)) : ‖y‖ ≲ ‖x‖).trans h

public lemma pinChange (h : p ≲ r) (e : Ev (s = p)) : s ≲ r :=
  (.of_ev_eq e : s ≲ p).trans h

lemma vadd (h : ‖x‖ ≲ r) (g : ‖y‖ ≲ r) : ‖x + y‖ ≲ r :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _))) (h.add g)

lemma vsub (h : ‖x‖ ≲ r) (g : ‖y‖ ≲ r) : ‖x - y‖ ≲ r :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le _ _))) (h.add g)

lemma vchain (h : ‖x - y‖ ≲ r) (g : ‖y - z‖ ≲ r) : ‖x - z‖ ≲ r :=
  (h.vadd g).vchange (.of_forall (sub_add_sub_cancel _ _ _).symm)

lemma vcost (h : ‖x - y‖ ≲ r) (g : ‖y‖ ≲ r) : ‖x‖ ≲ r :=
  (h.vadd g).vchange (.of_forall (sub_add_cancel _ _).symm)

lemma vpair {u : Hy F} (h : ‖x‖ ≲ r) (g : ‖u‖ ≲ r) :
    ‖(x, u)‖ ≲ r := by vgrow [h, g]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}

lemma vsmul (h : p ≲ r) (g : ‖x‖ ≲ s) : ‖p • x‖ ≲ r * s :=
  (h.vn_in.mul g).pinChange (.of_forall (norm_smul _ _))

lemma vscale (h : p ≲ r) (g : ‖x‖ ≲ 1) : ‖p • x‖ ≲ r := by
  simpa only [mul_one] using h.vsmul g

lemma vclm (h : ‖L‖ ≲ r) (g : ‖x‖ ≲ s) : ‖L x‖ ≲ r * s :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))) (h.mul g)

lemma vmap (h : ‖L‖ ≲ 1) (g : ‖x‖ ≲ s) : ‖L x‖ ≲ s := by
  simpa only [one_mul] using h.vclm g

lemma vpush (h : ‖L‖ ≲ 1) (g : ‖x - y‖ ≲ s) : ‖L x - L y‖ ≲ s :=
  (h.vmap g).vchange (.of_forall (map_sub _ _ _).symm)

end Ultra.Bound
end

section
namespace Pin

open _root_.Set _root_.Filter Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Locality API -/

namespace Locality

variable {g g' : Met} {K : Set (V 3)} {e : Phase} {P : ℝ}

lemma trapped (ht : Trapped g K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    Trapped g' K e :=
  ⟨ht.unit, fun t => ((ht.stays t).congr fun z hz => (h z hz).symm).1⟩

lemma rayEq (ht : Trapped g K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    ray g 0 e = ray g' 0 e :=
  funext fun t => ((ht.stays t).congr fun z hz => (h z hz).symm).2.symm

lemma tangent (ht : Tangency g P K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    Tangency g' P K e := by
  have h₁ : ∀ x ∈ cage (interior K), g =ᶠ[𝓝 x] g' :=
    fun x hx => h x (show sp x ∈ K from interior_subset hx)
  have inK : IsOpen (cage (interior K)) := isOpen_interior.preimage continuous_sp
  have he : ∀ᶠ y in 𝓝 e, ray g' 0 y P = ray g 0 y P := by
    have lim : Tendsto (fun y => (0, y, P)) (𝓝 e) (𝓝 ((0 : ℝ), e, P)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [lim.eventually ((ht.enclosed.stays P).eventually inK)] with y hy
      using (hy.congr fun x hx => (h₁ x hx).symm).2
  have pe : (fun y => pRay g' 0 y P) =ᶠ[𝓝 e] (fun y => pRay g 0 y P) :=
    he.mono fun _ h => congrArg normed h
  have me : (fun y => mult g' 0 y P) =ᶠ[𝓝 e] (fun y => mult g 0 y P) := by
    filter_upwards [he] with _ h
    unfold mult; rw [h]
  have de : phaseD (pRay g') 0 e P = phaseD (pRay g) 0 e P := pe.fderiv_eq
  refine {
    toTrapped := trapped ht.toTrapped h
    fixed := pe.eq_of_nhds.trans ht.fixed
    le := me.eq_of_nhds.trans_le ht.le
    enclosed := trapped ht.enclosed h₁
    neutral := me.eq_of_nhds.trans ht.neutral
    uniq := fun _ he => ht.uniq _ (trapped he (fun x hx => (h x hx).symm))
    side := ?_, center := ?_ }
  · rw [HyperSide, de]
    exact ht.side
  · obtain ⟨v, hv⟩ := ht.center
    exact ⟨v, hv.pair, by rw [de]; exact hv.fixed,
      by rw [me.fderiv_eq]; exact hv.sign⟩

lemma machine {D : Device} {U : Set (V 4)} {k : ℝ} (ha : D.Armed g P k U)
    (h : EqOn g g' (interior U)) :
    D.Armed g' P k U ∧ D.shot g P = D.shot g' P := by
  have h₁ : ∀ x ∈ interior U, g' =ᶠ[𝓝 x] g :=
    fun x hx => (isOpen_interior.eventually_mem hx).mono fun _ hy => (h hy).symm
  have he (l) : EqOn (D.residual g' P l) (D.residual g P l) D.ball := by
    intro w hw
    rw [Device.residual, Device.residual, ((ha.through w hw).congr h₁).2]
  have hs : D.shot g' P = D.shot g P := by
    funext l
    apply congrArg (Classical.epsilon (α := Phase × ℝ))
    funext w
    exact propext (and_congr_right fun hw => by rw [he l hw])
  refine ⟨{
    through := fun w hw => ((ha.through w hw).congr h₁).1
    inside := by rw [hs]; exact ha.inside
    solves := by rw [hs, he k (interior_subset ha.inside), ha.solves]
    unique := fun w hw => by rw [hs, he k hw]; exact ha.unique w hw
    sign := by rw [hs]; exact ha.sign
    invertible := ?_
  }, hs.symm⟩
  have hgerm : D.residual g' P k =ᶠ[𝓝 (D.shot g P k)] D.residual g P k :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp ha.inside) fun _ hw => he k hw
  rw [hs, hgerm.fderiv_eq]
  exact ha.invertible

public theorem provider : CongrAPI where
  trapped := trapped
  ray_eq := rayEq
  tangent := tangent
  armed ha h := (machine ha h).1
  shots ha h := (machine ha h).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.Locality.provider

end Locality

/-! ## A mode coordinate

The projective return has an axial eigenvector with eigenvalue 1 even
if the center is *not* fixed. We use a linear coordinate on differences;
calibration to second order is then especially simple.
-/

@[expose] public section

open Estimate
open ContinuousLinearMap

structure Bell where
  center : Phase
  axis : Phase
  hop : Phase → Phase
  cost : Phase → ℝ

def bell (D : Device) (g : Met) (P : ℝ) : Bell where
  center := D.state g P
  axis := D.axis g P
  hop z := pRay g 0 z P
  cost z := -Real.log (mult g 0 z P)

namespace Bell

variable (B : Bell)

def sheet (p : V 3) : Phase →L[ℝ] ℝ := (dotProductB p).comp (fst ℝ _ _)

def projection (z v : Phase) : Phase →L[ℝ] ℝ := (taut z v)⁻¹ • sheet z.2

def height : Phase →L[ℝ] ℝ := projection B.center B.axis

lemma height_apply (x : Phase) :
    B.height x = (taut B.center B.axis)⁻¹ * taut B.center x := rfl

def flat : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.id ℝ Phase - B.height.smulRight B.axis

lemma flat_apply (x : Phase) :
    B.flat x = x - B.height x • B.axis := rfl

lemma split (x : Phase) : B.flat x + B.height x • B.axis = x :=
  sub_add_cancel x _

def D := fderiv ℝ B.hop B.center

def D2 := fderiv ℝ (fderiv ℝ B.hop) B.center

def transverse := B.flat.comp B.D

/-- Identities from the contact calculation. -/
structure Tune : Prop where
  neg : taut B.center B.axis < 0
  noCost : B.cost B.center = 0
  delay : fderiv ℝ B.cost B.center B.axis = 1
  fixed : B.D B.axis = B.axis
  left (x : Phase) : B.height (B.D x) = B.height x
  curvature : B.height (B.D2 B.axis B.axis) = -1

namespace Tune

variable {B} (h : Tune B)
include h

lemma height_axis : B.height B.axis = 1 :=
  inv_mul_cancel₀ h.neg.ne

lemma height_flat (x : Phase) : B.height (B.flat x) = 0 := by
  rw [flat_apply, map_sub, map_smul, h.height_axis, smul_eq_mul, mul_one, sub_self]

lemma transverse_eq (x : Phase) : B.transverse x = B.D (B.flat x) := by
  change B.flat (B.D x) = _
  rw [flat_apply, h.left, flat_apply, map_sub, map_smul, h.fixed]

end Tune

lemma projection_cd {z v : Phase} (h : taut z v ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun x : Phase × Phase => projection x.1 x.2) (z, v) := by
  have u : ContDiffAt ℝ n (fun x : Phase × Phase => dotProductB x.1.2) (z, v) :=
    (dotProductB (n := Fin 3)).contDiff.contDiffAt.fun_comp _ contDiffAt_fst.snd
  exact ((u.clm_apply contDiffAt_snd.fst).inv h).smul (u.clm_comp contDiffAt_const)

end Bell

lemma bell_hyperbolic {D : Device} {g : Met} {P : ℝ}
    (ht : HyperSide g P (bell D g P).center)
    (h : (bell D g P).Tune) :
    Hyperbolic (bell D g P).transverse := by
  let B := bell D g P
  intro u hu hv
  have h0 (i) : B.height (u i) = 0 := by
    rw [← sub_add_cancel i 1, hu]
    exact h.height_flat _
  apply ht
  · intro i
    rw [hu, h.transverse_eq, Bell.flat_apply, h0, zero_smul, sub_zero]
    rfl
  · intro i
    exact (mul_eq_zero.mp (h0 i)).resolve_left (inv_ne_zero h.neg.ne)
  · exact ⟨_, hv⟩

section

variable {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)}
  (h : D.Armed g P 1 U)

include h

lemma bell_shift :
    let B := bell D g P
    B.hop B.center - B.center = D.read g P • ((D.dir, 0) : Phase) := by
  dsimp only [bell]
  rw [pRay, h.endpoint_state, normed, h.unit_state, inv_one]
  apply Prod.ext
  · exact add_sub_cancel_left _ _
  · simp [rescale]

lemma bell_height :
    let B := bell D g P
    B.height (B.hop B.center - B.center) = 2 * D.scale g P := by
  intro B
  rw [bell_shift h, map_smul, Bell.height_apply]
  change D.read g P *
    ((taut (D.state g P) (D.axis g P))⁻¹ * ((D.state g P).2 ⬝ᵥ D.dir)) = _
  simp only [Device.scale, Device.shape, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma bell_neg (hpos : 0 < D.shape g P) :
    taut (bell D g P).center (bell D g P).axis < 0 := by
  rw [Device.shape, lt_div_iff_of_neg h.sign_state, zero_mul] at hpos
  exact hpos

end
end

/-! ## Contact calculation -/

namespace Bell

lemma deriv_taut {t : ℝ} {x y : ℝ → Phase} {u v : Phase}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun r => taut (x r) (y r)) (taut (x t) v + taut u (y t)) t := by
  have hu : HasDerivAt (fun r => (x r).2) u.2 t := hx.snd
  have hv : HasDerivAt (fun r => (y r).1) v.1 t := hy.fst
  rw [add_comm]
  exact ((dotProductB (n := Fin 3)).hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

variable (B : Bell)

lemma curvature_lemma (m : Phase → ℝ)
    (hd : ContDiffAt ℝ 2 B.hop B.center) (hm : DifferentiableAt ℝ m B.center)
    (hn : ∀ᶠ z in 𝓝 B.center, rad (B.hop z).2 = 1)
    (hc : ∀ᶠ z in 𝓝 B.center,
      rad z.2 * taut (B.hop z) (fderiv ℝ B.hop z B.axis) =
        m z * taut z B.axis)
    (hv : (B.hop B.center).2 = B.center.2)
    (ha : B.D B.axis = B.axis)
    (h1 : m B.center = 1) (hm' : fderiv ℝ m B.center B.axis = -1) :
    taut B.center (B.D2 B.axis B.axis) = -taut B.center B.axis := by
  let y (r : ℝ) := B.center + r • B.axis
  have y0 : y 0 = B.center := by simp [y]
  have hy : HasDerivAt y B.axis 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const B.axis).const_add B.center)
  have yl : Tendsto y (𝓝 0) (𝓝 B.center) := y0 ▸ hy.continuousAt
  have d : HasFDerivAt B.hop B.D (y 0) := by
    rw [y0]; exact (hd.differentiableAt (by decide)).hasFDerivAt
  have dh : HasDerivAt (fun r => B.hop (y r)) B.axis 0 :=
    ha ▸ d.comp_hasDerivAt 0 hy

  have unit : rad (y 0).2 = 1 := by simpa [y0, hv] using hn.self_of_nhds
  have dr : HasDerivAt (fun r => rad (y r).2) 0 0 := by
    have f : HasFDerivAt rad (fderiv ℝ rad (y 0).2) (y 0).2 :=
      (differentiableAt_rad (rad_pos_iff.mp (by rw [unit]; exact zero_lt_one))).hasFDerivAt
    have g : HasDerivAt (fun r => rad (B.hop (y r)).2) 0 0 :=
      (hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq (yl.eventually hn)
    have f' : HasFDerivAt rad (fderiv ℝ rad (y 0).2) (B.hop (y 0)).2 := by
      simpa [y0, hv] using f
    have v : HasDerivAt (fun r => (B.hop (y r)).2) B.axis.2 0 := dh.snd
    have w : HasDerivAt (fun r => (y r).2) B.axis.2 0 := hy.snd
    have p := f'.comp_hasDerivAt 0 v
    have q := f.comp_hasDerivAt 0 w
    rw [← g.unique p] at q
    exact q
  have d2 : HasFDerivAt (fderiv ℝ B.hop) B.D2 (y 0) := by
    rw [y0]
    exact ((hd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have dg : HasDerivAt (fun r => fderiv ℝ B.hop (y r) B.axis) (B.D2 B.axis B.axis) 0 := by
    simpa using (d2.comp_hasDerivAt 0 hy).clm_apply (hasDerivAt_const _ B.axis)
  have df : HasFDerivAt m (fderiv ℝ m B.center) (y 0) := by rw [y0]; exact hm.hasFDerivAt

  have lhs := dr.mul (deriv_taut dh dg)
  have rhs := (df.comp_hasDerivAt 0 hy).mul (deriv_taut hy (hasDerivAt_const _ B.axis))
  have h := lhs.unique (rhs.congr_of_eventuallyEq (yl.eventually hc))
  have he : taut (B.hop B.center) = taut B.center := by funext; unfold taut; rw [hv]
  have hz : taut B.center 0 = 0 := dotProduct_zero _
  change fderiv ℝ B.hop B.center B.axis = _ at ha
  rw [y0] at unit
  simpa only [Function.comp_apply, y0, unit, he, ha, hz, h1, hm', zero_mul, neg_one_mul,
    one_mul, zero_add, add_left_inj] using h

end Bell

section Tune

open Bell

variable [DeviceAPI] {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)}

public lemma tune_of_contact (h : D.Armed g P 1 U) (hs : 0 < D.shape g P)
    (hd : ContDiffAt ℝ 2 (bell D g P).hop (D.state g P))
    (hm : DifferentiableAt ℝ (fun z => mult g 0 z P) (D.state g P))
    (hc : ∀ z : Phase, Lives g 0 z P → ∀ v : Phase,
      rad z.2 * taut (pRay g 0 z P) (phaseD (pRay g) 0 z P v) =
      mult g 0 z P * taut z v) :
    (bell D g P).Tune := by
  let B := bell D g P
  let m (z) := mult g 0 z P
  have hv : (B.hop B.center).2 = B.center.2 := by
    rw [sub_eq_iff_eq_add.mp (bell_shift h)]
    simp [B]
  have hunit : rad B.center.2 = 1 := h.unit_state
  have h1 : m B.center = 1 := by
    change mult _ _ (D.state g P) _ = _
    rw [mult, h.endpoint_state]
    exact div_self (by rw [h.unit_state]; exact one_ne_zero)
  have ha : B.D B.axis = B.axis := h.axis_fixed
  have hk : fderiv ℝ m B.center B.axis = -1 := h.axis_gain
  have hl : ∀ᶠ z in 𝓝 B.center, Lives g 0 z P :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      h.path_state.lives.eventually
  have hn := bell_neg h hs
  change B.Tune
  refine ⟨hn, ?_, ?_, ha, ?_, ?_⟩
  · change -Real.log (m B.center) = 0
    rw [h1, Real.log_one, neg_zero]
  · have em : DifferentiableAt ℝ m B.center := hm
    have he := (em.hasFDerivAt.log (by rw [h1]; exact one_ne_zero)).neg.fderiv
    change fderiv ℝ B.cost B.center = _ at he
    rw [he]
    simp [hk, h1]
  · intro x
    have ring : rad B.center.2 * taut (B.hop B.center) (B.D x) =
        m B.center * taut B.center x :=
      hc _ hl.self_of_nhds _
    have taut_eq : taut (B.hop B.center) = taut B.center := by funext; unfold taut; rw [hv]
    rw [hunit, taut_eq, h1, one_mul, one_mul] at ring
    rw [height_apply, height_apply, ring]
  · have curv := B.curvature_lemma m hd hm
        (hl.mono fun _ hz => hz.rad_pRay)
        (hl.mono fun z hz => hc z hz _)
        hv ha h1 hk
    rw [height_apply, curv, mul_neg, inv_mul_cancel₀ hn.ne]

end Tune

/-! ## Taylor estimates

Along a segment from x to y we can subtract the degree-2 part at
a third point z, retaining one whole factor of (y−x). This lets us
handle comparisons even at arbitrarily small separations.
-/

open Ultra

section
open Ultra.Extensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable {a : E} {x y z : Hy E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.tame (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, -, h⟩ := h.bounded
  vgrow [h]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.dust (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    ‖x - y‖ ≺ 1 := by
  have h : Near (𝓝 0) ‖x - y‖ := by simpa using (hx.sub hy).norm
  exact near_zero_iff.mp h

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.pinShift (hx : Near (𝓝 a) x) (hy : ‖y - x‖ ≺ 1) :
    Near (𝓝 a) y :=
  hx.trans_dist ((near_zero_iff.mpr hy).congr (Ev.of_forall fun [_] => by
    rw [dist_comm, dist_eq_norm]))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma line_half {f f' : ℝ → F} (h : ∀ t ∈ Icc 0 1, HasDerivAt f (f' t) t) :
    ∃ t ∈ Icc 0 1, ‖f 1 - f 0‖ ≤ 2 * ‖f' t‖ := by
  by_contra! hn
  have h1 := hn 0 (left_mem_Icc.mpr zero_le_one)
  have h2 : ‖f 1 - f 0‖ ≤ ‖f 1 - f 0‖ / 2 :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (h t ht).hasDerivWithinAt)
      fun t ht => by linarith [hn t ⟨ht.1,ht.2.le⟩]
  linarith [norm_nonneg (f' 0)]

lemma line_tilt (f : E → F) (x y : E) (p q : F)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x))) :
    ∃ t ∈ Icc (0:ℝ) 1, ‖f y - f x - p‖ ≤
      2 * ‖fderiv ℝ f (x + t • (y - x)) (y - x) - p - (t - 1/2) • q‖ := by
  have deriv (t : ℝ) : HasDerivAt (fun u => (u * u - u)/2) (t - 1/2) t := by
    have d := hasDerivAt_id' t
    convert! ((d.mul d).sub d).div_const 2 using 1
    ring
  have move (t : ℝ) : HasDerivAt (fun u : ℝ => x + u • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id' t).smul_const (y-x)).const_add x

  obtain ⟨t,ht,e⟩ := line_half fun t ht =>
    (((h t ht).hasFDerivAt.comp_hasDerivAt _ (move t)).sub
      ((hasDerivAt_id' t).smul_const p)).sub ((deriv t).smul_const q)
  rw [sub_right_comm _ (f x)]
  exact ⟨t,ht, by simpa using e⟩

variable {f : Hy (E → F)} {g : E → F}

lemma tilt (h : TendsCAt 1 uf @f g a) (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y)
    (p q : Hy F) :
    ∃ (t : Hy ℝ) (w : Hy E), t ≲ 1 ∧ Near (𝓝 a) w ∧ Ev (w = x + t • (y - x)) ∧
      ‖f y - f x - p‖ ≲ ‖fderiv ℝ f w (y - x) - p - (t - 1/2) • q‖ := by
  have near (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) : Near (𝓝 a) (x + t • (y - x)) := by
    obtain ⟨u,-,hu⟩ := isCompact_Icc.exists_near ht
    simpa using hx.add (hu.smul (hy.sub hx))
  have he : Ev (∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x))) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (h.ev_contDiffAt (near t ht) (by simp)).mono fun u => u.differentiableAt one_ne_zero

  obtain ⟨t,e⟩ := ev_exists.mp (he.mono fun u => line_tilt _ _ _ p q u)
  obtain ⟨ht,e⟩ := ev_and.mp e
  exact ⟨t, _, Bound.of_le (ht.mono And.left) (ht.mono And.right), near t ht,
    Ev.of_forall (fun [_] => rfl), by ugrow [e]⟩

lemma chord_est (h : TendsCAt 1 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (L : Hy (E →L[ℝ] F)) :
    ∃ (w : Hy E), Near (𝓝 a) w ∧ ‖w - x‖ ≲ ‖y - x‖ ∧
      ‖f y - f x - L (y - x)‖ ≲ ‖fderiv ℝ f w - L‖ * ‖y - x‖ := by
  obtain ⟨t,w,ht,hw,e,r⟩ := tilt h hx hy (L (y - x)) 0
  refine ⟨w,hw,?_,r.trans ?_⟩
  · have : Ev (w - x = t • (y - x)) := e.mono fun he => by rw [he, add_sub_cancel_left]
    vgrow [this, ht]
  simp only [smul_zero, sub_zero, ← sub_apply]
  exact Bound.vclm .rfl .rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.tilt (h : TendsCAt 1 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y)
    {L : Hy (E →L[ℝ] F)} (hl : Near (𝓝 (fderiv ℝ g a)) L) :
    ‖f y - f x - L (y - x)‖ ≺₀ ‖y - x‖ := by
  obtain ⟨w,hw,-,r⟩ := chord_est h hx hy L
  have d := h.fderiv_right (m := 0) (by simp)
  ugrow [r, (d.near hw).dust hl]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.slide (h : TendsCAt 1 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    ‖f y - f x‖ ≲ ‖y - x‖ := by
  obtain ⟨w,hw,-,r⟩ := chord_est h hx hy 0
  simp only [zero_apply, sub_zero] at r
  ugrow [r, ((h.fderiv_right (m := 0) (by simp)).near hw).tame]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.tilt₂ (h : TendsCAt 2 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (hz : Near (𝓝 a) z) :
    ‖f y - f x - fderiv ℝ f z (y - x)‖ ≲ (‖x - z‖ + ‖y - x‖) * ‖y - x‖ := by
  obtain ⟨w,hw,we,r⟩ := chord_est (h.of_le (by decide)) hx hy (fderiv ℝ f z)
  have e : Ev (w - z = (x - z) + (w - x)) := Ev.of_forall (by intro; abel)
  have b : ‖w - z‖ ≲ ‖x - z‖ + ‖y - x‖ := by vgrow [we, e]
  exact r.trans (((h.fderiv_right (m := 1) le_rfl).slide hz hw).trans b |>.mul .rfl)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.tilt₃ (h : TendsCAt 3 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (hz : Near (𝓝 a) z) :
    let Y : Hy E := (x - z) + (1/2:ℝ) • (y - x)
    let L : Hy (E →L[ℝ] F) := fderiv ℝ f z
    let M : Hy (E →L[ℝ] E →L[ℝ] F) := fderiv ℝ (fderiv ℝ f) z
    ‖f y - f x - (L (y - x) + M Y (y - x))‖ ≲
      (‖x - z‖ + ‖y - x‖)^2 * ‖y - x‖ := by
  intro Y L M
  let v : Hy E := y - x
  let p : Hy F := L v + M Y v
  obtain ⟨t,w,ht,hw,we,r⟩ := tilt (h.of_le (by decide)) hx hy p (M v v)
  have d := (h.fderiv_right (m := 2) le_rfl).tilt₂ hz hw hz
  simp only [sub_self, norm_zero, zero_add] at d
  have e : Ev (w - z = (x - z) + t • (y - x)) :=
    we.mono fun he => by rw [he]; abel
  have b : ‖w - z‖ ≲ ‖x - z‖ + ‖y - x‖ := by vgrow [ht, e]
  let R : Hy (E →L[ℝ] F) := fderiv ℝ f w - L - M (w - z)
  have db : ‖R‖ ≲ (‖x - z‖ + ‖y - x‖)^2 := by
    simpa only [pow_two] using d.trans (b.mul b)
  have e' : Ev (fderiv ℝ f w v - p - (t - 1/2) • M v v = R v) := by
    filter_upwards [e] with i he
    have hv : w - z = Y + (t - 1/2) • v := by
      rw [he]; dsimp only [Y, v]; rw [sub_smul]; abel
    simp only [R, p, hv, map_add, map_smul, add_apply, sub_apply, smul_apply]
    abel
  exact r.trans ((db.vclm .rfl).vchange e')

end

end Pin
end

/-!
# Upper-state resonance and passage charges

The return estimate of Ao1 at the exterior pin. We compute directly
in an affine coordinate; no invariant slow manifold is required.
The limiting return has one neutral direction; centered at each
step's shot, the axial displacement transforms quadratically as
x ↦ x + t²/2 − x²/2
up to controlled errors (t > 0 set by the detuning; the parameter
'd' of `Maximum` is used here for an **error scale**, not the detuning).
We select the attracting upper state +t using a supporting inequality,
rather than needing a basin argument in a slow manifold.

We state two estimates for clocks going down to zero, for a sequence of
steps indexed into the past. `Upper` treats an infinite orbit and
`Upper.sum` also finite passages.

-/

section
namespace Pin

open _root_.Filter _root_.Set Bichar Estimate Ultra
open Bell
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

@[expose] public section

structure Tone extends Bell where
  t : ℝ

namespace Tone

/-- Explicit upper-state approximation. -/
def high (B : Tone) : Phase := B.center + B.t • B.axis

lemma high_sub (B : Tone) : B.high - B.center = B.t • B.axis :=
  add_sub_cancel_left _ _

structure Resonant (a : Bell) (B : Hy Tone) : Prop where
  tune₀ : a.Tune
  tune : Ev (B.Tune)
  center : Near (𝓝 a.center) B.center
  axis : Near (𝓝 a.axis) B.axis
  hop : TendsCAt 3 uf (fun _ => B.hop) a.hop a.center
  cost : TendsCAt 2 uf (fun _ => B.cost) a.cost a.center
  pos : Ev (0 < B.t)
  t : B.t ≺ 1
  slide : ‖B.hop B.center - B.center‖ ≲ B.t^2
  strike : B.height (B.hop B.center - B.center) - B.t^2/2 ≲ B.t^3

structure Adjacent (B B' : Hy Tone) : Prop where
  center : ‖B'.center - B.center‖ ≲ B.t^3
  axis : ‖B'.axis - B.axis‖ ≲ B.t^3
  t : B'.t - B.t ≲ B.t^3

/-- The one-sided condition selecting the upper state. It will
come from a gap inequality; in a finite passage it will be used
between the two compared orbits themselves. -/
def Support (B : Hy Tone) (y u : Hy Phase) : Prop :=
  ∃ e : Hy ℝ, e ≺₀ ‖y - u‖ ∧ Ev (e ≤ B.height (y - u))

structure Clock (a : Bell) (B : ℕ → Tone) : Prop where
  hyper : Hyperbolic a.transverse
  resonant (i : Hy ℕ) (hi : Near atTop i) : Resonant a (B i)
  adj (i : Hy ℕ) (hi : Near atTop i) : Adjacent (B (i+1)) (B i)

/-- Orbit on the upper branch. -/
structure Upper (a : Bell) (B : ℕ → Tone) (x : ℕ → Phase) : Prop where
  clock : Clock a B
  close (i : Hy ℕ) (hi : Near atTop i) : Near (𝓝 a.center) (x i)
  step (i : Hy ℕ) (hi : Near atTop i) : Ev (x i = (B (i+1)).hop (x (i+1)))
  sign (i : Hy ℕ) (hi : Near atTop i) :
    ∃ u : Hy Phase, ‖u - (B i).center‖ ≲ (B i).t^2 ∧ Support (B i) (x i) u

end Tone

end

namespace Tone

namespace Resonant

variable {a : Bell} {B B' : Hy Tone} (h : Resonant a B)
include h

public lemma height : Near (𝓝 a.height) B.height :=
  (h.center.prodMk h.axis).map_nhds
    (Bell.projection_cd (n := 1) h.tune₀.neg.ne).continuousAt

lemma height_sub (h' : Resonant a B') (i : Adjacent B B') :
    ‖B'.height - B.height‖ ≲ B.t^3 :=
  ((Bell.projection_cd (n := 1) h.tune₀.neg.ne).tendsCAt.slide
    (h.center.prodMk h.axis) (h'.center.prodMk h'.axis)).trans
    (i.center.vpair i.axis)

lemma near_D : Near (𝓝 a.D) B.D :=
  (h.hop.fderiv_right (m := 2) le_rfl).near h.center

lemma D2 : ‖B.D2‖ ≲ 1 :=
  (((h.hop.fderiv_right (m := 2) le_rfl).fderiv_right
    (m := 1) le_rfl).near h.center).tame

lemma high_cost : ‖B.high - B.center‖ ≲ B.t :=
  (Bound.vscale .rfl h.axis.tame).vchange (.of_forall B.high_sub)

lemma high : Near (𝓝 a.center) B.high :=
  h.center.pinShift (h.high_cost.trans_strict h.t)

lemma high_sub' (h' : Resonant a B') (i : Adjacent B B') :
    ‖B'.high - B.high‖ ≲ B.t^3 := by
  have f : ‖B.t • (B'.axis - B.axis)‖ ≲ B.t^3 := by
    simpa only [one_mul] using h.t.bound.vsmul i.axis
  apply ((i.center.vadd (i.t.vscale h'.axis.tame)).vadd f).vchange
  apply Ev.of_forall
  intro
  rw [Tone.high, Tone.high, smul_sub, sub_smul]
  abel

public lemma audible {y u : Hy Phase} (hy : Near (𝓝 a.center) y)
    (hu : Near (𝓝 a.center) u)
    {f : Hy (Phase → ℝ)} {g : Phase → ℝ}
    (hf : TendsCAt 1 uf @f g a.center)
    (hg : fderiv ℝ g a.center = a.height)
    (he : Ev (f u ≤ f y)) : Support B y u := by
  have l := hf.tilt hu hy (hg.symm ▸ h.height :
    Near (𝓝 (fderiv ℝ g a.center)) B.height)
  refine ⟨-(f y - f u - B.height (y-u)), ?_, he.mono fun e => ?_⟩
  · simp only [Real.norm_eq_abs] at l
    ugrow [l]
  · dsimp only; rw [neg_sub]
    exact sub_le_self _ (sub_nonneg.mpr e)

/-- Scalar quadratic normal form, on approximately axial increments.
We use `q` for the error allowance on the increment y−x; this lets
the error below go all the way to zero as y approaches x. -/
lemma bend {x y : Hy Phase} (hx : Near (𝓝 a.center) x) (hy : Near (𝓝 a.center) y)
    {r q u s : Hy ℝ}
    (hr : r ≲ 1) (hq : q ≲ r^2) (hu : u ≲ r) (hs : s ≲ r) (hqs : r*s ≲ q)
    (base : ‖x - B.center - u • B.axis‖ ≲ r^2)
    (diff : ‖y - x - s • B.axis‖ ≲ q) :
    B.height (B.hop y - B.hop x) - (B.height (y - x) - (u+s/2)*s) ≲ r*q := by
  let v : Hy Phase := y - x
  let w : Hy Phase := x - B.center + (1/2:ℝ) • v
  let m : Hy ℝ := u + s/2
  let X : Hy Phase := s • B.axis
  let Y : Hy Phase := m • B.axis
  have r₂ : r^2 ≲ r := by ugrow [hr]
  have vm : ‖v‖ ≲ r :=
    (diff.trans (hq.trans r₂)).vcost (hs.vscale h.axis.tame)
  have vpay : r * ‖v‖ ≲ q := by
    have C : ‖v‖ ≲ |s| + |q| :=
      (diff.trans (by ugrow [])).vcost ((show s ≲ |s| + |q| from by ugrow []).vscale h.axis.tame)
    ugrow [C, hqs, hr]
  have xm := (base.trans r₂).vcost (hu.vscale h.axis.tame)

  let L : Hy (Phase →L[ℝ] Phase →L[ℝ] Phase) := B.D2
  have mixed : ‖B.hop y - B.hop x - (B.D v + L w v)‖ ≲ r*q := by
    refine (h.hop.tilt₃ hx hy h.center).trans ?_
    have mm := xm.add vm
    change (_ + ‖v‖)^2 * ‖v‖ ≲ _
    ugrow [mm, vpay]

  have approx : ‖w - Y‖ ≲ r^2 := by
    have c : (1:ℝ)/2 ≲ 1 := by ugrow []
    have e := c.vsmul (diff.trans hq)
    simp only [one_mul] at e
    apply (base.vadd e).vchange
    refine Ev.of_forall ?_
    intro; change _ + _ - (u+s/2) • B.axis = _
    rw [add_smul, smul_sub (1/2:ℝ) (y-x)]
    have eq : (s/2) • B.axis = (1/2:ℝ) • s • B.axis := by
      rw [← mul_smul, div_mul_eq_mul_div, one_mul]
    rw [eq]
    abel

  have curve : ‖L w v - L Y X‖ ≲ r*q := by
    have c : ‖(L (w - Y)) v‖ ≲ r*q :=
      ((h.D2.vmap approx).vclm .rfl).trans (by ugrow [vpay])
    have ym : ‖Y‖ ≲ r :=
      (show u + s/2 ≲ r from by ugrow [hu,hs]).vscale h.axis.tame
    apply (c.vadd ((h.D2.vmap ym).vclm diff)).vchange
    refine Ev.of_forall ?_
    intro; change _ = _ + L Y (v - X)
    rw [map_sub _ v X, map_sub L w Y, sub_apply, sub_add_sub_cancel]

  have bend : ‖B.hop y - B.hop x - (B.D v + L Y X)‖ ≲ r*q := by
    apply (mixed.vadd curve).vchange
    refine Ev.of_forall ?_
    intro; abel
  apply (h.height.tame.vpush bend).vn_out.pinChange
  filter_upwards [h.tune] with i hi
  have eq : B.height (L Y X) = -(m*s) := by
    dsimp only [L, Y, X]
    rw [map_smul B.D2, smul_apply, map_smul, map_smul, map_smul, hi.curvature,
      smul_eq_mul, smul_eq_mul, mul_neg_one, mul_neg]
  rw [map_add _ (B.D v), hi.left, eq]
  rfl

lemma upper_move (h' : Resonant a B') (i : Adjacent B B') :
    ‖B.hop B.high - B'.high‖ ≲ B.t^2 := by
  have qc : ‖B.hop B.high - B.hop B.center -
      B.D (B.high - B.center)‖ ≲ B.t^2 := by
    refine ((h.hop.of_le (by decide)).tilt₂ h.center h.high h.center).trans ?_
    simp only [sub_self, norm_zero, zero_add, pow_two]
    exact h.high_cost.mul h.high_cost
  apply ((qc.vadd h.slide).vsub ((h.high_sub' h' i).trans (by ugrow [h.t]))).vchange
  filter_upwards [h.tune] with j hj
  have he : B.D (B.high - B.center) = B.high - B.center := by
    rw [Tone.high_sub, map_smul, hj.fixed]
  rw [he]
  abel

lemma upper_strike (h' : Resonant a B') (i : Adjacent B B') :
    B.height (B.hop B.high - B'.high) ≲ B.t * B.t^2 := by
  have m := h.bend h.center h.high (u := 0) h.t.bound .rfl .zero .rfl
      (by ugrow [])
      (by simp only [sub_self, zero_smul, norm_zero]; exact .zero)
      (by simp only [Tone.high_sub, sub_self, norm_zero]; exact .zero)
  have c : B.t^3 ≲ B.t*B.t^2 := by ugrow []
  have n := (h.height.tame.vmap (h.high_sub' h' i)).vn_out
  apply ((m.add (h.strike.trans c)).sub (n.trans c)).pinChange
  apply Ev.of_forall
  intro
  have eq : (0 + B.t / 2)*B.t = B.t^2/2 := by ring
  rw [eq]
  simp only [map_sub]
  abel

lemma upper_cost : B.cost B.high - B.t ≲ B.t^2 := by
  have u := h.cost.tilt₂ h.center h.high h.center
  simp only [sub_self, norm_zero, zero_add] at u
  simp only [pow_two]
  have c := u.trans (h.high_cost.mul h.high_cost)
  apply c.vn_out.pinChange
  filter_upwards [h.tune] with i hi
  rw [hi.noCost, Tone.high_sub, map_smul, hi.delay, smul_eq_mul, mul_one, sub_zero]

end Resonant

/-! ## Local comparisons -/

/-- Comparison of `y` (an orbit) with `x` (an approximate orbit).
`d` gives the size of the defect in the orbit equation. -/
structure Test extends Tone where
  x : Phase
  y : Phase
  d : ℝ

namespace Test

variable (B : Test)

/-- Total displacement, axial displacement, hyperbolic displacement. -/
def v := B.y - B.x
def s := B.height B.v
def w := B.flat B.v
def pt : Point Phase := ⟨B.s, B.w, B.t, B.d⟩

/-- Price for quadratic terms. -/
def pay := B.d + (B.t + ‖B.v‖) * ‖B.v‖

def r := B.t + |B.s|
def q := B.d + B.r * |B.s| -- pt.Q

lemma split : B.w + B.s • B.axis = B.v := Bell.split _ _
lemma w_eq : B.w = B.v - B.s • B.axis := rfl

end Test

structure Ready (a : Bell) (B : Hy Test) : Prop where
  h : Resonant a B.toTone
  y : Near (𝓝 a.center) B.y
  base : ‖B.x - B.high‖ ≲ B.t^2
  d : B.d ≲ B.t^2
  dn : Ev (0 ≤ B.d)
  sign : Support B.toTone B.y B.x ∨
    ∃ u : Hy Phase, ‖u - B.center‖ ≲ B.t^2 ∧ Support B.toTone B.y u

structure Compare (a : Bell) (B B' : Hy Test) : Prop where
  left : Ready a B
  next : Resonant a B'.toTone
  adj : Adjacent B.toTone B'.toTone
  step : Ev (B'.y = B.hop B.y)
  defect : ‖B.hop B.x - B'.x‖ ≲ B.d
  axial : B.height (B.hop B.x - B'.x) ≲ B.t * B.d
  force : B'.d - B.d ≺₀ B.t * B.d

namespace Ready

variable {a : Bell} {B : Hy Test} (f : Ready a B)
include f

lemma sq : B.t^2 ≲ B.t := by ugrow [f.h.t]

lemma width : ‖B.x - B.center‖ ≲ B.t :=
  (f.base.trans f.sq).vchain f.h.high_cost

lemma x : Near (𝓝 a.center) B.x :=
  f.h.center.pinShift (f.width.trans_strict f.h.t)

lemma v : ‖B.v‖ ≺ 1 := f.y.dust f.x

lemma height : B.s ≲ ‖B.v‖ := (f.h.height.tame.vmap .rfl).vn_out

lemma w : ‖B.w‖ ≲ ‖B.v‖ :=
  Bound.vsub .rfl (f.height.vscale f.h.axis.tame)

lemma small : Small B.pt :=
  ⟨f.h.pos, f.dn, f.d, f.h.t, f.height.trans_strict f.v, f.w.trans_strict f.v⟩

lemma s : B.s ≺ 1 := f.small.s

lemma charge {p : Hy ℝ} (hs : B.s ≲ p) (hw : ‖B.w‖ ≲ p) :
    ‖B.v‖ ≲ p :=
  hw.vcost (hs.vscale f.h.axis.tame)

lemma bill : ‖B.v‖ ≲ |B.s| + ‖B.w‖ :=
  f.charge (by ugrow []) (by ugrow [])

lemma radius : B.t ≲ B.r ∧ B.s ≲ B.r ∧ B.r ≺ 1 ∧ Ev (0 < B.r) := by
  unfold Test.r
  ugrow [f.h.t, f.h.pos, f.s]

lemma purse : B.d ≲ B.q ∧ B.r*B.s ≲ B.q ∧ B.q ≲ B.r^2 := by
  unfold Test.q
  ugrow [f.radius, f.dn, f.d]

lemma cash : B.d ≲ B.pay ∧ (B.t + ‖B.v‖) * ‖B.v‖ ≲ B.pay ∧
    B.t * ‖B.v‖ ≲ B.pay := by
  unfold Test.pay
  ugrow [f.h.pos, f.dn]

lemma pay {m : Hy ℝ} (hq : B.q ≺ m) (hw : ‖B.w‖ ≲ m) :
    B.pay ≺ m := by
  have hs := f.purse.2.1
  have ts : B.t * B.s ≺ m := by ugrow [hq, f.radius.1, hs]
  have vs : ‖B.v‖ * B.s ≺ m := by
    ugrow [f.bill, f.s, hw, hs, f.radius.2.1, hq]
  unfold Test.pay
  ugrow [vs, ts, f.bill, f.h.t, f.v, hw, hq, f.purse.1]

lemma fine (hw : ‖B.w‖ ≲ B.q) : ‖B.v‖ ≲ B.r ∧ B.pay ≲ B.q := by
  have hv := f.charge f.radius.2.1 (hw.trans (by ugrow [f.purse.2.2, f.radius.2.2.1]))
  have vc : B.r * ‖B.v‖ ≲ B.q := by ugrow [f.bill, hw, f.purse.2.1, f.radius.2.2.1]
  unfold Test.pay
  ugrow [vc, hv, f.radius.1, f.purse.1]

lemma infer {p : Hy ℝ} (hp : p ≺ B.r) (hs : Ev (p ≤ B.s+B.t)) :
    Ev (-5/4*B.t ≤ B.s) := by
  filter_upwards [hp.lt_mul (show (0:ℝ) < 1/10 by norm_num), hs, f.h.pos] with i h z ht
  unfold Test.r at h
  rw [abs_of_pos (add_pos_of_pos_of_nonneg ht (abs_nonneg _))] at h
  by_cases hn : 0 ≤ B.s
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le) hn
  rw [abs_of_neg (not_le.mp hn)] at h
  linarith only [neg_le_abs p, ht, z, h]

lemma lower (hw : ‖B.w‖ ≲ B.q) : Ev (-5/4*B.t ≤ B.s) := by
  have vv := (f.fine hw).1
  have nr : Ev (B.r ≠ 0) := f.radius.2.2.2.mono ne_of_gt
  rcases f.sign with ⟨e,m,h⟩ | ⟨u,uc,e,m,h⟩
  · apply f.infer ((m.trans_bound vv).strict nr)
    exact (h.and f.h.pos).mono fun z => z.1.trans (le_add_of_nonneg_right z.2.le)
  have err : ‖(B.x-u) - B.t • B.axis‖ ≲ B.t^2 := by
    apply (f.base.vsub uc).vchange
    apply Ev.of_forall
    intro; rw [Tone.high]; abel
  have cost : ‖B.x-u‖ ≲ B.r :=
    ((err.trans f.sq).vcost (Bound.vscale .rfl f.h.axis.tame)).trans f.radius.1
  have tiny := (m.trans_bound (vv.vchain cost)).strict nr

  have sq : B.t^2 ≺ B.r := by ugrow [f.h.t, f.radius.1, nr]
  have fee := (f.h.height.tame.vmap err).vn_out.trans_strict sq
  apply f.infer (tiny.sub fee)
  filter_upwards [h, f.h.tune] with i hi t
  rw [map_sub, map_smul, t.height_axis, smul_eq_mul, mul_one,
    sub_le_iff_le_add, ← add_sub_assoc, add_right_comm B.s, add_sub_cancel_right]
  unfold Test.s Test.v
  rwa [← map_add, sub_add_sub_cancel]

end Ready

namespace Compare

variable {a : Bell} {B B' : Hy Test} (g : Compare a B B')
include g

lemma delta : Ev (B'.v = B.hop B.y - B.hop B.x + (B.hop B.x - B'.x)) :=
  g.step.mono fun h => by rw [Test.v, h, sub_add_sub_cancel]

lemma v : ‖B'.v - B.D B.v‖ ≲ B.pay := by
  have f := g.left
  have t := (f.h.hop.of_le (by decide)).tilt₂ f.x f.y f.h.center
  have wt : ‖B.x-B.center‖ + ‖B.v‖ ≲ B.t + ‖B.v‖ := by ugrow [f.width, f.h.pos]
  have e : ‖B.hop B.y - B.hop B.x - B.D B.v‖ ≲ B.pay :=
    (t.trans (wt.mul .rfl)).trans f.cash.2.1
  apply (e.vadd (g.defect.trans f.cash.1)).vchange
  exact g.delta.mono fun h => by rw [h]; abel

lemma drifts : B'.s - B.height B'.v ≲ B.t * B.pay := by
  have f := g.left
  have c : B.t * ‖B'.v‖ ≲ B.pay := by
    have r : ‖B.D B.v‖ ≲ ‖B.v‖ := f.h.near_D.tame.vmap .rfl
    have e : ‖B'.v‖ ≲ |B.pay| + ‖B.v‖ :=
      (g.v.trans (by ugrow [])).vcost (r.trans (by ugrow []))
    ugrow [e, f.cash.2.2, f.h.t]
  exact ((f.h.height_sub g.next g.adj).vclm .rfl).vn_out.trans (by ugrow [c, f.h.t])

lemma s : B'.s - B.s ≲ B.pay := by
  have f := g.left
  have d : B'.s - B.height B'.v ≲ B.pay :=
    g.drifts.trans (by ugrow [f.h.t])
  apply (d.add (f.h.height.tame.vpush g.v).vn_out).pinChange
  exact f.h.tune.mono fun h => by rw [h.left, sub_add_sub_cancel]; rfl

lemma w : ‖B'.w - B.D B.w‖ ≲ B.pay := by
  have f := g.left
  have e : ‖B.s • (B'.axis - B.axis)‖ ≲ B.pay :=
    (f.height.vsmul g.adj.axis).trans (by ugrow [f.cash.2.2, f.h.t])
  apply (g.v.vsub ((g.s.vscale g.next.axis.tame).vadd e)).vchange
  exact f.h.tune.mono fun h => by
    rw [Test.w_eq, Test.w_eq, map_sub, map_smul, h.fixed, smul_sub, sub_smul]
    abel

lemma scalar (hw : ‖B.w‖ ≲ B.q) :
    B'.s - (1-B.t-B.s/2)*B.s ≲ B.r * B.q := by
  have f := g.left
  obtain ⟨tr,sr,rs,-⟩ := f.radius
  obtain ⟨dq,qs,qr⟩ := f.purse
  have diff : ‖B.x - B.center - B.t • B.axis‖ ≲ B.r^2 := by
    apply (f.base.trans (show B.t^2 ≲ B.r^2 from by ugrow [tr])).vchange
    apply Ev.of_forall
    intro; rw [Tone.high, sub_add_eq_sub_sub]
  have d := f.h.bend f.x f.y rs.bound qr tr sr qs diff hw
  change B.height _ - (B.s - _) ≲ _ at d

  have c := g.drifts.trans (tr.mul (f.fine hw).2)
  apply (c.add (d.add (g.axial.trans (tr.mul dq)))).pinChange
  exact g.delta.mono fun h => by rw [h, map_add]; ring

omit g in
lemma third {x y z : Hy Phase} {p : Hy ℝ}
    (h : ‖x-y‖ ≺ p) (i : ‖y-z‖ ≺ p) : ‖x-z‖ ≺ p :=
  Bound.trans_strict
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub x y z)))
    (h.add i)

lemma refine_step : Step a.transverse B.pt B'.pt := by
  have f := g.left
  refine ⟨?_, g.force, ?_, g.scalar, f.lower⟩
  · change _ ≺ B.t
    exact g.adj.t.trans_strict (by ugrow [f.h.t, f.h.pos])
  intro m hm hw
  change ‖B.w‖ ≲ m at hw
  have pay := f.pay hm hw
  refine ⟨third (g.w.trans_strict pay) (third (y := a.D B.w) ?_ ?_), g.s.trans_strict pay⟩
  · exact (Bound.vclm (.refl ‖B.D-a.D‖) hw).trans_strict (by
      ugrow [f.h.near_D.dust (.const _), pay.nz])
  · have tiny := (Near.const _).dust f.h.height
    have c := (Bound.vclm (.refl ‖a.height-B.height‖) hw).vn_out
    have v : ‖a.axis‖ ≲ 1 := by ugrow []
    refine Bound.trans_strict ((c.vscale v).vchange ?_) (by ugrow [tiny, pay.nz])
    exact f.h.tune.mono fun h => by
      have e : B.height B.w = 0 := h.height_flat _
      change a.D B.w - a.flat (a.D B.w) = _
      rw [flat_apply, sub_apply, e, sub_zero, sub_sub_cancel, f.h.tune₀.left]

end Compare

/-! ## Half-line and finite passages -/

def reference (B : Tone) (x : Phase) : Test :=
  ⟨B, B.high, x, B.t^2⟩

def relative (B : Tone) (x y : Phase) : Test :=
  ⟨B, x, y, 0⟩

namespace Upper

lemma later {i j : Hy ℕ} (hi : Near atTop i) (he : Ev (i ≤ j)) : Near atTop j :=
  near_atTop.mpr fun n => ((near_atTop.mp hi n).and he).mono fun u => u.1.trans u.2

variable {a : Bell} {B : ℕ → Tone} {x : ℕ → Phase} (h : Upper a B x)
include h

lemma ready (i : Hy ℕ) (hi : Near atTop i) :
    Ready a ((B i).reference (x i)) := by
  refine ⟨h.clock.resonant i hi, h.close i hi, ?_, .rfl,
    .of_forall (sq_nonneg _), .inr (h.sign i hi)⟩
  simp only [reference, sub_self, norm_zero]
  exact .zero

lemma compare (i : Hy ℕ) (hi : Near atTop i) :
    Compare a ((B (i+1)).reference (x (i+1))) ((B i).reference (x i)) := by
  have k := h.ready (i+1) (later hi (.of_forall (Nat.le_succ i)))
  have f := h.clock.resonant (i+1) (later hi (.of_forall (Nat.le_succ i)))
  have f' := h.clock.resonant i hi
  have g := h.clock.adj i hi
  refine ⟨k, f', g, h.step i hi, f.upper_move f' g, f.upper_strike f' g, ?_⟩
  simp only [reference, sq_sub_sq]
  ugrow [f.t, f'.t, g.t]

lemma tail : Tail a.transverse (fun i => ((B i).reference (x i)).pt) where
  small i hi := (h.ready i hi).small
  step i hi := (h.compare i hi).refine_step
  pos := eventually_iff_near.mpr fun i hi =>
    (h.clock.resonant i hi).pos.mono fun u => pow_pos u _

/-- The selected orbit is within O(t²) of the explicit upper state. -/
public theorem bound (i : Hy ℕ) (hi : Near atTop i) :
    ‖x i - (B i).high‖ ≲ (B i).t^2 := by
  obtain ⟨s,w⟩ := h.tail.bound h.clock.hyper i hi
  exact (h.ready i hi).charge s w

/-- Per-step gain, with O(t²) error rather than just o(t). -/
public theorem cost (i : Hy ℕ) (hi : Near atTop i) :
    (B i).cost (x i) - (B i).t ≲ (B i).t^2 := by
  have f := h.clock.resonant i hi
  have c := (f.cost.of_le (by decide)).slide f.high (h.close i hi)
  exact ((c.trans (h.bound i hi)).vchain f.upper_cost.vn_in).vn_out

lemma ready_relative (i : Hy ℕ) (hi : Near atTop i)
    (y : Hy Phase) (hy : Near (𝓝 a.center) y)
    (hs : Support (B i) y (x i)) :
    Ready a ((B i).relative (x i) y) :=
  ⟨h.clock.resonant i hi, hy, h.bound i hi, .zero, .of_forall le_rfl, .inl hs⟩

lemma compare_relative (i : Hy ℕ) (hi : Near atTop i)
    (y y' : Hy Phase) (hf : Ready a ((B (i+1)).relative (x (i+1)) y))
    (step : Ev (y' = (B (i+1)).hop y)) :
    Compare a ((B (i+1)).relative (x (i+1)) y) ((B i).relative (x i) y') := by
  refine ⟨hf, h.clock.resonant i hi, h.clock.adj i hi, step, ?_, ?_, ?_⟩
  · exact bound_zero_iff.mpr ((h.step i hi).mono fun u => norm_eq_zero.mpr
      (sub_eq_zero.mpr u.symm))
  · simp only [relative, mul_zero, bound_zero_iff]
    exact (h.step i hi).mono fun u => by rw [u, sub_self, map_zero]
  · simp only [relative, sub_self]
    exact .zero

/-- Finite passage relative to the selected orbit. With a floor b
for t on the passage, the total absolute gain discrepancy is
O(log(1+1/b)), including both transient edges. -/
public theorem sum {p q : Hy ℕ} (hp : Near atTop p) (hpq : Ev (p ≤ q))
    {b : Hy ℝ} (hb : Ev (b ∈ Ioc 0 1))
    (lo : ∀ i : Hy ℕ, Ev (i ∈ Icc p q) → Ev (b ≤ (B i).t))
    (y : Hy (ℕ → Phase))
    (close : ∀ i : Hy ℕ, Ev (i ∈ Icc p q) → Near (𝓝 a.center) (y i))
    (sign : ∀ i : Hy ℕ, Ev (i ∈ Icc p q) → Support (B i) (y i) (x i))
    (step : ∀ i : Hy ℕ, Ev (i ∈ Ico p q) → Ev (y i = (B (i+1)).hop (y (i+1)))) :
    (∑ i ∈ Finset.Ico p q,
      |(B (i+1)).cost (y (i+1)) - (B (i+1)).cost (x (i+1))|) ≲ Real.log (1+b⁻¹) := by
  have right (i : Hy ℕ) (hi : Ev (i ∈ Ico p q)) : Ev (i+1 ∈ Icc p q) :=
    hi.mono fun u => ⟨u.1.trans (Nat.le_succ _), u.2⟩
  have casesAt (i : Hy ℕ) (hi : Ev (i ∈ Icc p q)) :=
    h.ready_relative i (later hp (hi.mono And.left)) (y i) (close i hi) (sign i hi)
  have seg : Segment a.transverse p q (fun i => ((B i).relative (x i) (y i)).pt) :=
    ⟨fun i hi => (casesAt i hi).small,
      fun i hi => (h.compare_relative i (later hp (hi.mono And.left)) _ _
        (casesAt _ (right i hi)) (step i hi)).refine_step⟩
  refine seg.sum h.clock.hyper hpq hb lo (fun _ _ => Ev.of_forall rfl)
    (fun i => (B (i+1)).cost (y (i+1)) - (B (i+1)).cost (x (i+1))) (fun i hi => ?_)
  have f := casesAt _ (right i hi)
  exact ((f.h.cost.of_le (by decide)).slide f.x f.y).vn_out.trans f.bill

end Upper
end Tone
end Pin
end

/-!
# Reading detuning on consecutive metrics

The stability input for Ao1.3–5 and for the anchor test. A device on
the limiting station determines the moving returning ray as well as
the scalar normalization in the log gain law. We'll operate this
device both on the normalized ticket metrics and on the actual
normalized metric (after shifting). To read the detuning to sufficient
accuracy, we thicken the step between metrics to a smooth family,
maintaining high regularity convergence even with the thickening
parameter. Family convergence of the shot then gives all the needed
rates. No periodicity is required of the sequence.
-/

@[expose] public section

namespace Pin

open _root_.Filter _root_.Set Bichar Estimate Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

structure Receiver where
  g : Met
  P : ℝ
  K : Set (V 3)
  D : Device

namespace Receiver

variable (c : Receiver)

def model := bell c.D c.g c.P

def tone (g : Met) (t : ℝ) : Tone :=
  ⟨bell c.D g c.P, t⟩

def state (g : Met) := c.D.state g c.P
def axis (g : Met) := c.D.axis g c.P
def read (g : Met) := c.D.read g c.P
def shape (g : Met) := c.D.shape g c.P

structure Calibrated : Prop where
  setup : Setup c.g c.P c.K
  centered : c.D.Centered c.g c.P (cage c.K) c.model.center
  tangent : Tangency c.g c.P c.K c.model.center

/-- Smooth convergence to the receiver station. -/
structure Approaches (g : Hy Met) : Prop extends Calibrated c where
  symm : Ev (∀ x, (g x).IsSymm)
  tends (x : V 4) : TendsCAt 4 uf @g c.g x

/-- Pair of metrics close, with precision `p`. -/
def Discount (p : Hy ℝ) (g g' : Hy Met) :=
  ∀ x : V 4, TendsCAt 3 uf (fun _ x => p⁻¹ • (g' x - g x)) (fun _ => 0) x

def scale (g : Met) := c.D.scale g c.P

/-- Accuracy of center, frame, detuning. -/
structure Quote (p : Hy ℝ) (g g' : Hy Met) : Prop where
  center : ‖c.state g' - c.state g‖ ≲ p
  axis : ‖c.axis g' - c.axis g‖ ≲ p
  scale : c.scale g' - c.scale g ≲ p

structure Beat (g : Hy Met) (t : Hy ℝ) : Prop extends Approaches c g where
  pos : Ev (0 < t)
  small : t ≺ 1
  price : c.scale g - t^2/4 ≲ t^3

variable {c} {p q t : Hy ℝ} {g g' g'' : Hy Met}

lemma Quote.trans (e : Quote c p g g') (f : Quote c p g' g'') : Quote c p g g'' :=
  ⟨f.center.vchain e.center, f.axis.vchain e.axis,
   (f.scale.vn_in.vchain e.scale.vn_in).vn_out⟩

lemma reverse {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (h : ‖x - y‖ ≲ p) : ‖y - x‖ ≲ p :=
  h.pinChange (.of_forall (norm_sub_rev _ _))

lemma Quote.symm (e : Quote c p g g') : Quote c p g' g :=
  ⟨reverse e.center, reverse e.axis, (reverse e.scale.vn_in).vn_out⟩

lemma Quote.raise (e : Quote c p g g') (h : p ≲ q) : Quote c q g g' :=
  ⟨e.center.trans h, e.axis.trans h, e.scale.trans h⟩

lemma Quote.adjacent (e : Quote c (t^3) g g') {t' : Hy ℝ}
    (ht : t' - t ≲ t^3) :
    Tone.Adjacent (c.tone g t) (c.tone g' t') :=
  ⟨e.center, e.axis, ht⟩

lemma Beat.forward (b : Beat c g t) (h : Approaches c g')
    (e : Quote c (t^3) g g') : Beat c g' t :=
  ⟨h, b.pos, b.small, (e.scale.vn_in.vchain b.price.vn_in).vn_out⟩

namespace Calibrated

variable (h : Calibrated c)
include h

lemma armed : c.D.Armed c.g c.P 1 (cage c.K) := h.centered.toArmed

lemma path : Through c.g (interior (cage c.K)) 0 c.model.center c.P :=
  h.armed.path_state

lemma shape_pos [DeviceAPI] : 0 < c.shape c.g := h.centered.shape_pos h.tangent

lemma sliced (x : V 4) (hx : x ∈ interior (cage c.K)) : Sliced (c.g x) :=
  (h.setup.regular x (interior_subset hx)).sliced

end Calibrated

namespace Approaches

variable (h : Approaches c g)
include h

lemma smooth : TendsCOn 2 uf @g c.g (interior (cage c.K)) :=
  fun x _ => (h.tends x).of_le (by decide)

lemma plus : Plus uf @g (fun _ => Corr.unit) c.g (interior (cage c.K)) :=
  plus_of_tends (baseLimit_of_symm isOpen_interior h.smooth h.toCalibrated.sliced
    (fun _ _ => (tendsto_fst.eventually h.symm).mono fun _ hi => hi _)) h.smooth

lemma flow {s t : ℝ} {z : Phase}
    (hz : Through c.g (interior (cage c.K)) s z t) :
    TendsCAt 3 uf (fun _ => inputs (ray g)) (inputs (ray c.g)) (s, z, t) :=
  (hz.lives.tends (by decide) (by simp) (fun _ _ => h.tends _)
    (fun _ hu => h.plus.eventually_regular _ (hz.mem _ hu))).1

lemma advance :
    TendsCAt 3 uf (fun _ z => ray g 0 z c.P) (fun z => ray c.g 0 z c.P) c.model.center :=
  (tendsCAt_fixed.prodMk (tendsCAt_id.prodMk tendsCAt_fixed)).andThen
    (h.flow h.toCalibrated.path)

lemma hop :
    TendsCAt 3 uf (fun _ => (bell c.D g c.P).hop) c.model.hop c.model.center :=
  h.advance.post (cd_normed h.toCalibrated.path.lives.finish.2)

lemma multiply :
    TendsCAt 3 uf (fun _ z => mult g 0 z c.P) (fun z => mult c.g 0 z c.P) c.model.center := by
  have e := h.toCalibrated.path.lives
  exact (tendsCAt_snd.post (contDiffAt_rad e.start.2)).div
    (h.advance.snd.post (contDiffAt_rad e.finish.2)) e.rad_pos.ne'

lemma cost :
    TendsCAt 3 uf (fun _ => (bell c.D g c.P).cost) c.model.cost c.model.center :=
  (h.multiply.post (Real.contDiffAt_log.mpr h.toCalibrated.path.lives.mult_pos.ne')).neg

variable [DeviceAPI]

lemma armed : Ev (c.D.Armed g c.P 1 (cage c.K)) :=
  (h.toCalibrated.armed.persists h.plus tendsto_const_nhds tendsto_const_nhds).1

lemma center : Near (𝓝 c.model.center) (c.state g) :=
  (h.toCalibrated.armed.persists h.plus tendsto_const_nhds tendsto_const_nhds).2.fst_nhds

lemma axis : Near (𝓝 c.model.axis) (c.axis g) :=
  (h.toCalibrated.armed.persists_shape h.plus tendsto_const_nhds).1

lemma shape : Near (𝓝 (c.shape c.g)) (c.shape g) :=
  (h.toCalibrated.armed.persists_shape h.plus tendsto_const_nhds).2

lemma positive_shape : Ev (0 < c.shape g) := h.shape.ev_pos h.toCalibrated.shape_pos

omit h [DeviceAPI] in
lemma equation {g : Met} {P : ℝ} (z : Phase) (hz : Lives g 0 z P) (v : Phase) :
    rad z.2 * taut (pRay g 0 z P) (phaseD (pRay g) 0 z P v) = mult g 0 z P * taut z v := by
  rw [hz.taut_pRay, ← mul_assoc, ← div_eq_mul_inv, mult]

lemma tune : Ev ((bell c.D g c.P).Tune) := by
  filter_upwards [h.armed, h.positive_shape, h.hop.ev_contDiffAt h.center (by decide),
      h.multiply.ev_contDiffAt h.center (by decide)] with _ ha hs hd hm
  exact tune_of_contact ha hs (hd.of_le (by decide)) (hm.differentiableAt (by decide)) equation

lemma model_tuned : c.model.Tune :=
  tune_of_contact h.toCalibrated.armed h.toCalibrated.shape_pos
    (h.hop.contDiffAt.of_le (by decide)) (h.multiply.contDiffAt.differentiableAt (by decide))
    equation

lemma hyper : Hyperbolic c.model.transverse :=
  bell_hyperbolic h.tangent.side h.model_tuned

lemma read_eq : Ev (c.read g = c.scale g * (2 * c.shape g)) :=
  h.positive_shape.mono fun e => Device.read_eq_scale_mul e.ne'

end Approaches

namespace Beat

variable (b : Beat c g t)
include b

lemma detune : c.scale g ≐ t^2 ∧ Ev (0 < c.scale g) := by
  ugrow [b.price, b.small, b.pos]

variable [DeviceAPI]

lemma gap : c.read g ≐ t^2 ∧ Ev (0 < c.read g) := by
  have h : c.shape g - c.shape c.g ≺ 1 :=
    near_zero_iff.mp (by simpa using b.toApproaches.shape.sub (.const (c.shape c.g)))
  ugrow [h, b.toCalibrated.shape_pos, b.detune, b.toApproaches.read_eq]

lemma resonant : Tone.Resonant c.model (c.tone g t) := by
  have h := b.toApproaches
  refine ⟨h.model_tuned, h.tune, h.center, h.axis, h.hop,
    h.cost.of_le (by decide), b.pos, b.small, ?_, ?_⟩
  · exact (b.gap.1.1.vscale (by ugrow [])).vchange
      (h.armed.mono fun i => bell_shift i)
  · have e : 2 * (c.scale g - t^2 / 4) ≲ t^3 := by ugrow [b.price]
    refine e.pinChange (h.armed.mono fun i => ?_)
    rw [mul_sub]
    dsimp only [tone]
    rw [bell_height i, scale]
    ring

end Beat

/-! ## Precision by interpolation -/

def line (p : ℝ) (g g' : Met) (r : ℝ) : Met :=
  fun x => g x + r • p⁻¹ • (g' x - g x)

lemma line_zero (p : ℝ) (g g' : Met) : line p g g' 0 = g := by
  funext x; simp [line]

lemma line_p {p : ℝ} (hp : p ≠ 0) (g g' : Met) : line p g g' p = g' := by
  funext x; rw [line, smul_inv_smul₀ hp, add_sub_cancel]

lemma line_slide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : p ≺ 1) (hn : Ev (p ≠ 0)) (f : Met → E) {a : E}
    (h : TendsCAt 1 uf (fun _ r => f (line p g g' r)) (fun _ => a) 0) :
    ‖f g' - f g‖ ≲ p := by
  have s := h.slide (.const _) (near_zero_iff.mpr hp)
  simp only [line_zero, sub_zero, Real.norm_eq_abs] at s
  apply (s.trans (show |p| ≲ p from by ugrow [])).vchange
  exact hn.mono fun i => by rw [line_p i]

def Strike (c : Receiver) (p : Hy ℝ) (g g' : Hy Met) :=
  TendsCAt 2 uf (fun _ (r : ℝ × ℝ) => c.D.shot (line p g g' r.1) c.P r.2)
    (fun r => c.D.shot c.g c.P r.2) (0, 1)

lemma Approaches.strike [DeviceAPI] (h : Approaches c g) (h' : Approaches c g')
    (he : Discount p g g') : Strike c p g g' := by
  let j : ℝ × ℝ := (0, 1)
  have flow (x : V 4) : TendsCAt 3 uf
      (fun _ y => line p g g' y.1.1 y.2) (fun y => c.g y.2) (j, x) := by
    simpa only [smul_zero, add_zero] using!
      ((h.tends x).of_le (m := 3) (by decide)).snd'.add
        (tendsCAt_fst.fst.smul ((he x).snd' (y := j)))
  refine h.toCalibrated.armed.tends_shot
    (g := fun _ => c.g) (x := j) (k := Prod.snd)
    (P := fun _ => c.P) (n := 2) (by decide)
    ?_ ?_ (fun x _ => flow x) tendsCAt_fixed tendsCAt_snd
  · intro x hx
    exact (continuous_snd.tendsto (j,x)).eventually ((isOpen_interior.eventually_mem hx).mono
      fun z hz => h.toCalibrated.sliced z hz)
  · intro x hx
    refine (flow x).tendsto.eventually_sliced (h.toCalibrated.sliced x hx) ?_
    filter_upwards [tendsto_fst.eventually h.symm, tendsto_fst.eventually h'.symm] with z i i'
    exact (i _).add ((((i' _).sub (i _)).smul _).smul _)

def Tracks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Receiver) (p : Hy ℝ) (g g' : Hy Met) (f : Met → E) :=
  TendsCAt 1 uf (fun _ r => f (line p g g' r)) (fun _ => f c.g) 0

lemma Strike.state_read (h : Strike c p g g') :
    c.Tracks p g g' c.state ∧ c.Tracks p g g' c.read := by
  unfold Strike at h
  have w := (tendsCAt_id.prodMk tendsCAt_fixed).andThen
    (h.of_le (m := 1) (by decide))
  exact ⟨w.fst, w.snd⟩

lemma Strike.axis (h : Strike c p g g') :
    c.Tracks p g g' c.axis := by
  unfold Strike at h
  have w := (tendsCAt_id.prodMk tendsCAt_fixed).andThen
    (h.fderiv2 (m := 1) le_rfl)
  exact (w.clm_apply (tendsCAt_fixed (c := (1:ℝ)))).fst

lemma Strike.scale [DeviceAPI] (h : Strike c p g g') (hc : Calibrated c) :
    c.Tracks p g g' c.scale := by
  obtain ⟨x,r⟩ := h.state_read
  have y := h.axis
  unfold Tracks at x r y
  have e : c.Tracks p g g' c.shape := by
    have d := x.post tautB.contDiff.contDiffAt
    exact (d.clm_apply y).div
      (d.clm_apply (tendsCAt_fixed (c := (c.D.dir,0)))) hc.armed.sign_state.ne
  unfold Tracks at e
  exact r.div (tendsCAt_fixed.mul e) (mul_ne_zero two_ne_zero hc.shape_pos.ne')

theorem Approaches.quote [DeviceAPI] (h : Approaches c g) (h' : Approaches c g')
    (hp : p ≺ 1) (hn : Ev (p ≠ 0)) (e : Discount p g g') :
    Quote c p g g' := by
  have s := h.strike h' e
  exact ⟨line_slide hp hn _ s.state_read.1, line_slide hp hn _ s.axis,
    (line_slide hp hn _ (s.scale h.toCalibrated)).vn_out⟩

/-! ## Timelike pin test

Successive shots with positive detuning produce a longitudinal
gap of the good sign. This proves `Detunes` with the path of each
reading as approximate null path; see `Expansion.Anchor` and
manuscript Ai2.2. -/

open Expansion

def curve (c : Receiver) (g : Met) (t : ℝ) :=
  (ray g 0 (c.state g) t).1

def succ (i : ℕ × ℤ) : ℕ × ℤ := (i.1, i.2 + 1)

/-- Successive calibrated readings at standard time steps, with
an approximate metric allowed some extra error at the seams. -/
structure Sequence (c : Receiver) (g : ℕ × ℤ → Met) (t : ℕ × ℤ → ℝ)
    (proto : ℕ → Met) (δ : ℕ → ℝ → ℝ) : Prop where
  calibrated : Calibrated c
  beat (i : Hy (ℕ × ℤ)) (hi : Near deep i) :
    Beat c (g i) (t i)
  quote (i : Hy (ℕ × ℤ)) (hi : Near deep i) :
    c.Quote (t i ^ 3) (g i) (g (succ i))
  agrees (i : Hy (ℕ × ℤ)) (hi : Near deep i) (s : Hy ℝ)
      (hs : Ev (s ∈ Icc 0 c.P)) :
    (δ i.1 (i.2 * c.P + s) ≺ t i ^ 2) ∧
    ∀ (x : Hy (V 3)), (∃ a, Near (𝓝 a) x) →
      ‖proto i.1 (tx (i.2 * c.P + s) x) - g i (tx s x)‖ ≺ t i ^ 2

lemma curve_zero (c : Receiver) (g : Met) : c.curve g 0 = (c.state g).1 := by
  simp [curve]

lemma curve_vel {g : Met} {s : ℝ} (h : Lives g 0 (c.state g) s) :
    Anchor.vel (c.curve g) s =
      tang (g (tx s (c.curve g s))) (ray g 0 (c.state g) s).2 := by
  have e : HasDerivAt (c.curve g) (field g (s, ray g 0 (c.state g) s)).1 s := h.deriv.fst
  rw [Anchor.vel, e.deriv]; rfl

lemma curve_null {g : Met} {s : ℝ} (h : Lives g 0 (c.state g) s) :
    bil (g (tx s (c.curve g s))) (Anchor.vel (c.curve g) s) (Anchor.vel (c.curve g) s) = 0 := by
  rw [curve_vel h]
  exact tang_null h.finish.1.sliced h.finish.2

lemma curve_cd {g : Met} {s : ℝ} (h : Lives g 0 (c.state g) s) :
    ContDiffAt ℝ 1 (c.curve g) s :=
  (h.cd1.comp s (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).fst

namespace Calibrated
variable (h : Calibrated c)
include h

lemma lives (s : ℝ) : Lives c.g 0 (c.state c.g) s :=
  (h.tangent.enclosed.stays s).lives

lemma loc (s : ℝ) : c.curve c.g s ∈ interior c.K :=
  (h.tangent.enclosed.stays s).mem s right_mem_uIcc

lemma through (s : ℝ) : Through c.g (interior (cage c.K)) 0 (c.state c.g) s := by
  have op : IsOpen (cage (interior c.K)) := isOpen_interior.preimage continuous_sp
  exact ⟨h.lives s, fun t ht => op.subset_interior_iff.mpr (preimage_mono interior_subset)
    ((h.tangent.enclosed.stays s).mem t ht)⟩

lemma endpoint : ray c.g 0 (c.state c.g) c.P = c.state c.g := by
  simp [state, h.armed.endpoint_state, h.centered.read_zero]

lemma periodic : Function.Periodic (ray c.g 0 (c.state c.g)) c.P := by
  intro t
  have e := ray_shift c.P c.g 0 (c.state c.g) t
  rw [zero_add, h.setup.period] at e
  rw [← (h.lives c.P).comp (h.lives _), h.endpoint, ← e]

lemma gain : bil (c.g (tx c.P (c.curve c.g c.P)))
    (Anchor.vel (c.curve c.g) c.P) (tx 0 (-c.D.dir)) < 0 := by
  have f := h.lives c.P
  have he := wav_dot f.finish.1.sliced f.finish.2 (tx 0 (-c.D.dir))
  rw [dot_tx_zero, sp_wav, dotProduct_neg] at he
  rw [curve_vel f]
  by_contra! hi
  have le := mul_nonpos_of_nonpos_of_nonneg (aff_neg f.finish.1.sliced f.finish.2).le hi
  have lt : (ray c.g 0 (c.state c.g) c.P).2 ⬝ᵥ c.D.dir < 0 := by
    rw [h.endpoint]; exact h.armed.sign_state
  exact (neg_pos.mpr lt).not_ge (he.trans_le le)

end Calibrated

lemma Approaches.curve [DeviceAPI] (h : Approaches c g) (s : ℝ) :
    TendsCAt 3 uf (fun _ => c.curve g) (c.curve c.g) s :=
  ((tendsCAt_fixed.prodMk ((tendsCAt_const h.center.tendsto).prodMk tendsCAt_id)).andThen
    (h.flow (h.toCalibrated.through s))).fst

lemma Approaches.lives [DeviceAPI] (h : Approaches c g) {s : Hy ℝ}
    (hs : Ev (s ∈ Icc 0 c.P)) : Ev (Lives g 0 (c.state g) s) :=
  (h.armed.and hs).mono fun i => i.1.path_state.lives.sub (Icc_subset_uIcc i.2)

namespace Sequence

variable [DeviceAPI] {c : Receiver} {seq : ℕ × ℤ → Met} {α : ℕ × ℤ → ℝ}
    {proto : ℕ → Met} {δ : ℕ → ℝ → ℝ}
    (h : Sequence c seq α proto δ)
include h

lemma small (i : Hy (ℕ × ℤ)) (hi : Near deep i) :
    Near (𝓝[>] 0) (c.read (seq i)) := by
  have f := h.beat i hi
  have sq : α i ^ 2 ≺ 1 := by ugrow [f.small]
  exact (near_zero_iff.mpr (f.gap.1.1.trans_strict sq)).within f.gap.2

omit h [DeviceAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.discount_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Hy E} {p : Hy ℝ} (h : ‖v‖ ≺ p) : Near (𝓝 0) (p⁻¹ • v) := by
  apply near_nhds_iff.mpr
  simp only [dist_zero_right, norm_smul, Real.norm_eq_abs]
  ugrow [h]

lemma gap (i : Hy (ℕ × ℤ)) (hi : Near deep i) :
    Near (𝓝 (-c.D.dir)) ((c.read (seq i))⁻¹ •
      (c.curve (seq (succ i)) 0 - c.curve (seq i) c.P)) := by
  have f := h.beat i hi
  have e : α i ^ 3 ≺ c.read (seq i) := by
    ugrow [f.gap.1, f.pos, f.small]
  have w := (discount_zero ((h.quote i hi).center.trans_strict e)).fst
  apply (Near.const (-c.D.dir)).trans_dist
  have a := w.norm
  rw [Prod.fst_zero, norm_zero] at a
  apply a.congr
  filter_upwards [f.toApproaches.armed, f.gap.2] with _ ha hp
  rw [dist_comm, dist_eq_norm, curve_zero]
  have endp : c.curve (seq i) c.P =
      (c.state (seq i)).1 + c.read (seq i) • c.D.dir :=
    congrArg Prod.fst ha.endpoint_state
  rw [endp, sub_add_eq_sub_sub, smul_sub _ _ (c.read _ • c.D.dir),
     inv_smul_smul₀ hp.ne', sub_neg_eq_add, sub_add_cancel]
  rfl

variable {i : Hy (ℕ × ℤ)} (hi : Near deep i)
    {s : Hy ℝ} {u : ℝ} (hs : Near (𝓝[Icc 0 c.P] u) s)
include hi hs

lemma move : Near (𝓝 (c.curve c.g u, deriv (c.curve c.g) u))
    (c.curve (seq i) s, deriv (c.curve (seq i)) s) := by
  have h := (h.beat i hi).toApproaches.curve u
  exact (h.near hs.of_within).prodMk ((h.deriv_right (m := 2) le_rfl).near hs.of_within)

lemma slack : Near (𝓝 0) (δ i.1 (i.2*c.P+s) / c.read (seq i)) := by
  apply near_zero_iff.mpr
  ugrow [(h.agrees i hi s hs.mem_of_within).1, (h.beat i hi).gap.1]

lemma almost :
    let x : Hy (V 3) := c.curve (seq i) s
    let v : Hy (V 4) := Anchor.vel (c.curve (seq i)) s
    Near (𝓝 0) (bil (proto i.1 (tx (i.2*c.P+s) x)) v v / c.read (seq i)) := by
  intro x v
  have f := h.beat i hi
  have e := h.move hi hs
  have m := discount_zero (((h.agrees i hi s hs.mem_of_within).2 x ⟨_,e.fst⟩).trans_bound f.gap.1.2)
  have a : Near (𝓝 (Anchor.vel (c.curve c.g) u)) v :=
    ((Near.const _).prodMk e.snd).map_nhds (txCLE 3).continuous.continuousAt
  have b := m.tendsto.bil a.tendsto a.tendsto
  rw [zero_bil] at b
  refine Near.congr b ((f.toApproaches.lives hs.mem_of_within).mono fun k => ?_)
  rw [smul_bil, sub_bil, curve_null k, sub_zero, div_eq_inv_mul]

omit hi hs in
theorem pinGap : Anchor.PinGap c.P c.K c.g (c.curve c.g) proto δ
    (fun i => c.curve (seq i)) (fun i => c.read (seq i)) (-c.D.dir) := by
  have : deep.IsCountablyGenerated := by rw [deep_eq]; infer_instance
  have f := h.calibrated
  exact {
    pos := f.setup.pos
    cd_pin := contDiff_iff_contDiffAt.mpr fun t => curve_cd (f.lives t)
    periodic_pin := fun t => congrArg Prod.fst (f.periodic t)
    loc := fun t _ => f.loc t
    lorentz := fun t _ => (f.lives t).finish.1.sliced.toLorentz
    null := fun t _ => curve_null (f.lives t)
    small := tendsto_iff_near.mpr h.small
    cd := eventually_iff_near.mpr fun i hi =>
      ev_forall.mpr fun s => ev_imp.mpr fun hs =>
        ((h.beat i hi).toApproaches.lives hs).mono fun k => curve_cd k
    tends := fun _ _ => tendsto_iff_near.mpr fun _ hz =>
      h.move (hz.map tendsto_fst) (hz.map tendsto_snd)
    almost := fun _ _ => tendsto_iff_near.mpr fun _ hz =>
      h.almost (hz.map tendsto_fst) (hz.map tendsto_snd)
    slack := fun _ _ => tendsto_iff_near.mpr fun _ hz =>
      h.slack (hz.map tendsto_fst) (hz.map tendsto_snd)
    gap := tendsto_iff_near.mpr h.gap
    gain := f.gain }

end Sequence
end Receiver
end Pin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
