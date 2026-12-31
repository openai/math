module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry

/-!
# Placement and its derivatives

## Placement in the fold

The driven (posed) placement is a deck chart too. The wave preserves
volume there, and comes with jet control on the chart. For analytic tests
the spatial angle-symmetry itself may vary, so we have also to test the
pose at labels moving at full unit width.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix
open Metric

variable [Scale]

section Rotation

variable {k : 𝓡 → O2}

lemma wdisc_inv_turn (hk : TurnPlot k) (x : Lab) :
    WDisc (turn (k 0)⁻¹ x) 1 (fun z => turn (k z)⁻¹ x) := by
  obtain ⟨g, θ, d, h, rfl⟩ := hk
  simp only [mul_inv_rev, ← O2.proper_neg, turn_mul, turn_proper, turn_add]
  refine (.const_add (WDisc.map_unit ?_ _ (fun _ => (norm_turnL ..).le)) _)
  exact WDisc.of_bdisc ((d.neg.smul (.const (asymptoticUnitVec 1))).bdisc fun z hz => by
    rw [norm_smul, norm_neg, norm_asymptoticUnitVec, mul_one]; exact (h z hz).le) rfl

lemma disc_act (hk : TurnPlot k) {y : 𝓡 → AsymptoticVector3} (dy : Disc y) :
    Disc fun z => (k z).act (y z) := by
  obtain ⟨g, θ, d, h, rfl⟩ := hk
  simp only [O2.mul_act]
  exact Disc.rotate d (dy.map g.act) (fun _ hz => um_sub (h _ hz).le (h 0 (by simp)).le)

end Rotation

section
variable [Params] [Setup]

private def bare (s : Scene) := (play s.i).f s.t ∘ route.place s.i

section Pose
variable {s} (hs : Scene.Ready s)
include hs

lemma regular_drive : Regular ((play s.i).f s.t) :=
  hs.wave.joint.comp ((RegularOn.const s.t).prod RegularOn.id) (fun _ h => ⟨hs.time, h⟩)

lemma regular_bare : Regular (bare s) := (regular_drive hs).after hs.data.regular_place

lemma jet_bare (x) : JetBound {v | ‖v‖ ≤ 1} (bare s) x 1 :=
  (hs.wave.jet hs.time x).comp (f := fun y => (s.t, route.place s.i y))
    ((PositiveOrderJetBound.const s.t (mem_closedBall_self waveWidth_pos.le)).prod
      ((hs.data.jet_place x).map.mono (fun _ => mem_closedBall_zero_iff.mpr)))

lemma regular_pose : Regular s.place :=
  ((regular_bare hs).after (regular_turn s.g⁻¹)).clm s.g.act

lemma jet_pose (x) : JetBound {v | ‖v‖ ≤ 1} s.place x 1 :=
  CJet.act ((jet_bare hs _).comp (jet_turn s.g⁻¹ x)) s.g

private def placeRot (s : Scene) := s.g⁻¹.act ∘ route.place s.i

omit hs in
lemma pose_as :
    s.place = s.g.act ∘ ((play s.i).f s.t ∘ placeRot s) := by
  funext x
  rw [Scene.place, Route.turn_place]
  rfl

public lemma det_pose {x} (hx : 1 ≤ level s x) :
    (jacobianWithin univ s.place x).det = vol s := by
  have h₁ := (hs.data.regular_place.regAt (x := x) univ_mem).diff
  have h₂ : DifferentiableAt 𝓡 (placeRot s) x := s.g⁻¹.act.differentiableAt.comp x h₁
  have h₃ := ((regular_drive hs).regAt (x := placeRot s x) univ_mem).diff
  rw [pose_as, jacobianWithin_comp s.g.act.differentiableAt (h₃.comp x h₂), jacobianWithin_comp h₃ h₂,
    placeRot, jacobianWithin_comp s.g⁻¹.act.differentiableAt h₁]
  simp only [Matrix.det_mul, O2.jacobianWithin_act, O2.det_mat, O2.sign_inv, Function.comp_apply]
  rw [← Route.turn_place, hs.wave.det hs.time, hs.data.det_place hx, one_mul, ← mul_assoc]
  simp [vol]

public lemma base_pose : (pose s).Base where
  regular_level := hs.data.regular_level
  per_level := hs.data.per_level
  even_level := hs.data.even_level
  jet_level := hs.data.jet_level
  reg := regular_pose hs
  per := (hs.data.per_place.turn s.g⁻¹).map (s.g.act ∘ (play s.i).f s.t)
  even x := by
    change s.place _ = s.place _
    rw [Scene.place, turn_blink, hs.data.even_place]; rfl
  inj {x y} hx hy h := by
    change s.place _ = s.place _ at h
    rw [pose_as] at h
    exact hs.data.inj_place hx hy
      (s.g⁻¹.injective_act (hs.wave.inj hs.time (s.g.injective_act h)))
  jet := jet_pose hs
  jac {x} hx := by
    change ‖(jacobianWithin univ s.place x).det‖ = _
    rw [det_pose hs hx]
    exact routeGood.norm_volume hs.node

end Pose

section Plot
variable {s} (hs : Scene.Plot s)
include hs

lemma plot_bare (x) : Disc fun z => bare (s z) x := by
  let t := (s 0).t
  let i := (s 0).i
  let y := route.place i x
  have hw := (hs.ready (show ‖(0 : 𝓡)‖ < 1 by simp)).wave
  have hball : ball t waveWidth ⊆ times := by
    intro a ha
    have : ‖a - t‖ < 1 :=
      ((dist_eq_norm a t).symm.trans_lt ha).trans waveWidth_lt_one
    rw [← sub_add_cancel a t]
    exact um_add this.le (hs.ready (by simp)).time
  have hr : RegularOn (fun u => (play i).f u y) (ball t waveWidth) :=
    hw.joint.comp (RegularOn.id.prod (.const _)) (fun _ h => ⟨hball h, trivial⟩)
  refine (hs.time.of_cjet (A := 1) waveWidth_pos hr ?_).disc.congr ?_
  · intro u hu
    exact (hw.jet (hball hu) x).comp (f := fun u => (u, y))
      ((PositiveOrderJetBound.id (mem_closedBall_self waveWidth_pos.le) Subset.rfl).prod
        (.const _ (mem_closedBall_self zero_le_one)))
  · intro z hz
    rw [bare, Function.comp_apply, hs.step hz]

public lemma plot_pose (x) : Disc fun z => (s z).place x := by
  have ht := wdisc_inv_turn hs.rotation x
  exact disc_act hs.rotation
    (ht.disc.compose_cjet_param (f := fun z => bare (s z)) zero_lt_one (fun _ h => ht.width h)
      (fun _ hz => (regular_bare (hs.ready hz)).mono (subset_univ _))
      (fun y _ => plot_bare hs y) (fun _ hz => ⟨1, fun y _ => jet_bare (hs.ready hz) y⟩))

end Plot

section Family

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P} {s}
  (hs : Scene.Family s D)
include hs

public lemma ni_pose :
    NearlyInternalOn (fun p => (s p.1).place p.2) (D ×ˢ univ) := by
  have hf : NearlyInternalOn Prod.fst (D ×ˢ @univ Lab) := NearlyInternalOn.id.fst
  have hd : MapsTo Prod.fst (D ×ˢ @univ Lab) D := fun _ h => h.1
  have hg := hs.action.comp hf hd
  have hi := hs.step.comp hf hd
  have hr := routeGood.ni_place.comp
    (hi.prod (ni_turn (NearlyInternalOn.inv_o2 hg) NearlyInternalOn.id.snd))
    (fun _ h => ⟨(hs.ready h.1).node, trivial⟩)
  exact NearlyInternalOn.actO2 hg (Setup.drive.ni.comp (hi.prod ((hs.time.comp hf hd).prod hr))
    (fun _ h => ⟨(hs.ready h.1).step, (hs.ready h.1).time, trivial⟩))

public lemma ni_level :
    NearlyInternalOn (fun p => level (s p.1) p.2) (D ×ˢ univ) :=
  routeGood.ni_level.comp
    ((hs.step.comp NearlyInternalOn.id.fst (fun _ h => h.1)).prod NearlyInternalOn.id.snd)
    (fun _ h => ⟨(hs.ready h.1).node, trivial⟩)

end Family

/-! ### The registered chart -/

public section

lemma registration {i} (hi : i ∈ route.nodes) {u} (hu : Narrow i u) :
    Registration (u.get .eta) σ :=
  .of_con (frame hi) ((hu.con .eta).mono (cost_eta_le_sigma hi)) hu.eta_v
    (fun x => by
      unfold State.get
      rw [hu.blink]
      exact neg_one_mul _)
    Setup.small

section
variable {s} (hs : Scene.Ready s)
include hs

lemma regist : Registration (eta s) σ := registration hs.node hs.box

lemma good : (chart s).Good :=
  (regist hs).register (base_pose hs).good (fun _ hx => hs.box.supp_eta hx)

lemma regular_Z : Regular (Z s) := (good hs).reg

lemma norm_stretch (x) : ‖stretch s x‖ = 1 := (regist hs).unit x

lemma norm_vol : ‖vol s‖ = 1 := routeGood.norm_volume hs.node

lemma norm_jac (x) : ‖jac s x‖ = 1 := by
  rw [jac, norm_mul, norm_stretch hs, norm_vol hs, mul_one]

lemma stretch_ne (x) : stretch s x ≠ 0 := norm_pos_iff.mp (by rw [norm_stretch hs]; exact one_pos)
lemma vol_ne : vol s ≠ 0 := norm_pos_iff.mp (by rw [norm_vol hs]; exact one_pos)
lemma jac_ne (x) : jac s x ≠ 0 := norm_pos_iff.mp (by rw [norm_jac hs]; exact one_pos)

lemma det_Z {x} (hx : 1 ≤ level s x) :
    (jacobianWithin univ (Z s) x).det = jac s x := by
  have hx' := (regist hs).clear (base_pose hs).toShape (fun _ h => hs.box.supp_eta h) hx
  rw [Z, slideAt, jacobianWithin_comp ((regular_pose hs).regAt univ_mem).diff
    ((regist hs).regular_slide.regAt univ_mem).diff, Matrix.det_mul, det_pose hs hx', (regist hs).det]
  rfl

lemma Z_close (x) : ‖Z s x - s.place x‖ < 1 :=
  ((base_pose hs).good.lip _ x).trans_lt ((regist hs).close x)

lemma up_eq (x) : up s x = vv s.place (slideAt s x) := by
  have e : vert Z s x = stretch s x • vv s.place (slideAt s x) := by
    have hd := (regist hs).vertical x
    rw [dirDerivWithin_univ] at hd
    unfold vert vv cv Z slideAt
    rw [fderiv_comp _ ((regular_pose hs).regAt univ_mem).diff
      ((regist hs).regular_slide.regAt univ_mem).diff, ContinuousLinearMap.comp_apply, hd, map_smul]
    rfl
  rw [up, e, inv_smul_smul₀ (stretch_ne hs x)]

end

omit [Scale] [Params] [Setup] in
lemma ni_uncurry_after
    {P X Y Z : Type} {P₀ X₀ Y₀ Z₀ : ℕ → Type}
    [Model P P₀] [Model X X₀] [Model Y Y₀] [Model Z Z₀] {D : Set P}
    (f : P → Y → Z) (g : P → X → Y)
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ univ))
      (hg : NearlyInternalOn (fun p => g p.1 p.2) (D ×ˢ univ)) :
    NearlyInternalOn (fun p => f p.1 (g p.1 p.2)) (D ×ˢ univ) :=
  hf.comp (NearlyInternalOn.id.fst.prod hg) (fun _ h => ⟨h.1, trivial⟩)

lemma ni_Z {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P} {s}
    (hs : Scene.Family s D) : NearlyInternalOn (fun p => Z (s p.1) p.2) (D ×ˢ univ) := by
  exact ni_uncurry_after (fun p => (s p).place) (fun p => slideAt (s p)) (ni_pose hs)
    (NearlyInternalOn.id.snd.add ((silk_eta.ni hs).smul (.const _)))

lemma plot_Z {s} (hs : Scene.Plot s) (x) : Disc fun z => Z (s z) x := by
  have h := wdisc_slide (p := fun _ => x) (e := fun z => eta (s z))
    (.const _ zero_le_one) (silk_eta.disc hs x) (fun _ hz => silk_eta.le (hs.ready hz) x)
  exact h.disc.compose_cjet_param (f := fun z => (s z).place) zero_lt_one
    (fun _ hz => h.width hz)
    (fun _ hz => (regular_pose (hs.ready hz)).mono (subset_univ _))
    (fun y _ => plot_pose hs y)
    (fun _ hz => ⟨1, fun y _ => jet_pose (hs.ready hz) y⟩)

lemma silk_Z : Silk Z 0 where
  layer {s} hs := by
    exact con_slide (f := s.place) hs.frame (silk_eta.layer hs) (regular_pose hs)
      (base_pose hs).per (jet_pose hs)
  ni hs := ni_Z hs
  disc hs := plot_Z hs
  flip hs x := by rw [Parity.m_zero, one_smul]; exact (good hs).even x
  rotates hs ht g h x := by
    simp only [Z, Function.comp_apply, Parity.a_zero, one_smul, rotate_vector, slideAt, slide]
    rw [← h.place, turn_add, map_smul, turnL_ce2, silk_eta.rotates hs ht h,
      rotate_scalar, Parity.a_mer, one_smul]

lemma plot_level {s} (hs : Scene.Plot s) {z} (hz : ‖z‖ < 1) :
    level (s z) = level (s 0) := by unfold level; rw [hs.step hz]

lemma rotates_level {s t : Scene} {g} (h : s.Rotates t g) (x) :
    level t (turn g x) = level s x := by rw [level, h.index, Route.turn_level]; rfl

lemma cut_def (a s x) : cut a s x = cstep (level s x - a) := rfl

lemma silk_cut (a) : Silk (cut a) 0 where
  layer hs :=
    con_of_cjet hs.frame ((good hs).regular_mask a) ((good hs).per_mask a) ((good hs).jet_mask a)
  ni hs := ((ni_level hs).sub (.const _)).cstep
  disc {s} hs x := (Disc.const (cut a (s 0) x)).congr fun z hz => by
    rw [cut_def, cut_def, plot_level hs hz]
  flip hs x := by rw [Parity.m_zero, one_smul]; exact (good hs).even_mask a x
  rotates _ _ _ h x := by simp [cut_def, rotates_level h]

section Cut
variable {a : 𝓡} {s : Scene} {x : Lab}

lemma cut_zero (hx : level s x ≤ a) : cut a s x = 0 := DeckChart.mask_zero hx
lemma cut_one (hx : a + 1 ≤ level s x) : cut a s x = 1 := DeckChart.mask_one hx

variable (hs : s.Ready)
include hs

lemma regular_level : Regular (level s) := (good hs).regular_level

lemma near_lt (hx : level s x < a) : ∀ᶠ y in nhds x, level s y < a :=
  ((OpenRep.Iio a).preimage (regular_level hs).ni).isOpen.mem_nhds hx

lemma near_gt (hx : a < level s x) : ∀ᶠ y in nhds x, a < level s y :=
  ((OpenRep.Ioi a).preimage (regular_level hs).ni).isOpen.mem_nhds hx

lemma bl_cut (a) : BL (cut a s) := (good hs).bl_mask _

end Cut

lemma silk_vol : Silk (fun s _ => vol s) 0 where
  layer hs := .const (norm_vol hs).le
  ni hs := (routeGood.ni_volume.comp hs.step (fun _ h => (hs.ready h).node)).comp
    NearlyInternalOn.id.fst (fun _ h => h.1)
  disc {s} hs _ := (Disc.const (vol (s 0))).congr fun _ hz => by unfold vol; rw [hs.step hz]
  flip := by simp
  rotates _ _ _ h _ := by simp [vol, h.index]

lemma silk_vol_inv : Silk (fun s _ => (vol s)⁻¹) 0 :=
  silk_vol.inv (fun _ hs _ => (norm_vol hs).ge)

variable [FarApart]

lemma silk_stretch : Silk stretch 0 :=
  Silk.one.add { silk_eta.vert with layer := fun hs => hs.box.eta_v.mono Setup.small.le }

lemma silk_stretch_inv : Silk (fun s x => (stretch s x)⁻¹) 0 :=
  silk_stretch.inv (fun _ hs x => (norm_stretch hs x).ge)

lemma silk_jac : Silk jac 0 := silk_vol.mul silk_stretch

lemma silk_jac_inv : Silk (fun s x => (jac s x)⁻¹) 0 :=
  silk_jac.inv (fun _ hs x => (norm_jac hs x).ge)

lemma silk_forward : Silk forward mFlip := silk_Z.front
lemma silk_side : Silk side aFlip := silk_Z.around

lemma silk_vert_Z : Silk (vert Z) mFlip :=
  silk_Z.vert.refine_bound fun s hs x => by
    have h := (good hs).deriv x (asymptoticUnitVec 2)
    rw [dirDerivWithin_univ, norm_asymptoticUnitVec] at h
    exact h

lemma silk_up : Silk up mFlip := silk_stretch_inv.smul silk_vert_Z

lemma silk_frontDual : Silk frontDual mFlip := silk_vol_inv.smul (silk_side.cross silk_up)
lemma silk_sideDual : Silk sideDual aFlip := silk_vol_inv.smul (silk_up.cross silk_forward)
lemma silk_normal : Silk normal mFlip := silk_vol_inv.smul (silk_forward.cross silk_side)

end
end

/-!
## Placement frame and transverse derivatives

The chosen columns and duals, unlike the full registered Jacobian,
are tame even after a vertical derivative. This is why we use them
throughout in estimates and cancellations.

Also the resulting frame estimates, and some local calculus of derivatives for later use.
-/

public section

/-! ### Calculus helpers -/

section Bound
variable {x y : AsymptoticVector3} {A : ℝ}

lemma dot_bound (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ A) : ‖x ⬝ᵥ y‖ ≤ A :=
  (norm_dotProduct_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

lemma dot_bound' (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ 1) : ‖x ⬝ᵥ y‖ ≤ A :=
  dotProduct_comm y x ▸ dot_bound hy hx

lemma cross_bound (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ A) : ‖x ⨯₃ y‖ ≤ A :=
  (norm_crossProduct_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

end Bound

section CD

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

lemma cd_vv {f : Lab → Y} (hf : Regular f) (x) :
    HasRegularDerivAlongAt x (asymptoticUnitVec 2) f (vv f x) :=
  ⟨hf.regAt univ_mem, dirDerivWithin_univ ..⟩

lemma vv_eq {f : Lab → Y} {x d} (h : HasRegularDerivAlongAt x (asymptoticUnitVec 2) f d) :
    vv f x = d :=
  (dirDerivWithin_univ ..).symm.trans h.eqn

variable [Params] [Setup]

omit [Params] [Setup] in
lemma vert_eq {f : Sheet Y} {s x d} (h : HasRegularDerivAlongAt x (asymptoticUnitVec 2) (f s) d) :
    vert f s x = d := vv_eq h

namespace Silk

variable [Fabric Y] {f : Sheet Y} {p A} (hf : Silk f p A) {s} (hs : Scene.Ready s)
include hf hs

lemma dc_front (x) : HasRegularDerivAlongAt x (T s x) (f s) (Current.front f s x) :=
  ⟨hf.germ hs x, dirDerivWithin_univ ..⟩
lemma dc_around (x) : HasRegularDerivAlongAt x (asymptoticUnitVec 1) (f s) (Current.around f s x) :=
  ⟨hf.germ hs x, dirDerivWithin_univ ..⟩
lemma dc_vert (x) : HasRegularDerivAlongAt x (asymptoticUnitVec 2) (f s) (Current.vert f s x) :=
  cd_vv (hf.reg hs) x

lemma dc_along (a b x) : HasRegularDerivAlongAt x (span a b s x) (f s) (Current.along a b f s x) := by
  refine ⟨hf.germ hs x, ?_⟩
  rw [dirDerivWithin_univ, span, map_add, map_smul, map_smul]
  rfl

end Silk
end CD

section Commute

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [Params] [Setup] {f : Sheet Y} {s : Scene}

lemma vert_front (hs : s.Ready) (hf : Regular (f s)) (x) :
    vert (front f) s x = front (vert f) s x + vert slope s x • vert f s x :=
  congrFun (vv_cv_leaf hf hs.frame.con.reg) x

omit [Params] [Setup] in
lemma vert_around (hf : Regular (f s)) (x) :
    vert (around f) s x = around (vert f) s x :=
  congrFun (cv_comm hf (asymptoticUnitVec 2) (asymptoticUnitVec 1)) x

end Commute

/-! ### Vertical bounds -/

section

variable [Params] [Setup] {s} (hs : Scene.Ready s)
include hs

lemma vert_cut_le (a x) : ‖vert (cut a) s x‖ ≤ 1 := by
  have h := (bl_cut hs a).lip.cd x (asymptoticUnitVec 2)
  rw [dirDerivWithin_univ, norm_asymptoticUnitVec] at h
  exact h

lemma vert_slope_le (x) : ‖vert slope s x‖ ≤ 1 := hs.frame.con_vv.le x

lemma bl_up : BL (up s) := by
  rw [show up s = vv s.place ∘ slideAt s from funext (up_eq hs)]
  have h : BL (vv s.place) := by
    apply BL.of_jet (regular_vv (base_pose hs).reg)
    intro x
    have hj := ((base_pose hs).jet x).unit_dirDerivWithin (asymptoticUnitVec 2)
    rw [norm_asymptoticUnitVec, mul_one] at hj
    rw [show dirDerivWithin univ (asymptoticUnitVec 2)
      (pose s).site = vv s.place from funext (fun _ => dirDerivWithin_univ ..)] at hj
    exact hj
  exact h.comp (fun x y => ((regist hs).iso x y).le)

lemma vert_up_le (x) : ‖vert up s x‖ ≤ 1 := by
  have h := (bl_up hs).lip.cd x (asymptoticUnitVec 2)
  rw [dirDerivWithin_univ, norm_asymptoticUnitVec] at h
  exact h

variable [FarApart]

lemma vert_forward_le (x) : ‖vert forward s x‖ ≤ 1 := by
  rw [forward, vert_front hs (regular_Z hs)]
  exact um_add (silk_vert_Z.front.le hs x)
    (um_smul_left (vert_slope_le hs x) (silk_vert_Z.le hs x))

lemma vert_side_le (x) : ‖vert side s x‖ ≤ 1 := by
  rw [side, vert_around (regular_Z hs)]
  exact silk_vert_Z.around.le hs x

omit [FarApart] in
private lemma dual_bound {f g : Sheet AsymptoticVector3} {p k}
    (hf : Silk f p) (hg : Silk g k)
    {x} (hf' : ‖vert f s x‖ ≤ 1) (hg' : ‖vert g s x‖ ≤ 1) :
    ‖vv (fun y => (vol s)⁻¹ • (f s y ⨯₃ g s y)) x‖ ≤ 1 := by
  rw [vv_eq (((hf.dc_vert hs x).cross (hg.dc_vert hs x)).const_smul _)]
  exact um_smul_left (silk_vol_inv.le hs x) (um_add
    (cross_bound hf' (hg.le hs x)) (cross_bound (hf.le hs x) hg'))

lemma vert_frontDual_le (x) : ‖vert frontDual s x‖ ≤ 1 :=
  dual_bound hs silk_side silk_up (vert_side_le hs x) (vert_up_le hs x)

lemma vert_sideDual_le (x) : ‖vert sideDual s x‖ ≤ 1 :=
  dual_bound hs silk_up silk_forward (vert_up_le hs x) (vert_forward_le hs x)

lemma vert_normal_le (x) : ‖vert normal s x‖ ≤ 1 :=
  dual_bound hs silk_forward silk_side (vert_forward_le hs x) (vert_side_le hs x)

end

/-! ### Algebra in a good local basis -/

structure Pairs (u v w i j n : AsymptoticVector3) : Prop where
  iu : i ⬝ᵥ u = 1
  iv : i ⬝ᵥ v = 0
  iw : i ⬝ᵥ w = 0
  ju : j ⬝ᵥ u = 0
  jv : j ⬝ᵥ v = 1
  jw : j ⬝ᵥ w = 0
  nu : n ⬝ᵥ u = 0
  nv : n ⬝ᵥ v = 0
  nw : n ⬝ᵥ w = 1

namespace Pairs

variable {u v w i j n : AsymptoticVector3}

lemma cross {c} (hc : c ≠ 0) (h : u ⬝ᵥ v ⨯₃ w = c) :
    Pairs u v w (c⁻¹ • (v ⨯₃ w)) (c⁻¹ • (w ⨯₃ u)) (c⁻¹ • (u ⨯₃ v)) := by
  have hv : v ⬝ᵥ w ⨯₃ u = c := by rw [← h, triple_product_permutation u]
  have hw : w ⬝ᵥ u ⨯₃ v = c := by rw [triple_product_permutation, h]
  constructor <;> rw [dotProduct_comm, dotProduct_smul] <;>
    simp [dot_self_cross, dot_cross_self, h, hv, hw, hc]

private def rows (u v w : AsymptoticVector3) : Matrix (Fin 3) (Fin 3) 𝓡 := Matrix.of ![u, v, w]

variable (h : Pairs u v w i j n)
include h

private lemma matrix : (rows u v w)ᵀ * rows i j n = 1 := by
  rw [mul_eq_one_comm]
  ext a b
  fin_cases a <;> fin_cases b
  · exact h.iu
  · exact h.iv
  · exact h.iw
  · exact h.ju
  · exact h.jv
  · exact h.jw
  · exact h.nu
  · exact h.nv
  · exact h.nw

lemma split (z : AsymptoticVector3) :
    z = (i ⬝ᵥ z) • u + (j ⬝ᵥ z) • v + (n ⬝ᵥ z) • w := by
  calc
    z = (rows u v w)ᵀ *ᵥ (rows i j n *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, h.matrix, Matrix.one_mulVec]
    _ = _ := by
      rw [Matrix.mulVec_transpose]
      ext a
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      rfl

lemma trace (L : Matrix (Fin 3) (Fin 3) 𝓡) :
    i ⬝ᵥ L *ᵥ u + j ⬝ᵥ L *ᵥ v + n ⬝ᵥ L *ᵥ w = L.trace := by
  calc
    _ = (rows i j n * (L * (rows u v w)ᵀ)).trace := by
      rw [Matrix.trace_fin_three]
      rfl
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h.matrix, Matrix.mul_one]

end Pairs

structure FrameBounds (u v w i j n : AsymptoticVector3) : Prop extends Pairs u v w i j n where
  le_u : ‖u‖ ≤ 1
  le_v : ‖v‖ ≤ 1
  le_w : ‖w‖ ≤ 1
  le_i : ‖i‖ ≤ 1
  le_j : ‖j‖ ≤ 1
  le_n : ‖n‖ ≤ 1

lemma FrameBounds.unit {u v w i j n} (h : FrameBounds u v w i j n) : ‖n‖ = 1 :=
  le_antisymm h.le_n (by simpa only [h.nw, norm_one] using dot_bound' (x := n) le_rfl h.le_w)

/-! ### Application to the chart -/

variable [Params] [Setup]

section
variable (s : Scene)

@[expose] def DZ := jacobianWithin univ (Z s)

lemma DZ_front (x) : DZ s x *ᵥ T s x =
    forward s x := by rw [DZ, jacobianWithin_mulVec, dirDerivWithin_univ]; rfl
lemma DZ_side (x) : DZ s x *ᵥ asymptoticUnitVec 1 =
    side s x := by rw [DZ, jacobianWithin_mulVec, dirDerivWithin_univ]; rfl
lemma DZ_vert (x) : DZ s x *ᵥ asymptoticUnitVec 2 =
    vert Z s x := by rw [DZ, jacobianWithin_mulVec, dirDerivWithin_univ]; rfl

lemma DZ_span (a b x) :
    DZ s x *ᵥ span a b s x = along a b Z s x := by
  rw [span, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, DZ_front, DZ_side]
  rfl

lemma triple_T (x) : T s x ⬝ᵥ asymptoticUnitVec 1 ⨯₃ asymptoticUnitVec 2 = 1 := by
  erw [T, triple_product_eq_det, Matrix.det_fin_three]
  simp [leaf, asymptoticUnitVec]

end

section
variable {s} (hs : Scene.Ready s)
include hs

lemma vert_Z_eq (x) : vert Z s x = stretch s x • up s x :=
  (smul_inv_smul₀ (stretch_ne hs x) _).symm

variable {x} (hx : 1 ≤ level s x)
include hx

lemma det_DZ : (DZ s x).det = jac s x := det_Z hs hx

lemma det_DZ_ne : (DZ s x).det ≠ 0 := (det_DZ hs hx).symm ▸ jac_ne hs x

lemma triple :
    forward s x ⬝ᵥ side s x ⨯₃ up s x = vol s := by
  apply mul_left_cancel₀ (stretch_ne hs x)
  have h := mulVec_triple (DZ s x) (T s x) (asymptoticUnitVec 1) (asymptoticUnitVec 2)
  rw [DZ_front, DZ_side, DZ_vert, vert_Z_eq hs, map_smul, dotProduct_smul, triple_T, one_mul,
    det_DZ hs hx, jac, mul_comm (vol s)] at h
  exact h

lemma pairs :
    Pairs (forward s x) (side s x) (up s x) (frontDual s x) (sideDual s x) (normal s x) :=
  Pairs.cross (vol_ne hs) (triple hs hx)

lemma basis [FarApart] :
    FrameBounds (forward s x) (side s x) (up s x) (frontDual s x) (sideDual s x) (normal s x) :=
  ⟨pairs hs hx, silk_forward.le hs x, silk_side.le hs x, silk_up.le hs x,
    silk_frontDual.le hs x, silk_sideDual.le hs x, silk_normal.le hs x⟩

end

/-- The label-frame tests determine a covector. -/
lemma test_frame (s : Scene) (x) {p q : AsymptoticVector3}
    (hf : p ⬝ᵥ T s x = q ⬝ᵥ T s x) (hs : p ⬝ᵥ asymptoticUnitVec 1 = q ⬝ᵥ asymptoticUnitVec 1)
    (hv : p ⬝ᵥ asymptoticUnitVec 2 = q ⬝ᵥ asymptoticUnitVec 2) : p = q := by
  rw [T, leaf_eq, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    hv, add_left_inj] at hf
  simp only [asymptoticUnitVec, dotProduct_single, mul_one] at hf hs hv
  ext i; fin_cases i
  · exact hf
  · exact hs
  · exact hv

/-! ### Square length -/

section
variable {f : Sheet AsymptoticVector3} {p} (hf : Silk f p)
include hf

lemma Silk.normSq : Silk (Current.normSq f) 0 :=
  (Parity.plus_self p ▸ hf.dot hf : Silk _ 0).add (Silk.one.sub (silk_cut 6)).square

lemma norm_normSq {s} (hs : Scene.Ready s) {x}
    (h : 1 ≤ level s x → ‖f s x‖ = 1) : ‖normSq f s x‖ = 1 := by
  refine le_antisymm (hf.normSq.le hs x) ?_
  rw [normSq]
  rcases le_or_gt 1 (level s x) with hx | hx
  · simpa only [norm_dotProduct_self, h hx, one_pow] using norm_mono
      (asymptoticVector_dot_self_nonneg (f s x))
      (le_add_of_nonneg_right (sq_nonneg (1 - cut 6 s x)))
  · rw [cut_zero (hx.le.trans (by norm_num)), sub_zero, one_pow]
    simpa only [norm_one] using norm_mono zero_le_one
      (le_add_of_nonneg_left (asymptoticVector_dot_self_nonneg (f s x)))

end
end
end HarmonicTransfer.FoldingLayer.Dyn.Current

end

end OAI.MathematicalPhysics.NavierStokes
