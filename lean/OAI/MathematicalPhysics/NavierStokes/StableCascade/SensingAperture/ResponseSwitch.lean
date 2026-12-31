module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.SensingApertureStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Material
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds

/-!
# Central window model

The console consists of the ideal drive and a small residual with
good frequency structure: a jointly slow function ("knob") fed the
drive itself (and position). This form allows for leakage from
interpolation. We define our smooth window velocity `H` this way.

We will substitute small offsets of band type; both residual
and its Jacobian then have small band cost. Exact knob bounds are
needed only for the console; the actual velocity and its Jacobian
track it up to discounted errors (`Session.approx`).

We actually construct a matching console via the forms of the
drive interpolation and exterior proxy (`Reel.session`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale] [p : Params]

open RotatingShear Function Filter

@[expose] public section Model

abbrev rangeD := power 194
abbrev rangeX := width 0.009
abbrev Knobs := AsymptoticMatrix3 × AsymptoticVector3
abbrev Strip := 𝓡 × Knobs

variable [FarApart]

structure Console (s : Stops) where
  stage : Stage
  res : Strip → AsymptoticVector3
  smooth : Regular res
  small : ∀ i, ∀ t ∈ (win s i).span, ∀ z, ‖z‖ ≤ 1 →
    JetBound (win s i).knobs res (t, z) (e 185)⁻¹

omit [FarApart] in
lemma Stage.regular_wind (u : Stage) :
    Regular (uncurry fun t y => u.D t *ᵥ (y - center)) :=
  (u.regular_D.after RegularOn.id.fst).mulVec (RegularOn.id.snd.sub (.const _))

lemma swift_sub {v} (h : v ∈ swiftDirections) : ‖v‖ ≤ exp (-4 / 5 * a.ω) :=
  le_trans h (show exp (-2 * a.ω) ≤ _ by trop [])

lemma swift_zero : 0 ∈ swiftDirections := by simp [swiftDirections, Real.exp_nonneg]

namespace Console

variable {s} (d : Console s) {i : Bool} {t : 𝓡} {y : AsymptoticVector3}

def feed (t : 𝓡) (y : AsymptoticVector3) : Knobs :=
  (rangeD⁻¹ • d.stage.D t, rangeX⁻¹ • (y - center))

def tail : Field := fun t y => d.res (t, d.feed t y)

def H : Field := fun t y => d.stage.D t *ᵥ (y - center) + d.tail t y

abbrev Del := jac d.tail

lemma regular_tail : Regular (uncurry d.tail) :=
  d.smooth.after (RegularOn.id.fst.prod
    (((RegularOn.const _).smul (d.stage.regular_D.after RegularOn.id.fst)).prod
      ((RegularOn.const _).smul (RegularOn.id.snd.sub (.const _)))))

lemma regular_H : Regular (uncurry d.H) :=
  d.stage.regular_wind.add d.regular_tail

lemma jac_H (t y) : jac d.H t y = d.stage.D t + d.Del t y := by
  have hd := (regular_spatial d.stage.regular_wind t).atPoint (x := y)
  have e := jacobianWithin_add hd.diff ((regular_spatial d.regular_tail t).atPoint).diff
  have g := jacobianWithin_affine (d.stage.D t) center 0 y
  simp only [zero_add] at g
  rw [g] at e
  exact e

local notation "W" => win s i

omit [FarApart] in
private lemma offset_jet (hy : y ∈ zone) :
    JetBound inner (fun y => y - center) y (wi 0.009) :=
  ((PositiveOrderJetBound.id_box y (Real.exp_nonneg _)).sub_const _).cjet (zone_iff.mp hy)

private lemma tail_jet
    {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : X → 𝓡} {g : X → AsymptoticVector3} {x : X} {P}
    (ht : f x ∈ (W).span) (hf : PositiveOrderJetBound P f x swiftDirections)
    (hg : JetBound P (fun z => g z - center) x (wi 0.009)) :
    JetBound P (fun z => d.tail (f z) (g z)) x (e 185)⁻¹ ∧
      JetBound P (fun z => d.H (f z) (g z)) x (e 195) := by
  have D := (d.stage.D_jet _).comp hf
  have feed : JetBound P (fun z => d.feed (f z) (g z)) x 1 :=
    (((JetBound.const _).smul D).prod ((JetBound.const _).smul hg)).mono (by trop [])
  have tf : PositiveOrderJetBound P f x (W).dirs := hf.mono (fun _ => swift_sub)
  have j := (d.small i _ ht _ feed.norm).comp
    (f := fun z => (f z, d.feed (f z) (g z))) (tf.prod feed.map)
  exact ⟨j, ((D.mulVec hg).add j).mono (by trop [])⟩

lemma tail_skin (ht : t ∈ (W).span) : Skin zone inner (d.tail t) (e 185)⁻¹ :=
  ⟨(regular_spatial d.regular_tail t).onSet, fun _ hy =>
    (d.tail_jet (g := id) ht (.const _ swift_zero) (offset_jet hy)).1⟩

lemma H_skin (ht : t ∈ (W).span) : Skin zone inner (d.H t) (e 195) :=
  ⟨(regular_spatial d.regular_H t).onSet, fun _ hy =>
    (d.tail_jet (g := id) ht (.const _ swift_zero) (offset_jet hy)).2⟩

lemma H_rate (ht : t ∈ (W).span) (hy : y ∈ zone) :
    ‖RotatingShear.dt (fun t => d.H t y) t‖ ≤ exp a.d := by
  have h := (d.tail_jet (g := fun _ => y) ht (.refl _ swift_zero)
    ((JetBound.const _).mono (zone_iff.mp hy))).2
  exact (h.map.dirDerivWithin_ball (Real.exp_pos _) 1).norm.trans (by trop [])

private lemma band_subst {F : Strip → AsymptoticVector3} {m : ℝ} {y : 𝓡 → AsymptoticVector3}
    (hm : 0 ≤ m) (hr : Regular F)
    (h : ∀ t ∈ (W).span, ∀ z, ‖z‖ ≤ 1 → JetBound (W).knobs F (t, z) m)
    (hy : Band W (fun t => y t - center) (wi 0.01)) :
    Band W (fun t => F (t, d.feed t (y t))) m := by
  refine Band.pi hm fun j => ?_
  have b : Knob W (fun z => F z j) m :=
    ⟨hr.apply _, fun t ht z hz => (h t ht z hz).apply _⟩
  exact b.band (((d.stage.D_band s i).smul_const rangeD⁻¹).prod
    (hy.smul_const rangeX⁻¹)) (by trop [])

lemma tail_band {y : 𝓡 → AsymptoticVector3} (hy : Band W (fun t => y t - center) (wi 0.01)) :
    Band W (fun t => d.tail t (y t)) (e 185)⁻¹ :=
  d.band_subst (by trop []) d.smooth (d.small i) hy

private lemma d_tail (t y) (v : AsymptoticVector3) :
    dirDerivWithin univ v (d.tail t) y =
      rangeX⁻¹ • dirDerivWithin univ (0, 0, v) d.res (t, d.feed t y) := by
  let a := rangeD⁻¹ • d.stage.D t
  have h := (HasRegularDerivAlongAt.const t).prod ((HasRegularDerivAlongAt.const a).prod
    (((HasRegularDerivAlongAt.id (x := y) (v := v)).sub (.const center)).const_smul rangeX⁻¹))
  rw [sub_zero] at h
  rw [← dirDerivWithin_smul_dir, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
  exact (h.after d.res d.smooth.atPoint).eqn

lemma Del_band {y : 𝓡 → AsymptoticVector3} (hy : Band W (fun t => y t - center) (wi 0.01)) :
    Band W (fun t => d.Del t (y t)) (e 186)⁻¹ := by
  refine Band.of_entry (by trop []) fun k j => ?_
  change Band W (fun t => dirDerivWithin univ (asymptoticUnitVec j) (d.tail t) (y t) k) _
  have v : ((0, 0, asymptoticUnitVec j) : Strip) ∈ (W).knobs :=
    ⟨swift_sub swift_zero, by simp [Prod.norm_def, norm_asymptoticUnitVec]⟩
  have b := d.band_subst (m := (e 185)⁻¹) (by trop []) (d.smooth.gcd _)
    (fun t ht z hz => (d.small i t ht z hz).cd v) hy
  simp only [d.d_tail]
  exact ((b.smul_const _).apply k).mono (by trop [])

end Console

variable [Capacity]

/-- A reel with matching console. -/
structure Session (c : Scene) extends Reel c where
  box : Console c.stops
  pilot : box.stage.g = c.base.pilot
  screen : ∀ i, ∀ t ∈ (win c.stops i).span, ∀ᶠ s in 𝓝 t,
    EqOn (box.H s) (wind c.model s) zone

/-! ## Comparison -/

namespace Session

variable {c} (r : Session c) {i : Bool} {t : 𝓡}

/-- Stage of this console. -/
abbrev stage := r.box.stage

local notation "W" => win c.stops i

lemma discrepancy (ht : t ∈ (W).span) :
    Skin zone inner (fun y => r.v t y - r.box.H t y) (exp (-1.005 * gain i)) := by
  refine ((r.vel.skin (span_times _ _ ht)).sub (r.box.H_skin ht)).charge zone_roomy ?_
  intro y hy
  rw [(r.screen i _ ht).self_of_nhds hy]
  exact r.model i _ ht _ hy

omit [Capacity] [Scale] in
lemma discount_room (i : Bool) : exp a.d ^ (10 ^ 5) ≤ exp (gain i) := by
  trop [lin% (gain_bounds i).1]

lemma rate_close (ht : t ∈ (W).span) {y} (hy : y ∈ zone) :
    ‖r.gradient t y - jac r.box.H t y‖ ≤ exp (-1.004 * gain i) := by
  have e := jacobianWithin_sub ((regular_spatial r.vel.reg t).atPoint (x := y)).diff
    ((regular_spatial r.box.regular_H t).atPoint).diff
  have b := ((r.discrepancy ht).jac isOpen_zone (Real.exp_pos _) Subset.rfl).norm hy
  exact le_trans (e ▸ b) (by trop [discount_room i])

lemma approx (i) : ∀ t ∈ (win c.stops i).span, ∀ y ∈ zone,
    ‖r.v t y - r.box.H t y‖ ≤ exp (-gain i) ∧
    ‖r.gradient t y - jac r.box.H t y‖ ≤ exp (-gain i) ∧
    ‖RotatingShear.dt (fun s => r.box.H s y) t‖ ≤ exp a.d :=
  fun _ ht _ hy => ⟨((r.discrepancy ht).norm hy).trans (by trop [discount_room i]),
    (r.rate_close ht hy).trans (by trop [discount_room i]), r.box.H_rate ht hy⟩

/-- Actual residual velocity. -/
def residual : Field :=
  fun t y => r.v t y - r.stage.D t *ᵥ (y - center)

lemma residual_sub (t y) :
    r.residual t y - r.box.tail t y = r.v t y - r.box.H t y :=
  sub_sub ..

lemma residual_regular : Regular (uncurry r.residual) :=
  r.vel.reg.sub r.stage.regular_wind

lemma residual_skin (ht : t ∈ (W).span) : Skin zone inner (r.residual t) (e 185)⁻¹ := by
  refine (((r.discrepancy ht).add (r.box.tail_skin ht)).congr isOpen_zone
    (fun _ _ => sub_eq_iff_eq_add.mp (r.residual_sub _ _))).mono ?_
  trop [discount_room i]

lemma residual_lip (ht : t ∈ (W).span) {y z} (hy : y ∈ zone) (hz : z ∈ zone) :
    ‖r.residual t y - r.residual t z‖ ≤ (e 186)⁻¹ * ‖y - z‖ :=
  ((r.residual_skin ht).lip zone_roomy hy hz).trans (by trop [])

variable {y : 𝓡 → AsymptoticVector3}

omit [Capacity] in
lemma zone_of_small {w : Window}
    (hy : Band w (fun t => y t - center) (wi 0.01)) (ht : t ∈ w.span) : y t ∈ zone :=
  zone_iff.mpr ((hy.norm _ ht).trans (by trop []))

omit [Capacity] [FarApart] in
lemma ni_of_small {w : Window}
    (hy : Band w (fun t => y t - center) (wi 0.01)) : NearlyInternalOn y w.span :=
  (hy.ni.add (.const center)).congr (fun _ _ => (sub_add_cancel ..).symm)

lemma residual_band (hy : Band W (fun t => y t - center) (wi 0.01)) :
    Band W (fun t => r.residual t (y t)) (e 185)⁻¹ := by
  refine (r.box.tail_band hy).of_close
    (r.residual_regular.ni.after (NearlyInternalOn.id.prod (ni_of_small hy))) fun t ht => ?_
  rw [residual_sub]
  apply ((r.discrepancy ht).norm (zone_of_small hy ht)).trans
  change _ ≤ exp (-gain i) * _
  trop [discount_room i]

lemma gradient_band (hy : Band W (fun t => y t - center) (wi 0.01)) :
    Band W (fun t => r.gradient t (y t) - r.stage.D t) (e 186)⁻¹ := by
  have n := ((regular_jac r.vel.reg).ni.after (NearlyInternalOn.id.prod (ni_of_small hy))).sub
    (r.stage.D_band _ i).ni
  refine (r.box.Del_band hy).of_close n fun t ht => ?_
  rw [sub_sub]
  apply (r.box.jac_H t (y t) ▸ r.rate_close ht (zone_of_small hy ht)).trans
  change _ ≤ exp (-gain i) * _
  trop [discount_room i]

end Session

end Model

/-!
## Configuring the console

Drive interpolation and exterior proxy. The leak coefficient is
already very small, and is slowly controlled if the drive is
regarded as a knob. For the proxy, we can improve the slow bounds
by interpolation from small pointwise values: the proxy follows
the tiny breeze closely, since both close the predicted velocity sum.
-/

/-! ## Improving bounds for the proxy -/

omit p in
lemma step (W : Window) : JetStep W.span W.dirs :=
  .of_ordConnected ordConnected_uIcc fun _ hv =>
    ⟨_, W.left_mem, _, W.right_mem, W.length.symm ▸ W.norm_dir hv⟩

lemma step_inner (W : Window) :
    JetStep (W.span ×ˢ inner) (W.dirs ×ˢ inner) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨v, y⟩ ⟨hv, hy⟩ r hr hr'
  obtain ⟨a, ha, h⟩ := step W t ht v hv r hr hr'
  exact ⟨a, ha, fun s hs => ⟨h s hs, thick_inner x hx y hy s
    ((dc_norm_step hs).trans_lt (ha.trans_lt hr'))⟩⟩

variable [FarApart] [Capacity]

lemma extend {c : Scene} (h : c.Sound) :
    ∃ B : Field, Regular (uncurry B) ∧ ∀ i, ∀ t ∈ (win c.stops i).span,
      ∀ᶠ s in 𝓝 t, EqOn (B s) (c.extra s) inner := by
  have l : start ≤ full := (win c.stops true).lt.le
  obtain ⟨f, hf, fm, fe⟩ := exists_smooth_clamp
    (sub_lt_self _ guard_pos) l (lt_add_of_pos_right _ guard_pos)
  obtain ⟨g, hg, gm, ge⟩ := retract_room
  refine ⟨(fun s x => c.extra (f s) (g x)), h.extra_reg.comp
    ((hf.after RegularOn.id.fst).prod (hg.after RegularOn.id.snd))
    (fun _ _ => ⟨fm _, gm _⟩), fun i t ht => ?_⟩
  rw [span] at ht
  filter_upwards [fe t ⟨ht.1, ht.2.trans (c.stops.stop_le i)⟩] with s hs x hx
  dsimp only; rw [hs, ge hx]; rfl

lemma proxy_norm {c} (f : Film c) {i t} (ht : t ∈ (win c.stops i).span)
    {x} (hx : x ∈ inner) :
    ‖c.extra t x‖ ≤ (e 185)⁻¹ := by
  have hl := loc_zone hx
  have hb := span_buffer _ _ ht
  have p := f.forecast t (buffer_times _ _ hb) _ hl
  have m := f.model i t ht _ hl
  have j := (f.sound.breeze.jet t (buffer_swTime _ _ hb) x
    (room_swBall (inner_room hx))).norm
  have e : c.extra t x - c.breeze t x = c.model t x - c.predicted t x := by
    simp [Scene.model, Script.predicted_right (buffer_right _ _ hb).1]
  have h : ‖c.extra t x - c.breeze t x‖ =
      ‖(f.v t (loc x) - c.pred t (loc x)) -
        (f.v t (loc x) - wind c.model t (loc x))‖ := by
    rw [e, sub_sub_sub_cancel_left, Script.pred, wind, wind, out_loc,
      ← Matrix.mulVec_sub, norm_axes_mulVec]
  rw [← sub_add_cancel (c.extra t x) (c.breeze t x)]
  trop [h, p, m, j, Session.discount_room i]

lemma proxy_jet {c} (f : Film c) {B : Field} (hr : Regular (uncurry B)) (i)
    (he : ∀ t ∈ (win c.stops i).span,
      ∀ᶠ s in 𝓝 t, EqOn (B s) (c.extra s) inner)
    {t} (ht : t ∈ (win c.stops i).span) {x} (hx : x ∈ inner) :
    JetBound ((win c.stops i).dirs ×ˢ inner) (uncurry B) (t, x) (e 185)⁻¹ := by
  refine hr.interp isOpen_univ (subset_univ _) (step_inner _) (B := old) ?_ ?_ _ ⟨ht, hx⟩
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    have j := f.sound.extra_jet i s (span_buffer _ _ hs) y (inner_room hy)
    exact ((j.mono_set (prod_mono Subset.rfl inner_room)).congr
      (mem_of_superset (prod_mem_nhds (he s hs) (isOpen_inner.mem_nhds hy))
        (fun _ w => w.1 w.2)))
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [uncurry_apply_pair, (he s hs).self_of_nhds hy]
    exact proxy_norm f hs hy

/-! ## Unpacking the blend -/

namespace Blend

open Program
open scoped FastVJet
open VJet (ceval)

structure Data (d : Base) (v : Wave degree) where
  good : d.Good
  i : Interp
  L : AsymptoticMatrix3 →L[𝓡] Coef 2
  cost : ‖L‖ ≤ 1
  command : ∀ t ∈ Shear.scan,
    v t = i.blend (d.main t, L (Shear.drive d.pilot t))
  drive : ∀ t ∈ Shear.scan,
    ∀ x, VJet.ceval (L (Shear.drive d.pilot t)) x = Shear.drive d.pilot t *ᵥ x

variable {d : Base} {v : Wave degree}

omit [FarApart] in
lemma get (hd : d.Good) (hv : Drives v d) : Nonempty (Data d v) := by
  obtain ⟨i, L, cost, h⟩ := hv
  exact ⟨⟨hd, i, L, cost, fun _ ht => (h _ ht).1, fun _ ht => (h _ ht).2⟩⟩

namespace Data

variable (b : Data d v)

def stage : Stage := ⟨d.pilot, b.good.pilot⟩

def mixed (D : AsymptoticMatrix3) : Coef 2 := b.L (axesᵀ * D * axes)

def pair (t : 𝓡) (D : AsymptoticMatrix3) := (d.main t, b.mixed D)

section Pair

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {t : X → 𝓡} {D : X → AsymptoticMatrix3}

omit [FarApart] in
lemma regular_pair (ht : Regular t) (hD : Regular D) :
    Regular (fun x => b.pair (t x) (D x)) :=
  (b.good.main.reg.after ht).prod ((((RegularOn.const _).matMul hD).matMul (.const _)).clm b.L)

lemma jet_pair {P} {x}
    (ht : PositiveOrderJetBound P t x {z | ‖z‖ ≤ exp (-4 / 5 * a.ω)})
    (hD : JetBound P D x (e 194)) :
    JetBound P (fun x => b.pair (t x) (D x)) x (e 194) := by
  have h := (b.good.main.jet _).comp
    (ht.mono (fun _ g => mem_closedBall_zero_iff.mpr
      (le_trans (show ‖_‖ ≤ exp (-4 / 5 * a.ω) from g) (by trop []))))
  have k := (((JetBound.const axesᵀ).matMul hD).matMul (.const axes)).clm_same b.cost
  exact (h.prod k).mono (by trop [])

end Pair

omit [FarApart] in
lemma mixed_D (t) :
    b.mixed (b.stage.D t) = b.L (Shear.drive d.pilot t) := by
  change _ = b.L (Shear.drive b.stage.g t)
  rw [b.stage.drive_eq]
  rfl

include b in
lemma swift (s : Stops) : Swift s v := by
  let f := fun t => b.i.blend (b.pair t (b.stage.D t))
  have hf : Regular f := (b.regular_pair .id b.stage.regular_D).clm _
  have h : EqOn v f Shear.scan := by
    intro t ht
    rw [b.command _ ht]
    simp [f, pair, mixed_D]
  refine ⟨hf.onSet.congr (h.mono (buffer_scan _ _)), fun t ht => ?_⟩
  have j : PositiveOrderJetBound swiftDirections (fun t => t) t {z | ‖z‖ ≤ exp (-4 / 5 * a.ω)} :=
    (PositiveOrderJetBound.refl t swift_zero).mono (fun _ => swift_sub)
  have k := b.jet_pair j ((b.stage.D_jet t).mono (by trop []))
  exact ((k.clm b.i.blend).mono (by trop [b.i.cost])).congr
    (mem_of_superset (buffer_open_scan _ _ ht) h)

def loss (z : Strip) := b.i.leak rangeX (b.pair z.1 (rangeD • z.2.1))

def side (z : Strip) := axesᵀ *ᵥ z.2.2

def residual (B : Field) (z : Strip) :=
  axes *ᵥ (VJet.ceval (b.loss z) (side z) + B z.1 (rangeX • side z))

omit [FarApart] in
lemma regular_residual [HarmCol] {B : Field} (hr : Regular (uncurry B)) :
    Regular (b.residual B) := by
  have ha : Regular side := (RegularOn.const _).mulVec RegularOn.id.snd.snd
  have hb : Regular b.loss :=
    (b.regular_pair RegularOn.id.fst ((RegularOn.const _).smul RegularOn.id.snd.fst)).clm _
  exact (RegularOn.const _).mulVec ((NearlyInternal.RegOn.ceval hb ha).add
    (hr.after (RegularOn.id.fst.prod ((RegularOn.const _).smul ha))))

lemma jet_residual [HarmCol] {s : Stops} {j} {B : Field}
    {t} {z : Knobs} (hz : ‖z‖ ≤ 1)
    (h : ∀ x ∈ inner, JetBound ((win s j).dirs ×ˢ inner) (uncurry B) (t, x) (e 185)⁻¹) :
    JetBound (win s j).knobs (b.residual B) (t, z) (e 185)⁻¹ := by
  have m : PositiveOrderJetBound (win s j).knobs id (t, z) (win s j).knobs :=
    .refl _ ⟨swift_sub swift_zero, by simp⟩
  have a := m.snd.cjet hz
  have D := (JetBound.const rangeD).smul a.fst
  have l : JetBound (win s j).knobs b.loss (t, z) (e 185)⁻¹ := by
    refine ((b.jet_pair m.fst (D.mono (by trop []))).clm _).mono ?_
    trop [b.i.leak_cost (r := rangeX) (by trop [])]
  have x : JetBound (win s j).knobs side (t, z) 1 :=
    ((JetBound.const _).mulVec a.snd).mono (by trop [])
  have y := ((JetBound.const rangeX).smul x).mono (B := wi 0.009) (by trop [])
  have k := (h _ y.norm).comp (f := fun z => (z.1, rangeX • side z)) (m.fst.prod y.map)
  exact ((JetBound.const axes).mulVec ((NearlyInternal.CJet.ceval l x).add k)).mono
    (by rw [norm_axes, one_mul, max_self])

omit [FarApart] in
lemma signal (B : Field) {t} (ht : t ∈ Shear.scan) (y : AsymptoticVector3) :
    b.stage.D t *ᵥ (y - center) + b.residual B
      (t, rangeD⁻¹ • b.stage.D t, rangeX⁻¹ • (y - center)) =
      wind (stream v + B) t y := by
  have s : rangeX • side (t, rangeD⁻¹ • b.stage.D t, rangeX⁻¹ • (y - center)) = out y := by
    simp [side, out, Matrix.mulVec_smul, smul_inv_smul₀ (cpowN_pos _).ne']
  have c := b.i.side rangeX (d.main t, b.L (Shear.drive d.pilot t))
    (side (t, rangeD⁻¹ • b.stage.D t, rangeX⁻¹ • (y - center)))
  rw [s, b.drive t ht] at c
  unfold residual loss pair
  dsimp only
  rw [smul_inv_smul₀ (cpowN_pos _).ne', b.mixed_D, s, wind, Pi.add_apply, Pi.add_apply,
    stream, TwoRegionControl.command, b.command _ ht]
  unfold sideVel at c
  rw [c, add_assoc, Matrix.mulVec_add axes (_ *ᵥ _)]
  congr 1
  rw [← b.stage.conj_drive t, Stage.conj, out, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

end Data
end Blend

open Program in
public lemma swift {d : Base} {v : Wave degree} (h : d.Good) (g : Drives v d) (s : Stops) :
    Swift s v :=
  let ⟨b⟩ := Blend.get h g
  b.swift s

/-- Upgrade the reel to a session. -/
public lemma Reel.session [HarmCol] {c} (f : Reel c) :
    ∃ r : Session c, r.toReel = f := by
  obtain ⟨b⟩ := Blend.get f.sound.good f.sound.drives
  obtain ⟨B, hB, he⟩ := extend f.sound
  let d : Console c.stops := {
    stage := b.stage
    res := b.residual B
    smooth := b.regular_residual hB
    small := fun i _ ht _ hz => b.jet_residual hz
      (fun _ hx => proxy_jet f.toFilm hB i (he i) ht hx)
  }
  refine ⟨⟨f, d, rfl, fun i t ht => ?_⟩, rfl⟩
  have a := buffer_open_scan _ _ (span_buffer _ _ ht)
  filter_upwards [a, he i _ ht] with u hu bu y hy
  refine (b.signal B hu y).trans ?_
  simp only [wind, Scene.model, Pi.add_apply, bu hy]

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
