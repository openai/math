module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Meridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Landing

/-!
# The crossing split in chamber optics

ADS roptic, including the fine input of the outer problem.
We pull back the sharp estimates of the donor on the crossing radius
(and its behavior in transport). To this end, recover that observable
near a target and also the donor vector field via the transplant.
The crossing correspondence itself is especially simple:
at latitude zero, the donor compact time on the matched crossing
differs just by the constant clock change, and similarly one has the
constant screw rate in longitude. Thus one can read and keep the tiny
favorable split. We preserve the resulting conditions through
restaging.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open scoped KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Filter Set G
open scoped FastInstances Gear Stores Quick Bridge

open Helm
attribute [local instance] Voyage.install
attribute [local irreducible] difZ HasDifZ
variable [Request] [Design] [Block] [Bridge]

section
variable [Zoom]
namespace Helm

/-- Radial observable in the crossing estimates. -/
def mark (k : Helm K) (p : Port) (z : TS K) := (k.lens.x z 1 - 3)/p.s

abbrev quietude : ℝ := 1.9* s 800

def Fine (p : Port) (k : Helm K) (z : TS K) : Prop :=
  |difZ (k.mark p) z (1, 0, 0)| + |difZ (k.mark p) z (0, vec3 1 0 0, 0)| < p.pow quietude ∧
  (∀ v, Cart.size v ≤ 1 → v.2.1 1 = 0 → v.2.2 1 = 0 →
    |difZ (fun y => k.mark p y - y.c) z v| < p.pow (s 290)) ∧
  |k.lens.transport (k.lens.transport (k.mark p)) z| < p.pow (s 290) ∧
  (k.lens.x z 2 = 0 → |k.lens.transport (k.mark p) z| < p.pow quietude)

/-- Matching physical time, longitude and inclination at equatorial
crossing (with opposite directions). Here no need to ask for equal
energy. -/
def Duo (k : Helm K) (u v : TS K) :=
  k.lens.x u 2 = 0 ∧ k.lens.x v 2 = 0 ∧ 0 ≤ u.2.2 2 ∧ v.2.2 2 ≤ 0 ∧
    u.c=v.c ∧ u.1=v.1 ∧ k.lens.x u 0=k.lens.x v 0

def Wedge (p : Port) (t φ : K) :=
  1 - 0.00000001 ≤ K.cos (φ-p.patch.2) ∧
  1 - p.pow (s 351) ≤ K.cos (p.slow*t-p.patch.1)

def Split (p : Port) (k : Helm K) (u v : TS K) :=
  |k.mark p u-k.mark p v| < p.cutgap ∧
    (Wedge p u.1 (k.lens.x u 0) → k.mark p u + 0.0001*p.cutgap < k.mark p v)

def Cherry (p : Port) (k : Helm K) :=
  (∀ z ∈ p.arcFoot, Fine p k z) ∧
    ∀ u ∈ p.arcFoot, ∀ v ∈ p.arcFoot, Duo k u v → Split p k u v

end Helm
end

namespace Trip.Dawn
open scoped ZoomCalc.KGrow
open G.Tor
abbrev k := dawn.k

def helm := dawn.b.toBooth
def proj := dawn.proj
def reach := helm.reach proj
def speed := helm.speed proj

variable {z : TS K}

/-! ## Reading the donor observable -/

private theorem stay {f g : TS K → K} (a : HolAt f z) (b : HolAt g z)
    (e : f z < g z) : ∀ᶠ y in nhdsZ z, f y ≤ g y :=
  (Soundings.near_pos (b.sub a) (sub_pos.mpr e)).mono fun _ h => (sub_pos.mp h).le

private theorem stay_abs {f g : TS K → K} (a : HolAt f z) (b : HolAt g z)
    (e : |f z| < g z) : ∀ᶠ y in nhdsZ z, |f y| ≤ g y :=
  ((stay b.neg a (abs_lt.mp e).1).and (stay a b (abs_lt.mp e).2)).mono fun _ => abs_le.mpr

private theorem far_near (h : z.Crown) (b : z ∈ dawn.b.Far 2) :
    ∀ᶠ y in nhdsZ z, y ∈ dawn.b.Far (dawn.aperture+1) := by
  change ∀ᶠ y in nhdsZ z, y ∈ dawn.b.Far (-3+1)
  rcases b with ⟨⟨l, u⟩, a, c, r, p⟩
  have i := HolAt.id (x:=z)
  have t := (i.snd.snd.apply 0).neg
  have s : 0 < dawn.b.scale := dawn.scale.symm ▸ standard_scale.s_pos
  simp only [Booth.Far, mem_ofPred, mem_Icc, eventually_and]
  exact ⟨⟨stay (.const _) t (by karith [l]), stay t (.const _) (by karith [u])⟩,
    stay_abs (i.snd.fst.apply _) (.const _) (by karith [a]),
    stay (.const _) h.holAt_c (by karith [c]),
    stay_abs ((i.snd.fst.apply _).sub (.const _)) (.const _) (by karith [r, s]),
    stay_abs (i.snd.snd.apply _) ((HolAt.const _).mul h.holAt_I)
      (by karith [p, mul_pos s h.I_pos])⟩

theorem far (g : standard.Deck z) {e} (a : e ≤ 2) : k.target z ∈ dawn.b.Far e :=
  dawn.out_far (dawn.ships.seat g) a

theorem proj_reg (g : standard.Deck z) : HolAt proj (k.target z) := by
  obtain ⟨r, h⟩ := mem_nhdsZ.mp (far_near (dawn.ships.target_crown g) (far g le_rfl))
  have v : HolAt (fun y => proj y - y) (k.target z) := by
    refine ⟨max r standard.w, fun x a m => dawn.form.proj_reg.arc
      ⟨⟨a, fun t ht => ?_⟩, fun _ i => h (disc_anti (le_max_left ..) (m i))⟩⟩
    have d : x t ∈ disc standard.w (x 0) := by
      apply mem_disc.mpr
      rw [← sub_sub_sub_cancel_right _ _ (k.target z)]
      exact ((mem_disc.mp (m ht)).sub (mem_disc.mp (m zero_mem_delta))).mono (le_max_right ..)
    have i := Port.Mist.disc standard_scale d
    unfold Port.Mist at i
    rw [wait, w, show standard.azimuth = s 271 from one_mul _] at i
    exact i
  simpa only [sub_add_cancel] using v.add HolAt.id

structure Pass (z : TS K) : Prop where
  deep : standard.Deep z
  incl : 0.2 < z.c

theorem Pass.near (h : Pass z) : ∀ᶠ y in nhdsZ z, Pass y :=
  ((h.deep.eventually standard_scale).and (Soundings.near_pos
    (h.deep.deck.crown.holAt_c.sub (.const _)) (sub_pos.mpr h.incl))).mono
    fun _ g => ⟨g.1, sub_pos.mp g.2⟩

namespace Pass
variable (h : Pass z)
include h

theorem projected : proj (k.target z) = k.old z := by
  have d := h.deep.deck
  have g := dawn.ships.seat d
  have s : k.old z ∈ dawn.b.Shore (dawn.aperture+2) :=
    dawn.old_shore g (show -3+(2:K) ≤ _ by karith)
  have i : z.c-0.00001 ≤ (k.old z).c := (dawn.mixed_c g).1
  rw [← dawn.ships.cast d, TS.castTo, Voyage.grad_high _ (dawn.ships.cabin d).chest.crown
    (by karith [i, h.incl])]
  exact (dawn.form.left_inv _ s).2

theorem lat : |(proj (k.target z)).2.1 2| < 1.6 := by
  rw [h.projected]
  exact ((dawn.ships.cabin h.deep.deck).chest.lat).trans_lt (by karith)

theorem boost : HolAt (fun y => helm.boost ((proj y).2.1 2)) (k.target z) :=
  let l := (proj_reg h.deep.deck).snd.fst.apply 2
  (HolAt.comp ⟨_, dawn.kit.holη _⟩ l).congr ((stay_abs l (.const 2)
    (by karith [h.lat])).mono fun _ m => (dawn.boost m).symm)

theorem reg : HolAt reach (k.target z) :=
  ((((proj_reg h.deep.deck).snd.fst.apply 1).add h.boost).sub (.const _)).div (.const _)
    (dawn.scale.symm ▸ standard_scale.s_pos.ne')

theorem matched : k.mark standard z = reach (k.target z) := by
  have e : helm.boost ((proj (k.target z)).2.1 2) = k.η ((proj (k.target z)).2.1 2) :=
    dawn.boost (by karith [h.lat])
  rw [reach, Booth.reach, e, h.projected, show helm.scale = standard.s from dawn.scale]
  change _ = (_ - k.η (k.lens.x z 2) + k.η (k.lens.x z 2) -3)/_
  rw [sub_add_cancel]
  rfl

end Pass

/-! ## Tangents have price zero -/

theorem I_reg (g : z.Crown) : Hol TS.I (disc 0 z) :=
  TS.fringe_I.hol TS.cozy_daylight g

theorem X_reg (g : standard.Deep z) : Hol k.lens.X (disc width z) := by
  have h : Hol k.lens.ham (disc width z) := by
    apply ((I_reg g.deck.crown).mono (disc_anti Crest.width_pos.le)).mul
    rw [← w]
    intro x a m
    have i := Port.Spray.swell a (fun _ t => Port.Mist.disc standard_scale (m t))
    exact dawn.kit.feed i fun _ t => g (Port.Mist.disc standard_scale (m t))
  exact (Hol.const _).pair
    ((hol_pi_iff.mpr fun _ => h.hol_difZ_const (.disc ..) _).pair
      (hol_pi_iff.mpr fun _ => h.hol_difZ_const (.disc ..) _).neg)

theorem U_cost (g : z.Crown) : Price 0 z.U :=
  let b := (grad_cost (I_reg g) (fun _ a => (g.near a).I_exact.price) mem_disc_self).mono
    (show (0:ℝ) ≤ _ by karith)
  Price.pair .zero (.pair b.snd.snd b.snd.fst.neg)

omit [Bridge] in
theorem Z_cost : Price 0 (TS.Z : TS K) :=
  .pair .zero (.pair (TS.three .one .zero .zero) (TS.three .zero .zero .zero))

theorem X_cost (g : standard.Deck z) : Price 0 (k.lens.X z) := by
  rw [(dawn.kit.spins g).eq g.crown]
  have t : Price 0 (TS.tick : TS K) := .pair .one .zero
  have c : Price 0 z.c := Price.one.of_le g.crown.c_pos.le g.crown.c_le
  have f : Price 0 (k.freq (z.1, z.c)) :=
    price_of_diff ((dawn.freq_cost (q:=(z.1, z.c)) c).mono (by eprice []))
      (by kgrow [weight_bounds.1, weight_bounds.2])
  have a : Price 0 (k.lens.speed (z.1, z.c)) :=
    (dawn.speed_cost (Kit.elbow g.band)).mono (by eprice [])
  rw [one_smul]
  exact t.add ((((f.add ((c.mul a).mono (by karith))).smul (U_cost g.crown)).add
    (a.smul Z_cost)).mono (by karith))

def τ (z) := (k.target z).1
def ebb (z) := τ z - z.1/k.a
def tide := k.lens.transport τ

theorem ebb_cost (g : standard.Deck z) : Price (2*T.hVal) (ebb z) := by
  change Price _ (z.1/k.a + _ - z.1/k.a)
  rw [add_sub_cancel_left]
  exact (feeMove (dawn.ships.seat g)).fst

theorem target_sub {y} (g : standard.Deep z) (m : y ∈ disc width z) :
    Price width (k.target y - k.target z) := by
  have d := (deep_disc g m).deck
  have p := (mem_disc.mp m).price
  have w : (width : ℝ) ≤ 2*T.hVal := by unfold width; eprice []
  apply Price.pair
  · change Price width (τ y-τ z)
    exact (((ebb_cost d).mono w).sub_trans
      ((dawn.kit.high_div (mem_disc.mp m).fst).price)).sub_trans
      ((ebb_cost g.deck).mono w).sub_symm
  have i : Price width (y.west.2-z.west.2) := by
    have py : Low 0 (C y) := d.crown.unit.low.neg
    have pz : Low 0 (C z) := g.deck.crown.unit.low.neg
    have r : Price width (C z-C y) := by
      rw [C, C, neg_sub_neg]
      exact p.snd.snd 0
    have s : Price width ((C y)⁻¹ - (C z)⁻¹) := by
      rw [inv_sub_inv py.ne_zero pz.ne_zero]; kgrow [py, pz, r]
    refine Price.pair p.snd.fst ?_
    change Price width ((C y)⁻¹ • _ - (C z)⁻¹ • _)
    apply Price.sub_trans (b:=(C y)⁻¹ • z.2.2)
    · rw [← smul_sub]
      exact (py.inv.smul p.snd.snd).mono (by karith)
    rw [← sub_smul]
    exact (s.smul (g.deck.well sound).mom).mono (by karith)
  change Price width ((dawn.k.out (k.sit y)).2 - (dawn.k.out (k.sit z)).2)
  rw [dawn.sail, dawn.sail, add_sub_add_comm]
  refine ((((dawn.slip (dawn.ships.seat d)).snd.mono w).sub_trans i).sub_trans
    ((dawn.slip (dawn.ships.seat g.deck)).snd.mono w).sub_symm).add ?_
  have b : Price width (-(k.b*y.1) - -(k.b*z.1)) := by
    rw [neg_sub_neg, ← mul_sub]
    exact (dawn.kit.feeB.mul p.fst.sub_symm).mono
      (by rw [show standard.dw=1 from rfl]; eprice [])
  exact Price.pair (TS.three b (by change Price width ((0:K)-0); rw [sub_self]; exact .zero)
    (by change Price width ((0:K)-0); rw [sub_self]; exact .zero))
      (show Price width ((0:KV 3)-0) by rw [sub_self]; exact .zero)

theorem trajectory (g : standard.Deep z) : Hol k.target (disc width z) :=
  (dawn.ships.hol_target g).mono (by rw [← w]; exact fun _ => Port.Mist.disc standard_scale)

theorem target_cost (g : standard.Deep z) {v} (b : Price 0 v) : Price 0 (difZ k.target z v) := by
  have t := ((trajectory g).sub (.const _)).price_difZ_disc (fun _ => target_sub g) mem_disc_self b
  rw [(dawn.ships.at_target g).difZ_sub (.const _), difZ_const, sub_zero] at t
  exact t.mono (by karith)

theorem τ_cost (g : standard.Deep z) :
    Price (2*T.hVal-width) (tide z-1/k.a) := by
  have i : HolAt τ z := ⟨_, (trajectory g).fst⟩
  let u := k.lens.X z
  have d : HasDifZ (fun y => y.1/k.a) z u (1/k.a) := by
    change HasDifZ (fun y => y.1/k.a) z u (u.1/k.a)
    simp only [div_eq_mul_inv]
    exact ((HasDifZ.id.fst).mul (.const _)).congr_value (by simp)
  have e : Hol ebb (disc width z) := by
    unfold ebb
    simp only [div_eq_mul_inv]
    exact (trajectory g).fst.sub (Hol.id.fst.mul (.const _))
  rw [← show difZ ebb z u = tide z-1/k.a from ((i.hasDifZ u).sub d).difZ]
  exact (e.price_difZ_disc (fun _ h => ebb_cost (deep_disc g h).deck) mem_disc_self
    (X_cost g.deck)).mono (by karith)

theorem tide_reg (g : standard.Deep z) : Hol tide (disc width z) :=
  (((trajectory g).fst.hol_difZ (.disc ..)).comp (Hol.id.pair (X_reg g)) (fun _ i => ⟨i, trivial⟩))

theorem tide_unit (g : standard.Deep z) : ExactPrice 0 (tide z) :=
  let i := τ_cost g
  have a : ExactPrice 0 k.a := dawn.kit.feeA
  by unfold width at i; kgrow [i, a]

theorem tide_dif (g : standard.Deep z) : Price (s 295) (k.lens.transport tide z) := by
  have t := ((tide_reg g).sub (.const _)).price_difZ_disc (fun _ m => τ_cost (deep_disc g m))
    mem_disc_self (X_cost g.deck)
  rw [((tide_reg g).at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero] at t
  exact t.mono (by unfold width; eprice [])

/-! ## Transport calculation -/

namespace Pass
variable (h : Pass z)
include h

theorem agree_freq :
    k.f =ᶠ[nhdsZ ((k.target z).1, z.c)] helm.freq :=
  mem_nhdsZ.mpr ⟨0, fun q a => k.f_high (by
    have e := (Future.nudge (mem_disc.mp a).snd).1
    dsimp only at e; karith [e, h.incl])⟩

theorem push :
    difZ k.target z (k.lens.X z) = tide z • helm.orbit (k.target z) := by
  have t : tide z = (difZ k.target z (k.lens.X z)).1 :=
    ((dawn.ships.at_target h.deep).hasDifZ _).fst.difZ
  rw [t]
  exact dawn.ships.flow h.deep h.agree_freq

theorem transport :
    k.lens.transport (k.mark standard) z = tide z * speed (k.target z) := by
  rw [Lens.transport, difZ_congr (h.near.mono fun _ g => g.matched),
      h.reg.difZ_comp (dawn.ships.at_target h.deep), h.push, h.reg.difZ_dir_smul]
  rfl

theorem orbit_reg : HolAt helm.orbit (k.target z) := by
  let i := HolAt.id (x:=k.target z)
  let g := dawn.ships.target_crown h.deep.deck
  let t := i.fst.pair g.holAt_c
  have f : HolAt helm.freq ((k.target z).1, (k.target z).c) := by
    rw [dawn.ships.target_c h.deep.deck]
    exact (dawn.kit.at_f (q:=((k.target z).1, z.c)) (Kit.elbow h.deep.deck.band) _).congr h.agree_freq
  let y := alongZ t ((f.holAt_difZ_const (0, 1)).neg)
  let a := holAt_grad g.holAt_I
  have u : HolAt TS.U (k.target z) :=
    (HolAt.const _).pair (a.snd.snd.pair a.snd.fst.neg)
  let v := alongZ t f
  exact ((HolAt.const _).add ((v.add (g.holAt_c.mul y)).smul u)).add (y.smul (.const _))

theorem speed_reg : HolAt speed (k.target z) :=
  let s := alongZ (HolAt.id.pair h.orbit_reg) (h.reg.holAt_difZ _)
  s

theorem accel :
    k.lens.transport (k.lens.transport (k.mark standard)) z =
      k.lens.transport tide z * speed (k.target z) +
      tide z*(tide z*difZ speed (k.target z) (helm.orbit (k.target z))) := by
  have t : HolAt tide z := ⟨_, tide_reg h.deep⟩
  let i := dawn.ships.at_target h.deep
  rw [Lens.transport, difZ_congr (h.near.mono fun _ g => g.transport),
      t.difZ_mul (h.speed_reg.comp i), h.speed_reg.difZ_comp i, h.push, h.speed_reg.difZ_dir_smul]
  rfl

end Pass

theorem quiet (g : standard.Deck z) (a b) :
    Price (smooth - T.sVal) (k.mark standard (z+TS.slide a b)-k.mark standard z) := by
  have d := (dawn.variable_base g a b).snd.fst 1
  change Price _ (k.lens.x (z+TS.slide a b) 1 - (z.2.1 1+0)-(k.lens.x z 1-z.2.1 1)) at d
  rw [add_zero, sub_sub_sub_cancel_right] at d
  rw [mark, mark, ← sub_div, sub_sub_sub_cancel_right, standard_s]
  exact d.div (by kgrow [])

theorem drift (g : standard.Deep z) {v} (h : Price 0 v)
    (e : ∀ t : K, ∃ a b, t • v = TS.slide a b) :
    Price hush (difZ (k.mark standard) z v) := by
  have m : Hol (k.mark standard) (disc width z) := by
    unfold mark
    simp only [div_eq_mul_inv]
    exact (((dawn.hol_base g).snd.fst.apply 1).sub (.const _)).mul (.const _)
  have n : Hol (fun t : K => k.mark standard (z+t • v)) (disc width 0) := by
    apply m.comp ((Hol.const z).add (Hol.id.smul (.const v)))
    intro t i
    have a := mem_disc.mp i
    rw [sub_zero] at a
    rw [mem_disc, add_sub_cancel_left]
    exact (a.smul_price h).mono (by karith)
  have q (t : K) : Price (smooth - T.sVal) (k.mark standard (z+t • v)-k.mark standard z) := by
    obtain ⟨_, _, r⟩ := e t
    rw [r]
    exact quiet g.deck ..
  have r := (n.sub (.const _)).price_difZ_disc (fun t _ => q t) mem_disc_self Price.one
  rw [(n.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero, difZ_line] at r
  exact r.mono (by unfold hush width; eprice [])

/-! ## Crossing aperture -/

section
variable (g : z ∈ standard.arcFoot)
include g

theorem pass : Pass z :=
  ⟨standard_scale.deep g.1, by karith [g.2.2.1]⟩

theorem belt : k.target z ∈ helm.belt :=
  ⟨far (pass g).deep.deck (by karith), k.target_foot g.2.1⟩

theorem close : CloseAt helm proj (k.target z) :=
  Orb.Clip.now _ (belt g)

theorem label : (k.target z).c = z.c :=
  dawn.ships.target_c (pass g).deep.deck

theorem sector : (k.target z).c ∈ Icc 0.07 0.4 := by
  rw [label g]
  exact ⟨by karith [g.2.2.1], by karith [g.2.2.2]⟩

theorem flat {v : TS K} (e : v.2.2 1 = 0) : (difZ k.target z v).2.2 1 = 0 := by
  let h := (pass g).deep
  have i := HasDifZ.id (x:=z) (v:=v)
  have p := i.snd.snd
  have r := ((dawn.ships.at_target h).hasDifZ v).snd.snd.apply 1
  rw [show (fun y => (k.target y).2.2 1) = _ from funext (k.target_radial)] at r
  rw [r.uniq ((((p.apply 0).neg).inv h.deck.Cpos.ne').mul (p.apply 1)),
      e, (TS.foot_eq.mp g.2.1).2, mul_zero, mul_zero, add_zero]

theorem first {v : TS K} (a : Price 0 v) (r : v.2.1 1 = 0) (p : v.2.2 1 = 0) :
    Price (s 292) (difZ (fun y => k.mark standard y-y.c) z v) := by
  have h := pass g
  let f := reach - TS.c
  have b : HolAt f (k.target z) := h.reg.sub (dawn.ships.target_crown h.deep.deck).holAt_c
  have m : (fun y => k.mark standard y-y.c) =ᶠ[nhdsZ z] fun y => f (k.target y) :=
    h.near.mono fun _ i => by dsimp only; rw [i.matched, ← dawn.ships.target_c i.deep.deck]; rfl
  rw [difZ_congr m, b.difZ_comp (dawn.ships.at_target h.deep)]
  exact (close g).tan (sector g) _ (target_cost h.deep a)
    ((dawn.ships.d_radial h.deep v).trans r) (flat g p)

theorem speed_cost : Price (s 292) (speed (k.target z)) := by
  let h := pass g
  let s := dawn.kit.spins h.deep.deck
  have t := first g (X_cost h.deep.deck) s.radial s.pr
  have m : HolAt (k.mark standard) z :=
    (h.reg.comp (dawn.ships.at_target h.deep)).congr (h.near.mono fun _ i => i.matched.symm)
  rw [m.difZ_sub h.deep.deck.crown.holAt_c, s.dc h.deep.deck.crown, sub_zero,
    ← Lens.transport, h.transport] at t
  have a := tide_unit h.deep
  kgrow [t, a]

theorem fine : Fine standard k z := by
  have h := pass g
  have d := h.deep
  have i : (quietude:ℝ) < hush := by unfold quietude hush; eprice []
  have j : (s 290:ℝ) < s 292 := by eprice []
  unfold Fine
  rw [standard_pow, standard_pow]
  refine ⟨?_, fun _ m a b =>
    ((first g (Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) m)) a b).high j).abs_lt_mon,
    ?_, ?_⟩
  · have t : Price 0 ((1, 0, 0) : TS K) := .pair .one .zero
    have a : Price 0 ((0, vec3 1 0 0, 0):TS K) := .pair .zero (.pair (TS.three .one .zero .zero) .zero)
    refine lt_of_le_of_lt (le_abs_self _) ((((drift d t ?_).abs.add
        (drift d a ?_).abs).high i).abs_lt_mon)
    · intro x
      exact ⟨x*1, 0, Prod.ext rfl (Prod.ext (funext (TS.three
        (mul_zero _) (mul_zero _) (mul_zero _))) (smul_zero _))⟩

    · intro x
      refine ⟨x*0, x*1, ?_⟩
      refine Prod.ext rfl (Prod.ext (funext (TS.three rfl (mul_zero _) (mul_zero _))) (smul_zero _))
  · rw [h.accel]
    have a : Price (s 292) (difZ speed (k.target z) (helm.orbit (k.target z))) :=
      (close g).accel (sector g)
    kgrow [a, tide_unit d, tide_dif d, speed_cost g]
  · intro e
    rw [h.transport]
    have a : Price hush (speed (k.target z)) :=
      (close g).speed (sector g) (by rw [h.projected]; exact e)
    exact (((tide_unit d).price.mul a).high (by rwa [zero_add])).abs_lt_mon

/-! ## Gap -/

variable (e : k.lens.x z 2 = 0)
include e

theorem baseline :
    k.shift (k.lens.x z 1, k.lens.x z 2) = 0 := by
  rw [e]
  have b : (k.lens.x z 1 - 3)/standard.s ∈ Icc 0.05 1.05 :=
    ((dawn.ships.seat (pass g).deep.deck).shallow dawn.kit).2
  apply Tack.Tied.baseline
  exact ⟨show |(0:K)| ≤ _ by rw [abs_zero]; karith,
    le_trans (by karith) b.1, b.2.trans (by karith)⟩

theorem hour : (k.target z).1 = z.1/k.a := by
  change _ + (k.shift (k.lens.x z 1, k.lens.x z 2)).1 = _
  rw [baseline g e]
  exact add_zero _

theorem cut : helm.CutAt proj (z.1/k.a) z.c (k.lens.x z 0 - k.b*z.1) (k.target z) := by
  refine ⟨belt g, hour g e, label g, ?_, ?_⟩
  · rw [(pass g).projected]
    change _ + (k.shift (k.lens.x z 1, k.lens.x z 2)).2 = _
    rw [baseline g e]
    exact add_zero _
  rw [(pass g).projected]
  exact e

theorem angle : (k.target z).2.2 = z.west.2.2 := by
  change (dawn.bearing (k.sit z)).2.2 = _
  change (z.west.rotor (k.beta z (k.target z).1) (k.gamma z (k.target z).1)).2.2 = _
  rw [hour g e, Helm.beta, Helm.gamma, clocks, Wind.span_zero, Wind.span_zero, mul_zero, add_zero,
    (pass g).deep.deck.belt.crown.rotor_zero]

theorem through : z.2.2 2 ≠ 0 := by
  intro n
  have d := (pass g).deep.deck
  have r := d.crown.circle
  rw [TS.v, n, mul_zero, zero_div] at r
  have y : |z.u| ≤ 0.1 := by
    apply (K.abs_sin_le_abs _).trans
    change z.2.1 2 + 0 + k.fix z 2 = 0 at e
    rw [add_zero] at e
    rw [eq_neg_of_add_eq_zero_left e, abs_neg]
    exact ((dawn.ships.seat d).small sound 2).trans (by karith [sound.small])
  karith [r, pow_le_pow_left₀ d.crown.c_pos.le g.2.2.2 2, sq_le_sq.mpr (y.trans (le_abs_self _))]

end

theorem local_gap {u v} (a : u ∈ standard.arcFoot) (b : v ∈ standard.arcFoot)
    (d : k.Duo u v) :
    |k.mark standard u-k.mark standard v| < standard.cutgap ∧
      (|Keel.size * (u.1/k.a-Marked.t₀)| ≤ mon (s 350) →
        |k.lens.x u 0 - k.b*u.1 - Marked.φ₀| ≤ 0.01 →
          k.mark standard u + 0.0001*standard.cutgap < k.mark standard v) := by
  obtain ⟨i, j, l, r, c, t, h⟩ := d
  have y : 0 < (k.target u).2.2 2 := by
    rw [angle a i]; exact mul_pos (inv_pos.mpr (pass a).deep.deck.Cpos)
      (l.lt_of_ne (through a i).symm)
  have n : (k.target v).2.2 2 < 0 := by
    rw [angle b j]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (pass b).deep.deck.Cpos)
      (r.lt_of_ne (through b j))
  have e : u.c ∈ Icc 0.238 0.242 := ⟨by karith [a.2.2.1], by karith [a.2.2.2]⟩
  have f := cut b j
  rw [← t, ← c, ← h] at f
  obtain ⟨p, q⟩ := Marked.splits _ _ _ e _ _ (cut a i) f y n
  rw [(pass a).matched, (pass b).matched]
  refine ⟨p.trans_lt (by karith [sound.cutgap_pos]), fun g m =>
    lt_sub_iff_add_lt.mp ((q ?_ m).trans ?_)⟩
  · rwa [← dawn.m] at g
  · exact sub_lt_sub_left (by karith [sound.cutgap_pos]) _

theorem patch : standard.patch=Marked.focus := (Reads.rep Marked.focus).ofZ_eq

end Trip.Dawn

/-! ## Sliding both encounters -/

section
variable [Zoom] {p : Port} {k : Helm K} {z u v : TS K} {a b : K}
omit [Bridge]

theorem arcFoot_slide (g : z ∈ p.arcFoot) (a b) : z+TS.slide a b ∈ p.arcFoot := by
  have d := TS.slide_drift a b
  exact ⟨Port.tube_slide g.1 d,
    by rw [TS.foot_eq, d.add_r, d.add_p]; exact TS.foot_eq.mp g.2.1,
    by rw [d.c_add]; exact g.2.2⟩

namespace Helm
omit [Request] [Design] [Block]

def CarriesX (k : Helm K) (z : TS K) (a b : K) :=
  k.lens.x (z+TS.slide a b) = k.lens.x z + vec3 b 0 0

namespace CarriesX

theorem mark_slide [Request] [Design] [Block] (h : CarriesX k z a b) :
    k.mark p (z+TS.slide a b)=k.mark p z := by
  rw [mark, h, mark, Pi.add_apply, vec3_1, add_zero]

theorem lat (h : CarriesX k z a b) :
    k.lens.x (z+TS.slide a b) 2 = k.lens.x z 2 := by
  rw [h]; exact add_zero _

theorem lon (h : CarriesX k z a b) :
    k.lens.x (z+TS.slide a b) 0 = k.lens.x z 0 + b := by rw [h]; rfl

end CarriesX

theorem Duo.slide (d : k.Duo u v) (i : CarriesX k u a b) (j : CarriesX k v a b) :
    k.Duo (u+TS.slide a b) (v+TS.slide a b) := by
  have t := TS.slide_drift a b
  rw [Duo, i.lat, j.lat, t.add_p, t.add_p, t.c_add, t.c_add, i.lon, j.lon,
    Prod.fst_add, Prod.fst_add, add_left_inj, add_left_inj]
  exact d

end Helm
end

namespace Trip.Dawn

theorem startup : Cherry standard k := by
  refine ⟨fun _ g => fine g, fun u a v b d => ⟨(local_gap a b d).1, fun w => ?_⟩⟩
  rw [Wedge, patch, standard_pow] at w
  obtain ⟨δ, t, l, j, i, q⟩ := Marked.refocus w.2 w.1
  have shift z (g : z ∈ standard.arcFoot) : k.CarriesX z δ (2*K.pi*j) := by
    have h := dawn.ships.shift_slide (pass g).deep.deck (Helm.calm (dawn.kit.fixed _ _ t i))
    have f := congrArg (fun y : TS K => y.2.1) h
    change k.lens.x _ - (z.2.1+vec3 _ 0 0) = k.lens.x z - z.2.1 at f
    unfold CarriesX
    rw [sub_eq_iff_eq_add.mp f, ← add_assoc, sub_add_cancel]
  have r := (local_gap (arcFoot_slide a ..) (arcFoot_slide b ..) (d.slide (shift u a) (shift v b))).2 l
  rw [(shift u a).lon, (shift u a).mark_slide, (shift v b).mark_slide] at r
  exact r q

end Trip.Dawn

open ZoomCalc.Cart

namespace Voyage
open scoped ZSignal

section

variable [Zoom] {p : Port} {k : Helm K} {u v z : TS K} {a b : K}

namespace Ocean
variable (H : Ocean p k)
include H

theorem carriesX (d : p.Deck z) (l : p.lattice a b) :
    k.CarriesX z a b := H.x_slide d l

theorem X_slide (d : p.Deep z) (l : p.lattice a b) :
    k.lens.X (z+TS.slide a b) = k.lens.X z := by
  have e := (d.eventually H.toScale).mono fun y g => H.ham_slide g.deck l
  simp only [Lens.X, gradTS, d_translate e]

theorem transport_slide (d : p.Deep z) (l : p.lattice a b)
    {f : TS K → K} (e : ∀ᶠ y in nhdsZ z, f (y+TS.slide a b)=f y) :
    k.lens.transport f (z+TS.slide a b) = k.lens.transport f z := by
  rw [Lens.transport, d_translate e, H.X_slide d l]
  rfl

theorem fine_slide (d : p.Deep z) (l : p.lattice a b) :
    Fine p k (z+TS.slide a b) ↔ Fine p k z := by
  have n := d.eventually H.toScale
  have e := n.mono fun y g => (H.carriesX g.deck l).mark_slide (p:=p)
  let sub y := k.mark p y - y.c
  have s : ∀ᶠ y in nhdsZ z, sub (y+TS.slide a b)=sub y :=
    e.mono fun _ h => by unfold sub; rw [h, (TS.slide_drift a b).c_add]
  have t := (n.and (eventually_eventually_nhdsZ e)).mono fun _ h => H.transport_slide h.1 l h.2
  have q := d_translate s
  unfold sub at q
  simp only [Fine, d_translate e, q, H.transport_slide d l t,
    H.transport_slide d l e, (H.carriesX d.deck l).lat]

theorem wedge_slide (l : p.lattice a b) (t φ) :
    Wedge p (t+a) (φ+b) ↔ Wedge p t φ := by
  obtain ⟨⟨i, h, rfl⟩, j, g, rfl⟩ := l
  have s : p.slow*p.step=2*K.pi := mul_div_cancel₀ _ H.slow_pos.ne'
  unfold Wedge
  rw [add_sub_right_comm φ, mul_comm _ j, K.cos_add_int_mul_two_pi _ g,
      mul_add, Port.period, mul_left_comm _ i, mul_left_comm _ p.multiple,
      s, ← mul_assoc i, add_sub_right_comm, K.cos_add_int_mul_two_pi _ (h.mul H.multiple_int)]

theorem split_slide (l : p.lattice a b) (f : p.Deck u) (g : p.Deck v) :
    Split p k (u+TS.slide a b) (v+TS.slide a b) ↔ Split p k u v := by
  have i := H.carriesX f l
  rw [Split, i.mark_slide, (H.carriesX g l).mark_slide, i.lon,
      show (u+TS.slide a b).1=u.1+a from rfl, H.wedge_slide l]
  rfl

theorem folds (f : p.Deck u) (ht : |u.1+a| ≤ p.period)
    (h : |k.lens.x u 0+b| ≤ 10) :
    size (u+TS.slide a b) ≤ p.limit := by
  apply H.box (f.slide (TS.slide_drift a b)) (ht.trans (by unfold Port.limit; karith [H.period_pos]))
  have n := abs_le.mp ((H.seat f).small H.toSound 0)
  change |u.2.1 0+0+(k.sit u).2 0+b| ≤ 10 at h
  change |u.2.1 0 + b| ≤ _
  exact abs_le.mpr ⟨by karith [(abs_le.mp h).1, n.2, H.small, H.limit_lo],
    by karith [(abs_le.mp h).2, n.1, H.small, H.limit_lo]⟩

theorem reduce (s : ∀ u v, size (u, v) ≤ p.limit → u ∈ p.arcFoot → v ∈ p.arcFoot →
      k.Duo u v → Split p k u v)
    (f : u ∈ p.arcFoot) (g : v ∈ p.arcFoot) (d : k.Duo u v) : Split p k u v := by
  have i := H.deck f.1
  have j := H.deck g.1
  obtain ⟨a, b, l, t, h⟩ := H.fold u.1 (k.lens.x u 0)
  have m := size_le_iff.mp (H.folds i t h)
  have r := d.2.2.2.2.2
  rw [r.1] at t
  rw [r.2] at h
  have n := size_le_iff.mp (H.folds j t h)
  refine (H.split_slide l i j).mp (s _ _ (size_le_iff.mpr ⟨m.1, ?_⟩)
    (arcFoot_slide f a b) (arcFoot_slide g a b) (d.slide (H.carriesX i l) (H.carriesX j l)))
  rintro (x|x)
  · exact m.2 x
  · exact n.2 x

end Ocean
end

/-! ## Transfer -/

theorem patch : Persists (fun p => Reads p.patch (p.atWorld Legacy.patch) ∧ Cart.size p.patch ≤ 10) := by
  apply (Persists.ev Marked.bound_raw).mono
  intro _ p h
  have m : Moderate ‖p.atWorld Legacy.patch‖ :=
    (Moderate.const 10).of_bound (.of_le (.of_forall (norm_nonneg _)) h)
  obtain ⟨_, r⟩ := m.exists_norm_value (A:=K × K)
  rw [Port.patch, r.ofZ_eq]
  exact ⟨r, r.size.le (.ofNat _) h⟩

def markR [UIdx] (x) := ((raw.lensR.base x).2.1 1 - 3)/photonWidth
def hamR [UIdx] (x : TS ℝ) := x.IR * raw.freqR (x.1, x.cR)
def XR [UIdx] (x : TS ℝ) : TS ℝ :=
  (1, (gradTSR hamR x).2.2, -(gradTSR hamR x).2.1)

section
variable [Zoom] {p : Port} {k : Helm K} (H : Ocean p k) {z : TS K}
include H

theorem Ocean.mark_draw (g : p.Deep z) : DrawsAt (k.mark p) (p.atWorld markR) z :=
  (((H.draw g).snd.fst.apply 1).sub (.const (.ofNat _))).div
    (.const H.reads_s) H.s_pos.ne'

theorem Ocean.X_draw (g : p.Deck z) : DrawsAt k.lens.X (p.atWorld XR) z :=
  have b : |z.c| ≤ 2 := by rw [abs_of_pos g.crown.c_pos]; karith [g.crown.c_le]
  have h : DrawsAt k.lens.ham (p.atWorld hamR) z :=
    (draw_I g.crown).mul (DrawsAt.comp (f:=fun y : TS K => (y.1, y.c))
      (H.draw_freq b) (DrawsAt.id.fst.pair (draw_c g.crown)))
  let s := drawGrad h
  DrawsAt.one.pair (s.snd.snd.pair s.snd.fst.neg)

end

omit [Bridge] in
theorem flash_arcFoot : ∃ s : Signal (TS ℝ), ∀ [Zoom] {p : Port}, p.Scale →
    ∀ {z} {x : Hy (TS ℝ)}, Reads z x → Flashes p (¬ z ∈ p.arcFoot) x s := by
  apply Exists.intro
  intro _ p hp z x r
  rw [Port.arcFoot, mem_ofPred, TS.foot_eq, mem_Icc]
  apply Flashes.not_and (Flash.tube.choose_spec hp r)
  intro g
  zsignal [r, (draw_c (hp.deck g).crown).reads r, readsScientific]

theorem flash_fine : ∃ s : Signal Unit, ∀ [Zoom] {p : Port} {k}, Ocean p k →
    Flashes p (∀ z ∈ p.arcFoot, Fine p k z) () s := by
  apply Exists.intro
  intro _ p k H
  have hp := H.toScale
  apply Flashes.window H.toSound
  · intro f z g
    have d := H.deep g.1
    obtain ⟨_, _, l, m⟩ := H.fold_TS d.deck
    exact (H.fine_slide d l).mp (f _ m (arcFoot_slide g ..))
  intro z x r
  apply Flashes.imp (Flashes.along Prod.snd (flash_arcFoot.choose_spec hp r))
  intro g
  have d := H.deep g.1
  have m := H.mark_draw d
  apply Flashes.both
  · have t := m.reads_difZ r (.pair .one .zero)
    have a : Reads (vec3 (1:K) 0 0) (vec3 1 0 0) := TS.three .one .zero .zero
    have u := m.reads_difZ r (.pair .zero (.pair a .zero))
    zsignal [t, u, hp.reads_pow]
  intro _
  apply Flashes.both
  · apply Flashes.window H.toSound
    · exact fun e v b => e v (b.trans (by karith [H.limit_lo])) b
    intro v _ rv
    zsignal [rv.size, rv, (m.sub (draw_c d.deck.crown)).reads_difZ r rv, hp.reads_pow]
  intro _
  have i := H.X_draw d.deck
  have a := m.difZ_apply i
  unfold Lens.transport Lens.x
  zsignal [a.reads r, (a.difZ_apply i).reads r, (H.draw d).reads r, hp.reads_pow]

variable [Shed.Commission]

theorem cherry : Across Cherry := by
  apply sustain Trip.Dawn.startup
  apply (ocean.and (across patch)).mono
  intro _ p k m
  have H := m.1
  have hp := H.toScale
  apply Flashes.both (flash_fine.choose_spec H)
  intro _
  have e : (∀ u ∈ p.arcFoot, ∀ v ∈ p.arcFoot, k.Duo u v → Split p k u v) ↔
      ∀ t : TS K × TS K, t.1 ∈ p.arcFoot → t.2 ∈ p.arcFoot →
        k.Duo t.1 t.2 → Split p k t.1 t.2 :=
    ⟨fun f _ a => f _ a _, fun f u a v => f (u, v) a⟩
  rw [e]
  apply Flashes.window H.toSound
  · intro f t a b d
    exact H.reduce (fun u v => f (u, v)) a b d
  intro t x r
  apply Flashes.imp (Flashes.along (z:=((), x)) (fun z => z.2.1) (flash_arcFoot.choose_spec hp r.fst))
  intro a
  apply Flashes.imp (Flashes.along (z:=((), x)) (fun z => z.2.2) (flash_arcFoot.choose_spec hp r.snd))
  intro b
  have i := H.deep a.1
  have j := H.deep b.1
  unfold Duo Split Wedge Lens.x
  zsignal [r, (H.draw i).reads r.fst, (H.draw j).reads r.snd,
    (draw_c i.deck.crown).reads r.fst, (draw_c j.deck.crown).reads r.snd,
    (H.mark_draw i).reads r.fst, (H.mark_draw j).reads r.snd,
    H.reads_cutgap, H.reads_slow, hp.reads_pow, m.2.1, readsScientific]

/-! ## Putting together the optical legacy -/

section

structure Batch [Zoom] (p : Port) (k : Helm K) : Prop extends InTow p k where
  cherry : Cherry p k
  charted : p.lens.Charted p (sheet p) p.edge
  patch : Reads p.patch (p.atWorld Legacy.patch) ∧ Cart.size p.patch ≤ 10

theorem batch : Across Batch :=
  (((inTow.and cherry).and charted).and (across patch)).mono
    fun _ _ i => ⟨i.1.1.1, i.1.1.2, i.1.2, i.2⟩

namespace Batch

omit [Shed.Commission]

variable [Zoom] {p : Port} {k : Helm K} {z u v : TS K}
variable (H : Batch p k)
include H

theorem R_eq (d : p.Deep z) : p.R z = k.mark p z := by rw [Port.R, H.sound.x_eq d]; rfl

theorem nearby (g : z ∈ p.arcFoot) :
    p.R =ᶠ[nhdsZ z] k.mark p :=
  ((H.deep g.1).eventually H.toScale).mono fun _ => H.R_eq

theorem tr (d : p.Deep z) :
    p.lens.transport p.R z = k.lens.transport (k.mark p) z := by
  rw [Lens.transport, difZ_congr ((d.eventually H.toScale).mono fun _ => H.R_eq), H.sound.X_eq d]
  rfl

theorem split_here (b : p.Pair u v) :
    |p.R u-p.R v| ≤ p.cutgap ∧
    (p.Favorable u → p.R u + 0.0001*p.cutgap < p.R v) := by
  obtain ⟨a, b, i, j, _, _, m, n, c, t, e⟩ := b
  have d := H.deep a.1
  have f := H.deep b.1
  rw [Port.Equator, H.sound.x_eq d] at i
  rw [Port.Equator, H.sound.x_eq f] at j
  rw [H.sound.x_eq d, H.sound.x_eq f] at e
  rw [H.R_eq d, H.R_eq f, Port.Favorable, H.sound.x_eq d]
  have r := H.cherry.2 _ a _ b ⟨i, j, m.le, n.le, c, t, e⟩
  exact ⟨r.1.le, r.2⟩

theorem optic : p.OpticSafe where
  worthy := H.worthy
  charted := H.charted
  base_model := H.models_base
  freq_model := H.models_freq
  freq_tame := H.tame_freq
  patch_read := H.patch.1
  patch_bound := H.patch.2
  freq_variation _ := H.freq_variation
  variation _ := H.variation
  freq_low _ := H.freq_low
  low _ := H.low
  drift z g := by
    rw [difZ_congr (H.nearby g), difZ_congr (H.nearby g)]
    exact (H.cherry.1 _ g).1.le
  first z g v i r l := by
    have e : (fun y => p.R y - y.c) =ᶠ[nhdsZ z] fun y => k.mark p y-y.c :=
      (H.nearby g).mono fun _ t => by dsimp only; rw [t]
    rw [difZ_congr e]
    exact ((H.cherry.1 _ g).2.1 v i r l).le
  second z g := by
    have d := H.deep g.1
    rw [Lens.transport, difZ_congr ((d.eventually H.toScale).mono fun _ => H.tr), H.sound.X_eq d]
    exact (H.cherry.1 _ g).2.2.1.le
  crossing z g e := by
    have d := H.deep g.1
    rw [Port.Equator, H.sound.x_eq d] at e
    rw [H.tr d]
    exact ((H.cherry.1 _ g).2.2.2 e).le
  split _ _ d := (H.split_here d).1
  gap_sign _ _ d := (H.split_here d).2

end Batch
end

theorem passage : Persists (fun p => p.OpticSafe ∧ p.Recorded) :=
  (Across.persists (batch.mono fun _ _ h => ⟨h.optic, h.recorded⟩))

theorem beginning : Legacy.Begin where
  real := Twist.real
  safe := passage.early.1
  worthy := stationary
  charted := OnKeel.charted Trip.day_keel
  freq := freq
  base := base
  lifts := Tack.Tied.lifts
  hol := Tack.Tied.clear
  symm := Tack.Tied.symm
  static_clear := Tack.Tied.static
  continuation := Tack.Tied.continuation

end Voyage

end

/-! ## Assembly -/

section
open G

variable [Request] [Design] [Block]
  [Bell] [AlmanacTables] [Morn] [Shed] [Tack] [Wave.Seat] [Screen.Beacon] [Outer] [Keel]
  [Aurora] [Aria] [Tor.Actual] [Orb.Chart] [Marked] [Donor] [Stores] [Morn.Ready] [Tuned]
  [OuterBeforeAPI] [Tack.Tied] [Aria.Sound] [Orb.Chart.OK] [Tor.Actual.OK] [Orb.Clip]
  [Donor.OK] [Rigged] [Shed.Commission]

attribute [local instance] Voyage.install

theorem begin_voyage : Legacy.Begin :=
  letI := takeBridge
  Voyage.beginning

theorem estate [Shed.Mature] : Estate :=
  letI := takeBridge
  ⟨Shed.Mature.stable.and Voyage.passage⟩

theorem keep_book : Legacy.Book :=
  letI := takeBridge
  ⟨Voyage.passage.early.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.begin_voyage
  SmoothBranching.ADS.Ext.Harbor.estate
  SmoothBranching.ADS.Ext.Harbor.keep_book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
