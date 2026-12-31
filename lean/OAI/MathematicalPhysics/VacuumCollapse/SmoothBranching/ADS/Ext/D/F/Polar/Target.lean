module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road.PolarRace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Drift

/-!
# Target kinematics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Payment site

Here we gather the hood-stable predicates for a payment.
-/

section
open ZoomCalc Spool Stress

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Analytic germ for payment. -/
abbrev patch (f : Gateway) (z : Place) := f.road.hood .regular z

/-- Core of a glider lane. -/
def Color (f : Gateway) (s : f.Stop) (z : Place) : Prop :=
  Price 0 (f.across s z.2.1)

/-- Hard leaf at work. -/
structure Pawn (f : Gateway) (l : f.Leaf) (z : Place) : Prop where
  act : active f z
  here : portico f l z

/-- Ticket for which the stress law applies here. -/
structure Call (t : Ticket f) (z : Place) : Prop where
  act : active f z
  here : t.here z.2.1
  live : Stress.live f f.c.wall t.label z

/-- Stop of the target slot. -/
def booth : Ticket f → f.Stop
  | .det j => j.1
  | .emit i _ => (f.port i).1

variable {z z' : Place} {s : f.Stop} {l : f.Leaf} {τ : f.Txn} {t : Ticket f}

theorem patch_self : z ∈ patch f z := Road.hood_self

theorem active_middle (m : f.Middle z.2.1) : active f z :=
  ⟨m.bed, m.range⟩

variable (u : f.Usable)
include u

theorem room : f.c.Room := u.valid.room

theorem range_fee :
    -(f.c.ω * 1e-12) ≤ f.c.annFee ∧ f.c.annFee ≤ f.c.ω * 1e-12 :=
  room u

theorem patch_back (g : z' ∈ patch f z) : z ∈ patch f z' :=
  (Road.hood_eq (room u) g).symm.subset patch_self

theorem active_move (a : active f z) (g : z' ∈ patch f z) : active f z' := by
  have m := Road.hood_radial g
  refine ⟨m.bed (room u) a.1, m.range (room u) a.2 ?_⟩
  change Low (f.c.ω * 0.3) (f.center / 2)
  have q : f.c.ω * 0.275 ≤ f.c.ω * 0.3 := by xpay f.c.y.pos []
  unfold Kiosk.center
  zprice [q]

theorem Pawn.move (a : Pawn f l z) (g : z' ∈ patch f z) : Pawn f l z' :=
  ⟨active_move u a.act g, u.won.tube_move le_rfl g.2 a.here.1,
    fun i h => (a.here.2 i h).move (Road.hood_gate (room u) g)⟩

theorem market_move (a : market f τ z) (g : z' ∈ patch f z) : market f τ z' :=
  ⟨u.won.cross_move g.2 a.1, fun i h => (a.2 i h).move (Road.hood_gate (room u) g)⟩

theorem Call.move (a : Call t z) (g : z' ∈ patch f z) : Call t z' where
  act := active_move u a.act g
  here := by
    cases t
    · trivial
    · exact Road.InHalf.move (room u) (Road.hood_radial g) a.here
  live := u.won.live_hood (room u) le_rfl g a.live

theorem glow_scale :
    ExactPrice f.c.glowWidth (f.c.b.a * f.c.penScale) := by
  rw [Chance.glowWidth, mul_comm 0.5, add_comm]
  exact u.valid.annFee_exact.mul (ExactPrice.mon _)

theorem color_iff :
    Color f s z ↔ Price f.c.glowWidth (z.2.1 - f.xSlot s) := by
  have p := glow_scale u
  unfold Color Kiosk.across
  constructor <;> intro h <;> zprice [h, p]

theorem Color.halo (c : Color f s z) : f.c.Halo (f.xSlot s) z.2.1 :=
  ((color_iff u).mp c).mono (by xpay f.c.y.pos [range_fee u])

theorem Color.act (c : Color f s z) : active f z :=
  active_middle (u.won.good.halo_middle (room u) (c.halo u))

theorem Color.move (c : Color f s z) (g : z' ∈ patch f z) : Color f s z' := by
  rw [color_iff u]
  have m := u.won.good.halo_middle (room u) (c.halo u)
  refine Price.sub_trans ?_ ((color_iff u).mp c)
  have h : Price (f.c.normalWidth f.center .regular z.2.1) _ :=
    Road.hood_radial g
  rw [m.transverse.regular] at h
  exact h.mono (Chance.glow_hi f.c).le

theorem Color.precise (c : Color f s z) (eq : f.stop τ = s) : f.Precise τ z.2.1 := by
  subst s
  exact ((color_iff u).mp c).mono (by xpay f.c.y.pos [range_fee u])

omit u in
theorem wall_pos (c : Chance) : 0 < c.wall :=
  c.m.pos (by decide +kernel)

theorem Color.cross (c : Color f s z) (eq : f.stop τ = s)
    (b : f.bell τ z.2.2 ≠ 0) : f.Cross τ z.2 := by
  intro i
  have g := u.won.braided z.1.1 z.2.1 z.2.2
  exact g.mono le_rfl (wall_pos f.c) (u.won.back (c.precise u eq) b i).1

theorem market_halo (m : market f τ z) : f.c.Halo (f.xSlot (f.stop τ)) z.2.1 :=
  (room u).beam_halo (u.won.exchange m.1).radial

theorem market_booth (m : market f τ z) (c : Color f s z) : f.stop τ = s :=
  u.won.good.halo_unique (room u) (market_halo u m) (c.halo u)

theorem market_act (m : market f τ z) : active f z :=
  active_middle (u.won.good.halo_middle (room u) (market_halo u m))

theorem market_pawn (m : market f τ z) (i) : Pawn f (τ,i) z :=
  ⟨market_act u m, market_portico m i⟩

theorem call_det {j : f.Glider} (c : Color f j.1 z) : Call (.det j) z :=
  ⟨c.act u, trivial, Road.live_primary _ 1 (wall_pos f.c) (c.halo u)⟩

omit u in
theorem Call.halo {j : f.Glider} (a : Call (.det j) z) : f.c.Halo (f.xSlot j.1) z.2.1 :=
  a.live.halo (j := j) (by simp [Ticket.label])

omit u in
theorem call_emit (j : f.Target) (n : Fin f.c.banner)
    (a : active f z) (b : f.road.InHalf (f.half j) z.2.1)
    (h : (f.front (f.carrier j)).Inner f.c (z.1.1,z.2.2)) :
    Call (.emit j n) z := by
  refine ⟨a, b, Road.live_note _ _ ?_ h⟩
  rw [Int.natAbs_natCast]
  refine n.isLt.trans_le ?_
  exact_mod_cast show (f.c.banner : ℝ) ≤ f.c.wall from by xpay []

omit u in
theorem active_glow (a : active f z) : f.GlowStage z :=
  a.1.price.mono (by change _ ≤ f.c.ω * _; xpay f.c.y.pos [])

omit u in
theorem active_rock (a : active f z) : z ∈ f.c.rock :=
  (show Price _ _ from active_glow a).mono (by xpay f.c.y.pos [])

theorem act_footprint {j : f.Carrier}
    (a : active f z) (h : (f.front j).Outer f.c (z.1.1,z.2.2)) :
    f.NoteStage j z :=
  (u.won.orchestra.valid j).footprint h (active_rock a)

theorem Call.stage {j : f.Target} {n} (a : Call (.emit j n) z) :
    f.NoteStage (f.carrier j) z :=
  act_footprint u a.act (a.live.outer (by simp [Ticket.label]; omega))

theorem Pawn.lift_off (p : Pawn f l z)
    (h : f.c.DeckY (z.2.2 - f.start l)) : ¬ Color f s z := by
  intro c
  have m := u.won.good.halo_middle (room u) (c.halo u)
  have t := (u.won.rays l).here le_rfl p.here.1
  apply t.turn
  have e := t.endpt
  rw [t.start h] at e
  rw [Arrow.foot, e]
  exact m.transverse

end

/-!
## Hard rays

Ray bridge, momentum speed through hoods and the improved speed at a payment.
-/

section
open ZoomCalc Spool Stress Geo Matrix RoadRates

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

omit [Request] [Design] [Forecast] in
theorem tail_mid (z : Place) : tailXY (mid z) = z.2 := rfl

omit [Request] [Design] [Forecast] in
theorem orient_exact (a : Bool) : ExactPrice 0 ((orient a : ℤ) : K) := by
  cases a <;> simp [orient] <;> zprice []

theorem nail_road (f : Gateway) (a : Bool) (l : f.Leaf) (z : Place) :
    nail f a l z = (orient a / f.c.brass : K) • f.road.momentum (.beam l 1) z := by
  rw [Road.momentum, Road.chirp_beam_one]; rfl

theorem rod_orient (f : Gateway) (a : Bool) (l : f.Leaf) (z : Place) :
    rod f a l z = (orient a : K) • rod f true l z := by
  rw [rod, rod, nail, nail, show orient true = 1 from rfl, Int.cast_one,
    ← mulVec_smul, smul_smul, ← mul_div_assoc, mul_one]

theorem baton_orient (f : Gateway) (a : Bool) (l : f.Leaf) (z : Place) :
    baton f a l z = (orient a : KC) • baton f true l z := by
  change cv _ = _
  rw [rod_orient, cv_smul, KC.ofK_intCast]
  rfl

variable {z : Place} {l : f.Leaf} {τ : f.Txn}
variable (u : f.Usable)
include u

theorem lens (a : active f z) : Lens (f.c.gp z) :=
  let h := active_rock a
  ⟨u.rig.rock.close h, u.rig.rock.gp.price h, u.rig.rock.gp_inv.price h⟩

theorem Pawn.bridge (p : Pawn f l z) (a) :
    nail f a l z = (orient a / f.c.brass : K) • (f.arrow l).chirp.momentum f.c (mid z) := by
  rw [nail_road, (u.rig.solo.beam p.here.1).bridge 1 (tail_mid z), one_smul]

variable [MeridianTheory]

theorem Pawn.ray (p : Pawn f l z) (a) :
    Ray (f.c.ω * 0.13) (f.c.gp z) (nail f a l z) := by
  let t := (f.arrow l).chirp.tempo f.c
  have ready := u.won.rays l
  have ht : ExactPrice 0 (t / f.c.brass) := ready.tempo
  have n : t ≠ 0 := (div_ne_zero_iff.mp ht.low.ne_zero).1
  have fee : ExactPrice 0 ((orient a : K) / f.c.brass * t) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    simpa only [zero_add] using (orient_exact a).mul ht
  have pilot := (ready.here le_rfl p.here.1).pilot _ (tail_mid z)
  have ray := Ray.of_heading (lens u p.act) fee pilot.heading pilot.null
  rw [Arrow.p, smul_smul, mul_inv_cancel_right₀ n] at ray
  rw [p.bridge u, mul_comm f.c.ω]
  exact ray

theorem Pawn.price (p : Pawn f l z) (a) : Price 0 (baton f a l z) :=
  fun i => ((p.ray u a).price (lens u p.act) (by xpay f.c.y.pos []) i).ofK

theorem parcel (m : market f τ z) :
    Parcel f τ (mid z) (fun i => nail f true (τ,i) z) where
  cross := m.1
  bridge i := by rw [(market_pawn u m i).bridge u]; simp [orient]
  ray i := (market_pawn u m i).ray u _
  total := by
    simp only [nail_road, orient, ↓reduceIte, Int.cast_one, one_div, ← Finset.smul_sum]
    have n := (ExactPrice.mon (-(f.c.ω * ADS.c 25))).inv
    exact (n.price.smul (u.rig.solo.cross m.1)).mono (by xpay f.c.y.pos [])

theorem paid (m : market f τ z) :
    Pole.Paid (acuity f.c) f.c.dWidth f.c.dSlope
      (fun i => baton f true (τ,i) z) (frameC (f.c.gp z))
      (third f τ) (fourth f τ) :=
  (parcel u m).paid u.won (lens u (market_act u m))

theorem baton_radial (m : market f τ z) (a i) :
    Price f.c.dWidth (baton f a (τ,i) z 2) := by
  have h : Price f.c.dWidth (rod f true (τ,i) z 2) :=
    (parcel u m).radial u.won (lens u (market_act u m)) i
  apply Price.ofK
  rw [rod_orient, Pi.smul_apply]
  exact ((orient_exact a).price.mul h).mono (zero_add _).ge

section
omit [MeridianTheory]

theorem Pawn.wide (p : Pawn f l z) (a) :
    Hol (baton f a l) (patch f z) := by
  have n : Hol (nail f a l) (patch f z) := by
    rw [funext (nail_road f a l)]
    exact (Hol.const _).smul (((u.rig.solo.beam p.here.1).wide 1).mono Road.hood_anti)
  have g : Hol (fun y => (f.c.gp y)⁻¹) (patch f z) :=
    (u.rig.rock.gp_inv.wide (active_rock p.act)).mono
      (fun _ h => ⟨Set.mem_univ _, Road.cell_flag (room u) h.2⟩)
  refine hol_pi_iff.mpr fun i => ?_
  have h : Hol (fun y => rod f a l y i) (patch f z) := by
    unfold rod mulVec dotProduct
    exact Hol.sum fun j _ => ((g.apply i).apply j).mul (n.apply j)
  exact h.linear (Algebra.linearMap K KC)

theorem lift_baton (a l) :
    LiftsOn (baton f a l) {z | Pawn f l z} := by
  have n : LiftsOn (nail f a l) {z | Pawn f l z} := by
    rw [funext (nail_road f a l)]
    apply (LiftsOn.const _).smul
    change LiftsOn ((fun p : f.Leaf × Place => f.road.momentum (.beam p.1 1) p.2) ∘
      (fun z => (l,z))) {z | Pawn f l z}
    apply u.rig.solo.beam_lift.comp
    · exact (LiftsOn.const l).pair .id
    · intro z h; exact (show Pawn f l z from h).here.1
  have h : LiftsOn (rod f a l) {z | Pawn f l z} :=
    (u.rig.rock.gp_inv.lifts.mono (fun _ h => active_rock h.act)).mulVec n
  exact LiftsOn.pi fun i => (h.apply i).ofK

abbrev haste (c : Chance) := 0.61 * c.ω
abbrev sprint (c : Chance) := (0.4 + 1.6 * κ) * c.ω

private theorem pocket_fee : Price (-f.c.η) (f.c.b.pocketUnit * f.c.b.red) :=
  (u.valid.unit_price.mul u.valid.red_exact.price).mono (by xpay f.c.y.pos [])

private theorem radial_cost :
    f.c.normalWidth f.center .regular z.2.1 ≤ sprint f.c + f.c.dWidth :=
  ((room u).normal_le ..).trans (by xpay f.c.y.pos [range_fee u])

private theorem angle_cost (a : active f z) :
    f.c.yWidth f.center z.2.1 ≤ sprint f.c :=
  (sub_le_sub_left (Chance.turn_bed (Kiosk.Middle.center f.toKiosk).bed a.1) f.c.loWidth).trans
    (by xpay f.c.y.pos [range_fee u])

theorem subdisc (a : active f z) : disc f.c.ω z ⊆ patch f z :=
  Road.hood_disc (show f.c.η ≤ _ by xpay f.c.y.pos [])
    ((radial_cost u).trans (by xpay f.c.y.pos []))
    ((angle_cost u a).trans (by xpay f.c.y.pos []))

variable [ArcTheory]

private theorem speed (p : Pawn f l z) (a : Bool)
    {d q : ℝ} (sd : sprint f.c ≤ d) (r : sprint f.c + f.c.dWidth ≤ d + q)
    (cost : ∀ y ∈ patch f z, Price 0 (baton f a l y))
    (rad : ∀ y ∈ patch f z, Price q (baton f a l y 2)) :
    Drift.Speed f.c (baton f a l) (patch f z) d := by
  intro v e hv hp y hy
  unfold Drift.drift dotProduct
  refine Price.sum fun i _ => ?_
  have b := Road.dp_price (r := f.road) (pocket_fee u) hv hp hy i
  by_cases e2 : i = 2
  · subst i
    refine ((rad y hy).mul b).mono ?_
    have w := (radial_cost (z := z) u).trans r
    change _ ≤ q + (e - f.c.normalWidth f.center .regular z.2.1)
    linarith only [w]
  · refine ((cost y hy i).mul b).mono ?_
    rw [zero_add]
    refine sub_le_sub_left (le_trans ?_ sd) _
    fin_cases i
    · change f.c.η + f.c.η ≤ _
      xpay f.c.y.pos []
    · change 0 ≤ _
      xpay f.c.y.pos []
    · exact (e2 rfl).elim
    · exact angle_cost u p.act

end
variable [ArcTheory]

theorem Pawn.hurried (p : Pawn f l z) (a : Bool) :
    Drift.Speed f.c (baton f a l) (patch f z) (haste f.c) :=
  speed u p a (q := 0) (by xpay f.c.y.pos []) (by xpay f.c.y.pos [])
    (fun _ hy => (p.move u hy).price u a) (fun _ hy => (p.move u hy).price u a 2)

theorem fast (m : market f τ z) (a i) :
    Drift.Speed f.c (baton f a (τ,i)) (patch f z) (sprint f.c) :=
  speed u (market_pawn u m i) a le_rfl le_rfl
    (fun _ hy => ((market_pawn u m i).move u hy).price u a)
    (fun _ hy => baton_radial u (market_move u m hy) a i)

end

/-!
## Freezing fields at a seat

Evaluate slowly varying geometry at a reference point or within a hood.
-/

section
open ZoomCalc Spool Stress

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Reference point in a station. -/
def point (f : Gateway) (s : f.Stop) (y : K) : Place := (0, f.xSlot s, y)

/-- Spatial proximity of two payment sites (up to deck). -/
structure Near (f : Gateway) (z z' : Place) : Prop where
  left : active f z
  right : active f z'
  depth : Price (f.c.ω * 0.1) (z.2.1 - z'.2.1)
  angle : ∃ d, f.c.DeckY d ∧ Price (f.c.ω * 0.1) (z.2.2 - (z'.2.2 + d))

/-- Intermediate spatial patch. -/
abbrev ground (f : Gateway) (z : Place) : Set Place :=
  Set.univ ×ˢ disc (0.02 * f.c.ω) z.2

variable {z z' : Place} (u : f.Usable)

theorem ground_glow (a : active f z) (g : z' ∈ ground f z) : f.GlowStage z' := by
  have h : Price (0.02 * f.c.ω) (z'.2.1 - z.2.1) := (mem_disc.mp g.2).price.fst
  unfold Gateway.GlowStage
  exact sub_add_cancel z'.2.1 z.2.1 ▸
    (h.mono (by xpay f.c.y.pos [])).add (active_glow a)

theorem ground_rock (a : active f z) (g : z' ∈ ground f z) : z' ∈ f.c.rock :=
  (show Price _ _ from ground_glow a g).mono (by xpay f.c.y.pos [])

theorem ground_flag :
    ground f z ⊆ Set.univ ×ˢ disc f.c.flagFee z.2 :=
  Set.prod_mono le_rfl (disc_anti (by xpay f.c.y.pos []))

theorem ground_note {i} (a : f.NoteStage i z) (g : z' ∈ ground f z) : f.NoteStage i z' :=
  Front.Footprint.move a (mem_disc.mp (ground_flag g).2).price

section
variable [ArcTheory]
  {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] {P : Place → V}

theorem chill {p : ℝ}
    (n : Near f z z')
    (still : ∀ w : Place, P (z.1, w.2) = P w)
    (wide : Hol P (ground f z))
    (cost : ∀ w ∈ ground f z, Price p (P w))
    (deck : ∀ ⦃d⦄, f.c.DeckY d → P (z' + (0,0,d)) = P z') :
    Couple (acuity f.c) p (P z) (P z') := by
  obtain ⟨d,hd,ad⟩ := n.angle
  have sub : disc (0.02 * f.c.ω) z ⊆ ground f z := by
    rw [disc_prod _ z]; exact Set.prod_mono (Set.subset_univ _) le_rfl
  rw [← deck hd, ← still (z' + (0,0,d))]
  apply Couple.symm
  apply Couple.freeze (q := f.c.ω * 0.1) (wide.mono sub) (fun w g => cost w (sub g)) _ (by xpay f.c.y.pos [])
  apply Price.sub_symm
  refine ⟨?_, ?_, ad⟩
  · change Price _ (z.1 - z.1)
    rw [sub_self]; exact Price.zero
  · change Price _ (_ - (z'.2.1 + 0))
    rw [add_zero]; exact n.depth

theorem Near.chilled {R : Type} [Reps V R] (n : Near f z z')
    (h : f.c.Stratum P)
    (still : ∀ w : Place, P (z.1,w.2) = P w) :
    Couple (acuity f.c) 0 (P z) (P z') :=
  chill n still ((h.wide (active_rock n.left)).mono ground_flag)
    (fun _ g => h.price (ground_rock n.left g))
    (fun _ d => h.deck (active_rock n.right) d)

include u

theorem Near.frame (n : Near f z z') :
    Couple (acuity f.c) 0 (frameC (f.c.gp z)) (frameC (f.c.gp z')) :=
  Couple.mat fun i j =>
    ((n.chilled (u.rig.rock.frame true) (fun _ => rfl)).entry i j).ofK

theorem Near.volume (n : Near f z z') :
    Couple (acuity f.c) 0 (f.c.volume z) (f.c.volume z') :=
  n.chilled u.rig.rock.vol (fun _ => rfl)

end

private theorem deck_zero : f.c.DeckY 0 :=
  ⟨0, by rw [T.Glide.Turn, zero_div]; exact .zero, (mul_zero _).symm⟩

theorem point_color (s y) : Color f s (point f s y) := by
  unfold Color point Kiosk.across
  rw [sub_self, zero_div]
  exact Price.zero

include u

theorem patch_space (g : z' ∈ patch f z) :
    Price (f.c.ω * 0.1) (z'.2 - z.2) :=
  ⟨((Road.hood_radial g).lo (room u)).mono (by xpay f.c.y.pos [range_fee u]),
   (mem_disc.mp (Road.cell_yCore g.2)).price.mono (by xpay f.c.y.pos [range_fee u])⟩

theorem patch_ground : patch f z ⊆ ground f z :=
  fun _ g => ⟨Set.mem_univ _, mem_disc.mpr ((patch_space u g).high (by xpay f.c.y.pos []))⟩

theorem patch_near (a : active f z) (g : z' ∈ patch f z) : Near f z' z :=
  let h := patch_space u g
  ⟨active_move u a g, a, h.fst, 0, deck_zero, by rw [add_zero]; exact h.snd⟩

theorem Color.near {s} (c : Color f s z) : Near f z (point f s z.2.2) where
  left := c.act u
  right := (point_color ..).act u
  depth := ((color_iff u).mp c).mono (by xpay f.c.y.pos [range_fee u])
  angle := ⟨0, deck_zero, by rw [add_zero, point, sub_self]; exact Price.zero⟩

theorem near_meet {τ y} (m : market f τ z)
    (g : Price (f.c.ω * 0.1) (f.seat τ - y)) : Near f z (point f (f.stop τ) y) where
  left := market_act u m
  right := (point_color ..).act u
  depth := (u.won.exchange m.1).radial.mono (by xpay f.c.y.pos [])
  angle := by
    obtain ⟨d,hd,a⟩ := (u.won.exchange m.1).seat
    refine ⟨d, hd, ?_⟩
    rw [sub_right_comm] at a
    change Price _ (_ - (y+d))
    rw [add_comm, ← sub_sub]
    exact (a.mono (by xpay f.c.y.pos [])).sub_trans g

theorem volume_exact (a : active f z) : ExactPrice 0 (f.c.volume z) := by
  have d := neg_pos.mpr (u.rig.rock.det (active_rock a))
  have n := (K.sqrt_pos.mpr d).ne'
  have nc : f.c.volume z ≠ 0 := by unfold Chance.volume; zprice [n]
  have ip : Price 0 (f.c.volume z)⁻¹ := u.rig.rock.vol_inv.price (active_rock a)
  zprice [nc, ip, u.rig.rock.vol.price (active_rock a)]

end

/-!
## Target ticket kinematics

Sight and glint of a primary. Sight of an emitted note and defect.
Freezing at reference points.
-/

section
open ZoomCalc Spool Stress Geo Glider Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Target covector in g units. -/
def target (t : Ticket f) (z : Place) : Geo.Vec K :=
  mon f.c.ω • f.road.momentum t.label z

/-- Fee for the target geometry. -/
def tax : Ticket f → ℝ
  | .det _ => f.c.gleamFee
  | .emit .. => f.c.η

/-- Geometry through this stage has the angle gap. -/
structure View (t : Ticket f) (z : Place) : Prop where
  act : active f z
  stage : match t with
    | .det j => f.c.Halo (f.xSlot j.1) z.2.1
    | .emit i _ => f.NoteStage (f.carrier i) z

variable {z z' : Place} {j : f.Glider} {i : f.Target} {n : Fin f.c.banner} {t : Ticket f}

theorem tax_range (t : Ticket f) : 0 ≤ tax t ∧ tax t ≤ f.c.η := by
  cases t <;> rw [tax] <;> xpay f.c.y.pos []

variable (u : f.Usable)
include u

theorem Call.view (c : Call t z) : View t z where
  act := c.act
  stage := by
    cases t
    · exact c.halo
    · exact c.stage u

theorem point_view (j : f.Glider) (y) : View (.det j) (point f j.1 y) :=
  (call_det u (point_color ..)).view u

local notation "ε" => f.c.gleamFee
local notation "A" => acuity f.c

private theorem target_eq (a : f.GlowStage z) (j : f.Glider) :
    target (.det j) z = mon f.c.ω • (f.g j).momentum f.c (mid z) := by
  rw [target, Ticket.label, (u.rig.solo.primary a j).bridge 1 (tail_mid z), one_smul]

private theorem glow_price (a : f.GlowStage z) (j : f.Glider) :
    Price (-ε) (target (.det j) z) := by
  rw [target_eq u a]
  exact u.geometry.momentum (u := mid z) a _

theorem glow_wide (a : active f z) (j : f.Glider) :
    Hol (f.road.momentum (.primary j 1)) (ground f z) :=
  (u.rig.solo.primary (active_glow a) j).wide 1

theorem View.twinkle [MeridianTheory] (v : View (.det j) z) :
    Sight ε (f.c.gp z) (target (.det j) z) ∧
    ∀ ⦃e⦄, Polarized f.c (mid z) e → Price (-ε) e →
      Low (80 * ε) (twinkle (f.c.gp z) (target (.det j) z) e) := by
  have a := active_glow v.act
  have h := u.geometry.apex (u := mid z) a
  have c := (u.geometry.clear_single j).1.exactPrice
  apply twinkle_near (lens u v.act) h c
  refine Couple.of_right (sight_apex h c).price ?_ (acuity_pos _).le
  rw [target_eq u a]
  exact (u.geometry.focus (j := j) (u := mid z) v.stage).direction.mono (by xpay f.c.y.pos [])

/-- Radial speed in target units. -/
def wheel (t : Ticket f) (z : Place) := ((f.c.gp z)⁻¹ *ᵥ target t z) 2

local notation "η" => f.c.η

structure Pitch (t : Ticket f) (z : Place) : Prop where
  sees : Sight η (f.c.gp z) (target t z)
  low : Low η (wheel t z)
  defect : Price (0.9 * f.c.ω) (target t z ⬝ᵥ ((f.c.gp z)⁻¹ *ᵥ target t z))

private theorem tone (i : f.Target) (n : Fin f.c.banner)
    (a : f.NoteStage (f.carrier i) z) :
    ∃ q, (-f.c.ω - 0.41 * f.c.db ≤ q ∧ q ≤ -f.c.ω - 0.39 * f.c.db) ∧
      f.c.TrueNote (f.road.momentum (Ticket.emit i n).label) q z := by
  obtain ⟨q,w,h⟩ := u.rig.solo.note (f.carrier i)
  exact ⟨q,w,(h z a).note (by positivity)⟩

private theorem note_price (i : f.Target) (n : Fin f.c.banner)
    (a : f.NoteStage (f.carrier i) z) :
    Price (-η) (target (.emit i n) z) := by
  obtain ⟨q,w,h⟩ := tone u i n a
  exact ((Price.mon _).smul h.price).mono (by xpay f.c.y.pos [w])

theorem View.pitch [MeridianTheory] (v : View (.emit i n) z) : Pitch (.emit i n) z := by
  obtain ⟨q,w,h⟩ := tone u i n v.stage
  have b := ExactPrice.mon f.c.ω
  refine ⟨⟨eta_pos _, note_price u i n v.stage, ?_, ?_⟩, ?_, ?_⟩
  · apply (lens u v.act).from_gain
    rw [target, smul_dotProduct]
    exact (b.mul h.gain).low.mono (by xpay f.c.y.pos [w])
  · exact (b.mul h.axial).low.mono (by xpay f.c.y.pos [w])
  · rw [wheel, target, mulVec_smul]
    exact (b.mul h.radial).low.mono (by xpay f.c.y.pos [w])
  · rw [target, mulVec_smul, smul_dotProduct, dotProduct_smul]
    exact (b.price.mul (b.price.mul h.defect)).mono (by xpay f.c.y.pos [])

theorem View.sees [MeridianTheory] (v : View t z) :
    Sight (tax t) (f.c.gp z) (target t z) := by
  cases t
  · exact (v.twinkle u).1
  · exact (v.pitch u).sees

theorem View.freeze [ArcTheory] (v : View t z) (v' : View t z') (a : Near f z z') :
    Couple A (-(tax t)) (target t z) (target t z') := by
  cases t with
  | det j =>
    apply chill a (fun _ => rfl) ((Hol.const _).smul (glow_wide u v.act j))
      (fun _ g => glow_price u (ground_glow v.act g) j)
    intro d hd
    exact congrArg (mon f.c.ω • ·) ((u.rig.solo.primary (active_glow v'.act) j).deck 1 hd)
  | emit i n =>
    obtain ⟨q,_,h⟩ := u.rig.solo.note (f.carrier i)
    have hz : f.NoteStage (f.carrier i) z := v.stage
    let k : ℤ := ((n.val+1 : ℕ) : ℤ)
    apply chill a (fun _ => rfl) ((Hol.const _).smul (((h z hz).wide k).mono ground_flag))
      (fun _ g => note_price u i n (ground_note hz g))
    intro d hd
    exact congrArg (mon f.c.ω • ·) ((h z' v'.stage).deck k hd)

theorem View.both [ArcTheory] [MeridianTheory]
    (v : View t z) (v' : View t z') (a : Near f z z') :
    Pole.Both A (tax t) (refC (f.c.gp z) (target t z)) (refC (f.c.gp z') (target t z')) :=
  (v.sees u).both (v'.sees u) (a.frame u) (v.freeze u v' a)

theorem wheel_freeze [ArcTheory]
    (v : View t z) (v' : View t z') (a : Near f z z') :
    Couple A (-(tax t)) (wheel t z) (wheel t z') :=
  (((a.chilled u.rig.rock.gp_inv (fun _ => rfl)).mulVec (v.freeze u v' a)).apply 2).mono (zero_add _).ge

end

/-!
## Dominant phase coefficient

Uniform low bound and, in a glider lane, patch-stable valuation.
-/

open ZoomCalc Spool Stress Geo Glider

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Dominant term in a return transport equation. -/
def symbol (t : Ticket f) (a : Bool) (l : f.Leaf) (z : Place) : KC :=
  Drift.symbol (baton f a l) (f.road.momentum t.label) z

/-- Denominator in pole units. -/
def divisor (t : Ticket f) (a : Bool) (l : f.Leaf) (z : Place) : KC :=
  cv (target t z) ⬝ᵥ baton f a l z

theorem divisor_real (t : Ticket f) (a l z) :
    divisor t a l z = KC.ofK (target t z ⬝ᵥ rod f a l z) :=
  dot_cv ..

theorem divisor_orient (t : Ticket f) (a l z) :
    divisor t a l z = orient a * divisor t true l z := by
  rw [divisor, baton_orient, dotProduct_smul, smul_eq_mul]; rfl

theorem symbol_eq (t : Ticket f) (a l z) :
    symbol t a l z = mon (-f.c.ω) * (KC.I * divisor t a l z) := by
  rw [divisor, target, cv_smul, smul_dotProduct, smul_eq_mul,
    mul_left_comm KC.I, ← mul_assoc, ← KC.ofK_mul, ← mon_add, neg_add_cancel, mon_zero, KC.ofK_one,
    one_mul, dotProduct_comm]
  rfl

variable {z : Place} {t : Ticket f} {l : f.Leaf} {j : f.Glider}
variable (u : f.Usable)
include u

theorem wide_symbol (j : f.Glider) (p : Pawn f l z) :
    Hol (symbol (.det j) true l) (patch f z) := by
  unfold symbol Drift.symbol dotProduct
  exact (Hol.const _).mul (Hol.sum fun i _ => ((p.wide u _).apply i).mul
    ((((glow_wide u p.act j).mono (patch_ground u)).apply i).linear (Algebra.linearMap K KC)))

theorem lift_symbol (l : f.Leaf) :
    LiftsOn (fun x : f.Glider × Place => symbol (.det x.1) true l x.2)
      {x | Pawn f l x.2} := by
  unfold symbol Drift.symbol dotProduct
  let s := {x : f.Glider × Place | Pawn f l x.2}
  have w := (lift_baton u true l).comp (LiftsOn.id (U := s)).snd (fun _ h => h)
  have g := u.rig.solo.primary_lift.mono (fun _ (h : _ ∈ s) => active_glow h.act)
  exact (LiftsOn.const _).mul (LiftsOn.sum fun i _ => (w.apply i).mul (g.apply i).ofK)

variable [MeridianTheory]

theorem Call.low (c : Call t z) (p : Pawn f l z) (a) :
    Low (tax t) (divisor t a l z) := by
  rw [divisor_real]
  exact ((p.ray u a).separated ((c.view u).sees u) (by xpay f.c.y.pos [tax_range t])).ofK

theorem low_symbol (c : Call t z) (p : Pawn f l z) (a) :
    Low (-f.c.ω + tax t) (symbol t a l z) := by
  rw [symbol_eq]; zprice [c.low u p a]

private theorem exact_symbol (c : Call t z) (p : Pawn f l z) (a)
    {q} (e : ExactPrice q (refC (f.c.gp z) (target t z) 0)) :
    ExactPrice (-f.c.ω + q) (symbol t a l z) := by
  obtain ⟨w,h,b⟩ := (p.ray u a).points
  have v := (c.view u).sees u
  have rle : q ≤ tax t := e.price.le (v.signal (lens u p.act)).low
  have ee : Price (-tax t + f.c.ω * 0.13)
      (target t z ⬝ᵥ (rod f a l z - w • forward (f.c.gp z) true 0)) := by
    unfold dotProduct; exact Price.sum (fun i _ => (v.price i).mul (b i))
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at ee
  have error :
      High q (divisor t a l z - w * refC (f.c.gp z) (target t z) 0) := by
    rw [divisor_real, refC_eq, ← KC.ofK_mul, ← KC.ofK_sub]
    exact ee.ofK.high (rle.trans_lt (by xpay f.c.y.pos [tax_range t]))
  have main : ExactPrice q (w * refC (f.c.gp z) (target t z) 0) :=
    zero_add q ▸ h.ofK.mul e
  have exact := main.add error
  rw [add_sub_cancel] at exact
  rw [symbol_eq]; zprice [exact]

theorem inverse_wide [ArcTheory] (c : Call (.det j) z) (p : Pawn f l z) :
    Hol (fun y => (symbol (.det j) true l y)⁻¹) (patch f z) := by
  have v := c.view u
  have low := ((v.sees u).signal (lens u c.act)).low
  obtain ⟨q, eq⟩ := exists_exact low.ne_zero
  apply (wide_symbol u j p).inv (p := -f.c.ω + q)
  intro y g
  have cy := c.move u g
  have b := (cy.view u).both u v (patch_near u c.act g)
  apply exact_symbol u cy (p.move u g)
  simpa only [add_sub_cancel] using eq.add ((b.cost.apply 0).err.high
    ((eq.price.le low).trans_lt (by rw [tax]; xpay f.c.y.pos [])))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
