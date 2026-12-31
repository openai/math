module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Waketide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierChock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.QuietPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCoda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Wake probes in the glider layer

Consider a snapshot pulled by a breeze. At a positive paint
encounter, view depth encodes actual position level almost
exactly; and this depth is covered by the crop financing.

When there's sufficient quiet up to this depth, we can sharpen
both the depth comparison (to equality) and the Killing independence:
even if we've looked in a breezed frame, we can unwind the encounter
to a calm frame without changing its observed position or local
optical data. This will be crucial to move through probes with
uncontrolled variations of the breeze.

Strategy:

* The two entrances (wake test and startup quiet test)
  both give a quiet basin around the path and a form of
  depth-relative tameness; see `Weather` below.
* To lift a challenge path at an anchor, unroll that
  encounter into stationary water, then lift through the
  probe in reference coordinates (see `calm_lease`).
  - Animate the views, controlling even *relative*
    variations in launch depth (by the tameness; here
    we use the pocket lift).
  - Ride the animation by labels; `Ride` abstracts
    this quiet packet step.
  - Then apply the sharp `Garter` estimates.
* Roll the resulting lease by the actual (possibly
  discontinuous) breeze. Here we have a local
  correspondence of shots, via the stationary-water
  repeat law from `Encore`. Transfer the sharp estimates;
  and notably, subtracting off the breeze-dependent shift,
  the label path still has arc regularity. See `Stamp`.

Also a boost result (`heat`): in startup quiet water,
once in motion along these rulings, there's room to use
a row neighborhood of the sharp long test
(`Room.Zones.Quiet`), because we are near a positive
depth not too close to zero compared with the launch
scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Heat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped KArith RealArith
open ZoomCalc DSL Stage Silo T.Glide Rotate
open Armor (rig rig_pair rig_height rig_onto)
open scoped ZoomCalc.Fast

open Spark (Soft Label)

section
variable [Zoom] {p : ℝ}

theorem relays {A : Type} [Sub A] [Prices A] {f g : K → A}
    (k : Spark.Moves p f) (e : ∀ u ∈ delta, f u = g u) : Spark.Moves p g := by
  intro u hu
  rw [← e u hu, ← e _ zero_mem_delta]
  exact k u hu

theorem sure {f g : K → K} (k : Spark.Certain p f) (e : ∀ u ∈ delta, f u = g u) :
    Spark.Certain p g :=
  let ⟨_, a, b⟩ := k
  ⟨_, fun u hu => e u hu ▸ a u hu, fun m => relays (b m) e⟩

theorem ripple {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A]
    {f : K → A} (s : Soft p f) {u v} (hu : u ∈ delta) (hv : v ∈ delta) :
    High p (f u - f v) :=
  (s.2 _ hu).sub_trans (s.2 _ hv).sub_symm

theorem speck {x z : K} (xp : Low p x) (x0 : 0 < x) (hz : High p z) :
    |z| ≤ x / 100 := by
  rw [le_div_iff₀ (by norm_num : (0:K)<100)]
  have hi := (hz.mul_price (Price.ofNat 100)).mono (add_zero p).ge
  refine le_of_not_gt fun hy => xp <| hi.of_abs_le ?_
  rw [abs_of_pos x0, abs_mul, abs_of_pos (by norm_num : (0:K)<100)]
  exact hy.le

theorem follows {x z : K} (xp : Low p x) (x0 : 0 < x) (k : x ≤ 2*z) : Low p z := by
  intro hz
  apply xp
  refine ((Price.ofNat 2).mul_high hz).mono (zero_add p).ge |>.of_abs_le ?_
  exact (abs_of_pos x0).le.trans (k.trans (le_abs_self _))

end

/-! ## Snapshot funding -/

variable [Request] [Design] [Forecast] [Block]

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
  [Spindle] [Show] [Bell] [PiecerAll]
  [AlmanacTables] [Zoom] [Desk] [Calendar]

variable {a : Take} {t : Toll}

local notation "h" => a.b.hall
local notation "y" => a.b.slip
local notation "δ" => a.b.slip.dialPrices.Δ
local notation "ω" => (Calendar.dw * s 610)
local notation "G" => (gap a.b.hall)
local notation "D" => (tip a.b.hall)

/-- A fully funded year and a fitted glider pencil. -/
structure Permit (a : Take) (t : Toll) where
  i : ℤ
  w : ℝ
  nonneg : 0 ≤ w
  roomy : Roomy t i a.b.slip w a.crop Role.fly.rank
  depths : Depths ⟨i, a.b, w⟩
  audit : Audit ⟨i, a.b, w⟩
  paid : (a.costume t).Paid
  dressed : (a.costume t).Dressed a.band
  bound : Bound a t
  paint : Paint
  reef : Armor.Reef a paint Calendar.dw

  station : Station a.b.hall Calendar.dw Cinema.threshold

section
variable [Aperture] [Vista] [Rider]
variable [Fit] [Cash] [Chest] [Ember] [Shuttle] [Lining] [Encore] [Garter] [Cellar] [Film] [Chock]

theorem fund {p : Province} {s₀ : Stagebill} (hp : p.OK) (hs : s₀.OK p)
    (role : a.role = .fly) (ha : a.At s₀ t) :
    Nonempty (Permit a t) := by
  obtain ⟨i, b, w⟩ := s₀
  obtain rfl : a.b = b := ha.eq
  have room := ha.roomy
  rw [role] at room
  obtain ⟨paint, reef⟩ := Armor.reef hp (ha.valid hs) role
  have r := Chest.reserves hp
  have eh : (h) = p.hall := hs.hall
  exact ⟨{
    i := i, w := w
    nonneg := hs.nonneg, roomy := room
    depths := r.depths hs, audit := Cash.audit hp hs
    paid := Ember.paid hp hs ha.pays
    dressed := Ember.dressed hp hs ha.pays
    bound := Garter.bound hp hs role ha
    paint := paint, reef := reef
    station := eh.symm ▸ r.camera }⟩

end

namespace Permit

/-! ## Spacing in price and in height -/

section
omit [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
  [Spindle] [Show] [Bell] [PiecerAll] [AlmanacTables]

omit [Forecast] [Zoom] [Desk] [Calendar] in
theorem slot {i j : ℚ} (hi : Slot.Valid i := by decide)
    (hj : Slot.Valid j := by decide) (hlt : i < j := by decide) :
    s i < s j :=
  (Slot.lt_step _).trans_le (s_step hi hj hlt)

theorem width {i j : ℚ} (hi : Slot.Valid i := by decide)
    (hj : Slot.Valid j := by decide) (hlt : i < j := by decide) :
    Calendar.dw * s i ≤ Calendar.dw * s j :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slot hi hj hlt).le) Calendar.dw_nonneg

theorem nn (n : ℕ) : 0 ≤ Calendar.dw * n :=
  mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)

end

variable (P : Permit a t)
include P

theorem capital : Capital y := P.audit.capital

theorem means : Means y P.w a.crop Role.fly.rank t :=
  P.audit.means (.inl P.roomy)

theorem fee : t.fee = t.η :=
  P.means.fee.resolve_right (fun h' => (by decide : ¬6 ≤ Role.fly.rank) h'.1)

theorem cap_pos : 0 < t.cap := by
  have hn := nn (s 650)
  exact (mul_nonneg (by positivity) hn).trans_lt
    (P.means.η.trans_le <| P.fee ▸ P.means.cap_fee)

theorem floor_lt : Calendar.dw * s 650 < δ := by
  eprice [Calendar.dw_nonneg, P.capital.η, P.capital.Δ]

theorem δ_pos : 0 < δ :=
  (nn _).trans_lt P.floor_lt

theorem δ_lt : 10000 * δ < t.cap :=
  (mul_le_mul_of_nonneg_right (by norm_num) P.δ_pos.le).trans_lt
    ((P.audit.margin P.roomy).2.resolve_left P.cap_pos.ne')

theorem cap_lt : 10^8 * t.cap < t.charge :=
  (mul_le_mul_of_nonneg_right (by norm_num) P.cap_pos.le).trans_lt (P.audit.margin P.roomy).1

theorem slot_lt (j : ℚ) (hj : Slot.Valid j := by decide) (hlt : j < 650 := by decide) :
    Calendar.dw * s j < δ :=
  (width hj (by decide) hlt).trans_lt P.floor_lt

theorem cut_lt : pCut Calendar.dw y a.crop < t.charge := by
  have n := (P.depths.cutoff a.crop).2.2.1
  have b := P.depths.bound P.roomy
  dsimp at b
  rarith [n, b, P.nonneg, P.δ_pos, nn (s 650)]

theorem dpos : 0 < (h).d :=
  let ⟨_, _, _, m, r, _⟩ := P.station.data
  r ▸ m.pos 1

theorem pow_exact (n : ℕ) : ExactPrice (Calendar.dw * n) ((h).d ^ n) := by
  obtain ⟨_, _, _, m, r, _⟩ := P.station.data
  have p : ExactPrice Calendar.dw (h).d := r ▸ (by simpa using m.exactPrice 1)
  rw [mul_comm]
  exact p.pow n

theorem tip_pos : 0 < D := pow_pos P.dpos _
theorem gap_pos : 0 < G := pow_pos P.dpos _

theorem dial_pos : 0 < (y).dial.a := P.reef.depthBase

/-! ## The quiet cylinder, through our heights -/

theorem reg : (h).ann.Regular ω := by
  obtain ⟨_, _, _, _, _, _, le, e⟩ := P.station.data
  exact e.regular.mono (le.trans width)

theorem quiet_height {x} (hx : |x| ≤ 3 * D) :
    (h).ann.Near ((h).ann.atDepth x) := by
  apply P.reg.quiet_near
  exact P.reef.spray.quiet (by chill! P.reef.spray.frost [hx])

theorem tube {x} (hx : |(h).level x| ≤ 3 * D) :
    x ∈ (h).ann.tube := by
  have k := P.quiet_height hx
  unfold Hall.level Ann.level at k
  rw [Ann.atDepth_x _ P.reg.a.pos.ne'] at k
  exact P.reg.near_wide k

theorem level_pocket {q} (hq : q ∈ (h).ann.pocketBand) :
    (h).level ((h).ann.pocketChart q) = q 2 := Lace.level_pocket P.reg hq

theorem high_level {x z : K4} {r} (hx : High r (x-z)) :
    High (r - ω) ((h).level x - (h).level z) := Lace.level_high P.reg hx

open Silo.Passport
open scoped Matrix

theorem cart_shift (v : Sky) {x} (hx : x ∈ (h).ann.tube) :
    (h).ann.gCart ((wind v).pos x) =
      (wind v).m * (h).ann.gCart x * (wind v).mᵀ := by
  have k : AxK.rot (v 1) x ∈ (h).ann.tube := by
    change (h).ann.Wide _
    rw [P.reg.pitch_rot]
    exact hx
  rw [wind, Iso.pos_az_eq, (P.reg.toric k).time, (P.reg.toric hx).axial, Iso.m_az,
    Iso.azMat_eq_rotM]

theorem calm {v : Sky} {r} (hr : r ≤ 3 * D)
    (sea : ∀ x, |(h).level x| ≤ r → Passport.base a.b.nom v x = (h).ann.gCart x)
    (x) (hx : |(h).level x| ≤ r) :
    a.b.nom (v 2) x = (h).ann.gCart x := by
  obtain ⟨u, rfl⟩ : ∃ u, (wind v).pos u = x := ⟨_, Iso.pos_pos_symm ..⟩
  rw [P.reef.wind_level] at hx
  rw [P.cart_shift v (P.tube (hx.trans hr)), ← sea u hx, Passport.base, Breeze.base]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Iso.orth', Matrix.one_mul,
    Matrix.mul_assoc, Iso.orth', Matrix.mul_one]

/-! ## Sounding at exposure through haze -/

open Stave (Bright)

structure Seed (_ : Permit a t) (e : Bool) (v : K) (z : Coord K) : Prop where
  haze : Bright ((a.half e v).haze a.short z)

theorem seed_light {e v z} (hz : 0 < (a.half e v).light z) :
    P.Seed e v z :=
  ⟨by rw [(P.reef.groom e v).haze_light _ hz]; exact ⟨1, by norm_num, by simp⟩⟩

namespace Seed

variable {P} {e : Bool} {v : K} {z : Coord K} (S : P.Seed e v z)
include S

local notation "X" => height a z
local notation "V" => frame a e z

theorem haze_pos : 0 < (a.half e v).haze a.short z := by
  obtain ⟨c, p, b⟩ := S.haze
  exact (show 0 < K.real c by simpa only [map_zero] using K.real_strictMono p).trans_le b

theorem vis : Armor.Vis a P.paint z :=
  (P.reef.vis_iff (e:=e) (i:=v)).mpr (.inl ⟨_, S.haze_pos⟩)

theorem framed : Framed a e z :=
  P.reef.framed S.vis e

theorem heights : 0.9959 * (y).dial.a ≤ X ∧ X ≤ D :=
  P.reef.spray.envelope (P.reef.envelope S.vis e)

theorem pos : 0 < X := P.reef.high_pos S.vis

theorem upper : X ≤ D := S.heights.2

theorem below : Wheel.cutoff h (y).dial a.crop ≤ 2 * X :=
  max_le (by karith [S.heights.1, S.pos])
    (by
      have he : 0.99 * limit h (y).dial a.crop ≤ X := (P.reef.envelope S.vis e).floor
      karith [he, S.pos])

theorem price : ∃ p, p < t.charge ∧ ExactPrice p X := by
  obtain ⟨p, pr⟩ := exists_exact S.pos.ne'
  refine ⟨p, lt_of_le_of_lt ?_ P.cut_lt, pr⟩
  have r : Price p (2 * X) := (zero_add p) ▸ ((Price.ofNat 2).mul pr.price)
  have co := P.depths.cutoff a.crop
  exact r.le (co.2.2.2.low.of_abs_le (by
    rw [abs_of_pos co.1]; exact S.below.trans (le_abs_self _)))

theorem level_cart : (h).level ((V).cart (h).ann) = X := P.reef.frame_level S.vis e

theorem level :
    |(h).level ((a.half e v).win.pos z) - X| ≤ 0.01 * X := by
  rw [P.reef.pose S.vis]
  have b := (P.reef.projects v).level ((V).cart (h).ann)
  rw [S.level_cart, abs_of_pos S.pos] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by chill! P.reef.spray.frost []) S.pos.le)

/-- Coarse bounds usable even without the frame label. -/
theorem located :
    0.9 * (y).dial.a ≤ (h).level ((a.half e v).win.pos z) ∧
    (h).level ((a.half e v).win.pos z) ≤ 2 * D := by
  have b := abs_le.mp S.level
  constructor
  · karith [b.1, S.heights.1, P.dial_pos]
  · karith [b.2, S.upper, S.pos]

theorem exact (still : Still h (a.b.nom v) z.1) :
    (a.half e v).win.pos z = (V).cart (h).ann :=
  P.reef.stationary S.vis e still

end Seed
end Permit

/-! ## Offsetting the observation -/

namespace Permit
open Silo.Passport

variable {e : Bool} {v : Sky} {z : Coord K}

theorem seed_roll (P : Permit a t) :
    P.Seed e (v 2) (rig v e z) ↔ P.Seed e (v 2) z := by
  have k : (a.half e (v 2)).haze a.short (rig v e z) = (a.half e (v 2)).haze a.short z := by
    rw [(P.reef.dyed _ _).haze, Function.comp_apply, rig_pair]; rfl
  exact ⟨fun S => ⟨k ▸ S.haze⟩, fun S => ⟨k.symm ▸ S.haze⟩⟩

namespace Seed

variable {P : Permit a t} (S : P.Seed e (v 2) z)
include S

local notation "f" => (a.booth t)

theorem roll_level :
    |(h).level (((f).half e v).win.pos (rig v e z)) - height a z| ≤
      0.01 * height a z := by
  have b := (P.seed_roll.mpr S).level
  rw [rig_height] at b
  rw [← P.reef.wind_level v]
  change |(h).level ((wind v).pos ((wind v).symm.pos _)) - _| ≤ _
  rwa [Iso.pos_pos_symm]

variable (still : Still a.b.hall (a.b.nom (v 2)) z.1)
include still

variable [ArcTheory]

/-- We can unroll a meeting in quiet water. -/
theorem same :
    Lens.Selfsame (a.gear t) (a.half e (v 2)).shot ((f).half e v).shot z (rig v e z) := by
  apply Lens.Shot.Local.selfsame _ ((P.dressed.calm _).shot e) ((P.dressed.snap _).shot e)
  have k := (P.reef.copy_to v e S.vis still still).breeze .ident (wind v)
  have eq : Iso.ident.trans (wind v) = wind v := by apply Iso.ext <;> simp [Iso.pos]
  rw [Half.breeze_ident, eq, Iso.trans_symm] at k
  exact k

theorem roll_pos :
    ((f).half e v).win.pos (rig v e z) = (a.half e (v 2)).win.pos z :=
  (S.same still).pos.symm

end Seed
end Permit

/-! ## Moving from views to launch labels -/

namespace Permit

variable (P : Permit a t)
include P

/-- A positive paint sample with an animation of the views.
We track rates in absolute and in relative depth. -/
structure Anim (e : Bool) (b : K → K) (z : Coord K) (u₀ : K)
    (v : K → View) (p : ℝ) : Prop where
  start : u₀ ∈ delta
  seed : P.Seed e (b u₀) z
  snap : v u₀ = frame a e z
  leg (u) : (v u).leg = (model a.color).leg e
  low : Low p (height a z)
  walk : Soft (1000 * t.cap) (fun u => (v u).q)
  float : Soft (p + 1000 * t.cap) (fun u => (v u).x)

namespace Anim

variable {P} {e b z u₀ v p} (A : P.Anim e b z u₀ v p)
include A

theorem depth_high {u} (hu : u ∈ delta) :
    High (p + 1000 * t.cap) ((v u).x - height a z) := by
  have w := ripple A.float hu A.start
  rw [A.snap] at w
  exact w

theorem depth {u} (hu : u ∈ delta) :
    (v u).x ∈ Set.Icc (0.99 * height a z) (1.01 * height a z) := by
  have lo := speck A.low A.seed.pos ((A.depth_high hu).mono (by rarith [P.cap_pos]))
  obtain ⟨l, r⟩ := abs_le.mp lo
  exact ⟨by karith [l], by karith [r]⟩

theorem pos {u} (hu : u ∈ delta) : 0 < (v u).x :=
  (mul_pos (by norm_num) A.seed.pos).trans_le (A.depth hu).1

theorem span {u} (hu : u ∈ delta) : (v u).Span h := by
  constructor
  · rw [abs_of_pos (A.pos hu)]
    karith [(A.depth hu).2, A.seed.upper, P.tip_pos]
  · have jump : |(v u).Y - (v u₀).Y| ≤ G / 100 :=
      speck (P.pow_exact _).low P.gap_pos
        (((ripple A.walk hu A.start).apply 3).mono
          (by rarith [P.slot_lt 611, P.δ_lt, P.cap_pos]))
    have bound : 0.8 * G ≤ (v u₀).margin (h).ann := A.snap.symm ▸ A.seed.framed.1.2
    rw [View.margin, A.leg] at bound ⊢
    obtain ⟨f, l⟩ := le_min_iff.mp bound
    obtain ⟨jl, jr⟩ := abs_le.mp jump
    exact lt_min (by karith [f, jl, P.gap_pos]) (by karith [l, jr, P.gap_pos])

theorem relative {f : K → K} (ff : ∀ u ∈ delta, f u = (v u).x) {c} (hc : c ∈ delta) :
    Soft (1000 * t.cap) (fun u => f u / f c) := by
  rw [ff c hc]
  constructor
  · simp only [div_eq_mul_inv]
    exact (A.float.1.congr (fun _ hu => (ff _ hu).symm)).mul (.const _)
  · have low : Low p (v c).x := follows A.low A.seed.pos
      (by karith [A.seed.pos, (A.depth hc).1])
    intro u hu
    dsimp only
    rw [ff u hu, ff 0 zero_mem_delta, ← sub_div]
    exact ((A.float.2 u hu).div low).mono (by rarith)

end Anim

/-- We will lift our views by a packet lemma from the quiet
geometry. Here is the form we'll use. -/
theorem Ride [ArcTheory] [GenericTheory] {e b z u₀ v p} (A : P.Anim e b z u₀ v p) :
    ∃ lab : Label, lab u₀ = z ∧ Soft (5 * t.cap) lab ∧
      (∀ u ∈ delta, frame a e (lab u) = v u) ∧
      ∃ c, ∀ u ∈ delta, spindleGuard a 45 (height a (lab u)) c :=
  P.reef.packet A.start A.snap A.seed.framed (fun _ hu => A.span hu)
    (fun u _ => A.leg u)
    (by unfold Armor.due; rarith [P.δ_lt, P.cap_pos])
    (by unfold Armor.due; rarith [P.δ_lt, P.cap_pos])
    A.walk (A.relative (fun _ _ => rfl) A.start).2

end Permit

/-! ## The startup cushion -/

open Room.Zones

def cushion (a : Take) : ℝ := Wage.step a.b.slip.year / 1000

namespace Permit

variable (P : Permit a t)

structure Startup (_ : Permit a t) : Prop where
  age : (y).age = 0
  rest (v x) : |(h).level x| ≤ (h).d ^ s 610 → a.b.nom v x = (h).ann.gCart x

include P

theorem wide_lt : t.wide < δ := calc
  _ ≤ (y).year.η * c 60 := by
    rw [Toll.wide, P.fee]
    exact mul_le_mul_of_nonneg_right P.means.η_bound (Nat.cast_nonneg _)
  _ < δ := by rarith [P.capital.Δ, P.δ_pos]

theorem cap_quiet : 10^8 * t.cap ≤ Wage.quiet (y).year 0 := by
  apply (mul_le_mul_of_nonneg_left P.means.cap (show (0:ℝ) ≤ 10^8 by norm_num)).trans
  rw [Wage.quiet, Nat.cast_zero, zero_mul, add_zero]
  change _ * ((y).x / _) ≤ (y).x / _
  eprice [(y).pos]

namespace Startup
variable {P} (U : P.Startup)
include U

theorem know : Calendar.dw = 1 ∧ (y).oldPage = (y).page := by
  rcases P.capital.patterns.d_cases with ⟨_, old⟩ | ⟨dw, pa, pb⟩
  · rw [U.age] at old
    exact False.elim ((by decide : ¬ (0:ℕ) = 31) old)
  · exact ⟨dw, pb.trans pa.symm⟩

theorem dw : Calendar.dw = 1 := U.know.1

theorem tolerance : t.wide + 1000 * δ ≤ cushion a := by
  apply (add_le_add_left P.wide_lt.le _).trans
  have r : δ = (y).x / (y).oldPage.v 244.8 := mul_one_div ..
  rw [r, U.know.2]
  unfold cushion Wage.step
  eprice [(y).pos]

theorem rates :
    (s 700 : ℝ) ≤ cushion a ∧
    1000 * (s 620 : ℝ) ≤ cushion a ∧
    1000 * cushion a ≤ Wage.quiet (y).year 0 := by
  have start := P.capital.patterns.x_base
  rw [U.dw, one_mul] at start
  unfold cushion Wage.step Wage.quiet
  rw [Nat.cast_zero, zero_mul, add_zero]
  eprice [start]

theorem tip_high : High (s 610) D :=
  (P.pow_exact _).price.high (by
    rw [U.dw, one_mul]; exact Nat.cast_lt.mpr slot)

theorem rest_tip (v x) (hx : |(h).level x| ≤ 100 * D) :
    a.b.nom v x = (h).ann.gCart x :=
  U.rest _ _ (by chill! P.reef.spray.frost [hx])

theorem plumb (l : Lamp h y) {q} (hq : Wage.quiet (y).year 0 ≤ q) :
    (hush h y).Plumb (h).ann q (s 610) (cushion a) := by
  obtain ⟨r, w, s'⟩ := U.rates
  apply l.plumb _ w (s'.trans hq)
  exact r.trans ((le_mul_of_one_le_left ((Nat.cast_nonneg _).trans r) (by norm_num)).trans
    (s'.trans hq))

end Startup

end Permit

/-! ## Quiet paths and challenges -/

open Silo.Passport
namespace Permit

/-- Uniform radius of quiet, covering the level of
the path with room (unless it already far exceeds the
tip of all crops). -/
structure Basin (_ : Permit a t) (v : K → Sky) (x : K → K4) (r : K) : Prop where
  max : r ≤ 3 * D
  covers (u) : u ∈ delta → min (3*D) (2 * |(h).level (x u)|) ≤ r
  sea (u) : u ∈ delta → ∀ w, |(h).level w| ≤ r →
    Passport.base a.b.nom (v u) w = (h).ann.gCart w

variable {P : Permit a t} {v : K → Sky} {x X : K → K4} {r : K}

/-- A point on a challenging path (unrolled labels).
It puts us in quiet water. -/
structure Contact (w : P.Basin v x r) (X : K → K4)
    (u₀ : K) (e : Bool) (z : Coord K) : Prop where
  arc : Arc X
  near (u) : u ∈ delta → High (1000 * t.charge) (X u - x u)
  start : u₀ ∈ delta
  seed : P.Seed e (v u₀ 2) z
  pos : ((a.booth t).half e (v u₀)).win.pos (rig (v u₀) e z) = X u₀

namespace Contact

variable {u₀ : K} {e : Bool} {z : Coord K} {W : P.Basin v x r}
variable (C : Contact W X u₀ e z)
include C

theorem reach : 1.5 * height a z ≤ r := by
  refine le_trans (le_min ?_ ?_) (W.covers u₀ C.start)
  · karith [C.seed.upper, P.tip_pos]
  · have a₁ := C.seed.roll_level
    rw [C.pos] at a₁
    obtain ⟨p, p₁, pr⟩ := C.seed.price
    have a₂ := P.high_level (C.near u₀ C.start)
    have le : p ≤ 1000 * t.charge - ω := by
      rarith [p₁, P.slot_lt 610, P.δ_lt, P.cap_lt, P.cap_pos]
    have b := speck pr.low C.seed.pos (a₂.mono le)
    karith [C.seed.pos, (abs_le.mp a₁).1, (abs_le.mp b).2, le_abs_self ((h).level (x u₀))]

theorem water (u) (hu : u ∈ delta) (w)
    (hw : |(h).level w| ≤ 1.5 * height a z) :
    a.b.nom (v u 2) w = (h).ann.gCart w :=
  P.calm W.max (W.sea u hu) w (hw.trans C.reach)

variable [ArcTheory]

theorem cart : (frame a e z).cart (h).ann = X u₀ := by
  have still : Still h (a.b.nom (v u₀ 2)) z.1 := by
    refine ⟨_, ?_, C.water u₀ C.start⟩
    change |height a z| < _
    rw [abs_of_pos C.seed.pos]
    karith [C.seed.pos]
  rw [← C.seed.exact still, ← C.seed.roll_pos still, C.pos]

theorem depth : (h).level (X u₀) = height a z :=
  C.cart ▸ C.seed.level_cart

end Contact

/-- Lifting in calm labels, at which we still have
the stationary repeat law. -/
structure Lee (_ : Permit a t) (e : Bool) (b : K → K)
    (X : K → K4) (l : Label) : Prop where
  arc : Arc l
  notches : ∃ c, ∀ u ∈ delta, spindleGuard a 45 (height a (l u)) c
  hazy : Hazy (a.gear t) (a.half e ∘ b) a.short l
  firm : Firm t (a.half e ∘ b) l
  pos (u) : u ∈ delta → (a.half e (b u)).win.pos (l u) = X u
  still (u) : u ∈ delta → Still h (a.b.nom (b u)) (l u).1

namespace Contact

variable {u₀ : K} {e : Bool} {z : Coord K} {W : P.Basin v x r}
variable (C : Contact W X u₀ e z)
include C
local notation "B" => (fun u => v u 2)

theorem lee [ArcTheory] [GenericTheory]
    {q : K → View} {p} (A : P.Anim e B z u₀ q p)
    (follows : ∀ u ∈ delta, (q u).cart (h).ann = X u) :
    ∃ l, l u₀ = z ∧ P.Lee e B X l := by
  obtain ⟨l, match₀, soft, frame₁, notches⟩ := P.Ride A
  have ht (u) (hu : u ∈ delta) : height a (l u) = (q u).x :=
    congrArg View.x (frame₁ u hu)
  have pin : Pinned a t e B l := by
    refine ⟨⟨soft, ?_, ?_, ?_⟩, u₀, C.start, ?_⟩
    · have rel := A.relative ht zero_mem_delta
      exact ⟨rel.1, fun u hu => (rel.2 u hu).mono (by rarith [P.cap_pos])⟩
    · rw [ht _ zero_mem_delta]
      exact A.pos zero_mem_delta
    · intro u hu w hw
      rw [ht u hu] at hw
      exact C.water u hu w (hw.trans (by karith [(A.depth hu).2, C.seed.pos]))
    · rw [match₀]
      exact C.seed.haze
  have holds (u) (hu : u ∈ delta) : Still h (a.b.nom (v u 2)) (l u).1 := by
    refine ⟨_, ?_, C.water u hu⟩
    change |height a (l u)| < _
    rw [ht u hu, abs_of_pos (A.pos hu)]
    karith [(A.depth hu).2, C.seed.pos]
  obtain ⟨hazy, firm⟩ := P.bound.firm pin
  refine ⟨_, match₀, soft.1, notches, hazy, firm, ?_, holds⟩
  intro u hu
  have s₀ : P.Seed e (v u 2) (l u) := ⟨hazy.fires u hu⟩
  rw [s₀.exact (holds u hu), frame₁ u hu, follows u hu]

end Contact

theorem touch (W : P.Basin v x r)
    (arc : Arc X) (near : ∀ u ∈ delta, High (1000 * t.charge) (X u - x u))
    {e u₀ z₁} (start : u₀ ∈ delta)
    (lit : Stave.Bright (((a.booth t).half e (v u₀)).haze a.short z₁))
    (pos : ((a.booth t).half e (v u₀)).win.pos z₁ = X u₀) :
    ∃ z, rig (v u₀) e z = z₁ ∧ Contact W X u₀ e z := by
  obtain ⟨z, rfl⟩ := rig_onto (v u₀) e z₁
  exact ⟨z, rfl, arc, near, start, P.seed_roll.mp ⟨lit⟩, pos⟩

variable [ArcTheory]

theorem motion (W : P.Basin v x r) (soft : Soft (10000 * t.cap) x)
    {e : Bool} {l : Label}
    (lit : ∀ u ∈ delta, Stave.Bright (((a.booth t).half e (v u)).haze a.short (l u)))
    (pos : ∀ u ∈ delta, ((a.booth t).half e (v u)).win.pos (l u) = x u) :
    Spark.Moves (3 * t.cap) (fun u => ((a.booth t).shot e (v u)).g (x u)) := by
  have good (u) (hu : u ∈ delta) : |(h).level (x u)| ≤ r := by
    obtain ⟨_, _, C⟩ := touch W soft.1 (fun _ _ => by rw [sub_self]; exact High.zero)
      hu (lit u hu) (pos u hu)
    rw [C.depth, abs_of_pos C.seed.pos]
    karith [C.seed.pos, C.reach]
  have eq (u) (hu : u ∈ delta) :
      ((a.booth t).shot e (v u)).g (x u) = (h).ann.gCart (x u) :=
    (congrFun (P.dressed.entry.metric e (v u)) _).trans (W.sea u hu _ (good u hu))
  intro u hu
  dsimp only
  rw [eq u hu, eq 0 zero_mem_delta]
  have base := P.tube ((good 0 zero_mem_delta).trans W.max)
  have rg := P.reg.cart_reg
  have mv := soft.2 u hu
  have le : 2 * ω ≤ t.cap := by
    rarith [P.slot_lt 610, P.δ_pos, P.δ_lt]
  exact ((rg.hol _ base).high_sub_disc (rg.val _ base)
    (mv.mono (by rarith [le, P.cap_pos])) (by simp) mv).mono
    (by rarith [le, P.cap_pos])

end Permit

/-! ## Both entrances to the quiet test -/

namespace Permit

open Lace J.Ray.Island

variable {v : K → Sky} {x : K → K4}

/-- Test which allows us, through all nearby challenges, to track
labels with depth-relative width. -/
structure Weather (P : Permit a t) (v : K → Sky) (x : K → K4) : Prop where
  nom : Tabs.Solid Tabs.arc (fun u => Passport.base a.b.nom (v u) (x u))
  basin : ∃ r, P.Basin v x r
  held : Held (h).ann (y).dial.a (10000 * t.cap) x

variable [ArcTheory]

theorem ofWake (P : Permit a t) (test : openWake a.b t v x) : P.Weather v x := by
  obtain ⟨⟨q, arc, r, _, all⟩, _, nom⟩ := test
  dsimp only at all
  refine ⟨nom, ⟨min (3*D) r, min_le_left .., ?_, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨b, pos, sm, -⟩ := all u hu
    rw [← pos, P.level_pocket b]
    exact min_le_min_left _ sm
  · intro u hu w hw
    exact (all u hu).2.2.2.2.2 w (hw.trans (min_le_right ..))
  · have fw : Flutter (wakeFee y t) q :=
      ⟨arc, fun hu => (all _ hu).2.2.2.1.price⟩
    have fee : 10000 * t.cap + 3 * ω ≤ wakeFee y t := by
      unfold wakeFee
      rarith [P.slot_lt 610, P.δ_pos, P.cap_pos]
    have b := held_view P.reg P.dial_pos fw
      (fun u hu => (all u hu).1) (fun u hu => (all u hu).2.2.2.2.1)
      (by rarith [fee, P.cap_pos])
    exact (b.mono (le_sub_iff_add_le.mpr fee)).congr (fun u hu => (all u hu).2.1)

theorem ofQuiet {P : Permit a t} (U : P.Startup)
    {b : K → K} (test : openQuiet a.b b x) :
    P.Weather (Passport.calm ∘ b) x := by
  obtain ⟨⟨arc, _, wig, rel⟩, nom⟩ := test
  refine ⟨?_, ⟨3*D, le_rfl, fun _ _ => min_le_left .., ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, Passport.base_calm] using nom
  · intro u _ w hw
    rw [Function.comp_apply, Passport.base_calm]
    exact U.rest_tip _ _ (hw.trans (by karith [P.tip_pos]))
  · have fw : Flutter (Wage.quiet (y).year 0) x :=
      ⟨arc.snd, fun hu => (wig _ hu).snd.price⟩
    apply held_edge P.reg (e := s 620) P.dial_pos fw rel
    · exact mul_nonneg (by norm_num) P.cap_pos.le
    · exact (mul_le_mul_of_nonneg_right (by norm_num) P.cap_pos.le).trans P.cap_quiet
    · have j := P.slot_lt 620
      rw [U.dw, one_mul] at j
      rarith [P.cap_quiet, P.cap_pos, P.slot_lt 610, j, P.δ_lt]

namespace Weather

variable {P : Permit a t} (T₀ : P.Weather v x)
include T₀

theorem soft : Soft (10000 * t.cap) x :=
  ⟨T₀.held.float.arc, fun _ hu => T₀.held.float.high hu⟩

theorem animate {r X u₀ e z} {W : P.Basin v x r} (C : Contact W X u₀ e z) :
    ∃ q p, P.Anim e (fun u => v u 2) z u₀ q p ∧
      ∀ u ∈ delta, (q u).cart (h).ann = X u := by
  obtain ⟨p, p₁, hp⟩ := C.seed.price
  have a_price : Price p (y).dial.a :=
    (((Price.ofNat 2).mul hp.price).mono (zero_add p).ge).of_abs_le (by
      rw [abs_of_pos P.dial_pos]
      refine le_trans ?_ (le_abs_self _)
      change _ ≤ 2 * height a z
      karith [C.seed.heights.1, C.seed.pos])
  have met : Price p ((h).ann.level (X u₀)) := by
    change Price p ((h).level _)
    rw [C.depth]
    exact hp.price
  have w : 3 * ω ≤ t.cap := by
    rarith [P.slot_lt 610, P.δ_lt, P.δ_pos]
  have fit := Held.fitted P.reg T₀.held (by rarith [P.cap_pos]) (by
    show 10000 * t.cap ≤ 1000 * t.charge
    rarith [P.cap_lt, P.cap_pos]) C.arc C.near C.start a_price met
    (by rarith [p₁, P.cap_lt, P.cap_pos, w])
  have qm : |(frame a e z).q 2| ≤ 3 * D := by
    change |height a z| ≤ _
    rw [abs_of_pos C.seed.pos]
    karith [C.seed.upper, P.tip_pos]
  obtain ⟨q, j, fq, fx, m⟩ := fit.lift P.reg C.start (P.quiet_height qm)
    (by rarith [w, P.cap_pos]) C.cart
  refine ⟨(fun u => ⟨_, q u⟩), p,
    ⟨C.start, C.seed, ?_, fun _ => rfl, hp.low, ?_, ?_⟩, fun u hu => (m u hu).2⟩
  · rw [j]
    rfl
  · exact ⟨fq.arc, fun _ hu => (fq.high hu).mono (by rarith [w, P.cap_pos])⟩
  · exact ⟨fx.arc, fun _ hu => (fx.high hu).mono (by rarith [P.cap_pos])⟩

theorem calm_lease [GenericTheory]
    {X} (arc : Arc X) (near : ∀ u ∈ delta, High (1000 * t.charge) (X u - x u))
    {e u₀ z₁} (start : u₀ ∈ delta)
    (lit : Stave.Bright (((a.booth t).half e (v u₀)).haze a.short z₁))
    (pos : ((a.booth t).half e (v u₀)).win.pos z₁ = X u₀) :
    ∃ l : Label, rig (v u₀) e (l u₀) = z₁ ∧ P.Lee e (fun u => v u 2) X l := by
  obtain ⟨_, W⟩ := T₀.basin
  obtain ⟨_, rfl, C⟩ := touch W arc near start lit pos
  obtain ⟨_, _, a', g⟩ := T₀.animate C
  obtain ⟨_, e₀, lee⟩ := C.lee a' g
  exact ⟨_, congrArg _ e₀, lee⟩

end Weather
end Permit

/-! ## Persistent aperture through long glider moves -/

open D.Geo.Echo

namespace Permit

def rayOf (a : Take) (e : Bool) (v : K) : Ruling :=
  rulingOf ((a.stave v).wing e)

variable (P : Permit a t) [«D».Geo.Echo.SlideTheory]
include P

theorem made (e v) : Made (rayOf a e v) := by
  let p := Palette.mk 0 (fun i b => rulingOf (((a.booth t).stave b).wing i))
  have k := P.paid.valid
  have n := k.cost_nonneg.trans k.cost_le
  have y₁ := P.dressed.entry.stave.wing
  have g : p.Quality (a.gear t).b (a.gear t).b (a.gear t).cost :=
    ⟨le_rfl, n, n, k.cost_nonneg, fun i => (y₁ i).chart, fun i => (y₁ i).warp⟩
  have m := SlideTheory.palette g e (Passport.calm v)
  change Made (rulingOf (((a.costume t).sky.stave _).wing e)) at m
  rw [P.dressed.stave, Passport.stave_calm] at m
  exact m

theorem locate {e v H x} (hz : Hush.warm (rayOf a e) H v x) :
    0.9 * (y).dial.a ≤ (h).level x ∧ (h).level x ≤ 2 * D := by
  obtain ⟨m, _, f, _, ne⟩ := hz
  let r := rayOf a e v
  have b : 0 < r.chart.pad x :=
    lt_of_not_ge fun l => ne (SlideTheory.dark r m l f)
  have k := (P.made e v).chart
  obtain ⟨j, sj⟩ : ∃ j, 0 < r.chart.share j x := by
    by_contra! k'
    exact not_le_of_gt (zero_lt_one' K) <| (k.sum_share b).symm.trans_le
      (Finset.sum_nonpos (fun j _ => k' j))
  have lj : 0 < (a.half e v).light (r.chart.back j x) :=
    b.trans_eq (k.light_back b sj).symm
  rw [← k.pos_back b sj]
  exact (P.seed_light lj).located

namespace Startup
variable {P} (U : P.Startup)
include U

local notation "α" => (cushion a)
local notation "z₀" => (hush h y)

theorem localized (e H) : (z₀).localized (rayOf a e) H (s 610) := by
  intro v x _ hz
  obtain ⟨lb, ub⟩ := P.locate hz
  have p := (mul_pos (by norm_num) P.dial_pos).trans_le lb
  change High _ ((h).level _)
  exact ((Price.ofNat 2).mul_high U.tip_high).mono (zero_add _).ge |>.of_abs_le <|
    (abs_of_pos p).le.trans (ub.trans (le_abs_self _))

theorem window {u d e v H}
    (B : (z₀).Basis (h).ann (s 610) α u d)
    (hz : Hush.warm (rayOf a e) H v ((h).ann.pocketChart u)) :
    Window (h).ann (y).dial a.b.nom α (Hush.stool u α d) := by
  have a₀ : 0 ≤ α := (Nat.cast_nonneg _).trans U.rates.1
  have b := P.locate hz
  rw [P.level_pocket B.band] at b
  have p := (mul_pos (by norm_num) P.dial_pos).trans_le b.1
  have low : Low d (u 2) := by
    intro hu
    apply B.price.low
    refine ((Price.ofNat 3).mul_high hu).mono (zero_add d).ge |>.of_abs_le ?_
    change |(y).dial.a + _| ≤ _
    rw [abs_of_pos (add_pos P.dial_pos (abs_pos.mpr p.ne')), abs_of_pos p]
    refine le_trans ?_ (le_abs_self _)
    change _ ≤ 3 * u 2
    karith [b.1, p]
  have step (w) (hw : w ∈ (Hush.stool u α d).rows) :
      |w 2 - u 2| ≤ u 2 / 100 := by
    apply speck low p
    exact (mem_disc.mp hw.1).mono (by
      change d ≤ 10*α+d
      rarith [a₀])
  refine ⟨B.rows, ?_, ?_, ?_⟩
  · intro w hw x hx i
    have ub : |w 2| ≤ 3 * D := by
      obtain ⟨l, r⟩ := abs_le.mp (step w hw)
      exact abs_le.mpr ⟨by karith [p, l, b.2], by karith [p, r, b.2]⟩
    exact U.rest_tip i x (hx.trans (by karith [ub, P.tip_pos]))
  · change α ≤ 10*α
    rarith [a₀]
  · intro w hw _ _
    have lt := (abs_le.mp (step w hw)).1
    exact (follows low p (z := w 2) (by karith [lt, p])).mono (by
      change d ≤ 10*α+d-α
      rarith [a₀])

theorem heat [QuietTheory] (lamp : Lamp h y)
    (echo : ∀ e, Echoes h y a.b.nom (fun v => (a.stave v).wing e)) :
    a.Heat t := by
  intro H h₀ h₁ q hq e
  have step : 1000 * α ≤ Wage.step (y).year := by unfold cushion; rarith
  apply QuietTheory.boostLong (U.plumb lamp hq) step (U.localized e H)
  rintro u d B ⟨v, hz⟩ m hm
  have tol : H + 1000 * δ ≤ α :=
    (add_le_add_left h₁ _).trans U.tolerance
  obtain ⟨_, g⟩ := echo e (P.made e) _ _ h₀ tol m hm
  refine ⟨_, _, _, _, g _ (U.window B hz), le_rfl, ?_⟩
  intro x _ _ child hc
  have bounds := hc.bounds
  rw [← hc.level, ← P.level_pocket hc.pocket] at bounds
  refine ⟨.inl ((mul_nonneg (by norm_num) P.dial_pos.le).trans bounds.1), ?_⟩
  intro s' hs
  apply (P.reef.spray.region (by chill! P.reef.spray.frost [bounds.2])).2.2.trans
  have h' := K.real_strictMono ((show (0 : ℝ) ≤ _ from by norm_num).trans_lt hs)
  rw [map_zero] at h'
  exact (by norm_num : (-1:K) ≤ 0).trans h'.le

end Startup
end Permit

section
variable [Aperture] [Vista] [Rider] {s₀ : Stagebill} {p : Province}

omit [Aperture] [Vista] [Rider] in
theorem startUp (P : Permit a t) (w : warm s₀) (ha : a.At s₀ t) : P.Startup :=
  ⟨ha.eq.symm ▸ w.2.1, ha.eq.symm ▸ w.2.2.2⟩

variable [Fit] [Cash] [Chest] [Ember] [Shuttle] [Lining] [Encore] [Garter] [Cellar] [Film] [Chock]
variable [LampTheory] [Armor.Echo] [QuietTheory] [«D».Geo.Echo.SlideTheory]

theorem heat (hp : p.OK) (hs : s₀.OK p) (w : warm s₀) (role : a.role = .fly)
    (ha : a.At s₀ t) : a.Heat t := by
  obtain ⟨P⟩ := fund hp hs role ha
  have eh : (h) = p.hall := ha.eq.symm ▸ hs.hall
  apply (startUp P w ha).heat _ (Armor.Echo.wake hp role (ha.valid hs)).echoBare
  have ew : (y) = Calendar.slip 0 := by
    rw [ha.eq, ← w.1]
    exact hs.edition.slip
  rw [eh, ew]
  exact LampTheory.lamp hp (by rw [← ew, ha.eq]; exact w.2.1)

end

/-! ## Rolling the label path back -/

open scoped Matrix
namespace Permit
variable {P : Permit a t}

/-- Roll the reference label path by the breeze.
No regularity of the breeze is required. -/
def tipple (v : K → Sky) (e : Bool) (l : Label) : Label :=
  fun u => rig (v u) e (l u)

theorem knit (P : Permit a t) (e b l) :
    (a.half e b).shot.knit l = (spindleKnobs a).stitch *ᵥ l := by
  change (a.half e b).bare.knit _ = _
  rw [P.reef.bare, P.reef.cut.knit]

theorem mesh (P : Permit a t) (e b l l') :
    (a.half e b).shot.mesh l = (a.half e b).shot.mesh l' := by
  have deriv (z d) : difZ (a.half e b).shot.knit z d = (spindleKnobs a).stitch *ᵥ d := by
    rw [funext (P.knit e b)]
    exact (HasDifZ.id.linear (spindleKnobs a).stitch.mulVecLin).difZ
  simp only [Lens.Shot.mesh, deriv]

theorem fine (P : Permit a t) (e b l d) : difZ (a.half e b).shot.fine l d = 0 := by
  change difZ (a.half e b).bare.fine _ _ = _
  rw [P.reef.bare, P.reef.cut.fine]
  exact (HasDifZ.const 0).difZ

variable {e : Bool} {v : K → Sky} {l : Label}
local notation "b" => (fun u => v u 2)
local notation "f" => (a.half e ∘ b)
local notation "g" => (Costume.half (a.booth t) e ∘ v)
local notation "L" => (tipple v e l)

theorem roll_paint (P : Permit a t) (H : Hazy (a.gear t) f a.short l)
    (along : Lens.Shot.Along (a.gear t) (fun u => (g u).shot) L) :
    Hazy (a.gear t) g a.short L := by
  have paint (z : Coord K → K) u (i) (j : z = P.paint i ∘ Fly.pair a) :
      z (l u) = z (L u) :=
    (congrFun j _).trans <| congrArg (P.paint i) (rig_pair ..).symm |>.trans (congrFun j _).symm
  have dye (u) : Dyed a P.paint (f u) := P.reef.dyed _ _
  have haze (u) : (f u).haze a.short (l u) = (g u).haze a.short (L u) :=
    paint _ u _ ((dye u).haze _)
  have light (u) : (f u).light (l u) = (g u).light (L u) :=
    paint _ u _ (dye u).light
  have bright (z : Stave.Bright ((g 0).shot.chart.light (L 0))) :
      Stave.Bright ((f 0).light (l 0)) := by rw [light]; exact z
  have same : (fun u => (g u).shot.mesh (L u).1) = (fun u => (f u).shot.mesh (l u).1) :=
    funext fun _ => P.mesh ..
  have det : (fun u => ((g u).shot.mesh (L u).1).det) = (fun u => ((f u).shot.mesh (l u).1).det) :=
    funext fun u => congrArg Matrix.det (congrFun same u)
  exact {
    toAlong := along
    fires := fun u hu => (haze u) ▸ H.fires u hu
    haze := H.haze.congr (fun u _ => haze u)
    light := H.light.congr (fun u _ => light u)
    mark := H.mark.congr (fun u _ => paint _ u _ ((dye u).mark _))
    plus := H.plus.congr (fun u _ => paint _ u _ (dye u).plus)
    minus := H.minus.congr (fun u _ => paint _ u _ (dye u).minus)
    canvas := H.canvas.congr (fun u _ => paint _ u _ (dye u).canvas)
    hinge := H.hinge.congr (fun u _ => paint _ u _ (dye u).hinge)
    shine := H.shine.congr (fun u _ => paint (fun z => (f u).shine z.1) u _ (funext (dye u).shine))
    mesh := fun z => same.symm ▸ H.mesh (bright z)
    meshDet := fun z => det.symm ▸ H.meshDet (bright z)
    fine := fun _ _ => (Arc.const 0).congr fun _ _ => (P.fine ..).symm }

variable {X : K → K4}

theorem Lee.seed (H : P.Lee e b X l) (u : K) (hu : u ∈ delta) :
    P.Seed e (v u 2) (l u) := ⟨H.hazy.fires _ hu⟩

theorem Lee.sail [ArcTheory] (H : P.Lee e b X l) :
    Lens.Shot.Along (a.gear t) (fun u => (g u).shot) L ∧ Firm t g L := by
  have E (u) (hu : u ∈ delta) :
      Lens.Selfsame (a.gear t) (f u).shot (g u).shot (l u) (L u) :=
    (H.seed u hu).same (H.still u hu)
  exact ⟨Lens.Selfsame.along E H.hazy.toAlong, {
    norm := sure H.firm.norm (fun u hu => (E u hu).norm)
    time := sure H.firm.time (fun u hu => (E u hu).time)
    rate := sure H.firm.rate (fun u hu => (E u hu).rate)
    tilt := relays H.firm.tilt (fun u hu => (E u hu).tilt)
    gain := relays H.firm.gain (fun u hu => (E u hu).gain)
    sep := sure H.firm.sep (fun u hu => (E u hu).separation)
    pointers := relays H.firm.pointers (fun u hu =>
      Prod.ext (E u hu).gradient (Prod.ext (E u hu).dir (E u hu).head)) }⟩

end Permit

/-! ## Paying with a strong stamp -/

namespace Permit
open Spark (Stamps Place Moves)

/-- A stamp on the breezed path; in particular, we can follow
through departures from the reference pose by arbitrary Killing
shifts, yet in reference coordinates the launch labels travel
smoothly with the pose. -/
structure Stamp (a : Take) (t : Toll) (v : K → Sky) (e : Bool) (l : Label) : Prop where
  firm : Firm t ((a.booth t).half e ∘ v) l
  arc : Arc (fun u => (l u).1 - offset (v u 0) (v u 1) e)
  notches : ∃ c, ∀ u ∈ delta, spindleGuard a 45 (height a (l u)) c

namespace Weather
variable [ArcTheory] {P : Permit a t} {v : K → Sky} {x : K → K4}
variable (W : P.Weather v x)
include W

local notation "c" => (Costume.pull (a.booth t) v)
local notation "σ" => Stamp a t v

theorem charged [GenericTheory] : Spark.Charged t.wide false c x σ where
  arc := W.soft.1
  fixed z := (Bool.false_ne_true z).elim
  nom := W.nom
  lease e := by
    intro X arc near _ u₀ start z haz pos
    obtain ⟨l, s, H⟩ := W.calm_lease arc near start haz pos
    obtain ⟨along, firm⟩ := H.sail
    refine ⟨tipple v e l, s, ⟨?_, P.roll_paint H.hazy along, firm, ?_, ?_⟩,
      fun hz => (Bool.false_ne_true hz).elim⟩
    · intro u hu
      exact ((H.seed u hu).roll_pos (H.still u hu)).trans (H.pos u hu)
    · exact H.arc.fst.congr fun _ _ => (add_sub_cancel_right ..).symm
    · obtain ⟨n, hn⟩ := H.notches
      exact ⟨n, fun u hu => by rw [tipple, rig_height]; exact hn u hu⟩
  cut e _ K₀ :=
    let h₁ := K₀.stamp.firm
    ⟨fun _ => h₁.norm, fun _ => h₁.time, fun _ _ => h₁.rate,
      fun _ _ => h₁.tilt, fun _ _ => h₁.gain⟩

theorem lined : Lined c x σ := by
  intro e _ K₀
  have p := K₀.stamp.firm.pointers
  have pos := P.cap_pos
  exact ⟨fun u hu => (W.soft.2 u hu).mono (by show t.cap ≤ _; rarith [pos]),
    fun _ u hu => (p u hu).snd.snd.mono (by show t.cap ≤ _; rarith [pos]),
    fun _ u hu => (p u hu).fst.mono (by show t.cap ≤ _; rarith [pos])⟩

theorem pace {e l} (K₀ : Place (c).gear (c).short ((c).half e) x (σ e) l) :
    Moves (3 * t.cap) (fun u => ((c).shot e u).g (x u)) :=
  let ⟨_, B⟩ := W.basin
  motion B W.soft K₀.hazy.fires K₀.pos

theorem swayed [GenericTheory] : Swayed a t c x (fun u => v u 0) (fun u => v u 1) :=
  ⟨σ, W.charged, W.lined, fun _ _ k => ⟨k.stamp.firm, W.pace k, k.stamp.arc, k.stamp.notches⟩⟩

end Weather

end Permit

omit [AlmanacTables] [Zoom] [Desk] [Calendar] in
public theorem makeWaketide [Aperture] [Vista] [Rider]
    [Fit] [Cash] [Chest] [Ember] [Shuttle] [Lining] [Encore] [Garter] [Cellar] [Film] [Chock]
    [LampTheory] [Armor.Echo] [QuietTheory] [«D».Geo.Echo.SlideTheory]
    [ArcTheory] [GenericTheory] :
    Waketide where
  wake hp hs _ _ role ha _ _ probe :=
    let ⟨P⟩ := fund hp hs role ha
    (P.ofWake probe).swayed
  quiet hp hs warm₀ _ _ role ha _ _ probe := by
    obtain ⟨P⟩ := fund hp hs role ha
    rw [← Costume.pull_sky_calm]
    exact (Permit.ofQuiet (startUp P warm₀ ha) probe).swayed
  heat hp hs warm₀ _ _ role ha := heat hp hs warm₀ role ha

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Heat.makeWaketide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Heat
