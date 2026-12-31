module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The anchor and the bed

First check for using the slate procedure in ADS demit: prepare
inputs by cutting off prior work against the anchor, with all the
necessary prices and regularity for the Era studio. In both solves
we use the same conventions.

See `Pict/House` for the conventions on masks.
Here we relate the various regions: the goal ROI (on the positive
side), the region where we allow work (on both sides), track of the
anchor metric and area of cleaning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc T.Glide

open Ultra

section
namespace House

variable [Request] [Design] [Forecast] [Zoom] (b : House)

/-! ## Comparing prices

Note there are two menus here. For comparisons by `xpay`, a typical
invocation is `xpay b.c.y.pos [v.pages, v.fee]` when using `b.c`
expressions and next-year expressions. Mind syntactic matching.
-/

theorem track_db : b.track < b.c.db := by xpay b.c.y.pos []

theorem track_width : b.track ≤ b.c.F75 := by xpay b.c.y.pos []

theorem wcart_width (a) : (b.frame a).wcart ≤ b.c.F75 := by
  change (b.frame a).wfee + geo b.c.y ≤ _
  have e : 2*b.c.db ≤ (b.frame a).wfee ∧ (b.frame a).wfee ≤ b.c.ω :=
    (b.frame a).wfee_bounds
  xpay b.c.y.pos [e]

abbrev ticket : ℝ := b.z.x * b.z.page.v 225

theorem ticket_pos : 0 < b.ticket := by xpay b.z.pos []

namespace Lawful

variable {b} (v : b.Lawful)
include v

theorem dial : b.z.dial = b.c.d :=
  congrArg Dial.atPrices (b.y.dialPrices_step b.z v.age_ne v.old_page v.old v.fee)

theorem pages : b.c.m.Next b.z.page := v.page

theorem ticket_le : b.ticket ≤ b.c.f * b.c.m.v 230 := by
  xpay b.c.y.pos [v.pages, v.fee]

theorem level_map {X Y : K4} {p}
    (h : High (p+geo b.c.y) (X-Y)) : High p (b.h.level X - b.h.level Y) :=
  Door.high_level v.chance.regular h

theorem ground_wide (a) {X} (h : X ∈ b.ground) :
    disc (b.frame a).wcart X ⊆ b.ground := by
  intro Y g
  have le : b.track ≤ (b.frame a).wfee :=
    b.track_db.le.trans ((show b.c.db ≤ (2*b.c.db) by linarith only [b.c.db_pos]).trans
      (b.frame a).wfee_bounds.1)
  have m : High b.track (b.h.level Y - b.h.level X) :=
    (v.level_map g).mono le
  change High .. at h ⊢
  simpa using m.add h

end Lawful

/-! ## Carriage of cleaning

Work with a fuzzy carriage containing all critical masks; it still
sits comfortably inside the track and region of venue agreement.
-/

def carriage : Set K4 :=
  {X | Fuzzy (b.h.level X) (2.1*b.c.d.Ldiam) ∧
       Fuzzy (-b.h.level X) (2.1*b.c.d.Ldiam)}

theorem enters_carriage {X} (h : |b.h.level X| ≤ 2.1*b.c.d.Ldiam) :
    X ∈ b.carriage :=
  ⟨.of_le ((le_abs_self _).trans h), .of_le ((neg_le_abs _).trans h)⟩

theorem carriage_bound {X} (h : X ∈ b.carriage) :
    |b.h.level X| ≤ 3*b.c.d.Ldiam := by
  have p : 0 ≤ 2.1*b.c.d.Ldiam := mul_nonneg (by norm_num) b.c.L_pos.le
  have f : (1 : ℝ) < 10/7 := by norm_num
  have u := h.1.coeff p f
  have l := h.2.coeff p f
  rw [map_div₀, map_ofNat, map_ofNat] at u l
  rw [abs_le]
  constructor
  · linarith only [l]
  · linarith only [u]

theorem carriage_price {X} (h : X ∈ b.carriage) :
    Price (2*b.c.db) (b.h.level X) := by
  have e : Price (2*b.c.db) (3*b.c.d.Ldiam) := by zprice [b.c.L_exact]
  exact e.of_abs_le ((b.carriage_bound h).trans (le_abs_self _))

theorem carriage_price' {X} (h : X ∈ b.carriage) :
    Price b.c.db (b.h.level X) :=
  (b.carriage_price h).mono (by linarith only [b.c.db_pos])

theorem carriage_ground : b.carriage ⊆ b.ground :=
  fun _ h => (b.carriage_price' h).high b.track_db

theorem work_carriage (a) : (b.frame a).work ⊆ b.carriage := by
  intro X h
  have e : |b.h.level X| ≤ 0.6*b.c.d.Ldiam := (b.frame a).workX_bound h
  exact b.enters_carriage (by linarith only [e, b.c.L_pos])

theorem seat_carriage (a) {X} (h : (b.frame a).seat X ≠ 0) : X ∈ b.carriage := by
  obtain ⟨l, u⟩ := (b.frame a).seatX_range h
  have lo : -1.9e-5*b.c.d.Ldiam < b.h.level X := l
  have hi : b.h.level X < 2.009*b.c.d.Ldiam :=
    u.trans_le (b.frame a).ranking.2.2
  exact b.enters_carriage (abs_le.mpr ⟨
    by linarith only [lo, b.c.L_pos],
    by linarith only [hi, b.c.L_pos]⟩)

namespace Lawful

variable {b} (v : b.Lawful)
include v

theorem carriage_wide {X} (h : X ∈ b.carriage) :
    disc (2*b.c.db + geo b.c.y) X ⊆ b.carriage := by
  intro Y g
  have p : Low (2*b.c.db) (2.1*b.c.d.Ldiam) := by zprice [b.c.L_exact]
  exact ⟨h.1.perturb p (v.level_map g), h.2.perturb p
    (by simpa only [neg_sub_neg,neg_sub] using (v.level_map g).neg)⟩

theorem carriage_width {X} (h : X ∈ b.carriage) :
    disc b.c.F75 X ⊆ b.carriage :=
  fun _ g => v.carriage_wide h (High.mono g (by xpay b.c.y.pos []))

theorem venue_carriage {X} (h : X ∈ b.carriage) (i) :
    b.active.venue i X = b.cart X :=
  v.venue _ (by rw [v.dial]; exact b.carriage_bound h)

theorem ga_price {X} (h : X ∈ b.carriage) (i) :
    Price b.ticket (b.ga X - b.active.venue i X) := by
  rw [v.venue_carriage h]
  exact (v.ga_close (b.carriage_ground h)).mono v.ticket_le

theorem start_pos : 0 < b.start := by
  unfold Purse.start
  rw [v.dial]
  exact mul_pos (by norm_num) b.c.a_pos

theorem goal_pos : 0 < b.goal :=
  v.goal_at.1.pos v.start_pos

theorem roi_carriage : b.roi ⊆ b.carriage := by
  intro X h
  have p : 0 < b.h.level X := h.1.pos v.goal_pos
  refine ⟨h.2.trans_right ?_, .of_le ?_⟩
  · rw [v.dial]
    exact mul_le_mul_of_nonneg_right (by norm_num) b.c.L_pos.le
  · linarith only [b.c.L_pos, p]

end Lawful

/-! ## Applying a mask -/

open scoped ComplexConjugate

variable {τ : Type}

structure Shade (m : K4 → K) : Prop where
  width : UniformZ b.c.F75 m
  price (X) : Price 0 (m X)
  turn (i : Sky) (X) : m (i.turn.pos X) = m X
  off {X} : X ∉ b.carriage → m X = 0

def blend (m : K4 → K) (g : Line τ) : Line τ :=
  fun k X => g k X + m X • (b.ga X - g k X)

theorem clean_blend (a) (g : Line τ) :
    b.clean a g = b.blend (fun X => 1 - (b.frame a).trim X) g := by
  funext k X
  unfold clean blend
  rw [sub_smul, one_smul, ← neg_sub (g k X) (b.ga X), smul_neg]
  abel

theorem set_blend (a) (g : Line τ) :
    b.set a g = b.blend (b.frame a).seat (b.clean a g) := by
  funext k X
  unfold set blend
  rw [← neg_sub (b.ga X) (b.clean a g k X), smul_neg, sub_neg_eq_add]

theorem Shade.keep {b : House} {m} (s : b.Shade m) {X} (h : X ∉ b.carriage)
    (g : Line τ) (k) : b.blend m g k X = g k X := by
  rw [blend, s.off h, zero_smul, add_zero]

namespace Lawful

variable {b} (v : b.Lawful)
include v

theorem depth_turn (a) (i : Sky) X :
    (b.frame a).depth (i.turn.pos X) = (b.frame a).depth X :=
  v.valid.level_turn ..

theorem trim_turn (a) (i : Sky) X :
    (b.frame a).trim (i.turn.pos X) = (b.frame a).trim X :=
  congrArg (b.frame a).trimX (v.depth_turn a i X)

theorem seat_turn (a) (i : Sky) X :
    (b.frame a).seat (i.turn.pos X) = (b.frame a).seat X :=
  congrArg (b.frame a).seatX (v.depth_turn a i X)

theorem hook_turn (a) (i : Sky) X :
    (b.frame a).hook (i.turn.pos X) = (b.frame a).hook X :=
  congrArg (b.frame a).hookX (v.depth_turn a i X)

theorem trim_shade [ElemTheory] (a) :
    b.Shade (fun X => 1 - (b.frame a).trim X) where
  width := by
    have u := (b.frame a).trim_uniform v.chance
    exact ⟨LiftsOn.sub (.const _) u.lifts, fun X =>
      Hol.sub (.const _) ((u.hol X).mono
        fun _ g => High.mono g (b.wcart_width a))⟩
  price X := Price.one.sub ((b.frame a).trimX_price _)
  turn i X := by rw [v.trim_turn]
  off h := sub_eq_zero.mpr ((b.frame a).trimX_off fun w => h (b.work_carriage a w)).symm

theorem seat_shade [ElemTheory] (a) : b.Shade (b.frame a).seat where
  width := by
    have u := (b.frame a).seat_uniform v.chance
    exact ⟨u.lifts, fun X => (u.hol X).mono fun _ g => High.mono g (b.wcart_width a)⟩
  price X := (b.frame a).seatX_price _
  turn := v.seat_turn a
  off h := by_contra fun g => h (b.seat_carriage a g)

/-- Restore width after an edit in the carriage. -/
theorem edit_width {T Y R S : Type} [Sub T] [Prices T] [Arcs T] [Arcs Y]
    [Reps T R] [Reps Y S] {w : ℝ} {g f : T × K4 → Y}
    (hw : 2*b.c.db + geo b.c.y ≤ w) (u : UniformZ w g)
    (off : ∀ z, z.2 ∉ b.carriage → g z = f z)
    (lifts : LiftsOn f {z | z.2 ∈ b.ground})
    (hol : ∀ z, z.2 ∈ b.carriage → Hol f (disc w z)) :
    UniformZ w f where
  lifts := by
    have e : Lifts (fun z : T × K4 => b.h.level z.2) :=
      LiftsOn.id.snd.post v.chance.lifts_level
    refine LiftsOn.glue₂ (DetectOn.highK e b.track) (DetectOn.not_priceK e b.c.db)
      ?_ (lifts.mono fun _ h => h.2) ?_
    · intro z _
      by_cases h : Price b.c.db (b.h.level z.2)
      · left; exact h.high b.track_db
      · exact Or.inr h
    · exact (u.lifts.restrict _).congr fun _ h => off _ fun c => h.2 (b.carriage_price' c)
  hol z := by
    by_cases h : z.2 ∈ b.carriage
    · exact hol z h
    · apply (u.hol z).congr
      intro y hy
      have k : High w (y.2 - z.2) := (high_prod_iff.mp hy).2
      have t : High w (z.2 - y.2) := by simpa using k.neg
      exact off _ fun c => h (v.carriage_wide c (t.mono hw))

theorem blend_width {g : Line τ} {m}
    (u : Width b.c.F75 g) (s : b.Shade m) :
    Width b.c.F75 (b.blend m g) := by
  apply v.edit_width (by xpay b.c.y.pos []) u (fun z h => (s.keep h _ _).symm)
  · exact (u.lifts.restrict _).add ((LiftsOn.id.snd.post s.width.lifts).smul
      ((v.ga_rate.lifts.comp LiftsOn.id.snd (fun _ h => h)).sub (u.lifts.restrict _)))
  · intro z h x k d
    have g_arc := u.hol z k d
    have m_arc := s.width.hol z.2 k.snd fun _ h => (high_prod_iff.mp (d h)).2
    have a_arc := v.ga_rate.hol z.2 (b.carriage_ground h) k.snd fun _ h =>
      ((high_prod_iff.mp (d h)).2).mono b.track_width
    exact g_arc.add (m_arc.smul (a_arc.sub g_arc))

omit v [Request] [Design] [Forecast] in
private theorem unmat_blend (i : Rotate.Iso) (G A : KM) (x : K) :
    i.unmat (G + x • (A - G)) = i.unmat G + x • (i.unmat A - i.unmat G) := by
  unfold Rotate.Iso.unmat
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

theorem blend_bed {a} {g : Line τ} {m} (p : b.Bed a g) (s : b.Shade m) :
    b.Bed a (b.blend m g) where
  width := v.blend_width p.width s
  symm k X := by
    by_cases h : X ∈ b.carriage
    · exact (p.symm k X).add (((v.ga_symm (b.carriage_ground h)).sub (p.symm k X)).smul _)
    · rw [s.keep h]
      exact p.symm ..
  real k X i j := by
    by_cases h : X ∈ b.carriage
    · rw [blend, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Algebra.smul_def, map_add, map_mul, map_sub, p.real k X i j,
        v.ga_real (b.carriage_ground h)]
      exact congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) (KC.conj_ofK _) rfl)
    · rw [s.keep h]
      exact p.real ..
  sync := {
    beat := by
      intro _ h r i
      funext X
      rw [blend, blend, p.sync.beat h]
    turn := by
      intro r i j
      funext X
      rw [Rotate.Iso.pull, blend, blend, unmat_blend, s.turn, p.sync.turn, Rotate.Iso.pull]
      by_cases h : X ∈ b.carriage
      · have e := v.ga_turn i (b.carriage_ground h)
        rw [Rotate.Iso.pull] at e
        rw [e]
      · rw [s.off h, zero_smul, zero_smul] }
  price := by
    intro k X
    change Price b.ticket (b.blend m g k X - b.active.venue (sky k) X)
    have e : Price b.ticket (g k X - b.active.venue (sky k) X) := p.price k X
    by_cases h : X ∈ b.carriage
    · have p' := (v.ga_price h (sky k)).sub e
      rw [sub_sub_sub_cancel_right] at p'
      have q := (s.price X).smul p'
      rw [zero_add] at q
      rw [blend, add_sub_right_comm]
      exact e.add q
    · rw [s.keep h]
      exact e

theorem clean_bed [ElemTheory] {a} {g : Line τ} (p : b.Bed a g) :
    b.Bed a (b.clean a g) := by
  rw [clean_blend]
  exact v.blend_bed p (v.trim_shade a)

theorem set_bed [ElemTheory] {a} {g : Line τ} (p : b.Bed a g) :
    b.Bed a (b.set a g) := by
  rw [set_blend]
  exact v.blend_bed (v.clean_bed p) (v.seat_shade a)

end Lawful

end House
end

/-! ## Locality away from fresh work

This is the exact dormancy assertion needed to start every slate step.
If the move ends still inside the atrium but outside the work region,
it's on the positive side and we can use positive-door locality.
Otherwise, use the negative shutter of the Arcade: from out there,
changes in the atrium can't be felt either.
-/

section
namespace House

open Clip

variable [Zoom]

/-- Linearity of air moves, from a singleton background. -/
theorem echo_sub {B} {r : Track B} {a : B}
    (clear : r.Clear (fun _ : Unit × (Empty → K) => a))
    {E} (he : E ∈ r.move)
    {f g} (hf : Lifts f) (hg : Lifts g) :
    E a (f-g) = E a f - E a g := by
  let F : Strip Unit Empty := fun _ z => (f-g) z.2
  let G : Strip Unit Empty := fun _ z => g z.2
  have hF : Hull.Good F := fun _ => LiftsOn.id.snd.post (hf.sub hg)
  have hG : Hull.Good G := fun _ => LiftsOn.id.snd.post hg
  have h := (clear.2 _ he).map_add hF hG (fun i => (hF i).add (hG i))
  rw [eq_sub_iff_add_eq]
  have eq : E a (f-g+g) = E a (f-g) + E a g := by
    funext X; exact congrFun (congrFun h ()) (0,X)
  rw [← eq, sub_add_cancel]

variable [Request] [Design] [Forecast]

namespace Lawful

variable {b : House} (v : b.Lawful)
include v

theorem inRange_iff (x) :
    InRange b.z x ↔
      Fuzzy (-x) (0.3*b.c.d.Ldiam) ∧ Fuzzy x (2*b.c.d.Ldiam) := by
  unfold InRange
  rw [v.dial, Fuzzy.range b.c.L_pos.le (by norm_num) (by norm_num)]
  rw [map_ofNat, map_neg, show K.real 0.3 = 0.3 by
      rw [show (0.3 : ℝ) = 3/10 by norm_num, map_div₀, map_ofNat, map_ofNat]; norm_num,
    neg_mul, ← Fuzzy.neg_iff, neg_neg]

theorem inRange_price {x} (h : InRange b.z x) : Price (2*b.c.db) x := by
  by_cases hx : 0 ≤ x
  · exact ((v.inRange_iff x).mp h).2.price hx (by zprice [b.c.L_exact])
  · have p := ((v.inRange_iff x).mp h).1.price (by simpa using (lt_of_not_ge hx).le)
      (p := 2*b.c.db) (by zprice [b.c.L_exact])
    simpa using p.neg

theorem atrium_iff (X) :
    X ∈ Atrium b.h.ann b.z ↔ InRange b.z (b.h.level X) := by
  constructor
  · rintro ⟨x, h, rfl⟩
    have band := v.chance.halo_band (b.c.db_halo₂ (v.inRange_price h))
    change InRange b.z (b.c.b.level (b.c.b.pocketChart x))
    rwa [Door.level_chart v.chance.regular band]
  · intro h
    have tube := v.chance.halo_tube (b.c.db_halo₂ (v.inRange_price h))
    obtain ⟨q,band,rfl⟩ := Door.exists_pocket v.chance.regular tube
    refine ⟨q, ?_, rfl⟩
    change InRange b.z (q 2)
    rwa [← Door.level_chart v.chance.regular band]

theorem work_atrium (a) :
    (b.frame a).work ⊆ Atrium b.h.ann b.z := by
  intro X hx
  obtain ⟨l,r⟩ := (b.frame a).workX_iff.mp hx
  rw [v.atrium_iff, v.inRange_iff]
  refine ⟨l, r.trans_right ?_⟩
  exact (b.frame a).width_le.trans (mul_le_mul_of_nonneg_right (by norm_num) b.c.L_pos.le)

theorem start_exact : ExactPrice (b.c.f*10) b.start := by
  unfold Purse.start
  rw [v.dial]
  zprice [b.c.a_exact]

theorem start_width (a) : b.start ≤ (b.frame a).width := by
  have lt : (b.frame a).wfee < b.c.f*10 :=
    lt_of_le_of_lt (b.frame a).wfee_bounds.2 (show b.c.ω < _ from by xpay b.c.y.pos [])
  zprice +sign [lt, v.start_exact, (b.frame a).width_exact, (b.frame a).width_pos]

theorem wall_width (a) : ¬ Fuzzy b.wall (b.frame a).width := by
  intro h
  have t := h.two_mul (b.frame a).width_pos.le
  have k : (b.frame a).width ≤ 1e-10 * b.c.d.Ldiam := (b.frame a).width_le
  rw [Purse.wall, v.dial] at t
  linarith only [t,k,b.c.L_pos]

/-- A purse door between right edge of work and further observation. -/
theorem door_near (a) {X} (hx : X ∈ Atrium b.h.ann b.z)
    (out : X ∉ (b.frame a).work) :
    ∃ φ, b.At φ ∧ X ∈ b.door φ ∧ b.door φ ⊆ (b.frame a).workᶜ := by
  rw [v.atrium_iff, v.inRange_iff] at hx
  let φ := min (b.h.level X) b.wall
  have gap : ¬ Fuzzy φ (b.frame a).width := by
    unfold φ
    rcases le_total (b.h.level X) b.wall with g|g
    · rw [min_eq_left g]
      exact fun h => out ((b.frame a).workX_iff.mpr ⟨hx.1,h⟩)
    · rw [min_eq_right g]
      exact v.wall_width a
  refine ⟨φ, ⟨.of_le ((v.start_width a).trans ?_), .of_le (min_le_right ..)⟩,
    ⟨.of_le (min_le_left ..), ?_⟩, ?_⟩
  · exact le_of_not_gt (fun g => gap (.of_le g.le))
  · rw [v.dial]
    exact hx.2
  · intro Y hy w
    exact gap (hy.1.trans ((b.frame a).workX_iff.mp w).2)

theorem work_locality (a) :
    b.active.air.Locality (b.frame a).workᶜ where
  wide := by
    refine ⟨(b.frame a).wcart, fun X h Y d w => h
      ((b.frame a).work_wide v.chance w ?_)⟩
    change High _ _
    simpa using (show High (b.frame a).wcart (Y-X) from d).neg
  echo {E} he i {f g} hf hg eq X out := by
    by_cases hx : X ∈ Atrium b.h.ann b.z
    · obtain ⟨_,atφ,x,sub⟩ := v.door_near a hx out
      exact (v.valid.locality atφ).echo he i hf hg (eq.mono sub) x
    · have u : Function.support (f-g) ⊆ (b.frame a).work := by
        intro Y h
        by_contra o
        exact h (sub_eq_zero.mpr (eq o))
      have e : E i (f-g) X = 0 :=
        by_contra fun h => hx (v.arcade.shutter he i (f-g) (hf.sub hg)
          (u.trans (v.work_atrium a)) h)
      rw [echo_sub (v.valid.active.clear _) he hf hg] at e
      · exact sub_eq_zero.mp e
      · exact fun _ j => ⟨i j, 0, Price.zero, by simp⟩

theorem blank_locality {U} (h : b.active.air.Locality U) :
    b.blank.air.Locality U :=
  ⟨h.wide, fun g => h.echo (v.blank_move g)⟩

end Lawful
end House
end

section
namespace House

variable [Request] [Design] [Forecast] [Zoom]

namespace Lawful

variable {b : House} (v : b.Lawful)
include v

theorem mint (a) : (b.studio a).Mint b.z.year 0 ∅ := by
  cases a
  · exact v.valid.active
  · exact v.valid.blank

theorem room (a) : b.c.F75 ≤ (b.studio a).room := by
  rw [v.width, (v.mint a).room, ← v.valid.active.room]
  exact v.valid.room

theorem w (a) : b.c.F75 ≤ (b.studio a).w :=
  (v.room a).trans (v.mint a).room_le

theorem w_eq (a a') : (b.studio a).w = (b.studio a').w := by
  rw [(v.mint a).w, (v.mint a').w]

theorem cast {σ τ : Type} [Finite σ] [Finite τ] {a}
    {q : b.ListSlate a σ τ} (r : q.Ready) : q.Cast :=
  ⟨r, (v.mint a).toWorks, v.room a⟩

theorem studio_locality (a) :
    (b.studio a).air.Locality (b.frame a).workᶜ := by
  cases a
  · exact v.work_locality .fan
  · exact v.blank_locality (v.work_locality .emit)

theorem studio_rotates (a) : (b.studio a).Rotates := by
  cases a
  · exact v.rotates
  · exact v.blank_rotates

theorem studio_repeats {a i} (h : (b.frame a).beat i) : (b.studio a).Repeats i := by
  cases a
  · exact v.repeats h
  · exact v.blank_repeats h

end Lawful
end House
end

/-! ## Summation on lines -/

section

variable [Zoom] {σ τ : Type}

section

variable {ι : Type*} {s : Finset ι} {f g : ι → Line τ}

theorem Symm.sum (h : ∀ i ∈ s, Symm (f i)) : Symm (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Symm.add) Symm.zero h

theorem Pair.sum (h : ∀ i ∈ s, Pair (f i) (g i)) :
    Pair (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k X i j
  simp only [Finset.sum_apply, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun _ m => h _ m ..

theorem Width.sum [RawTheory] [Finite τ] {w} (h : ∀ i ∈ s, Width w (f i)) :
    Width w (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Width.add) Width.zero h

theorem Taped.sum {P : Cloth σ τ} {d} (st : Hull.Stable (P d))
    (h : ∀ i ∈ s, Taped P d (f i)) : Taped P d (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Taped.add st) (Taped.zero st) h

variable [Request] [Design] [Forecast] {p : Frame}

theorem Sync.sum (h : ∀ i ∈ s, Sync p (f i)) : Sync p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Sync.add) Sync.zero h

theorem Fresh.sum (h : ∀ i ∈ s, Fresh p (f i)) : Fresh p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Fresh.add) Fresh.zero h

end

variable {s : Studio} {f : Panel s σ τ}

namespace Panel

def score (f : Panel s σ τ) (k : Key τ) : Series (s.Tag σ) MF :=
  ⟨fun d => f d k⟩

variable [Finite σ]

theorem eval_apply (f : Panel s σ τ) (k) : f.eval k = (f.score k).eval s.cap :=
  (Finset.sum_apply ..)

theorem Real.eval (h : f.Real) (ws : s.Specs) : Pair f.eval f.eval := by
  intro k X i j
  rw [Panel.eval_apply]
  have e : s.Paired (f.score k) (f.score k) := fun _ hd => h hd k
  exact e.eval ws ..

theorem eval_add (f g : Panel s σ τ) : Panel.eval (f+g) = f.eval + g.eval :=
  Finset.sum_add_distrib

theorem eval_sub (f g : Panel s σ τ) : Panel.eval (f-g) = f.eval - g.eval :=
  Finset.sum_sub_distrib _ _

theorem eval_zero : Panel.eval (0 : Panel s σ τ) = 0 :=
  Finset.sum_eq_zero (fun _ _ => rfl)

end Panel

variable [Request] [Design] [Forecast] [Finite σ] {p : Frame}

theorem Slate.g_eval (q : Slate p s σ τ) (h : Panel s σ τ) :
    q.g h = q.base.eval + h.eval := by
  rw [← Panel.eval_add]
  funext k
  exact (Panel.eval_apply (q.base+h) k).symm

namespace Slate.Paid

variable {q : Slate p s σ τ} {h : Panel s σ τ} {u w} (i : q.Paid u w h)
include i

theorem eval_fresh : Fresh p h.eval :=
  .sum (fun _ m => (i.line (MI.mem_cap.mp m)).fresh)

theorem eval_sync : Sync p h.eval :=
  .sum (fun _ m => (i.line (MI.mem_cap.mp m)).sync)

theorem eval_symm : Symm h.eval :=
  .sum (fun _ m => (i.line (MI.mem_cap.mp m)).symm)

theorem eval_width [Finite τ] [RawTheory] : Width w h.eval :=
  .sum (fun _ m => (i.line (MI.mem_cap.mp m)).width)

theorem line_price {t d} (hd : d.size ≤ s.cap)
    (le : q.Bills d → t ≤ q.cost d + u * s.fee) :
    Price t (h d) := by
  by_cases b : q.Bills d
  · exact (i.line hd).price.mono (le b)
  · rw [(i.line hd).null b]
    exact Price.zero

theorem eval_price {t}
    (le : ∀ ⦃d⦄, d.size ≤ s.cap → q.Bills d → t ≤ q.cost d + u * s.fee) :
    Price t h.eval :=
  .sum (fun _ m => i.line_price (MI.mem_cap.mp m) (le (MI.mem_cap.mp m)))

end Slate.Paid

end

variable [Request] [Design] [Forecast] [Zoom] {σ τ : Type}

open scoped Classical

/-! ## Sheet of base prices

A shortcut for issuing the base. Use a static tag (one general
price) and thick tags (at better prices). On the support of the
thick part we charge the prior work against the *anchor*. Each
thick tag starts non-static, thus will be billed.

Obviously, users prove tape and budget rules.
-/

abbrev dot {s : Studio} (i : σ) : MI (s.Tag σ) := MI.basis (.inl i)

theorem Slate.stat_dot {p : Frame} {s : Studio} (q : Slate p s σ τ) (i) :
    q.Stat (Pict.dot i) ↔ i = q.stat := by
  constructor
  · intro h
    by_contra ne
    have e := h _ (Sum.inl.inj.mt ne)
    rw [Pict.dot, MI.basis_self] at e
    contradiction
  · rintro rfl
    exact fun _ ne => MI.basis_ne ne

namespace House

variable (b : House)

def flat (a : Act) (g : Line τ) : Line τ :=
  b.set a g - venue (b.studio a)

variable {η : Type} [Fintype η]

def stamps (a : Act) (g : Line τ) (stat : σ) (tag : η → σ) (income : η → Line τ) :
    Panel (b.studio a) σ τ :=
  fun d => (if d = 0 then venue (b.studio a) else 0) +
    (if d = dot stat then b.flat a g else 0) +
    ∑ j, if d = dot (tag j) then income j else 0

def sheet (a : Act) (g : Line τ) (stat : σ) (tag : η → σ) (income : η → Line τ)
    (cost : MI ((b.studio a).Tag σ) → ℝ)
    (tape : Cloth ((b.studio a).Tag σ) τ) : b.ListSlate a σ τ :=
  ⟨b.stamps a g stat tag income, stat, cost, tape⟩

/-- Base on this sheet. -/
structure Sheet (a : Act) (g : Line τ) (tag : η → σ) (income : η → Line τ)
    (q : b.ListSlate a σ τ) : Prop where
  inj : Function.Injective tag
  ne (j) : tag j ≠ q.stat
  total : ∑ j, income j = b.insert a g
  stamps : q.base = b.stamps a g q.stat tag income

theorem sheet_single (a : Act) (g : Line τ) {stat thick : σ} (ne : thick ≠ stat)
    (cost tape) :
    b.Sheet a g (fun _ : Unit => thick) (fun _ => b.insert a g)
      (b.sheet a g stat (fun _ : Unit => thick) (fun _ => b.insert a g) cost tape) :=
  ⟨fun _ _ _ => rfl, fun _ => ne, by simp, rfl⟩

/-- Checks for using sheet to make a plan. -/
structure Issue [Finite σ] [Finite τ] (a : Act) (g : Line τ)
    (q : b.ListSlate a σ τ) : Prop where
  entry : b.Entry a g
  budget : (b.studio a).Budget q.cost
  small : q.cost (dot q.stat) + 2 * (b.studio a).fee ≤ b.ticket
  warm {d} : d.size ≤ (b.studio a).cap → Studio.cool b.z.year * d.size ≤ q.cost d
  bills {d} : d.size ≤ (b.studio a).cap → q.Bills d → b.ticket ≤ q.cost d
  deck : (b.studio a).Deck lens q.tape
  hook : Hook (b.frame a) q.tape
  static : Taped q.tape (dot q.stat) (b.flat a g)

structure Expense (a : Act) (tag : σ) (z : Line τ) (q : b.ListSlate a σ τ) : Prop where
  symm : Symm z
  width : Width b.c.F75 z
  real : Pair z z
  sync : Sync (b.frame a) z
  price : Price (q.cost (dot tag) + 2 * (b.studio a).fee) z
  taped : Taped q.tape (dot tag) z

/-- Charging the expensive tag. Need the better price only on
points marked by both seat and trim. -/
theorem insert_apply (a : Act) (g : Line τ) (k X) :
    b.insert a g k X = (b.frame a).seat X •
      ((b.frame a).trim X • (g k X - b.ga X)) := by
  rw [insert, Pi.sub_apply, Pi.sub_apply, set, sub_sub_cancel, clean,
    add_sub_cancel_left]

variable {b} {a : Act} {g : Line τ} {tag : η → σ} {income : η → Line τ}
  {q : b.ListSlate a σ τ}

theorem insert_price {t} (p : ∀ k X, (b.frame a).seat X ≠ 0 →
    (b.frame a).trim X ≠ 0 → Price t (g k X - b.ga X)) :
    Price t (b.insert a g) := by
  intro k X
  rw [insert_apply]
  by_cases s : (b.frame a).seat X = 0
  · rw [s, zero_smul]
    exact Price.zero
  by_cases u : (b.frame a).trim X = 0
  · rw [u, zero_smul, smul_zero]
    exact Price.zero
  have w : Price 0 ((b.frame a).trim X) := (b.frame a).trimX_price _
  have z : Price 0 ((b.frame a).seat X) := (b.frame a).seatX_price _
  simpa only [zero_add] using z.smul (w.smul (p k X s u))

theorem insert_expense [Finite τ] [ElemTheory] [RawTheory] {j}
    (v : b.Lawful) (p : b.Bed a g)
    (price : Price (q.cost (dot j) + 2 * (b.studio a).fee) (b.insert a g))
    (tape : Taped q.tape (dot j) (b.insert a g)) :
    b.Expense a j (b.insert a g) q := by
  have pb := v.set_bed p
  have cb := v.clean_bed p
  exact ⟨cb.symm.sub pb.symm, cb.width.sub pb.width, cb.real.sub pb.real,
    cb.sync.sub pb.sync, price, tape⟩

namespace Sheet

variable (s : b.Sheet a g tag income q)
include s

theorem head : q.base 0 = venue (b.studio a) := by
  rw [s.stamps, House.stamps, ite_eq_left rfl,
    ite_eq_right (Ne.symm (MI.basis_ne_zero _)), add_zero, Finset.sum_eq_zero, add_zero]
  exact fun _ _ => ite_eq_right (Ne.symm (MI.basis_ne_zero _))

theorem thick_ne (j) : dot (s := b.studio a) (tag j) ≠ dot q.stat :=
  fun h => s.ne _ (Sum.inl.inj (MI.basis_inj.mp h))

theorem static : q.base (dot q.stat) = b.flat a g := by
  rw [s.stamps, House.stamps, ite_eq_right (MI.basis_ne_zero _), ite_eq_left rfl,
    zero_add, Finset.sum_eq_zero, add_zero]
  exact fun _ _ => ite_eq_right (s.thick_ne _).symm

theorem thick_stamp (j) : q.base (dot (tag j)) = income j := by
  rw [s.stamps, House.stamps, ite_eq_right (MI.basis_ne_zero _), ite_eq_right (s.thick_ne _),
    zero_add, zero_add, Finset.sum_eq_single_of_mem j (Finset.mem_univ j), ite_eq_left rfl]
  intro k _ e
  exact ite_eq_right (fun h => e (s.inj (Sum.inl.inj (MI.basis_inj.mp h.symm))))

theorem other {d} (n0 : d ≠ 0) (ns : d ≠ dot q.stat) (nt : ∀ j, d ≠ dot (tag j)) :
    q.base d = 0 := by
  rw [s.stamps, House.stamps, ite_eq_right n0, ite_eq_right ns, zero_add, zero_add]
  exact Finset.sum_eq_zero (fun _ _ => ite_eq_right (nt _))

theorem cases {P : MI ((b.studio a).Tag σ) → Line τ → Prop}
    (zero : P 0 (venue (b.studio a)))
    (stat : P (dot q.stat) (b.flat a g))
    (mark : ∀ j, P (dot (tag j)) (income j))
    (other : ∀ d, P d 0)
    (d) : P d (q.base d) := by
  by_cases x : d = 0
  · rwa [x,s.head]
  by_cases y : d = dot q.stat
  · rwa [y,s.static]
  by_cases z : ∃ j, d = dot (tag j)
  · obtain ⟨j,rfl⟩ := z
    rw [s.thick_stamp]; exact mark j
  rw [s.other x y (fun j h => z ⟨j,h⟩)]
  exact other d

theorem sum {U : Finset (MI ((b.studio a).Tag σ))} (z : 0 ∈ U) (st : dot q.stat ∈ U) :
    ∑ d ∈ U, q.base d = b.set a g + ∑ j, if dot (tag j) ∈ U then income j else 0 := by
  rw [s.stamps]
  unfold House.stamps
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left z, ite_eq_left st, flat, add_sub_cancel, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq']

variable (v : b.Lawful)
include v

theorem flip (d) : q.base ((b.studio a).flip d) = q.base d := by
  let e := (v.mint a).toSpecs
  have z : (b.studio a).flip d = 0 ↔ d = 0 := by
    change _ = (b.studio a).flip 0 ↔ _
    exact e.flip_twice.injective.eq_iff
  have k (j : σ) : (b.studio a).flip d = dot j ↔ d = dot j := by
    have f : (b.studio a).flip (dot j) = dot j := e.flip_basis (.inl j)
    exact (iff_of_eq (congrArg (_ = ·) f.symm)).trans e.flip_twice.injective.eq_iff
  simp only [s.stamps, House.stamps, z, k]

variable [Finite σ] [Finite τ] (i : b.Issue a g q)
include i

theorem plan [ElemTheory] [RawTheory]
    (e : ∀ j, b.Expense a (tag j) (income j) q) : b.Plan a g q := by
  have vb : b.Bed a (venue (τ := τ) (b.studio a)) := by
    rw [v.studio_venue]; exact v.venue_bed a
  have pb := v.set_bed i.entry.toBed
  have cap (j : σ) : dot (s := b.studio a) j ∈ MI.cap (b.studio a).cap := by
    rw [MI.mem_cap, dot, MI.size_basis]
    exact (v.mint a).cap_pos
  refine {
    entry := i.entry
    warm := i.warm
    bills := i.bills
    base_sum := by
      rw [Panel.eval, s.sum (by simp) (cap _)]
      simp_rw [ite_eq_left (cap _)]
      rw [s.total, insert, add_sub_cancel]
    plain_sum := by
      rw [s.sum, Finset.sum_eq_zero, add_zero]
      · exact fun j _ => ite_eq_right (fun h => s.ne j
          ((q.stat_dot _).mp (Finset.mem_filter.mp h).2))
      · exact Finset.mem_filter.mpr ⟨by simp, q.stat_zero⟩
      · exact Finset.mem_filter.mpr ⟨cap _, (q.stat_dot _).mpr rfl⟩
    ready := {
      budget := i.budget
      deck := i.deck
      hook := i.hook
      head := s.head
      symm := fun _ => s.cases (P := fun _ => Symm)
        vb.symm (pb.symm.sub vb.symm) (fun j => (e j).symm) (fun _ => .zero) _
      width := fun _ => s.cases (P := fun _ => Width _)
        vb.width (pb.width.sub vb.width) (fun j => (e j).width) (fun _ => .zero) _
      sync := fun _ => s.cases (P := fun _ => Sync _)
        vb.sync (pb.sync.sub vb.sync) (fun j => (e j).sync) (fun _ => .zero) _
      real := by
        intro d _
        rw [s.flip v]
        exact s.cases (P := fun _ z => Pair z z)
          vb.real (pb.real.sub vb.real) (fun j => (e j).real) (fun _ => .zero) d
      price := fun _ => s.cases
        (P := fun d z => d ≠ 0 → Price (q.cost d + 2 * (b.studio a).fee) z)
        (fun h => (h rfl).elim)
        (fun _ => by rw [flat,v.studio_venue]; exact pb.price.mono i.small)
        (fun j _ => (e j).price) (fun _ _ => Price.zero) _
      taped := fun hd => s.cases
        (P := fun d z => d.size ≤ (b.studio a).cap → Taped q.tape d z)
        (fun _ j k => i.deck.sound.signal ((v.mint a).venue_cue j k))
        (fun _ => i.static) (fun j _ => (e j).taped)
        (fun _ h => Taped.zero (i.deck.sound.stable h)) _ hd
      void := by
        intro d _ h
        apply s.other
        · rintro rfl; simp at h
        · rintro rfl; simp [dot] at h
        · rintro j rfl; simp [dot] at h } }

end Sheet
end House

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
