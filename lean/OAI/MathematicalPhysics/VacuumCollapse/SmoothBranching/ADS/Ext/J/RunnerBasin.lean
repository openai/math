module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerAccess
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Recovery zones around the junction

ADS `jbelt`, `dstations`.

We allow a station chamber to be cut to the region from a small
multiple of `front` up to a depth larger than `xJ`. Thus we include
the junction belt and both the active and quiet edge in full.
The cut is made using price neighborhoods, with also an infinitesimal
relative halo at the shallow end. The chamber can be cut in angle
too, using aperture membership. We verify the local and segment
properties needed to recover vacuum on such a zone.

Most of this file is in namespace `Basin`.

* `cradle_inside`: base geometry.
* `Chamber.Ticket.pen_admit`: identification of aperture membership.
* `Channel`: properties for recovery, also off the aperture.
* `Anchored`: relating the zone to doors and the shadow cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

open scoped XPay Ultra.Auction

open ZoomCalc D Recoil

variable [Request] [Design] [Forecast] [Zoom]

attribute [local price_def] Params.frontCost

namespace Basin

variable {c : Chamber} {s : Stage} {G : Rest} {φ : K}

local notation "Ω" => c.Cradle s φ
local notation "B" => s.frontCost
local notation "w₁" => s.fy (0.333 * s.w)

/-! ## Trail neighborhoods -/

public abbrev Frontlet (s : Stage) (φ : K) : Prop :=
  φ ∈ Set.Icc (s.front / 10) (2 * s.front)

public theorem Frontlet.pos (v : Frontlet s φ) : 0 < φ :=
  (div_pos (mon_pos _) (by norm_num : (0 : K) < 10)).trans_le v.1

public theorem Frontlet.exact (v : Frontlet s φ) : ExactPrice B φ := by
  have h : ExactPrice B s.front := ExactPrice.mon _
  constructor
  · have t := (Price.ofNat 2).mul h.price
    rw [zero_add] at t
    exact t.of_le v.pos.le v.2
  · have t := h.low.div (Price.ofNat 10) (by norm_num)
    rw [sub_zero] at t
    apply t.of_abs_le
    have : 0 < s.front := mon_pos _
    rw [abs_of_pos v.pos, abs_of_pos (by positivity)]
    exact v.1

theorem trail_thick (p : c.Proper s G) (v : Frontlet s φ) :
    ∀ X ∈ c.Trail s φ, disc (B + s.seam) X ⊆ c.Trail s φ := by
  intro X hx Y hy
  have d := Door.high_level p.regular hy
  refine ⟨?_, hx.2.perturb_right v.exact.low d⟩
  simpa only [sub_add_cancel] using (d.price.mono (show w₁ ≤ B by xpay s.weight_pos [])).add hx.1

theorem onto [RoomTheory] (p : c.Proper s G) :
    Set.SurjOn (c.pen s) Ω (c.Trail s φ) := by
  intro X hx
  have xs := p.in_sleeve (hx.1.mono (by xpay s.weight_pos []))
  obtain ⟨u, hu, e⟩ := p.kit.pen_onto xs
  exact ⟨u, ⟨hu, show c.pen s u ∈ _ from e.symm ▸ hx⟩, e⟩

theorem narrow [RoomTheory] (p : c.Proper s G) :
    ∀ u ∈ Ω, Price (s.fy (0.332 * s.w)) (s.α * u 2) := by
  intro u hu
  exact (p.price_normal hu.1 (by xpay s.weight_pos [])
    ((p.exact_xJ.price.mono (by xpay s.weight_pos [])).sub hu.2.1)).mono (by xpay s.weight_pos [])

theorem short : ∀ u ∈ s.U, Price (s.fy (-2)) (u 2) := by
  intro u hu
  change High s.shirt _ at hu
  have k := hu.price.div (ExactPrice.mon (s.fy ((1 - s.β) / 2))).low
  rw [← Params.α, mul_div_cancel_left₀ _ (show s.α ≠ 0 from (mon_pos _).ne')] at k
  exact k.mono (by xpay s.weight_pos [])

theorem shift [RoomTheory] (p : c.Proper s G) :
    ∀ u ∈ Ω, ∀ a b k, IntK k →
      u + shift4 a b k ∈ Ω ∧ c.depth s (u + shift4 a b k) = c.depth s u := by
  intro u hu a b k hk
  have turn : T.Glide.Turn (shift4 a b k 3) := by
    change IntK (2 * K.pi * k / (2 * K.pi))
    rwa [mul_div_cancel_left₀ _ (mul_pos zero_lt_two K.pi_pos).ne']
  have hlevel : c.ann.level (c.pen s (u + shift4 a b k)) = c.ann.level (c.pen s u) := by
    rw [p.kit.pen_shift hu.1 rfl turn, T.Glide.Ann.level, p.regular.pitch_time, p.regular.pitch_rot]
    rfl
  refine ⟨⟨?_, ?_⟩, hlevel⟩
  · change High s.shirt (s.α * (u 2 + 0))
    rw [add_zero]
    exact hu.1
  · change Price _ _ ∧ Fuzzy _ _
    rw [hlevel]
    exact hu.2

theorem span [RoomTheory] [ArcTheory] (p : c.Proper s G) (v : Frontlet s φ) :
    Span s Ω where
  thick := by
    intro u hu w hw
    have lip := p.kit.pen_rate.mapsTo_disc hu.1 (show 0 ≤ B + s.seam by xpay s.weight_pos [])
    exact ⟨p.kit.disc_U hu.1 (disc_anti (by xpay s.weight_pos []) hw),
      trail_thick p v _ hu.2 (lip (disc_anti (by xpay s.weight_pos []) hw))⟩
  axial u hu a := (shift p u hu 0 a 0 IntK.zero).1
  short u hu := short u hu.1

/-! ## Normal segments -/

theorem depth_anti [RoomTheory] (p : c.Proper s G) {u v : X4} (hu : u ∈ s.U) (hv : v ∈ s.U)
    (same : ∀ i, i ≠ 2 → u i = v i) (le : u 2 ≤ v 2) :
    c.depth s v ≤ c.depth s u := by
  unfold Chamber.depth T.Glide.Ann.level T.Glide.Ann.x
  rw [p.pitch_pen_eq hu, p.pitch_pen_eq hv]
  apply mul_le_mul_of_nonneg_left _ p.regular.a.pos.le
  refine sub_le_sub_right (p.deploy_anti hu hv ?_ ?_) _
  · intro i hi
    rw [dil, dil, same i hi]
  · exact mul_le_mul_of_nonneg_left le (mon_pos _).le

omit [Request] [Design] [Forecast] in
theorem high_between {a b x : K} {t} (ha : High t a) (hb : High t b)
    (lo : a ≤ x) (hi : x ≤ b) : High t x := by
  rcases abs_choice x with hx | hx
  · exact hb.of_abs_le ((hx.trans_le hi).trans (le_abs_self _))
  exact ha.of_abs_le ((hx.trans_le (neg_le_neg lo)).trans (neg_le_abs _))

theorem between [RoomTheory] (p : c.Proper s G) (v : Frontlet s φ) {u a b : K4}
    (ha : a ∈ Ω) (hb : b ∈ Ω)
    (ea : ∀ i, i ≠ 2 → a i = u i) (eb : ∀ i, i ≠ 2 → b i = u i)
    (lo : a 2 ≤ u 2) (hi : u 2 ≤ b 2) :
    u ∈ Ω ∧ c.depth s b ≤ c.depth s u := by
  have n : 0 ≤ s.α := (mon_pos _).le
  have hu : u ∈ s.U := high_between ha.1 hb.1
    (mul_le_mul_of_nonneg_left lo n) (mul_le_mul_of_nonneg_left hi n)
  have l := depth_anti p ha.1 hu ea lo
  have r := depth_anti p hu hb.1 (fun _ h => (eb _ h).symm) hi
  have f := hb.2.2.trans_right r
  exact ⟨⟨hu, ha.2.1.of_le (f.nonneg v.pos.le) l, f⟩, r⟩

theorem reaches [RoomTheory] (p : c.Proper s G) (v : Frontlet s φ)
    {e} (he : ∀ u : K4, u 2 = e → u ∈ Ω) :
    Reaches Ω e := by
  intro u hu x hx
  let y := Function.update u 2 e
  let z := Function.update u 2 x
  have h : y 2 = e := Function.update_self ..
  have g : z 2 = x := Function.update_self ..
  have zu : ∀ i, i ≠ 2 → u i = z i := fun i hi => (Function.update_of_ne hi ..).symm
  have zy : ∀ i, i ≠ 2 → y i = z i := fun i hi => (Function.update_of_ne hi ..).trans (zu i hi)
  rcases Set.mem_uIcc.mp hx with hx | hx
  · exact (between p v (he _ h) hu zy zu (by rw [g, h]; exact hx.1)
      (g.trans_le hx.2)).1
  exact (between p v hu (he _ h) zu zy (hx.1.trans_eq g.symm)
    (g.trans_le (hx.2.trans_eq h.symm))).1

/-! ## Near the belt -/

local notation "wJ" => s.fy s.w
local notation "w₂" => s.fy (1.04 * s.w)

theorem close_depth [RoomTheory] (p : c.Proper s G) {u} (hu : u ∈ s.U)
    (hn : Price w₂ (s.α * u 2)) :
    High wJ (c.xJ - c.depth s u) :=
  (p.price_delta_depth hu (by xpay s.weight_pos []) hn).high (by xpay s.weight_pos [])

public theorem front_normal [RoomTheory] (p : c.Proper s G) {u} (hu : u ∈ s.U)
    (hd : Price B (c.depth s u)) :
    Low w₂ (s.α * u 2) := by
  intro hn
  have h := (close_depth p hu hn.price).add (hd.high (by xpay s.weight_pos []))
  rw [sub_add_cancel] at h
  exact p.exact_xJ.low h

/-- Up through the quiet edge, we're at least as deep as the
junction up to relative infinitesimals. -/
theorem not_shallow [RoomTheory] (p : c.Proper s G) {u} (hu : u ∈ s.U)
    (hi : u 2 ≤ s.edge / s.α) :
    Fuzzy c.xJ (c.depth s u) := by
  let y := Function.update u 2 (s.edge / s.α)
  have e : y 2 = _ := Function.update_self ..
  have k : Price w₂ (s.α * y 2) := by
    rw [e, mul_div_cancel₀ _ (show s.α ≠ 0 from (mon_pos _).ne')]
    exact (Price.mon _).mono (by xpay s.weight_pos [])
  have hy : y ∈ s.U := k.high (by xpay s.weight_pos [])
  have d := depth_anti p hu hy (fun _ g => (Function.update_of_ne g ..).symm) (hi.trans_eq e.symm)
  apply Fuzzy.trans_right _ d
  apply (Fuzzy.refl _).perturb_right p.exact_xJ.low
  rw [← neg_sub]
  exact (close_depth p hy k).neg

local notation "cost" => s.fy (0.335 * s.w)

omit [Request] [Design] [Forecast] in
open OfScientific in
public theorem real_sci (n : ℕ) (b : Bool) (d : ℕ) :
    K.real (ofScientific n b d) = ofScientific n b d := by
  erw [NNRatCast.toOfScientific_def, map_nnratCast]
  rfl

theorem inner [RoomTheory] (p : c.Proper s G) (v : Frontlet s φ) (u : X4)
    (lo : s.other / s.α ≤ u 2) (hi : u 2 ≤ s.edge / s.α) :
    u ∈ Ω ∧ 0.99 * c.xJ ≤ c.depth s u := by
  have a : 0 < s.α := mon_pos _
  have n : Price cost (s.α * u 2) := by
    rcases abs_choice (s.α * u 2) with e | e
    · have k : Price cost s.edge := (Price.mon _).mono (by xpay s.weight_pos [])
      exact k.of_abs_le ((e.trans_le ((le_div_iff₀' a).mp hi)).trans (le_abs_self _))
    · have k : Price cost s.other := (Price.mon _).neg
      exact k.of_abs_le ((e.trans_le (neg_le_neg ((div_le_iff₀' a).mp lo))).trans (neg_le_abs _))
  have hu : u ∈ s.U := n.high (by xpay s.weight_pos [])
  have price : Price w₁ (c.depth s u) := by
    rw [← sub_sub_cancel c.xJ (c.depth s u)]
    exact (p.exact_xJ.price.mono (by xpay s.weight_pos [])).sub
      ((p.price_delta_depth hu (by xpay s.weight_pos []) n).mono (by xpay s.weight_pos []))
  have g := not_shallow p hu hi
  have h := (v.exact.price.high (by xpay s.weight_pos [])).abs_lt p.exact_xJ.low
  rw [abs_of_pos v.pos, abs_of_pos p.positive_xJ] at h
  refine ⟨⟨hu, price, g.trans_left h.le⟩, ?_⟩
  have g' : Fuzzy (K.real 1 * c.xJ) (c.depth s u) := by rwa [map_one, one_mul]
  have d := g'.coeff_lt p.positive_xJ (by norm_num : (0.99 : ℝ) < 1)
  simpa only [real_sci] using d.le

theorem outer [RoomTheory] (p : c.Proper s G) {u} (hu : u ∈ s.U)
    (he : u 2 = s.other / s.α) :
    Low (s.fy (0.336 * s.w)) (c.depth s u) := by
  intro hn
  have h := p.price_normal hu (by xpay s.weight_pos [])
    ((p.exact_xJ.price.mono (by xpay s.weight_pos [])).sub hn.price)
  rw [he, mul_div_cancel₀ _ (show s.α ≠ 0 from (mon_pos _).ne')] at h
  exact (ExactPrice.mon cost).low.neg (h.high (by xpay s.weight_pos []))

theorem middle (x : K) (h : Price (-radius s) x) :
    s.other / s.α ≤ x ∧ x ≤ s.edge / s.α := by
  have hα : 0 < s.α := mon_pos _
  have k : Price (s.fy (2 * s.w)) (s.α * x) :=
    ((Price.mon _).mul h).mono (by xpay s.weight_pos [])
  rw [div_le_iff₀' hα, le_div_iff₀' hα]
  have bound {t} (ht : t < s.fy (2 * s.w)) : |s.α * x| ≤ mon t :=
    (abs_of_pos (mon_pos _)) ▸ ((k.high ht).abs_lt (ExactPrice.mon t).low).le
  exact ⟨(abs_le.mp (bound (by xpay s.weight_pos []))).1,
    (abs_le.mp (bound (by xpay s.weight_pos []))).2⟩

public theorem cradle_inside [RoomTheory] [ArcTheory] (p : c.Proper s G) (v : Frontlet s φ) :
    Inside s c φ := by
  have e : s.other / s.α ≤ s.edge / s.α :=
    let h := middle (s := s) 0 Price.zero
    h.1.trans h.2
  have lo := fun u (h : u 2 = s.other / s.α) => (inner p v u h.ge (h.trans_le e)).1
  have hi := fun u (h : u 2 = s.edge / s.α) => (inner p v u (e.trans h.ge) h.le).1
  exact {
    onto := onto p
    thick := fun X hx => (disc_anti (by xpay s.weight_pos [])).trans (trail_thick p v X hx)
    shift := shift p
    span := span p v
    active := reaches p v lo
    quiet := reaches p v hi
    narrow := narrow p
    inner := inner p v
    outer := fun u h => outer p (lo u h).1 h
    middle := middle }

end Basin

/-! ## Aperture test -/

namespace Chamber.Ticket

variable {c : Chamber} {s : Stage} {G : Rest} {w : ℝ} {j : Metric}
  (t : c.Ticket s G w j)
include t

theorem halo : 0 ≤ c.dial.Δ ∧ Low s.shirt c.dial.Δ := by
  rw [t.dial]
  change 0 ≤ mon (s.fy (Dial.room s.m)) ∧ Low _ (mon (s.fy (Dial.room s.m)))
  exact ⟨(mon_pos _).le, (ExactPrice.mon _).low.mono (by xpay s.weight_pos [])⟩

theorem pen_angle {u} (hu : u ∈ s.U) :
    High s.shirt (c.ann.a * c.deploy (dil s.α u) 3 - c.ann.a * u 3) := by
  have d := t.proper.deploy_s (show dil s.α u ∈ s.Y from hu)
  rw [show dil s.α u 3 = u 3 from one_mul _] at d
  have b := (show High s.shirt _ from hu).abs.add
    ((Price.mon (s.fy (s.cost / 2))).high (by xpay s.weight_pos []))
  rw [← mul_sub]
  simpa only [zero_add] using t.proper.price_factor.mul_high
    (b.of_abs_le (d.trans (le_abs_self _)))

public theorem pen_admit [RoomTheory] {u} (hu : u ∈ s.U) {k} :
    c.dial.Admit c.ann k (c.pen s u) ↔ c.dial.Ap c.ann k (c.ann.a * u 3) :=
  have p := t.proper
  have b := p.kit.Q_band (p.deploy_maps (show dil s.α u ∈ s.Y from hu))
  (Dial.admit_chart p.regular b).trans
    ⟨fun h => h.perturb t.halo.1 t.halo.2 (t.pen_angle hu).sub_symm,
     fun h => h.perturb t.halo.1 t.halo.2 (t.pen_angle hu)⟩

end Chamber.Ticket

/-! ## Channels

A recovery channel, usable also off the aperture. We specify a Cartesian
region and use its preimage in Penrose coordinates. -/

namespace Basin

variable {c : Chamber} {s : Stage} {G : Rest}

public abbrev bed (c : Chamber) (s : Stage) (V : Set K4) :=
  s.U ∩ (c.pen s ⁻¹' V)

public structure Channel (c : Chamber) (s : Stage) (V : Set K4) : Prop where
  sub : V ⊆ c.lowTrail s
  thick : ∀ X ∈ V, disc (width s) X ⊆ V
  onto : Set.SurjOn (c.pen s) (bed c s V) V
  span : Span s (bed c s V)
  reach : Reaches (bed c s V) (s.other / s.α)

public abbrev late (c : Chamber) (s : Stage) :=
  c.Trail s (0.9 * s.front)

public abbrev offshore (c : Chamber) (s : Stage) : Set K4 :=
  {X | X ∈ late c s ∧ ¬c.dial.Admit c.ann 240 X}

public theorem low_front (s : Stage) : Frontlet s (0.70 * s.front) :=
  have h : 0 < s.front := mon_pos _
  ⟨by linarith only [h], by linarith only [h]⟩

public theorem late_front (s : Stage) : Frontlet s (0.9 * s.front) :=
  have h : 0 < s.front := mon_pos _
  ⟨by linarith only [h], by linarith only [h]⟩

public theorem low_channel [RoomTheory] [ArcTheory] (p : c.Proper s G) :
    Channel c s (c.lowTrail s) :=
  let h := cradle_inside p (low_front _)
  ⟨fun _ => id, h.thick, h.onto, h.span, h.active⟩

public theorem late_channel [RoomTheory] [ArcTheory] (p : c.Proper s G) :
    Channel c s (late c s) :=
  let h := cradle_inside p (late_front _)
  have d : 0.70 * s.front ≤ 0.9 * s.front :=
    mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le
  ⟨fun _ hx => ⟨hx.1, hx.2.trans_left d⟩, h.thick, h.onto, h.span, h.active⟩

section

variable [RoomTheory] {j : Metric} {w} (t : c.Ticket s G w j)
include t

/-- Exclusion transports exactly to any point in the late region
with the same Penrose angle. -/
theorem deeper {u v}
    (hu : u ∈ bed c s (offshore c s)) (hv : v ∈ bed c s (late c s)) (e : v 3 = u 3) :
    v ∈ bed c s (offshore c s) := by
  refine ⟨hv.1, hv.2, fun k => hu.2.2 ?_⟩
  rw [t.pen_admit hu.1, ← e]
  exact (t.pen_admit hv.1).mp k

theorem offshore_step {X Y} (hx : X ∈ offshore c s) (hy : Y ∈ late c s)
    (e : Y ∈ disc (s.shirt + s.seam) X) :
    Y ∈ offshore c s :=
  have tube := t.proper.kit.X_tube (t.proper.in_sleeve (hx.1.1.mono (by xpay s.weight_pos [])))
  ⟨hy, fun k => hx.2 (k.perturb t.proper.regular (by xpay s.weight_pos [])
    t.halo.1 t.halo.2 (High.sub_symm e) tube)⟩

public theorem offshore_channel [ArcTheory] :
    Channel c s (offshore c s) := by
  have p := late_channel t.proper
  have sub : bed c s (offshore c s) ⊆ bed c s (late c s) := fun _ hu => ⟨hu.1, hu.2.1⟩
  refine ⟨fun _ hx => p.sub hx.1, ?_, ?_,
    ⟨?_, ?_, fun u hu => p.span.short u (sub hu)⟩, ?_⟩
  · intro X hx Y h
    exact offshore_step t hx (p.thick X hx.1 h) (disc_anti (by xpay s.weight_pos []) h)
  · intro X hx
    obtain ⟨u, hu, rfl⟩ := p.onto hx.1
    exact ⟨u, ⟨hu.1, hx⟩, rfl⟩
  · intro u hu v h
    have hv := p.span.thick u (sub hu) h
    refine ⟨hv.1, offshore_step t hu.2 hv.2 ?_⟩
    apply t.proper.kit.pen_rate.mapsTo_disc hu.1 (by xpay s.weight_pos [])
    exact disc_anti (by xpay s.weight_pos []) h
  · intro u hu a
    refine deeper t hu (p.span.axial u (sub hu) a) ?_
    change u 3 + 2 * K.pi * 0 = _
    simp
  · intro u hu x hx
    exact deeper t hu (p.reach u (sub hu) x hx) (Function.update_of_ne (by decide) ..)

end

/-! ## Comparing with the annulus doors

Gate: entrance to the trial. Wall: below the maximum solver depth (and
the upper limit for setting the lower door endpoint).
Start: beginning of annulus recovery.
Reef: a depth deeper than junction changes, but still reached by
the active testing edge. We take the rear door from here.
-/

public structure Anchored (c : Chamber) (s : Stage) : Prop where
  frame : ∃ G, c.Proper s G
  dial : c.dial = (Dial.fees false s.m c.y.x s.weight).atPrices
  currency : c.Currency s.toParams

public theorem anchor {j : Metric} {w} (t : c.Ticket s G w j) :
    Anchored c s :=
  ⟨⟨_, t.proper⟩, t.dial, t.currency⟩

public abbrev door (c : Chamber) := c.dial.door c.ann
public abbrev gate (c : Chamber) := 0.8 * c.xJ
public abbrev wall (c : Chamber) := 1e-7 * c.dial.Ldiam
public abbrev start (c : Chamber) := 3 * c.dial.a
public abbrev reefCost (s : Stage) := s.fy (0.337 * s.w)
public abbrev reef (s : Stage) := mon (reefCost s)

public theorem Channel.doorWide {V} (h : Channel c s V) (t : Anchored c s) :
    doorWide c.z V :=
  fun X hx => (disc_anti (by rw [t.currency.future]; xpay s.weight_pos [])).trans (h.thick X hx)

omit [Request] [Design] [Forecast] in
public theorem smaller {a b : K} {p q : ℝ} (ha : Price p a) (hb : Low q b)
    (h : 0 < b) (gap : q < p) : a < b :=
  (le_abs_self _).trans_lt (by simpa only [abs_of_pos h] using (ha.high gap).abs_lt hb)

namespace Anchored

variable (h : Anchored c s)
include h

local notation "wallCost" => 2 * s.fy (db s.m)
local notation "wJ" => s.fy s.w

public theorem gate_pos : 0 < gate c :=
  mul_pos (by norm_num) (let ⟨_, p⟩ := h.frame; p.positive_xJ)

public theorem gate_exact : ExactPrice wJ (gate c) := by
  obtain ⟨_, p⟩ := h.frame
  simpa only [real_sci, zero_add] using
    (ExactPrice.real (by norm_num : (0.8 : ℝ) ≠ 0)).mul p.exact_xJ

public theorem start_pos : 0 < start c := by
  rw [start, h.dial]
  exact mul_pos (by norm_num) (mon_pos _)

public theorem start_price : Price (s.fy 10) (start c) := by
  rw [start, h.dial]
  change Price _ (3 * mon (s.fy 10))
  simpa only [zero_add] using (Price.ofNat 3).mul (Price.mon (s.fy 10))

public theorem diameter_pos : 0 < c.dial.Ldiam := by
  rw [h.dial]
  exact mul_pos (by norm_num) (pow_pos (mon_pos _) _)

public theorem wall_pos : 0 < wall c :=
  mul_pos (by norm_num) h.diameter_pos

public theorem diameter_exact : ExactPrice wallCost c.dial.Ldiam := by
  rw [h.dial]
  change ExactPrice _ (1e-14 * mon (s.fy (db s.m)) ^ 2)
  simpa only [zero_add, real_sci, Nat.cast_ofNat] using
    (ExactPrice.real (by norm_num : (1e-14 : ℝ) ≠ 0)).mul
      ((ExactPrice.mon (s.fy (db s.m))).pow 2)

public theorem wall_exact : ExactPrice wallCost (wall c) := by
  simpa only [real_sci, zero_add] using
    (ExactPrice.real (by norm_num : (1e-7 : ℝ) ≠ 0)).mul h.diameter_exact

public theorem before_wall {x} (hx : Price (s.fy (0.30 * s.w)) x) :
    x < wall c :=
  smaller hx h.wall_exact.low h.wall_pos (by xpay s.weight_pos [])

public theorem start_before {φ} (v : Frontlet s φ) : start c < φ :=
  smaller h.start_price v.exact.low v.pos (by xpay s.weight_pos [])

public theorem gate_after {φ} (v : Frontlet s φ) : φ < gate c :=
  smaller v.exact.price h.gate_exact.low h.gate_pos (by xpay s.weight_pos [])

public theorem gate_before_reef : gate c < reef s :=
  smaller h.gate_exact.price (ExactPrice.mon _).low (mon_pos _) (by xpay s.weight_pos [])

public theorem start_before_gate : start c < gate c :=
  (h.start_before (low_front _)).trans (h.gate_after (low_front _))

public theorem reef_before_wall : reef s < wall c :=
  h.before_wall ((Price.mon _).mono (by xpay s.weight_pos []))

public theorem trail_door {φ} : c.Trail s φ ⊆ door c φ := by
  intro X hx
  have a : wall c ≤ 2 * c.dial.Ldiam :=
    mul_le_mul_of_nonneg_right (by norm_num) h.diameter_pos.le
  exact ⟨hx.2, .of_le ((h.before_wall (hx.1.mono (by xpay s.weight_pos []))).le.trans a)⟩

public theorem trail_start {φ} (v : Frontlet s φ) :
    c.Trail s φ ⊆ door c (start c) :=
  h.trail_door.trans (Dial.door_anti (.of_le (h.start_before v).le))

public theorem reef_gate : door c (reef s) ⊆ door c (gate c) :=
  Dial.door_anti (.of_le h.gate_before_reef.le)

public theorem reef_at : Fuzzy (start c) (reef s) ∧ Fuzzy (reef s) (wall c) :=
  ⟨.of_le (h.start_before_gate.trans h.gate_before_reef).le, .of_le h.reef_before_wall.le⟩

omit h in
public theorem reef_far {X} (hx : X ∈ door c (reef s)) :
    ¬Price (s.fy (0.34 * s.w)) (c.ann.level X) :=
  fun k =>
    ((hx.1.low (mon_pos _).le (ExactPrice.mon _).low)
      (k.high (by xpay s.weight_pos [])))

omit h in
public theorem cover {X} (hx : X ∈ door c s.front) :
    X ∈ late c s ∨ X ∈ door c (reef s) := by
  rcases le_total (reef s) (c.ann.level X) with e | e
  · exact Or.inr ⟨.of_le e, hx.2⟩
  exact Or.inl ⟨((Price.mon _).of_le (hx.1.nonneg (mon_pos _).le) e).mono (by xpay s.weight_pos []),
    hx.1.trans_left (mul_le_of_le_one_left (mon_pos _).le (by norm_num))⟩

public theorem reef_edge [RoomTheory] [ArcTheory] {u} (hu : u ∈ bed c s (late c s))
    (e : u 2 = s.other / s.α) :
    c.pen s u ∈ door c (reef s) := by
  obtain ⟨_, p⟩ := h.frame
  have g := (cradle_inside p (late_front _)).outer u e
  exact ⟨.of_le (smaller (Price.mon _) g (hu.2.2.pos (late_front _).pos)
    (by xpay s.weight_pos [])).le, (h.trail_door hu.2).2⟩

/-! ### Shadow cutoff -/

public theorem shadow_gate {x} (nz : c.shadow x ≠ 0) : Fuzzy (gate c) x := by
  obtain ⟨_, p⟩ := h.frame
  refine Fuzzy.of_le (le_of_not_ge (fun e => nz ?_))
  apply K.smoothTransition.zero_of_nonpos
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by norm_num)
  exact le_trans ((div_le_iff₀ p.positive_xJ).mpr e) (by norm_num)

public theorem reef_shadow {X} (hx : X ∈ door c (reef s)) :
    c.shadow (c.ann.level X) = 1 := by
  obtain ⟨_, p⟩ := h.frame
  apply K.smoothTransition.one_of_one_le
  have low := hx.1.low (mon_pos _).le (ExactPrice.mon _).low
  have d := smaller p.exact_xJ.price low (hx.1.pos (mon_pos _)) (by xpay s.weight_pos [])
  have e : 1 ≤ c.ann.level X / c.xJ := (one_le_div p.positive_xJ).mpr d.le
  exact (le_div_iff₀ (by norm_num)).mpr (le_trans (by norm_num) (sub_le_sub e (le_refl _)))

open T.Glide

public theorem shadow_adapted [RoomTheory] [ElemTheory] :
    Adapted (width s) (c.lowTrail s) (fun X => c.shadow (c.ann.level X)) := by
  obtain ⟨_, p⟩ := h.frame
  have tr : Adapted 0 Set.univ K.smoothTransition :=
    ⟨.smoothTransition .id, fun x _ => hol_smoothTransition x⟩
  let level := c.ann.level
  have a : Adapted (width s) (c.lowTrail s) level :=
    Adapted.mul (.const c.ann.a)
      (.sub ((p.regular.pitch_reg.mono (by xpay s.weight_pos [])).toAdapted.restrict fun _ hx =>
        p.kit.X_tube (p.in_sleeve (hx.1.mono (by xpay s.weight_pos [])))) (.const c.ann.pdag))
  refine tr.comp_of_disc (f := fun X => (level X / c.xJ - 0.9) / 0.02)
    ?_ (fun _ _ => trivial) ?_
  · simp only [div_eq_mul_inv]
    exact ((a.mul (.const _)).sub (.const _)).mul (.const _)
  intro X _ Y e
  change High 0 (_ - _)
  rw [← sub_div, sub_sub_sub_cancel_right, ← sub_div]
  have d : High wJ (level Y - level X) :=
    Door.high_level p.regular (High.mono e (by xpay s.weight_pos []))
  have lo := ExactPrice.real (by norm_num : (0.02 : ℝ) ≠ 0)
  simpa only [real_sci, sub_self] using (d.div p.exact_xJ.low).div lo.low

end Anchored
end Basin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
