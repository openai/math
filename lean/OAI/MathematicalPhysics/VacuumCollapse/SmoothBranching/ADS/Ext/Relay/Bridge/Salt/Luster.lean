module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt.Voyage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.MilestoneRoad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Compass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox

/-!
# Paying with the portrait

Here we put together the portrait, paint and lantern criteria,
bridge and mates, to finish the payments:

* site and blur, high contacts;
* routing and escort;
* common zones and tips (including the seat-to-launch test here).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith

open ZoomCalc Set Silo Zinc Jetty
open Plate (atTime_self atTime)
open Drape.Paint

/-!
## Seated, lit, aboard

Here we add in the paint. Crossing and clearance in `Voyage`
used the gate, scores and depths but not the actual paint choices.
Verify that we can board the wing of a seat; verify also taper
exit. Conversely, a showing half gives a seat.
-/

section

private lemma lev_light : 42.4 ∈ Veil.levels := by constructor <;> norm_num
private lemma lev_flag : 42 ∈ Veil.levels := by constructor <;> norm_num
private lemma lev_shine : 43 ∈ Veil.levels := by constructor <;> norm_num
private lemma lev_canvas : 42.6 ∈ Veil.levels := by constructor <;> norm_num

private lemma flare [Zoom] {r} (hr : r ∈ Veil.levels) {x : K} (h : 50 ≤ x) :
    τ r x = 1 := by
  have y := K.real_strictMono.monotone hr.2
  rw [map_ofNat] at y
  exact K.smoothTransition.one_of_one_le (by karith [y, h])

private lemma τ_cap [Zoom] {r} (hr : r ∈ Veil.levels) (x : K) :
    τ r x = τ r (min 80 x) := by
  rcases le_total x 80 with l|l
  · rw [min_eq_right l]
  rw [min_eq_left l, flare hr (le_trans (by karith) l), flare hr (by karith)]

private lemma score_cap [Zoom] {x x' : K} (h : min 80 x = min 80 x') (y g : K) :
    score x y g = score x' y g := by
  rw [score, score, min_max_distrib_left, min_max_distrib_left]
  apply congrArg (max _)
  have m (z : K) : min 30 (z - 50) = min 80 z - 50 := by
    rw [← min_sub_sub_right, show (80:K) - 50 = 30 by karith]
  simp only [m, ← min_assoc, h]

private lemma speck [Zoom] {r} (hr : r ∈ Veil.levels) {x : K} (h : 0 < τ r x) :
    41 ≤ x := by
  have y := K.real_strictMono.monotone hr.1
  rw [map_ofNat] at y
  refine le_of_not_ge (fun z => h.ne' (K.smoothTransition.zero_of_nonpos ?_))
  karith [z, y]

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube] [Zoom] [Screen]

def craft (i : Track) (b : Brochure) (e : Bool) (v : K) :=
  dress b.hall.s e (veil i b e v) (lamp i b e v)

structure Skipper (b : Brochure) (dw : ℝ) : Prop extends Pilot b dw where
  cast_off {e v q} : Seat 0 b e v q →
    let x := sail 0 b e v q 0
    b.hall.R x = q 2 ∧ Zinc.lat x = 0
  graze_off {v t r φ : K} : r ≤ 0.1 → (b.ledger v).graze.ζ t r φ = 0
  glow (i) : ∃ w, Lantern.Glows (stick i) b w
  follows (i) : Follows (stick i) b
  paint (i e v) : Colors i b e v
  veil_good (i e v) : Veil.Good (plate i) e (lamp i b e v) (veil i b e v)
  leaf (i v) : (Piecer.piece (role i)).deckK b.print (b.ledger v) (col i) =
    deck b.hall.s (b.hall.d ^ SmoothBranching.ADS.s 630) (veil i b · v) (lamp i b · v)

namespace Skipper

variable {b dw} (h : Skipper b dw) {i : Track} {e : Bool} {v : K} {q : KV 4}
include h

local notation "w" => craft i b e v
local notation "V" => veil i b e v

lemma embark (i e v) : pen b (role i) (berth i e) v = (craft i b e v).wing := by
  unfold pen berth
  dsimp only
  rw [h.leaf]
  rfl

lemma cabin {a} (p : Plays i a) (m : a.b = b) (e v) :
    a.half e v = craft i b e v ∧
    a.band v = fun _ => b.hall.d ^ SmoothBranching.ADS.s 630 := by
  rw [Take.half, Take.band, p.role, p.col, m, h.leaf]
  exact ⟨rfl, rfl⟩

lemma pose (s : Seat i b e v q) :
    (w).win.pos (enc b.hall.s e q) = (pin i b e v q).2 :=
  (h.glow i).choose_spec.pos s.slab e v

lemma seat {r} (y : r ∈ Veil.levels) (z : 0 < (V).P r q) :
    Seat i b e v q := by
  have l := h.veil_good i e v
  have m := h.paint i e v
  have a := pos_of_mul_pos_left z (l.G.bound y q).1
  have g := pos_of_mul_pos_right z a.le
  have u := m.viable y a
  have r := m.slab y g
  rw [m.L y] at a
  rw [m.G y u r] at g
  refine ⟨u, r, by karith [speck y g], ?_, ?_⟩
  · exact (le_div_iff₀ (h.amounts i v q).1.1).mp (le_trans (by karith)
      (speck y (pos_of_mul_pos_left a (K.smoothTransition.nonneg _))))
  exact (le_div_iff₀ (h.amounts i v q).2.1.1).mp (le_trans (by karith)
    (speck y (pos_of_mul_pos_right a (K.smoothTransition.nonneg _))))

lemma shown {a} (y : (w).Shows a) :
    ∃ q, enc b.hall.s e q = a ∧ Seat i b e v q :=
  ⟨_, enc_dec h.s.1.ne' e a, y.elim (fun u => h.seat lev_light u) (fun u => h.seat lev_flag u)⟩

lemma canv :
    (w).canvas (enc b.hall.s e q) = (V).P 42.6 q :=
  congrArg ((V).P 42.6) (dec_enc h.s.1.ne' e q)

lemma shine :
    (w).shine (enc b.hall.s e q).1 = (V).L 43 q :=
  (congrArg ((V).L 43) (dec_enc h.s.1.ne' e (atTime q 0))).trans
    ((h.veil_good i e v).label lev_shine q 0)

lemma shine_one (y : 0 ≤ ticket i b v q) :
    (V).L 43 q = 1 := by
  have k := (h.pay ⟨by karith, by karith⟩).mp y
  rw [Load, add_zero, sub_nonneg, sub_nonneg] at k
  have l := h.amounts i v q
  rw [(h.paint i e v).L lev_shine,
    flare lev_shine ((le_div_iff₀ l.1.1).mpr k.1),
    flare lev_shine ((le_div_iff₀ l.2.1.1).mpr k.2), one_mul]

lemma canvas_one (s : Seat i b e v q) (g : 200 ≤ gate i b e v q) (y : 0 < (V).L 43 q) :
    (w).canvas (enc b.hall.s e q) = 1 := by
  rw [h.canv, Veil.P,
    (h.veil_good i e v).L.nested lev_canvas lev_shine (by norm_num) y, one_mul,
    (h.paint i e v).G lev_canvas s.viable s.slab]
  exact flare lev_canvas (by karith [g])

lemma span (s : Seat i b e v q) (g : 200 ≤ gate i b e v q) (y : 0 ≤ ticket i b v q) :
    Span (w).wing {x | ∃ t, Seat i b e v (atTime q t) ∧ sail i b e v q t = x}
      (pin i b e v q).2 := by
  have r := h.shine_one (e := e) y
  refine ⟨_, h.pose s, le_trans (by karith) (h.shine.trans r).ge,
    le_trans (by karith) (h.canvas_one s g (r.symm ▸ zero_lt_one)).ge, ?_⟩
  intro t k
  change _ ≤ (w).canvas (enc b.hall.s e (atTime q t)) at k
  rw [h.canv] at k
  have u := h.seat lev_canvas (lt_of_lt_of_le (by karith) k)
  exact ⟨t, u, (h.pose u).symm⟩

lemma taper {a} (l : 0 < (w).light a) (y : 0 < (w).shine a.1) (k : (w).canvas a ≤ 0.94) :
    Gone i b (v, (w).win.pos a) := by
  obtain ⟨q, rfl, s⟩ := h.shown (.inl l)
  rw [h.shine] at y
  rw [h.pose s]
  refine h.edge s (.inl (le_of_not_ge (fun g => ?_)))
  rw [h.canvas_one s g y] at k
  karith [k]

lemma both (s : Seat 0 b e v q) (f : Bool) :
    ∃ r, Seat 0 b f v r ∧ pin 0 b f v r = pin 0 b e v q := by
  rcases (show f = e ∨ f = !e by cases f <;> cases e <;> decide) with rfl|rfl
  · exact ⟨_, s, rfl⟩
  have pl : plate 0 = .eq := board.plate_zero
  have z := pl ▸ s.slab
  have r : run 0 b (!e) v (back q) = run 0 b e v q :=
    ((h.glow 0).choose_spec.opposite pl v).run z e
  refine ⟨back q, ⟨s.viable, ?_, ?_, s.top, s.bot⟩, by rw [pin, pin, r]⟩
  · rw [pl]
    refine ⟨z.1, ?_⟩
    change |_ + -q 3| ≤ _
    simpa only [Plate.eq_start, map_zero, zero_add, abs_neg] using z.2
  apply le_trans s.g
  rw [gate, gate, r]
  cases e <;> simp [gateWith, Wing.sign]

lemma convoy [GenericTheory] [ArcTheory] [AxK.Theory] [IntegrationTheory] :
    Convoy b dw where
  toPilot := h.toPilot
  axis := h.crossings
  span s g y := by rw [h.embark]; exact h.span s g y
  taper i e v a := by rw [h.embark]; exact fun l y _ k => h.taper l y k
  bridge := h.both

end Skipper
end

/-!
## The shared-zone test at a seat

Compare brochures within a shared zone, as in
the hypotheses of `Zinc.Test`. From the pose portrait
and zone preservation we can follow a seat back through
the zone.

A mate seat in this test has to be close to its
upper edge. On the bridge, in the lower zone we go
back *all the way to the equator* to see the clear
margin testing against `cut`. We find we're close to
the lower edge, thus not encountering any grazing yaw,
even though no equality on the grazing inputs is assumed
for this zone.

Hence yaw and nomination match in the senses needed
to actually compare the runs.
-/

section
open Wallet

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube] [Zoom]

variable [Screen]

section
variable [Iron] [Loom]

structure School (c f : Coupon) (v w : K) (P : Panel) (a : ℝ) : Prop extends
    Silvering c f v w P a where
  crew : Crew
  defense : Defense c
  gold : Gold c
  glaze : Glaze c v P a
  hall (d) : (c.day d).hall = c.y.hall
  left (d) : Skipper (c.day d) c.dw
  repeats (d i) : Repeats (stick i) (c.day d) (f.day d)
  right (d) : Skipper (f.day d) f.dw

end

lemma Skipper.depth {b dw} (h : Skipper b dw) (v q) :
    0.24 - p ^ 100 ≤ topD 0 b v q + q 2 := by
  have r := (abs_le.mp (h.amounts 0 v q).2.2).1
  rw [board.hi_zero, ← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific] at r
  karith [r]

lemma Skipper.spare {b dw} (h : Skipper b dw) (v q) (k : q 2 ≤ 0.08) :
    80 ≤ topD 0 b v q / topE 0 b v q := by
  refine (le_div_iff₀ (h.amounts 0 v q).1.1).mpr ?_
  karith [h.depth v q, k, (h.amounts 0 v q).1.2, step 0 100]

lemma Skipper.mute {b dw} (h : Skipper b dw) (e v q) (k : q 2 ≤ 0.08) :
    Lantern.yaw (stick 0) b e v =ᶠ[nhdsZ (enc b.hall.s e q).1] fun _ => 0 := by
  have r : 0 < (Hall.Scalar.sqrt 3 : K) := K.sqrt_pos.mpr (by karith)
  have e0 := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (show q 2 < 0.1 by karith [k]) h.s.1) r
  obtain ⟨w, y⟩ := exists_mon_lt (sub_pos.mpr e0)
  refine ⟨w, ?_⟩
  intro l hl
  have z := (abs_lt.mp (((mem_disc.mp hl).apply 2).abs_lt_mon.trans y)).2
  have z' : l 2 < b.hall.s * 0.1 / Hall.Scalar.sqrt 3 := sub_lt_sub_iff_right _ |>.mp z
  have k' : dec b.hall.s e (l, 0) 2 ≤ 0.1 :=
    (div_le_iff₀ h.s.1).mpr (by karith [(lt_div_iff₀ r).mp z'])
  change Lantern.yaw _ _ _ _ l = 0
  rw [Lantern.yaw, ite_eq_left (show (stick 0).plate = .eq from board.plate_zero)]
  dsimp only
  rw [h.graze_off k', mul_zero]

lemma Skipper.rest {b dw} (h : Skipper b dw) {x} (l : Zinc.lat x = 0) :
    cut x ≤ 0.24 := by
  have k : 1 ≤ (1-(0:K)^2) / p^2 := (le_div_iff₀ (pp 2)).mpr (by karith [step 0 2])
  have z : 1 ≤ ((1-(0:K)^2) / p^2 - 0.39^2) / (0.42^2 - 0.39^2) :=
    (le_div_iff₀ (by karith)).mpr (by karith [k])
  rw [cut, l]
  unfold Zinc.shape
  dsimp only
  rw [min_eq_left z, max_eq_right zero_le_one, sub_self, mul_zero]
  karith [h.peak_zero, pp 30, step 30 31]

variable [Iron] [Loom]

namespace School

variable {c f : Coupon} {v w : K} {P : Panel} {a : ℝ} (h : School c f v w P a)
variable {d : Bool} {i : Track} {e : Bool} {q : KV 4}
include h

local notation "U" => mask c.y v P a
local notation "bos" => c.day d
local notation "aft" => f.day d

lemma h_eq (d) : (c.day d).hall = (f.day d).hall :=
  congrArg Ticket.hall (h.ticket d)

lemma panels : P = .upper ∨ P = .lower := by
  have k := h.panel
  revert k
  cases P <;> decide

lemma narrow (s : Seat i bos e v q) (m : (pin i bos e v q).2 ∈ U) :
    topD i bos v q ≤ p^31 ∨ (i = 0 ∧ botD i bos v q ≤ p^31) := by
  have y := (h.glaze.mem _).mp m
  let q' := qlow 9 (pin i bos e v q)
  have u : pin i bos e v q ∈ nudge c.y.hall q' := .inl rfl
  have z : Due c q' (idx i) := by
    refine ⟨h.crew.ticket i, Token.rank_mem _ |>.2, h.gold.anchor ?_
      (y.2.2.mono (h.level.2.trans (by norm_num))),
      _, u, d, .inl ⟨false, nofun, (h.left d).scan s⟩⟩
    exact ⟨(show (9 : ℤ) ∈ Icc 3 9 from ⟨by decide, le_rfl⟩), .inl y.1, nofun, nofun⟩
  exact (h.defense.badge z s u).imp (fun t => t.2.2) (fun t => ⟨t.2.1, t.2.2.2.2⟩)

lemma retrace (s : Seat i bos e v q) (m : (pin i bos e v q).2 ∈ U)
    {t : K} (ht : t ∈ uIcc 0 (q 3)) :
    sail i bos e v q t ∈ U := by
  by_cases z : q 3 = 0
  · rw [← z, uIcc_self] at ht
    rw [mem_singleton_iff.mp ht, sail, atTime_self]
    exact m
  obtain ⟨r, rr, rv, -, k, every⟩ := h.defense.go s z
  obtain ⟨b, b1, b2⟩ := every t ht
  rw [sail, ← b2]
  exact h.glaze.back rr rv (by change (r.trace _).2 ∈ U; rwa [k]) b b1

lemma nominal (s : Seat i bos e v q) (m : (pin i bos e v q).2 ∈ U)
    (t : K) (ht : t ∈ uIcc 0 (q 3)) :
    (bos).nom v =ᶠ[nhdsZ (sail i bos e v q t)] (aft).nom w :=
  h.glaze.nom h.toSilvering d (h.retrace s m ht)

lemma lower (lo : P = .lower) (s : Seat 0 bos e v q)
    (m : (pin 0 bos e v q).2 ∈ U) : q 2 ≤ 0.08 := by
  subst P
  rcases h.narrow s m with n|⟨_, n⟩
  · have y := h.glaze.clear (h.retrace s m left_mem_uIcc)
    obtain ⟨start, lat⟩ := (h.left d).cast_off s
    rw [sideClear, ite_eq_left rfl, ← h.hall d, start] at y
    exfalso
    karith [y, n, (h.left d).rest lat, (h.left d).depth v q, step 30 31, step 30 100, pp 30]
  · change q 2 - K.real (board.lo 0) ≤ _ at n
    rw [board.lo_zero, ← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific] at n
    karith [n, step 0 31]

lemma clocked (s : Seat i bos e v q) (m : (pin i bos e v q).2 ∈ U) :
    i = 0 ∨ topD i bos v q ≤ p^6 := by
  rcases h.narrow s m with n|n
  · exact .inr (n.trans (by karith [step 6 31, pp 6]))
  · exact .inl n.1

lemma yaw (s : Seat i bos e v q) (m : (pin i bos e v q).2 ∈ U) :
    Lantern.yaw (stick i) bos e v =ᶠ[nhdsZ (enc (bos).hall.s e q).1]
      Lantern.yaw (stick i) aft e w := by
  rcases h.panels with r|r
  · exact Filter.Eventually.of_forall fun l => by
      rw [Lantern.yaw, Lantern.yaw, h.graze d r, h.h_eq d]
  by_cases k : (stick i).plate = .eq
  · have t := (board.plate_eq_iff i).mp k
    subst i
    have y := h.lower r s m
    apply ((h.left d).mute _ _ _ y).trans
    rw [h.h_eq d]
    exact ((h.right d).mute _ _ _ y).symm
  exact Filter.Eventually.of_forall fun _ => by
    rw [Lantern.yaw, Lantern.yaw, ite_eq_right k, ite_eq_right k]

lemma bot_eq (i q) : botE i bos v q = botE i aft w q := by
  rw [bottomE, bottomE, h.ticket d]

section
variable (s : Seat i (c.day d) e v q) (m : (pin i (c.day d) e v q).2 ∈ mask c.y v P a)
include s m

/-- From agreement on nominations all along the return
passage and agreement of yaw, match the runs. -/
lemma run_eq : run i bos e v q = run i aft e w q :=
  (h.repeats d i).run s.slab (h.yaw s m) (h.nominal s m)

lemma gate_eq : gate i bos e v q = gate i aft e w q := by
  rw [gate, gate, rail, rail, h.ticket d, h.run_eq s m]

lemma room_top : min 80 (topD i bos v q / topE i bos v q) =
    min 80 (topD i aft w q / topE i aft w q) := by
  by_cases ni : i ≠ 0
  · rw [mateD _ _ ni, mateD _ _ ni, mateE _ _ ni, mateE _ _ ni, h.ticket d]
  obtain rfl := of_not_not ni
  rcases h.panels with r|r
  · rw [bridgeD, bridgeD, bridgeE, bridgeE, h.ticket d, h.graze d r]
  have z := h.lower r s m
  rw [min_eq_left ((h.left d).spare _ _ z), min_eq_left ((h.right d).spare _ _ z)]

lemma same_seat : Seat i aft e w q := by
  refine ⟨s.viable, s.slab, s.g.trans_eq (h.gate_eq s m), ?_, ?_⟩
  · apply (le_div_iff₀ ((h.right d).amounts i w q).1.1).mp
    refine le_trans ?_ (min_le_right 80 _)
    rw [← h.room_top s m]
    exact le_min (by karith) ((le_div_iff₀ ((h.left d).amounts i v q).1.1).mpr s.top)
  rw [← h.bot_eq]
  exact s.bot

lemma same_score :
    val i bos (pin i bos e v q) = val i aft (pin i aft e w q) := by
  rw [(h.left d).formula s, (h.right d).formula (h.same_seat s m), h.bot_eq, h.gate_eq s m]
  exact score_cap (h.room_top s m) ..

lemma paint_match : Veil.Match (veil i aft e w) (veil i bos e v) q q := by
  have l := (h.left d).paint i e v
  have g := (h.right d).paint i e w
  have lamp {r} (hr : r ∈ Veil.levels) :
      (veil i bos e v).L r q = (veil i aft e w).L r q := by
    rw [l.L hr, g.L hr, h.bot_eq, τ_cap hr, h.room_top s m, ← τ_cap hr]
    rfl
  refine ⟨lamp, fun hr => ?_, ?_⟩
  · rw [Veil.P, Veil.P, lamp hr, l.G hr s.viable s.slab, g.G hr s.viable s.slab,
      h.gate_eq s m]
  have t := h.clocked s m
  rw [l.early t, g.early, clock, clock, h.ticket d]
  by_cases ni : i = 0
  · exact .inl ni
  right
  rw [mateD _ _ ni, ← mateD i bos ni v]
  exact t.resolve_left ni

lemma twin :
    (craft i bos e v).bare.Twin (craft i aft e w).bare (enc (bos).hall.s e q).1 :=
  (h.repeats d i).twin (eq_of_eventuallyEq_nhdsZ (h.yaw s m))

lemma tip : (craft i bos e v).Tip (craft i aft e w) (enc (bos).hall.s e q) := by
  let y := enc (bos).hall.s e q
  have z : y = enc (aft).hall.s e q := by rw [← h.h_eq d]
  have b : dec (bos).hall.s e y = q := dec_enc (h.left d).s.1.ne' e q
  have k : dec (aft).hall.s e y = q := by rwa [← h.h_eq d]
  have r := h.paint_match s m
  have pl {r'} (hr : r' ∈ Veil.levels) :
      (veil i bos e v).P r' (dec (bos).hall.s e y) =
        (veil i aft e w).P r' (dec (aft).hall.s e y) := by rw [b, k]; exact r.P hr
  refine ⟨pl lev_light, pl lev_flag, ?_, pl lev_canvas, ?_, h.twin s m, ?_⟩
  · rw [(h.left d).shine, r.L lev_shine]
    change _ = (craft ..).shine y.1
    rw [z, (h.right d).shine]
  · apply congrArg shutter
    rw [b, k]
    exact r.dial
  intro t ht
  obtain ⟨u, vq⟩ := Plate.slab_iff.mp s.slab
  have l := Plate.atTime_mem u (uIcc_subset_Icc (board.ready i).range_zero vq ht)
  change (bulb (stick i) bos e v).half.guide.g =ᶠ[
      nhdsZ ((bulb (stick i) bos e v).half.guide.Z (enc (bos).hall.s e (atTime q t)))]
        (bulb (stick i) aft e w).half.guide.g
  rw [((h.left d).glow i).choose_spec.metric, ((h.right d).glow i).choose_spec.metric,
    ((h.left d).follows i).position l]
  exact h.nominal s m t ht

lemma shared :
    val i bos (pin i bos e v q) = val i aft (w, (pin i bos e v q).2) := by
  rw [h.same_score s m, pin, pin, h.run_eq s m, h.h_eq d]

end

lemma test {r} (hr : aboard r) : Zinc.Test c f v w P a r where
  slot := by
    rintro X x _ rfl valid m score
    obtain ⟨i, rfl⟩ := h.crew.find hr valid
    change -12 ≤ val i (c.day true) (v, x) at score
    obtain ⟨e, q, s, eq⟩ := (h.left true).recover score
    have k := h.shared s (by rwa [eq])
    rw [eq] at k
    exact (congrArg prune k).le
  tip := by
    rintro d A B rfl same left right plays x m e y
    obtain ⟨i, _, r, z⟩ := h.crew.mend (x := (A.color, e)) hr plays
    have p : Plays i A := ⟨r, congrArg Prod.fst z⟩
    have p' : Plays i B := ⟨same.role.symm.trans p.role, same.color.symm.trans p.col⟩
    obtain ⟨l, k⟩ := (h.left d).cabin p left e v
    obtain ⟨l', k'⟩ := (h.right d).cabin p' right e w
    rw [l, l', k, k', h.h_eq d]
    rintro shown rfl
    obtain ⟨q, rfl, s⟩ := (h.left d).shown shown
    rw [(h.left d).pose s] at m
    exact ⟨h.tip s m, rfl⟩

end School
end

/-!
## Transfers for routing

The last payments before the basin abstractions entirely take over.
-/

section
open Wallet

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube] [Zoom] [Iron] [Loom]

structure Flotilla (c : Coupon) : Prop extends Convoy c.y c.dw where
  crew : Crew
  defense : Defense c
  rich : Rich c
  gold : Gold c
  anchorage : Bay.Anchorage c
  seam {x} : deposit c.y x → Bay.Seam c x
  well (i) : Well (role i) c.y i.val

namespace Flotilla

variable {c : Coupon} (h : Flotilla c)
include h

lemma retire {i v x} (g : Gone i c.y (v, x)) :
    x ∈ retired c.y v (role i) := by
  let j := ((role i).rank.val : ℤ) - 1
  apply Or.inl
  apply D.Geo.AtLeast.of_le
  change K.real 10 ≤ Gulf.score c.y j v x
  rw [map_ofNat]
  apply le_trans _ (h.gold.through j false (v, x)).ge
  refine le_through_iff.mpr ⟨by karith, .inr ?_⟩
  rcases g with a | ⟨z, e, q, place, seat⟩
  · obtain ⟨X, r, k, y⟩ := h.anchorage.reach (x := (v, x)) a.1 a.2 false false
    refine ⟨X, k, ?_, le_trans (by karith) y⟩
    rw [Token.rank, r]
    exact le_sub_iff_add_le.mpr (Int.ofNat_le.mpr (all_aboard i).rank.1)
  · have y := h.gem seat
    rw [place] at y
    exact ⟨idx 0, h.crew.ticket _, by unfold j role; rw [ite_eq_right z]; decide, le_trans (by karith) y⟩

lemma fleet : Fleet c.y c.dw :=
  ⟨h.toConvoy, h.crew, h.well, h.retire⟩

lemma fuse (new : c.y.slip.age = 0) (bright : c.dw = 1) (v) : Fuse c v :=
  ⟨h.toConvoy, new, bright, h.crew, ⟨fun t => (h.seam t).dawn new bright v⟩⟩

lemma pump (v) {A δ} (a : A ∈ Icc 10 12.5) (y : δ ∈ Ioc 0 (c.y.hall.d ^ SmoothBranching.ADS.s 700)) :
    Pump c v A δ :=
  ⟨h.toConvoy, a, y, h.crew, ⟨fun t => (h.seam t).renew v A δ a y⟩, h.rich, h.defense⟩

lemma unload {r} (hr : aboard r) : Unloads c r :=
  ⟨h.fleet.pass hr, fun _ =>
    ⟨fun v _ _ a y => (h.pump v a y).colony hr,
      fun e b v => (h.fuse e b v).sparks hr⟩⟩

lemma escort : Solution c :=
  ⟨fun e b v => (h.fuse e b v).escort, fun v _ _ a y => (h.pump v a y).escort⟩

end Flotilla
end

/-!
## Motion and location clearance

A support post emphasis for our portrait: guaranteed away
from the polar zones even for the broad test. We also keep
velocity price (including for R) on the swinging tests.
-/

section
open Wallet
variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube] [Zoom]

variable [AxK.Theory]

namespace Portrait
open scoped ZoomCalc.KTrigBox
variable {b dw} (h : Portrait b dw) {i : Track} {e : Bool} {v : K} {q : KV 4}
include h

omit [AxK.Theory] in
lemma spool (l : q ∈ (plate i).slab 0) (e v) :
    Spool b.hall (pin i b e v q).2 (run i b e v q) := by
  have k := kinetic (h.region.shape i e v) l
  exact ⟨h.region.tiny.small_s, rfl, k.r.trans (by karith), k.y.trans (by karith)⟩

lemma land {x} (a : post i b x) : Ashore b.hall x.2 := by
  obtain ⟨e, q, n, l, g, r⟩ := a
  obtain ⟨-, y, z, -⟩ := h.region.on l n g
  have u := h.spool l e x.1
  have c := u.compass (y.trans (by karith))
  rw [← r]
  refine ⟨u.R_eq.symm ▸ ⟨le_trans (by karith) z.1, z.2.trans (by karith)⟩,
    le_trans ?_ c.cyl, lt_trans (by karith) c.u_far, ?_⟩
  · karith [p_pos, p_small, p_pos.le * c.radius.2]
  rw [Zinc.peak, ← c.ray_lat]
  rfl

lemma side (a : Seat i b e v q) (n : i ≠ 0) :
    1 ≤ Wing.sign e * (pin i b e v q).2 3 := by
  obtain ⟨-, y, -, r⟩ := h.region.on a.slab a.viable (le_trans (by karith) a.g)
  have u := h.spool a.slab e v
  rw [u.last]
  have l := (r n).1
  cases e
  · rw [Wing.sign, one_mul] at l ⊢
    ktrigbox [u.srad_bounds, And.intro l (abs_le.mp y.le).2]
  · rw [Wing.sign, neg_one_mul] at l ⊢
    ktrigbox [u.srad_bounds, And.intro (abs_le.mp y.le).1 (le_neg.mp l)]

end Portrait

variable [ArcTheory] [GenericTheory]

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube]
  [AxK.Theory] [ArcTheory] [GenericTheory]

private lemma sail_price {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {r σ t : K} (sgn : σ = 1 ∨ σ = -1)
    {f g : K → A} (e : g =ᶠ[nhdsZ t] fun u => f (r + σ * u))
    {z} (h : HasDifZ f (r + σ * t) 1 z) (p : Price 0 z) :
    Price 0 (difZ g t 1) := by
  have k : HasDifZ (fun u => f (r + σ * u)) t 1 (σ • z) :=
    (h.dir_smul σ).congr_line (Filter.Eventually.of_forall (fun s =>
      congrArg f (by simp only [smul_eq_mul]; karith)))
  rw [(k.congr e.symm).difZ]
  rcases sgn with rfl|rfl
  · rwa [one_smul]
  rw [neg_smul, one_smul]
  exact p.neg

end

lemma Pilot.motion {b dw} (h : Pilot b dw) {i e v q} {t r σ : K} (sgn : σ = 1 ∨ σ = -1)
    (a : Seat i b e v (atTime q (r + σ * t))) {g : K → KV 4}
    (j : g =ᶠ[nhdsZ t] fun u => sail i b e v q (r + σ * u)) :
    Price 0 (difZ g t 1) ∧ Price 0 (difZ (fun u => b.hall.R (g u)) t 1) := by
  have m := h.region.shape i e v
  have k := kinetic m a.slab
  have c : HasDifZ (sail i b e v q) _ 1 _ := cart_speed (m.track_dif a.slab) b.hall.s
  constructor
  · exact sail_price sgn j c (fun i =>
      (Price.ofNat 100).of_abs_le ((k.paddle m.sign_abs h.sea i).trans (le_abs_self _)))
  have s := h.spool a.slab e v
  have d := (c.comp s.holAt).apply 2
  refine sail_price sgn ?_ d ?_
  · exact j.fun_comp b.hall.R
  change Price 0 (s.vel _ 2)
  rw [s.vel_tangent]
  exact (Price.ofNat 51).of_abs_le (k.vr.trans (le_abs_self _))

variable [Iron]

lemma Defense.torch {c : Coupon} (h : Defense c)
    (l : ∀ d, Pilot (c.day d) c.dw) (hall : ∀ d, (c.day d).hall = c.y.hall) (i) :
    Torch c (idx i) where
  radial _ k y m d := h.radial ⟨rfl, k.top⟩ k.due d y m
  motion w r _ _ := by
    obtain ⟨e, q, σ, n, f⟩ := h.run r.step r.swing
    constructor
    · intro t ht
      rw [← hall w.day]
      exact (l _).motion n (f t ht).1 ((f t ht).2.fun_comp Prod.snd)
    refine ⟨topD i (c.day w.day) w.v q, ?_⟩
    intro x k t ht z
    obtain ⟨s, a⟩ := f t ht
    rw [eq_of_eventuallyEq_nhdsZ a] at z ⊢
    rcases h.badge k.due s z with b|b
    · rw [dep, b.1]
      change High _ (topD _ _ _ q - _)
      rw [sub_self]; exact .zero
    exact (b.1 ⟨rfl, k.top⟩).elim

omit [AxK.Theory] [ArcTheory] [GenericTheory] in
lemma Defense.glare {c : Coupon} (h : Defense c) {i j : Track} (n : i ≠ j) :
    Glare c (idx i) (idx j) :=
  fun _ l k _ w => h.glance n ⟨rfl, l.top⟩ l.due k.due w.step w.swing

lemma Defense.hail {c : Coupon} (h : Defense c) (crew : Crew)
    (l : ∀ d, Pilot (c.day d) c.dw) (hall : ∀ d, (c.day d).hall = c.y.hall)
    {r} (hr : aboard r) : MidHail c r := by
  rintro X rfl v
  have a : X.rank ≤ 7 := Int.ofNat_le.mpr hr.rank.2
  obtain ⟨i, rfl⟩ := crew.find hr v
  refine ⟨?_, h.torch l hall i, ?_⟩
  · rintro x ⟨d, w⟩
    exact ((l d).land (h.support w)).u
  intro Y y u z ne
  obtain ⟨j, rfl⟩ := crew.find (rank_aboard ⟨u, z.trans a⟩) y
  have n : i ≠ j := fun e => ne (congrArg idx e)
  exact ⟨h.glare n, h.glare n.symm⟩

end

/-!
## Payments
-/

open Wallet

variable [Request] [Design] [Forecast] [Block]

section
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Zoom] [Desk] [Calendar]

omit [Aperture] [Vista] [Bell] [AlmanacTables] in
private theorem daily (e : Ensemble) (d) : e.coupon.day d = (e.day d).b := by cases d <;> rfl

private theorem hall {p : Province} {e : Ensemble} (y : e.OK p) (d) :
    (e.coupon.day d).hall = e.coupon.y.hall := by rw [daily, (y.day d).hall, ← y.y.hall]; rfl

end

variable [Grain] [PiecerAll] [Tube] [Screen] [Checked]

private theorem crew : Crew where
  ticket i := (Checked.slots (all_aboard i) i.val).mpr ⟨i, rfl, rfl⟩
  find := by
    rintro ⟨r, n⟩ a v
    obtain ⟨i, rfl, rfl⟩ := (Checked.slots (r := r) a n).mp v
    exact ⟨i, rfl⟩
  board i e := ⟨(Checked.colors (all_aboard i) (col i)).mpr ⟨i, rfl, rfl⟩, Checked.slot i e⟩
  mend := by
    rintro r ⟨x, e⟩ a y
    obtain ⟨i, rfl, rfl⟩ := (Checked.colors a x).mp y
    exact ⟨i, e, rfl, rfl⟩

variable [Peaks] [Iron] [AxK.Theory]
  [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook] [Bell] [Rider]
  [Geod.RoundTheory] [Margin] [Province.Trust] [Forecast.Ready] [Sketch]

section
omit [Screen] [Checked]
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}

private theorem pilot (h : p.OK) {a : Stagebill} (y : a.OK p) : Pilot a.b Calendar.dw :=
  have r := Sketch.first h y
  ⟨r, soundings h y, r.land, r.side⟩

private theorem pilots (h : p.OK) {e : Ensemble} (y : e.OK p) (d) :
    Pilot (e.coupon.day d) Calendar.dw := daily e d ▸ pilot h (y.day d)

end

private theorem docks {r} (hr : aboard r) : Gulf.Docks r := by
  rintro _ _ _ _ p e h y d X v rfl
  obtain ⟨i, rfl⟩ := crew.find hr v
  exact (pilots h y d).dock (fare_day h y d) (Sketch.next h y) i

theorem bridgePort : Gulf.BridgePort := ⟨docks (.inl rfl)⟩
theorem matePort : Gulf.MatePort := ⟨docks (.inr rfl)⟩

section
variable [ArcTheory] [GenericTheory]

private theorem acclaim {r} (hr : aboard r) : Acclaim r := by
  intro _ _ _ _ p e h y
  have z := (Sketch.next h y).hail crew (pilots h y) (hall y) hr
  rcases hr with rfl|rfl <;> exact z

theorem bridgeHail : BridgeHail := ⟨acclaim (.inl rfl)⟩
theorem mateHail : MateHail := ⟨acclaim (.inr rfl)⟩

end

variable [PaidLantern] [OrbitalTheory] [Once]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}

private theorem skipper (h : p.OK) {a : Stagebill} (y : a.OK p) :
    Skipper a.b Calendar.dw := by
  let := Once.single
  have g i := PaidLantern.ok h (stick i) (board.ready i)
  refine ⟨pilot h y, ?_, ?_, fun i => ⟨_, (g i).glows y⟩,
    fun i => (OrbitalTheory.orbital h (g i)).follows y,
    Once.colors h y, fun i => ((Single.tests h i).year y).good, ?_⟩
  · intro e v q s
    have q0 := Plate.atTime_mem (Plate.slab_iff.mp s.slab).1 (board.ready 0).range_zero
    have z := (pilot h y).spool q0 e v
    have j : (plate 0).lat = 0 := congrArg Plate.lat board.plate_zero
    have l : run 0 a.b e v (atTime q 0) = vec4 (q 0) (q 1) (q 2)
        (Wing.sign e * K.real (plate 0).lat) :=
      ((g 0).glows y).start q0 rfl e v
    dsimp only [sail]
    rw [z.R_eq, z.sine, l, j, map_zero, mul_zero]
    exact ⟨rfl, K.sin_zero⟩
  · intro v t r φ l
    nth_rw 1 [← mul_div_cancel_right₀ t Calendar.tag_slow.pos.ne']
    refine (y.fair.outside (vec4 v (t*Calendar.slow) φ r) ?_).2
    exact le_trans (by karith [l]) (neg_le_abs (r-0.24))
  · intro i v
    rw [Checked.k, buildK, y.card, y.hall]
    rfl

private theorem skippers (h : p.OK) {e : Ensemble} (y : e.OK p) (d) :
    Skipper (e.coupon.day d) Calendar.dw :=
  daily e d ▸ skipper h (y.day d)

end

variable [Loom] [Bank]

section
variable [Facia] [Lock]

private theorem refines {r} (hr : aboard r) : Refines r := by
  intro _ _ _ _ p e f v w P a h y z s
  have g := Bank.gold h y
  refine School.test ⟨s, crew, Sketch.next h y, g, g.silverGlaze (Lock.frame h y.y) s,
    hall y, skippers h y, fun d i => ?_, skippers h z⟩ hr
  rw [daily, daily]
  apply (OrbitalTheory.orbital h (PaidLantern.ok h (stick i) (board.ready i))).repeats
    (y.day d) (z.day d)
  rw [← daily, ← daily]
  exact s.ticket d

theorem bridgeSilver : BridgeSilver := ⟨refines (.inl rfl)⟩
theorem mateSilver : MateSilver := ⟨refines (.inr rfl)⟩

end

variable [Treasury] [BridgeKey] [MateKey] [Bay.Paths] [Bay.Arc]
  [GenericTheory] [ArcTheory] [IntegrationTheory]

private theorem flotilla [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}
    (h : p.OK) {a : Stagebill} (y : a.OK p) : Flotilla a.coupon := by
  have key : ∀ {r}, aboard r → Key r := by
    rintro _ (rfl|rfl)
    · exact BridgeKey.well
    exact MateKey.well
  exact ⟨(skipper h y).convoy, crew, Sketch.next h y.solo, Treasury.rich h y.solo,
    Bank.gold h y.solo, Bay.Arc.ready h y.solo, fun x => Bay.Paths.ready h y x.1 x.2,
    fun i => key (all_aboard i) h y i.val (crew.ticket i)⟩

theorem escort : Escort where
  get h y := (flotilla h y).escort

theorem bridgePaid : BridgePaid where
  paid := fun h y => (flotilla h y).unload (.inl rfl)

theorem matePaid : MatePaid where
  paid := fun h y => (flotilla h y).unload (.inr rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.bridgePort
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.matePort
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.bridgeHail
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.mateHail
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.bridgeSilver
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.mateSilver
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.escort
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.bridgePaid
  SmoothBranching.ADS.Ext.Relay.Bridge.Salt.matePaid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt
