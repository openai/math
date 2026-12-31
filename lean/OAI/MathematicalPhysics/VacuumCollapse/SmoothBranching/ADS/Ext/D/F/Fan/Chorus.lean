module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Chirp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothCodec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Company
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Releasing exit carriers into the external choir

ADS demit (final splitting; F §F1).

For each outgoing leg keep a voice with its axial pitch (turned to be
positive) and a phase obtained by freezing the clock debt modulo one.
To pass to the downstream aperture conditions:
* Detect the intersections of the leg with depth zero by the leading
  parabolic formula. Keep both sides together. The radial velocity
  never vanishes there (even to leading order). Combine with the two
  clock slots, read at depth zero; smaller errors from shifting are
  covered by gate buffers. Only one leg at most can be present.
* Localize a gate and flag by these tests, with a wider margin for
  the flag. Periodize with exact deck law.
* Check the phase shape on the whole flag aperture and read it exactly
  on the exiting packet up to a bounded clock twist.

Together with `Company` this proves `Prep`. At the end we show how
to feed its output to the splitting step of the equations, finishing
the assembly here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

noncomputable section

open ZoomCalc Ultra E.Place T.Glide
open scoped Matrix

namespace Theater
open scoped ZoomCalc.KGrow ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable [Zoom]

/-! ## Periodic functions -/

namespace Loop

theorem raw_round {a : K} {x : Hy ℝ} (h : Reads a x) :
    ∃ j, IntK j ∧ |a-j| ≤ 1/2 ∧ Reads j (fun [UIdx] => (round x : ℝ)) := by
  let i : Hy ℤ := round x
  have d : Ev (|x-i| ≤ 1/2) := .of_forall (abs_sub_round _)
  have m : Moderate (fun [UIdx] => (i : ℝ)) := by
    refine (h.abs.add (.real (1/2))).moderate.of_bound ?_
    refine .of_abs_le (d.mono fun e => ?_)
    refine le_trans ?_ (le_abs_self _)
    simpa using (abs_sub _ _).trans (add_le_add (le_refl |x|) e)
  refine ⟨_, ⟨i, m.reads⟩, ?_, m.reads⟩
  simpa only [map_div₀, map_one, map_ofNat] using (h.sub m.reads).abs.le (.real (1/2)) d

def jump (x : K) := (raw_round (.rep x)).choose

theorem int (x) : IntK (jump x) := (raw_round (.rep x)).choose_spec.1

theorem dist (x) : |x-jump x| ≤ 1/2 := (raw_round (.rep x)).choose_spec.2.1

def Tight (f : K → K) := ∀ x, f x ≠ 0 → |x| ≤ 1/4

def wrap (f : K → K) (x : K) := f (x - jump x)

theorem wrap_eq {f} (h : Tight f) {x i} (e : IntK i) (d : |x-i| ≤ 0.7) :
    wrap f x = f (x-i) := by
  by_cases n : i = jump x
  · exact n.symm ▸ rfl
  have sep : 1 ≤ |i-jump x| := by
    rcases lt_or_gt_of_ne n with p|p
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le'.mpr (e.add_one_le (int x) p)).trans (le_abs_self _)
    · exact (le_sub_iff_add_le'.mpr ((int x).add_one_le e p)).trans (le_abs_self _)
  have b := (abs_sub_le i x (jump x))
  rw [abs_sub_comm i x] at b
  have a := sep.trans b
  unfold wrap
  apply Eq.trans (b := 0)
  · by_contra r
    exact (by norm_num : ¬(1:K) ≤ 0.7+1/4) (a.trans (add_le_add d (h _ r)))
  · symm; by_contra r
    exact (by norm_num : ¬(1:K) ≤ 1/4+1/2) (a.trans (add_le_add (h _ r) (dist x)))

theorem period {f} (h : Tight f) {i} (e : IntK i) (x) :
    wrap f (x+i) = wrap f x := by
  rw [wrap_eq h ((int x).add e)]
  · simp [wrap]
  · simpa using (dist x).trans (by norm_num : (1:K)/2 ≤ 0.7)

theorem center {f} (h : Tight f) {x} (e : High 0 x) : wrap f x = f x := by
  rw [wrap_eq h IntK.zero]
  · simp
  · rw [sub_zero]; kgrow [e]

theorem lift {A R : Type} [Reps A R] {x : A → K} {f : A → K → K}
    (hf : Lifts (Function.uncurry f)) (tight : ∀ a, Tight (f a)) (hx : Lifts x) :
    Lifts (fun a => wrap (f a) (x a)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hx
  refine ⟨fun a => p (a, q a - round (q a)), fun a _ _ ha => ?_⟩
  have r := hq (Set.mem_univ _) ha
  obtain ⟨_, e, d, v⟩ := raw_round r
  dsimp only
  rw [wrap_eq (tight _) e (d.trans (by norm_num))]
  exact hp (Set.mem_univ _) (ha.pair (r.sub v))

theorem lifts {f} (hf : Lifts f) (tight : Tight f) : Lifts (wrap f) :=
  lift (LiftsOn.id.snd.post hf) (fun _ => tight) .id

theorem nearby {f} (h : Tight f) {x y} (e : High 0 (y-x)) : wrap f y = f (y-jump x) :=
  wrap_eq h (int _) (by
    rw [← sub_add_sub_cancel y x (jump x)]
    kgrow [dist x, e])

end Loop

/-! ## Window switch -/

def mask (x : K) :=
  K.smoothTransition (184 - 200*x) * K.smoothTransition (184+200*x)

theorem mask_support {x} (h : mask x ≠ 0) : |x| ≤ 0.92 := by
  have e {x} (v : K.smoothTransition x ≠ 0) : 0 < x :=
    lt_of_not_ge (fun g => v (K.smoothTransition.zero_of_nonpos g))
  unfold mask at h
  rw [abs_le]
  constructor
  · linarith [e (right_ne_zero_of_mul h)]
  · linarith [e (left_ne_zero_of_mul h)]

theorem mask_one {x} (e : |x| ≤ 0.915) : mask x = 1 := by
  rw [mask, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le]
  · simp
  · linarith [abs_le.mp e]
  · linarith [abs_le.mp e]

theorem mask_inner {x} (e : High 0 x) : mask x = 1 := mask_one (by kgrow [e])

theorem mask_price (x) : Price 0 (mask x) :=
  zero_add (0 : ℝ) ▸ (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem mask_lift : Lifts mask :=
  LiftsOn.mul ((LiftsOn.const _).sub ((LiftsOn.const _).mul .id)).smoothTransition
    ((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).smoothTransition

theorem mask_hol [ElemTheory] (x) : Hol mask (disc 0 x) := by
  have l : Hol (fun y => 200*y) (disc 0 x) := (Hol.const _).mul .id
  refine ((hol_smoothTransition (184-200*x)).comp ((Hol.const _).sub l) ?_).mul
    ((hol_smoothTransition (184+200*x)).comp ((Hol.const _).add l) ?_)
  · intro y e
    rw [mem_disc, sub_sub_sub_cancel_left, ← mul_sub]
    zprice [mem_disc.mp e]
  · intro y e
    rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
    zprice [mem_disc.mp e]

/-- Periodic switch at slot width. -/
def peep (w : K) := Loop.wrap (fun x => mask (x/w))

structure Shutter (w : K) (p : ℝ) : Prop where
  pos : 0 < w
  exact : ExactPrice p w
  small : 0 < p

namespace Shutter

variable {w : K} {p : ℝ} (s : Shutter w p) {x : K}
include s

theorem high : High 0 w := s.exact.1.high s.small

theorem bound (e : mask (x/w) ≠ 0) : |x| ≤ 0.92*w :=
  (div_le_iff₀ s.pos).mp (by simpa [abs_div, abs_of_pos s.pos] using mask_support e)

theorem tight : Loop.Tight (fun x => mask (x/w)) :=
  fun _ e => (s.bound e).trans (by kgrow [s.high])

theorem period {i} (e : IntK i) (x) : peep w (x+i) = peep w x := Loop.period s.tight e x

omit s in
theorem price (w x) : Price 0 (peep w x) := mask_price _

theorem lifts : Lifts (peep w) := by
  apply Loop.lifts _ s.tight
  exact (LiftsOn.id.div (.const w) (fun _ _ => s.pos.ne')).post mask_lift

theorem hol [ElemTheory] (x) : Hol (peep w) (disc p x) := by
  have l : Hol (fun y => (y-Loop.jump x)/w) (disc p x) := by
    simp only [div_eq_mul_inv]
    zmove
  refine ((mask_hol ((x-Loop.jump x)/w)).comp l ?_).congr (fun y e =>
    (Loop.nearby s.tight ((mem_disc.mp e).mono s.small.le)).symm)
  intro y e
  rw [mem_disc, ← sub_div, sub_sub_sub_cancel_right]
  zprice [mem_disc.mp e, s.exact]

theorem read {y} (e : peep w x ≠ 0) (d : High p (y-x)) :
    ∃ i, IntK i ∧ |y+i| ≤ 0.93*w := by
  refine ⟨_, (Loop.int x).neg, ?_⟩
  have b := s.bound e
  have v : y-x ≺ₖ w := by kgrow [d, s.exact]
  rw [← sub_eq_add_neg, ← sub_add_sub_cancel y x]
  kgrow [b, v, s.pos]

theorem see {y i} (e : IntK i) (b : |x+i| ≤ 0.91*w) (d : High p (y-x)) : peep w y = 1 := by
  have v : y-x ≺ₖ w := by kgrow [d, s.exact]
  have l : |y+i| ≤ 0.915*w := by
    rw [show y+i = (y-x)+(x+i) by abel]
    kgrow [b, v, s.pos]
  have h : High 0 (y+i) := by zprice +sign [l, s.high]
  rw [← s.period e y, peep, Loop.center s.tight h]
  exact mask_one (by rwa [abs_div, abs_of_pos s.pos, div_le_iff₀ s.pos])

end Shutter

variable [Request] [Design] [Forecast] {t : Theater} {g : Gear}

/-! ## Deck and resolution -/

section
variable (t : Theater)

/-- Physical deck circumference for the angle. -/
def circle := t.b.a * (2*K.pi)

/-- Shared fine resolution for gate stability. -/
abbrev fine := 20*t.db

theorem fine_eta : t.fine ≤ t.η/4 := by linarith [t.eta_gt, t.old_gt, t.db_pos]

theorem fine_flag : t.fine ≤ t.flagFee := by
  refine t.fine_eta.trans ?_
  unfold Chance.η Chance.flagFee
  linarith [t.freq_eq, t.fast_pos, t.db_pos]

theorem flag_exit : t.flagFee ≤ 0.269*t.ω := by
  unfold Chance.flagFee
  linarith [t.freq_eq, t.fast_pos, t.db_pos]

theorem loose_pos : 0 < loose t.y := by eprice [t.y.pos]

theorem loose_small : loose t.y < 0.1*t.db := by eprice [t.y.pos]

theorem pulse_spec : Shutter (pulse t.y) (t.f/t.m.v 242.4) :=
  ⟨mon_pos _, by unfold pulse; zprice [], by eprice [t.y.pos]⟩

theorem pulse_small : t.f/t.m.v 242.4 < t.db := by eprice [t.y.pos]

theorem ticket_spec : Shutter t.ticket (0.00015*t.db) :=
  ⟨mon_pos _, by unfold ticket; zprice [], by linarith [t.db_pos]⟩

omit [Request] [Design] [Forecast] in
theorem turn {i} (e : IntK i) : Turn (2*K.pi*i) := by
  unfold Turn
  rwa [mul_div_cancel_left₀ _ (mul_pos two_pos K.pi_pos).ne']

omit [Request] [Design] [Forecast] in
theorem turn_add {j k} (u : Turn j) (v : Turn k) : Turn (j+k) :=
  by rw [Turn, add_div]; exact IntK.add u v

theorem by_turn (x) : t.circle*x = t.b.a * (2*K.pi*x) := mul_assoc ..

theorem turn_by (x) : t.b.a*x = t.circle*(x/(2*K.pi)) := by
  rw [t.by_turn, mul_div_cancel₀ _ (mul_pos two_pos K.pi_pos).ne']
end

namespace Session
variable (h : t.Session)
include h

theorem circle : Low t.w t.circle := by
  have a := h.valid.regular.a
  unfold Theater.circle
  zprice [a.inv, a.pos]

theorem narrow {x} (p : Price t.db x) : High 0 (x/t.circle) :=
  (p.div h.circle).high (by linarith [t.db_pos, h.budget])

end Session

/-! ## Angular contact test -/

section
variable (t : Theater)

def alt (a i Y) :=
  t.height (t.S.onRay a) (t.rise a i) (t.along (t.S.onRay a) Y)

/-- Approaching a contact of the leading parabola with the exit.
Either root. -/
def Hit (a i Y) := High 0 (t.alt a i Y)

end

variable {a : t.S.Tx} {i j : Leg} {Y Y' : K}

namespace Aim

variable (h : t.Aim g)
include h
local notation "r₁" => t.S.onRay a

theorem slope (w : t.Hit a i Y) : t.along r₁ Y ≐ₖ 1 := h.reaches (h.rise a i).1 w

theorem loc (w : t.Hit a i Y) : Price t.db (Y - t.C.eye r₁) :=
  h.along_price (by kgrow [h.slope w])

theorem center (w : t.Hit a i Y) :
    (Y-t.C.eye r₁)/t.unit - (t.pane r₁).β*t.S.meeting r₁ ≲ₖ[g.room] t.S.ε := by
  rw [show _ - _ = (t.pane r₁).β * (t.along r₁ Y * t.S.ε) by
    rw [along, h.past_mul, mul_sub, mul_div_cancel₀ _ (h.ray r₁).β.ne_zero]]
  kgrow [h.unitβ r₁, h.slope w]

theorem reader (w : t.Hit a i Y) {ξ}
    (b : |ξ - t.C.slot r₁| ≤ 0.93*pulse t.y) :
    t.Reader r₁ ξ ![0, 0, 0, Y] 2 := by
  have e := h.angle_suff (x:=0) (by simp; exact t.L_pos.le) (by rw [zero_div]; kgrow []) (h.center w)
  refine ⟨by norm_num at b ⊢; exact b, le_trans e ?_⟩
  kgrow [h.D_pos, h.posε]

theorem only (w : t.Hit a i Y) (v : t.Hit a j Y) : i = j := by
  by_contra ne
  have d := High.sub w v
  unfold alt height at d
  rw [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, ← sub_mul, ← mul_sub] at d
  kgrow [h.slope w, h.distinct a ne, d, h.unitα r₁, h.thin]

theorem past_price (r) {s} (e : Price 0 s) : Price 0 (t.past r s) := by
  unfold past
  zprice [e, h.toPrice (h.meeting r), h.exactε]

theorem height_move (a i) {x x' p} (e : Price 0 x) (d : Price p (x'-x)) (pn : 0 ≤ p) :
    let r := t.S.onRay a
    Price p (t.height r (t.rise a i) x' - t.height r (t.rise a i) x) := by
  intro r
  have b : Price 0 (t.rise a i) := by kgrow [h.rise a i]
  unfold height
  rw [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, sq_sub_sq]
  zprice [e, d, pn, b, h.toExact (h.unitα r), h.toExact (h.unitκ r)]

theorem move_alt (w : t.Hit a i Y) (e : Price t.fine (Y'-Y)) :
    Price t.db (t.alt a i Y' - t.alt a i Y) := by
  refine h.height_move a i (by kgrow [h.slope w]) ?_ t.db_pos.le
  unfold along past
  rw [← sub_div, sub_sub_sub_cancel_right, ← sub_div, ← sub_div, sub_sub_sub_cancel_right]
  unfold fine at e
  zprice [e, h.session.dilation, (h.ray r₁).β, h.exactε, t.db_pos]

theorem move_hit (w : t.Hit a i Y) (e : Price t.fine (Y'-Y)) : t.Hit a i Y' := by
  unfold Hit
  simpa using ((h.move_alt w e).high t.db_pos).add w

theorem angle_alt {p : K4} (b : p ∈ Glass.patch) (e : Y = (t.pane r₁).port p 3) :
    Price (0.9*t.db) (t.alt a i Y - t.height r₁ (t.rise a i) (t.past r₁ (p 3))) := by
  refine h.height_move a i (h.past_price r₁ b.2) ?_ (by linarith [t.db_pos])
  have v := (h.ray r₁).angle b
  unfold along past
  rw [e, ← sub_div, sub_sub_sub_cancel_right, div_sub' (h.ray r₁).β.ne_zero]
  have c := h.cast
  have ey : (t.pane r₁).y = t.C.eye r₁ := by
    obtain ⟨_, _, _, _, _, d⟩ := c.array
    exact d.at_eye _ (c.eye _)
  rw [ey] at v
  zprice [v, (h.ray r₁).β, h.exactε]

theorem normal {p : K4} (b : p ∈ Glass.patch)
    (w : t.Hit a i ((t.pane r₁).port p 3)) :
    ExactPrice 0 ((t.pane r₁).α*t.S.vx a i - 2*(t.pane r₁).κ*p 3) := by
  have v : High 0 (t.height r₁ (t.rise a i) (t.past r₁ (p 3))) := by
    simpa using High.sub w ((h.angle_alt (a := a) (i := i) b rfl).high (by linarith [t.db_pos]))
  have d : (t.pane r₁).α*t.rise a i - 2*(t.pane r₁).κ*t.past r₁ (p 3) ≐ₖ 1 := by
    have m := h.reaches (h.rise a i).1 v
    let x := t.past r₁ (p 3)
    have e : ((t.pane r₁).α*t.rise a i - 2*(t.pane r₁).κ*x)*x =
        (t.height r₁ (t.rise a i) x - 1) - (t.pane r₁).κ*x^2 := by
      unfold height; ring
    unfold x at e
    kgrow [v, e, m, (h.ray r₁).κ_bound]
  rw [show _ - _ = ((t.pane r₁).α*t.rise a i -
      2*(t.pane r₁).κ*t.past r₁ (p 3))*t.S.ε by
    rw [sub_mul, mul_assoc _ (t.rise a i), h.rise_mul, mul_assoc (2*_),
      h.past_mul, mul_sub, mul_comm _ (t.tangent _), h.tangent_mul]
    ring]
  kgrow [d, h.exactε]

theorem exiting {p : K4} (b : p ∈ Glass.patch)
    (w : Price (loose t.y) (t.S.offset a i p))
    (d : Price t.fine ((t.pane r₁).port p 2)) :
    Price (loose t.y) (t.alt a i ((t.pane r₁).port p 3)) := by
  have m := h.leg_depth b rfl w
  have e := h.angle_alt (a := a) (i := i) b rfl
  zprice [m, e, d, h.depth_exact, t.db_pos, t.loose_small]

omit h in
theorem hol_alt (a i) : Hol (t.alt a i) Set.univ := by
  unfold alt height along past
  simp only [div_eq_mul_inv]
  zmove

theorem lift_alt (i) : Lifts (fun x : t.S.Tx × K => t.alt x.1 i x.2) := by
  unfold alt height along past Theater.rise
  zmove [h.lifts, h.lifts_onRay, h.lifts_α, h.lifts_κ, h.lifts_β,
    h.cast.published.eye, h.lifts_meeting, h.lifts_tangent]
  all_goals try zside
  exact fun _ _ => (h.ray _).β.ne_zero

end Aim

/-! ## Readers' angular marks -/

section
variable (t : Theater)

def baseY (a) := t.C.eye (t.S.onRay a)

def arc (a) (Y : K) := (Y - t.baseY a)/t.circle

def unarc (a) (x : K) := x*t.circle + t.baseY a

def stain (p : ℝ) (a i Y) := mask (t.alt a i Y / mon p)

def spot (p : ℝ) (a i Y) := Loop.wrap (fun x => t.stain p a i (t.unarc a x)) (t.arc a Y)

/-- Contact through a deck translation. -/
def Seen (a i) (Y : K) := ∃ j, IntK j ∧ t.Hit a i (Y - t.circle*j)

end

theorem stain_price {p} (e : t.stain p a i Y ≠ 0) : Price p (t.alt a i Y) :=
  Price.of_mon ((div_le_one (mon_pos _)).mp (by
    rw [← abs_of_pos (mon_pos p), ← abs_div]
    exact (mask_support e).trans (by norm_num)))

theorem stain_hit {p} (hp : 0 < p) (e : t.stain p a i Y ≠ 0) : t.Hit a i Y :=
  (stain_price e).high hp

namespace Aim
variable (h : t.Aim g)
include h

theorem arc (w : t.Hit a i Y) : High 0 (t.arc a Y) :=
  h.session.narrow (h.loc w)

theorem arc_add (a Y j) :
    t.arc a (Y+t.circle*j) = t.arc a Y + j := by
  rw [Theater.arc, add_sub_right_comm, add_div, mul_div_cancel_left₀ _ h.session.circle.ne_zero]
  rfl

theorem spot_eq (p a i Y) :
    t.spot p a i Y = t.stain p a i (Y - t.circle*Loop.jump (t.arc a Y)) := by
  rw [spot, Loop.wrap]
  congr 1
  rw [unarc, sub_mul]
  simp only [Theater.arc, div_mul_cancel₀ _ h.session.circle.ne_zero]
  ring

omit h in
theorem spot_price (t : Theater) (p a i Y) : Price 0 (t.spot p a i Y) := mask_price _

variable {p : ℝ} (hp : 0 < p)
include hp

theorem seen (e : t.spot p a i Y ≠ 0) : t.Seen a i Y :=
  ⟨_, Loop.int (t.arc a Y), stain_hit hp (by rwa [← h.spot_eq])⟩

theorem tight (a i) : Loop.Tight (fun x => t.stain p a i (t.unarc a x)) := by
  intro x e
  have d := h.arc (stain_hit hp e)
  rw [Theater.arc, unarc, add_sub_cancel_right, mul_div_cancel_right₀ _ h.session.circle.ne_zero] at d
  kgrow [d]

theorem lift_spot (i) : Lifts (fun x : t.S.Tx × K => t.spot p x.1 i x.2) := by
  unfold spot
  refine Loop.lift ?_ (fun _ => h.tight hp _ i) ?_
  · unfold Function.uncurry stain unarc baseY
    zmove [mask_lift, h.lift_alt, h.cast.published.eye, h.lifts_onRay]
    all_goals zside
  · unfold Theater.arc baseY
    zmove [h.cast.published.eye, h.lifts_onRay]
    all_goals zside

theorem spot_deck (a i Y) {j} (e : IntK j) :
    t.spot p a i (Y+t.circle*j) = t.spot p a i Y := by
  rw [spot, h.arc_add]
  exact Loop.period (h.tight hp a i) e _

theorem spot_chart (w : t.Hit a i Y) : t.spot p a i Y = t.stain p a i Y := by
  rw [spot, Loop.center (h.tight hp a i) (h.arc w), unarc, Theater.arc,
    div_mul_cancel₀ _ h.session.circle.ne_zero, sub_add_cancel]

theorem spot_sheet {j} (e : IntK j) (w : t.Hit a i (Y-t.circle*j)) :
    t.spot p a i Y = t.stain p a i (Y-t.circle*j) := by
  simpa using ((h.spot_deck hp a i _ e).trans (h.spot_chart hp w))

omit hp in
theorem move_seen (w : t.Seen a i Y) (d : Price t.fine (Y'-Y)) : t.Seen a i Y' :=
  w.imp fun _ v => ⟨v.1, h.move_hit v.2 (by rwa [sub_sub_sub_cancel_right])⟩

variable (small : p < t.db)
include small

theorem spot_inner (e : High p (t.alt a i Y)) (d : Price t.fine (Y'-Y)) :
    t.spot p a i Y' = 1 := by
  have w : t.Hit a i Y := e.mono hp.le
  rw [h.spot_chart hp (h.move_hit w d), stain]
  apply mask_inner
  have z := ((h.move_alt w d).high small).add e
  rw [sub_add_cancel] at z
  zprice [z]

theorem spot_over {p'} (le : p < p') (e : t.spot p' a i Y ≠ 0)
    (d : Price t.fine (Y'-Y)) : t.spot p a i Y' = 1 := by
  rw [h.spot_eq] at e
  rw [← sub_add_cancel Y' (t.circle*Loop.jump (t.arc a Y)), h.spot_deck hp _ _ _ (Loop.int _)]
  exact h.spot_inner hp small ((stain_price e).high le) (by rwa [sub_sub_sub_cancel_right])

theorem hol_spot [ElemTheory] (a i Y) : Hol (t.spot p a i) (disc t.fine Y) := by
  by_cases w : t.Seen a i Y
  · obtain ⟨j, e, w⟩ := w
    let f := fun y => t.alt a i (y-t.circle*j) / mon p
    have l : Hol f (disc t.fine Y) := by
      simp only [f, div_eq_mul_inv]
      zmove [hol_alt]
      zside
    refine ((mask_hol (f Y)).comp l ?_).congr (fun y d =>
      (h.spot_sheet hp e (h.move_hit w ?_)).symm)
    · intro y d
      rw [mem_disc]
      unfold f
      rw [← sub_div]
      have x : Price t.fine ((y-t.circle*j) - (Y-t.circle*j)) := by
        simpa using (mem_disc.mp d).price
      zprice [h.move_alt w x, small]
    · simpa using (mem_disc.mp d).price
  · refine (Hol.const 0).congr (fun y d => ?_)
    symm; by_contra e
    exact w (h.move_seen (h.seen hp e) (mem_disc.mp d).sub_symm.price)

end Aim

/-! ## Gate geometry -/

abbrev Pair := K × K

section
variable (t : Theater)

/-- Reference pocket point for reading clocks at a time-angle pair:
depth and axial coordinate zero. -/
def sill (z : Pair) : K4 := ![z.1/(t.b.pocketUnit*t.b.red), 0, 0, z.2]

def peep₁ (a q) := t.l.χ q - t.C.slot (t.S.onRay a)

def peep₂ (a q) := t.S.ν q - t.S.slot a

abbrev wide := loose t.y / 4

abbrev narrow := loose t.y / 2

def flag := t.spot t.wide

def gate (a i z) :=
  t.spot t.narrow a i z.2 *
    (peep (pulse t.y) (t.peep₁ a (t.sill z)) * peep t.ticket (t.peep₂ a (t.sill z)))

theorem wide_pos : 0 < t.wide := div_pos t.loose_pos (by norm_num)

theorem wider : t.wide < t.narrow := by unfold wide narrow; linarith [t.loose_pos]

theorem narrow_pos : 0 < t.narrow := t.wide_pos.trans t.wider

theorem narrow_loose : t.narrow < loose t.y := by unfold narrow; linarith [t.loose_pos]

theorem narrow_small : t.narrow < t.db := t.narrow_loose.trans (by linarith [t.loose_small, t.db_pos])

theorem wide_small : t.wide < t.db := t.wider.trans t.narrow_small

/-- Slot with sky zero. -/
abbrev zeroSlot := t.chance.slot 0

theorem zero_slot (q) :
    t.zeroSlot q = (q 0*(t.b.pocketUnit*t.b.red), q 3) := by
  simp [zeroSlot, Chance.slot, Ann.pocket, mul_assoc]

theorem hol_sill : Hol t.sill Set.univ := by
  unfold sill
  simp only [div_eq_mul_inv]
  zmove

theorem lift_sill : Lifts t.sill := by
  unfold sill
  simp only [div_eq_mul_inv]
  zmove

end

variable {z z' : Pair} {q : K4}

namespace Session
variable (h : t.Session)
include h

theorem slot_sill (z) : t.zeroSlot (t.sill z) = z := by
  rw [zero_slot]
  exact Prod.ext (div_mul_cancel₀ _ (mul_ne_zero h.PU_ne h.red.ne_zero)) rfl

theorem slot_near (x : Price t.fine (q 2)) (d : Price t.fine (t.zeroSlot q - z)) :
    High (10*t.db) (slide 0 (-q 1) q - t.sill z) := by
  rw [zero_slot] at d
  have le : 15*t.db ≤ t.fine := by unfold fine; linarith [t.db_pos]
  refine Price.high (p := 15*t.db) ?_ (by linarith [t.db_pos])
  intro i
  fin_cases i <;> simp [slide, sill]
  · have b := d.fst.div (h.PU.2.mul h.red.2)
    simp only [Prod.fst_sub, sub_div, mul_div_cancel_right₀ _ (mul_ne_zero h.PU_ne h.red.ne_zero)] at b
    exact b.mono (by unfold fine; linarith [t.db_pos])
  · change Price _ (q 1 + -q 1)
    simp
  · exact x.mono le
  · exact d.snd.mono le

theorem sill_near (d : Price t.fine (z'-z)) :
    t.sill z' ∈ disc (100*t.w) (t.sill z) := by
  have b := h.slot_near (q := t.sill z') (z := z) Price.zero (by rwa [h.slot_sill])
  rw [show slide 0 (-(t.sill z') 1) (t.sill z') = t.sill z' by simp [slide, sill]] at b
  exact b.mono (by linarith [h.budget])

theorem turn : Price (-2*t.db) t.S.turn := by
  zprice [h.clock.shift, h.dilation, t.db_pos, t.tilt_pos]

variable [ArcTheory]

theorem near (a) (x : Price t.fine (q 2)) (d : Price t.fine (t.zeroSlot q - z)) :
    High t.db (t.peep₁ a q - t.peep₁ a (t.sill z)) ∧
    High t.db (t.peep₂ a q - t.peep₂ a (t.sill z)) := by
  have l : 100*t.w ≤ t.db := by linarith [h.lamp.small, h.lamp.nonneg]
  have b := h.slot_near x d
  have v := ((h.lamp.hol (t.sill z)).sub (.const (t.l.C (t.sill z)))).high_sub_disc
    (fun y hy => (h.lamp.shift High.zero _ hy).price)
    (b.mono (by linarith [t.db_pos])) (by simp) b
  rw [sub_sub_sub_cancel_right, h.lamp.slide_eq, add_zero] at v
  have u : High (3*t.db) (t.l.χ q - t.l.χ (t.sill z)) := by
    rw [Lamp.χ, Lamp.χ, ← mul_sub]
    zprice [v, h.M_price, l, t.db_pos]
  simp only [peep₁, peep₂, sub_sub_sub_cancel_right]
  refine ⟨u.mono (by linarith [t.db_pos]), ?_⟩
  rw [Stage.ν, Stage.ν, add_sub_add_comm, ← mul_sub, ← mul_sub]
  have y : Price t.fine (q 3 - (t.sill z) 3) := d.snd
  zprice [u, y, h.beats, h.turn, t.db_pos]

theorem near_sill (a) (d : Price t.fine (z'-z)) :
    High (t.f/t.m.v 242.4) (t.peep₁ a (t.sill z') - t.peep₁ a (t.sill z)) ∧
    High (0.00015*t.db) (t.peep₂ a (t.sill z') - t.peep₂ a (t.sill z)) := by
  have b := h.near (q:=t.sill z') (z:=z) a Price.zero (by rwa [h.slot_sill])
  exact ⟨b.1.mono t.pulse_small.le, b.2.mono (by linarith [t.db_pos])⟩

end Session

theorem fine_ball (d : z' ∈ t.chance.gateBall z) : Price t.fine (z'-z) :=
  ⟨d.1.mono (by linarith [t.fine_eta, t.eta_gt, t.old_pos]), d.2.mono t.fine_flag⟩

namespace Aim
variable (h : t.Aim g)
include h

theorem gate_lift (i) : Lifts (fun x : t.S.Tx × Pair => t.gate x.1 i x.2) := by
  unfold gate peep₁ peep₂ Stage.ν Lamp.χ
  zmove [h.lift_spot t.narrow_pos, t.pulse_spec.lifts, t.ticket_spec.lifts, t.lift_sill,
    h.session.lamp.lifts, h.lifts_onRay, h.cast.published.slot, h.slot]
  all_goals zside

theorem gate_hol [ArcTheory] [ElemTheory] (a i z) :
    Hol (t.gate a i) (disc t.fine z) := by
  have l : Hol (fun z => t.l.χ (t.sill z)) (disc t.fine z) :=
    (h.session.χ_hol (t.sill z)).comp (t.hol_sill.mono (Set.subset_univ _))
      (fun _ d => h.session.sill_near (mem_disc.mp d).price)
  have f := (t.pulse_spec.hol (t.peep₁ a (t.sill z))).comp
    (l.sub (.const (t.C.slot (t.S.onRay a))))
    (fun _ d => (h.session.near_sill a (mem_disc.mp d).price).1)
  have s := t.hol_sill.mono (Set.subset_univ (disc t.fine z))
  have g₂ := (t.ticket_spec.hol (t.peep₂ a (t.sill z))).comp
    ((((Hol.const t.S.beats).mul l).add ((Hol.const t.S.turn).mul (s.apply 3))).sub
      (.const (t.S.slot a))) (fun _ d => (h.session.near_sill a (mem_disc.mp d).price).2)
  refine Hol.mul ?_ (f.mul g₂)
  exact (h.hol_spot t.narrow_pos t.narrow_small a i z.2).comp Hol.id.snd
    (fun _ d => (mem_disc.mp d).snd)

omit h in
theorem gate_price (t : Theater) (a i z) : Price 0 (t.gate a i z) :=
  (show (0:ℝ)+(0+0) = 0 by norm_num) ▸
    (spot_price ..).mul ((Shutter.price ..).mul (Shutter.price ..))

theorem marked (d : z' ∈ t.chance.gateBall z) (e : t.gate a i z' ≠ 0) :
    t.flag a i z.2 = 1 :=
  h.spot_over t.wide_pos t.wide_small t.wider (left_ne_zero_of_mul e)
    ((fine_ball d).sub_symm.snd)

theorem pair [ArcTheory] (d : z' ∈ t.chance.gateBall z) (e : t.gate a i z' ≠ 0) :
    (∃ j, IntK j ∧ |t.peep₁ a (t.sill z) + j| ≤ 0.93*pulse t.y) ∧
    (∃ j, IntK j ∧ |t.peep₂ a (t.sill z) + j| ≤ 0.93*t.ticket) :=
  ⟨t.pulse_spec.read (left_ne_zero_of_mul (right_ne_zero_of_mul e))
    (h.session.near_sill a (fine_ball d).sub_symm).1,
   t.ticket_spec.read (right_ne_zero_of_mul (right_ne_zero_of_mul e))
    (h.session.near_sill a (fine_ball d).sub_symm).2⟩

theorem solo [ArcTheory] {z'' b}
    (d : z' ∈ t.chance.gateBall z) (e : t.gate a i z' ≠ 0)
    (d' : z'' ∈ t.chance.gateBall z) (e' : t.gate b j z'' ≠ 0) :
    a=b ∧ i=j := by
  obtain ⟨⟨u, iu, f⟩, v, iv, s⟩ := h.pair d e
  obtain ⟨⟨u', iu', f'⟩, v', iv', s'⟩ := h.pair d' e'
  obtain ⟨k, ik, w⟩ := h.seen t.wide_pos ((h.marked d e).trans_ne one_ne_zero)
  obtain ⟨k', ik', w'⟩ := h.seen t.wide_pos ((h.marked d' e').trans_ne one_ne_zero)
  rw [peep₁, sub_add_eq_add_sub] at f f'
  have r := h.reader w f
  have r' := h.reader w' f'
  have eq : (![0, 0, 0, z.2-t.circle*k] : K4) +
      Pi.single 3 (t.b.a*(2*K.pi*(k-k'))) = ![0, 0, 0, z.2-t.circle*k'] := by
    rw [← t.by_turn, mul_sub]
    ext l; fin_cases l <;> simp
  obtain ⟨ray, _, ek⟩ := h.unique (by simp; exact t.L_pos.le)
    (iu'.sub iu) (turn (ik.sub ik')) r (by rw [eq, add_assoc, add_sub_cancel]; exact r')
  have := sub_eq_zero.mp ((mul_eq_zero.mp ek).resolve_left (mul_pos two_pos K.pi_pos).ne')
  subst k'
  have : a=b := (h.slot_unique ray (iv'.sub iv) (by
    rw [peep₂] at s s'
    rw [abs_le] at *
    constructor <;> linarith only [s, s', t.ticket_spec.pos])).1
  subst b
  exact ⟨rfl, h.only w w'⟩

theorem gate_deck {v w} (iv : Turn (t.y.time.inherited*v)) (iw : Turn w) (a i z) :
    t.gate a i (z+(v, t.b.a*w)) = t.gate a i z := by
  let p := t.b.pocketUnit*t.b.red
  have np : p ≠ 0 := mul_ne_zero h.session.PU_ne h.session.red.ne_zero
  let z' := z+(v, t.b.a*w)
  have e : t.sill z' = slide (v/p) 0 (t.sill z + Pi.single 3 (t.b.a*w)) := by
    simp [sill, z', slide, add_div, p]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have ix : IntK (t.l.χ (t.sill z') - t.l.χ (t.sill z)) := by
    rw [e, h.session.chi_slide, add_sub_right_comm]
    refine (h.session.lamp.period _ iw).add ?_
    have u := h.cast.clock.mul iv
    obtain ⟨_, k⟩ := h.valid.time
    convert u using 1
    rw [mul_comm t.b.red]
    change _ = _ / (p*t.y.time.inherited) * _
    field_simp [k.inherited_pos.ne', K.pi_pos.ne']
  have iv' : IntK (t.S.ν (t.sill z') - t.S.ν (t.sill z)) := by
    rw [Stage.ν, Stage.ν, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (h.clock.beats.mul ix).add ?_
    change IntK (t.S.turn * (z.2+_ - z.2))
    rw [add_sub_cancel_left]
    convert h.clock.turn.mul iw using 1
    field_simp [K.pi_pos.ne']
  rw [gate, gate, Prod.snd_add, t.turn_by w, h.spot_deck t.narrow_pos _ _ _ iw]
  rw [← t.turn_by]
  congr 2
  · rw [← t.pulse_spec.period ix (t.peep₁ a (t.sill z)), peep₁, peep₁]
    dsimp only [z']
    congr 1
    abel
  · rw [← t.ticket_spec.period iv' (t.peep₂ a (t.sill z)), peep₂, peep₂]
    dsimp only [z']
    congr 1
    abel

theorem open_gate [ArcTheory] {ξ η}
    (x : Price t.fine (q 2)) (b : z ∈ t.chance.gateBall (t.zeroSlot q))
    (u : IntK (ξ - t.l.χ q)) (v : IntK (η - t.S.ν q))
    (xu : |ξ - t.C.slot (t.S.onRay a)| ≤ 0.91*pulse t.y)
    (xv : Price (slit t.y) (η - t.S.slot a))
    (e : Price (loose t.y) (t.alt a i (q 3))) : t.gate a i z = 1 := by
  have d := fine_ball b
  have f := h.session.near a x d.sub_symm
  rw [gate, h.spot_inner t.narrow_pos t.narrow_small (e.high t.narrow_loose) d.snd, one_mul]
  conv_rhs => rw [← mul_one (1:K)]
  congr 1
  · refine t.pulse_spec.see u ?_ (f.1.sub_symm.mono t.pulse_small.le)
    rwa [peep₁, add_comm, sub_add_sub_cancel]
  · refine t.ticket_spec.see v ?_ (f.2.sub_symm.mono (by linarith [t.db_pos]))
    rw [peep₂, add_comm, sub_add_sub_cancel]
    zprice +sign [xv, t.db_pos, t.ticket_spec.pos, t.ticket_spec.exact]

end Aim

/-! ## Periodic lift of the transverse phase -/

section
variable (t : Theater)

/-- Contract outside a radius. -/
def clip (b x : K) := x * mask (x/b)

def Ymax := t.unit/t.S.ε

/-- Transverse coordinates sent into the patch window. Clipping won't
enter calculations where regularity is needed. -/
def stagePoint (a) (z : Pair) :=
  ![0, 0, clip (t.unit^2) z.1,
    Loop.wrap (fun x => clip t.Ymax (x*t.circle)) (t.arc a z.2) + t.baseY a]

end

section
omit [Request] [Design] [Forecast]

theorem lift_clip (b) : Lifts (clip b) := by
  unfold clip
  simp only [div_eq_mul_inv]
  zmove [mask_lift]
  zside

theorem price_in {p b x} (pb : ExactPrice p b) (e : clip b x ≠ 0) : Price p x := by
  have l := mask_support (right_ne_zero_of_mul e)
  zprice +sign [l, pb]

theorem price_clip {p b} (pb : ExactPrice p b) (x) : Price p (clip b x) := by
  by_cases e : clip b x = 0
  · rw [e]; exact .zero
  exact add_zero p ▸ (price_in pb e).mul (mask_price _)

def slice0 (z : Pair) : K4 := ![0, 0, z.1, z.2]

end

namespace Aim
variable (h : t.Aim g)
include h

theorem depth_clip : ExactPrice (2*t.db) (t.unit^2) := by zprice [h.session.dilation]

theorem y_clip : ExactPrice t.db t.Ymax := by unfold Ymax; zprice [h.session.dilation, h.exactε]

theorem clip_tight : Loop.Tight (fun x => clip t.Ymax (x*t.circle)) := by
  intro x e
  have d := h.session.narrow (price_in h.y_clip e)
  rw [mul_div_cancel_right₀ _ h.session.circle.ne_zero] at d
  kgrow [d]

theorem point_deck (a z) {j} (e : IntK j) :
    t.stagePoint a (z+(0, t.circle*j)) = t.stagePoint a z := by
  simp only [stagePoint, Prod.fst_add, Prod.snd_add, add_zero, h.arc_add,
    Loop.period h.clip_tight e]

theorem point_lift : Lifts (Function.uncurry t.stagePoint) := by
  have c : Lifts (fun x => clip t.Ymax (x*t.circle)) :=
    (LiftsOn.id.mul (.const _)).post (lift_clip _)
  unfold Function.uncurry stagePoint Theater.arc baseY
  zmove [Loop.lifts c h.clip_tight, lift_clip, h.lifts_onRay, h.cast.published.eye]
  all_goals zside

theorem point (a z) : t.stagePoint a z ∈ t.window (t.S.onRay a) := by
  refine ⟨price_clip h.depth_clip _, ?_⟩
  simp [stagePoint, baseY]
  exact price_clip h.y_clip _

theorem point_eq (x : Price t.fine z.1) (w : t.Hit a i z.2) :
    t.stagePoint a z = slice0 z := by
  have d : |(z.2-t.baseY a)/t.Ymax| ≤ 0.915 := by
    rw [Ymax, div_div_eq_mul_div, mul_div_right_comm]

    change |(z.2-t.C.eye (t.S.onRay a))/t.unit*t.S.ε| ≤ _
    kgrow [h.center w, h.meeting (t.S.onRay a), h.unitβ (t.S.onRay a), h.tiny]
  have v : High 0 (z.1/t.unit^2) :=
    (x.div h.depth_clip.2).high (by unfold fine; linarith [t.db_pos])
  rw [stagePoint, Loop.center h.clip_tight (h.arc w), Theater.arc,
    div_mul_cancel₀ _ h.session.circle.ne_zero]
  simp [clip, mask_one d, mask_inner v, slice0]

theorem here (x : Price t.fine (q 2)) (w : t.Hit a i (q 3)) :
    q ∈ t.window (t.S.onRay a) :=
  ⟨x.mono (by unfold fine; linarith [t.db_pos]), h.loc w⟩

end Aim

/-! ## Front construction -/

section
variable (t : Theater)

/-- Choice of bounded twists. -/
structure Key where
  k : t.S.Tx → Leg → K
  int (a : _) (i : _) : IntK ((t.S.wave a i).k - k a i)
  price (a : _) (i : _) : Price 0 (k a i)
  lift (i : _) : Lifts (fun a => k a i)

variable (n : t.Key)

def play (a i q) :=
  t.sign i * t.release (t.pane (t.S.onRay a)) (t.S.wave a i) (n.k a i) q

def front (a : t.S.Tx) (i : Leg) : Front where
  freq := t.freq a i
  tone := t.sign i * t.tune (t.pane (t.S.onRay a)) (t.S.wave a i) (t.S.pitch a i) (n.k a i)
  gate := t.gate a i
  flag := t.flag a i
  space z := t.play n a i (t.stagePoint a z)

open scoped ZoomCalc.Tablet in
def chorus : Choir where
  Voice := letI : Nonempty (Fin arity) := ⟨mark⟩; Tablet.of (t.S.Tx × Leg)
  front v := t.front n v.1 v.2

end

open scoped ZoomCalc.Tablet

namespace Company

variable (h : t.Company g)
include h

theorem key : Nonempty t.Key := by
  choose j lj dj using fun i => round_table (h.lift_wave i).k
  refine ⟨fun a i => (t.S.wave a i).k - j i a,
    fun a i => ?_, fun a i => ?_, fun i => (h.lift_wave i).k.sub (lj i)⟩
  · simpa using (dj i a).1
  · zprice +sign [(dj i a).2]

variable (n : t.Key)

theorem release (a i) :
    t.Releasing (t.pane (t.S.onRay a)) (t.S.wave a i) (t.S.pitch a i)
      (t.sign i) (n.k a i) (t.front n a i) :=
  ⟨h.head_leg a i, h.ray _,
    by
      have e : Price (10*t.db) (t.norm (t.S.onRay a)) := (h.norm _).1.mono
        (by linarith [t.fast_gt, t.old_gt, t.db_pos])
      zprice [h.unit_leg a i, e],
    n.price _ _, n.int _ _, t.sign_abs _, h.freq_pos a i, rfl, rfl⟩

theorem lift_tone (i) : Lifts (fun a => (t.front n a i).tone) := by
  simp only [front, tune, speed, Theater.pitch]
  zmove [n.lift, h.lifts_B, h.lifts_A, h.lifts_onRay, h.lift_pitch, (h.lift_wave i).energy]
  · zside
  · exact fun _ _ => (h.ray _).A.ne_zero

theorem lift_space (b : t.Base) (i) :
    Lifts (fun x : t.S.Tx × Pair => (t.front n x.1 i).space x.2) := by
  have l : Lifts (fun x : t.S.Tx × Pair =>
      (t.pane (t.S.onRay x.1)).back (t.stagePoint x.1 x.2)) :=
    b.back_ray.comp ((LiftsOn.id.fst.post h.lifts_onRay).pair h.point_lift)
      (fun _ _ => h.point ..)
  have u := (h.lift_wave i).base (fun a => h.bank.degree a i)
  simp only [front, play, Theater.release, active, Lamp.χ]
  zmove [n.lift, u, l, h.session.lamp.lifts, h.point_lift]
  all_goals zside

omit [Forecast] h in
theorem choose_leg {A R : Type} [Reps A R] {f : Leg → A → K} {leg : A → Leg}
    (b : Lifts leg) (u : ∀ i, Lifts (f i)) : Lifts (fun x => f (leg x) x) := by
  choose p hp using u
  obtain ⟨s, hs⟩ := b
  refine ⟨fun x => p (s x) x, fun a ha _ e => (hp (leg a) ha e).congr ?_⟩
  have d := hs ha e
  exact (StandardZ.reads_iff.mp d).mono (fun v => by dsimp only; dsimp only at v; rw [v])

omit h in
theorem lift_vox (f : Leg → t.S.Tx → K) (l : ∀ i, Lifts (f i)) :
    Lifts (fun v : (t.chorus n).Voice => f v.2 v.1) :=
  choose_leg (A:=t.S.Tx × Leg) (f:=fun i v => f i v.1) LiftsOn.id.snd (fun i => LiftsOn.id.fst.post (l i))

omit h in
theorem lift_pair {A R : Type} [Reps A R] (f : Leg → t.S.Tx → A → K)
    (l : ∀ i, Lifts (Function.uncurry (f i))) :
    Lifts (fun v : (t.chorus n).Voice × A => f v.1.2 v.1.1 v.2) :=
  choose_leg (A:=(t.S.Tx × Leg) × A) (f:=fun i v => f i v.1.1 v.2) LiftsOn.id.fst.snd
    (fun i => (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (l i))

theorem liftable (b : t.Base) : (t.chorus n).Liftable where
  freq := lift_vox n (fun i a => t.freq a i)
    (fun i => (LiftsOn.const (t.sign i)).mul (h.lift_pitch i))
  tone := lift_vox n _ (h.lift_tone n)
  gate := lift_pair n (fun i a => t.gate a i) h.gate_lift
  flag := lift_pair n (fun i a => t.flag a i) (h.lift_spot t.wide_pos)
  space := lift_pair n (fun i a => (t.front n a i).space) (h.lift_space n b)

theorem eye_eq (r) : (t.pane r).y = t.C.eye r := by
  obtain ⟨_, _, _, _, _, d⟩ := h.cast.array
  exact d.at_eye _ (h.cast.eye _)

theorem window_hit (x : Price t.fine (q 2)) (w : t.Hit a i (q 3)) :
    q ∈ Glass.window t.db (t.pane (t.S.onRay a)).y := by
  rw [h.eye_eq]
  exact h.here x w

theorem window_slice (x : Price t.fine z.1) (w : t.Hit a i z.2) :
    slice0 z ∈ Glass.window t.db (t.pane (t.S.onRay a)).y :=
  h.window_hit x w

theorem space_deck {v} (e : Turn v) (a i z) :
    (t.front n a i).space (z+(0, t.b.a*v)) = (t.front n a i).space z := by
  simp only [front, t.turn_by v, h.point_deck _ _ e]

theorem space_hit (x : Price t.fine z.1) (w : t.Hit a i z.2) :
    (t.front n a i).space z = t.play n a i (slice0 z) := by
  simp only [front, h.point_eq x w]

theorem space_hol_hit (x : Price t.fine z.1) (w : t.Hit a i z.2) :
    Hol (t.front n a i).space (disc t.fine z) := by
  have sl : Hol slice0 (disc t.fine z) := by unfold slice0; zmove
  have l : Hol (t.play n a i) (disc (2*t.db) (slice0 z)) :=
    (Hol.const _).mul ((h.ray _).hol_release (h.window_slice x w) _ _)
  refine (l.comp sl ?_).congr (fun y d =>
    (h.space_hit n ?_ (h.move_hit w (mem_disc.mp d).price.snd)).symm)
  · intro y dy
    refine Price.high (p:=t.fine) (fun j => ?_) (by unfold fine; linarith [t.db_pos])
    fin_cases j
    · change Price _ (0-0:K); simp
    · change Price _ (0-0:K); simp
    · exact (mem_disc.mp dy).price.fst
    · exact (mem_disc.mp dy).price.snd
  · have v := (mem_disc.mp d).price.fst.add x
    simpa using v

theorem play_hit (x : Price t.fine (q 2)) (w : t.Hit a i (q 3)) :
    (t.front n a i).phase t.chance 0 q = t.play n a i q := by
  simp only [Front.phase, Ann.pocket, Pi.zero_apply, add_zero]
  rw [h.space_hit n (z := (q 2, q 3)) x w]
  have r := (h.release n a i).slide
    (h.window_slice (z := (q 2, q 3)) x w) (q 0) (q 1)
  rw [show slide (q 0) (q 1) (slice0 (q 2, q 3)) = q by
    ext l; fin_cases l <;> simp [slide, slice0]] at r
  exact r.symm

theorem phase_deck {v} (e : Turn v) (a i q) :
    (t.front n a i).phase t.chance 0 (q + Pi.single 3 (t.b.a*v)) =
      (t.front n a i).phase t.chance 0 q := by
  simp [Front.phase, Ann.pocket]
  simpa using h.space_deck n e a i (q 2, q 3)

theorem sense (z) (f : (t.front n a i).Footprint t.chance z) :
    Price t.fine z.1 ∧ t.Seen a i z.2 :=
  let ⟨x, _, ne, v⟩ := f
  ⟨x.mono t.fine_flag, h.move_seen (h.seen t.wide_pos ne) (v.mono t.fine_flag)⟩

omit h in
theorem sheet (w : t.Seen a i Y) :
    ∃ y v, t.Hit a i y ∧ Turn v ∧ Y = y + t.b.a*v :=
  let ⟨_, e, q⟩ := w
  ⟨_, _, q, turn e, by rw [← t.by_turn, sub_add_cancel]⟩

theorem space_hol (x : Price t.fine z.1) (w : t.Seen a i z.2) :
    Hol (t.front n a i).space (disc t.fine z) := by
  obtain ⟨y, v, w, e, d⟩ := sheet w
  let add : Pair := (0, t.b.a*v)
  have l := h.space_hol_hit n (z := (z.1, y)) x w
  rw [show (z.1, y) = z-add from Prod.ext (by simp [add]) (by simp [add, d])] at l
  refine (l.comp (Hol.id.sub (.const add)) ?_).congr (fun x _ => ?_)
  · intro x e
    rwa [mem_disc, sub_sub_sub_cancel_right]
  · simpa [add] using (h.space_deck n e a i (x-add)).symm

theorem admitted (w : t.Seen a i Y) : t.d.Ap t.b 520 Y := by
  obtain ⟨y, v, w₁, e, rfl⟩ := sheet w
  have ap : t.d.Ap t.b 550 y :=
    h.aperture (h.here (q := ![0, 0, 0, y]) Price.zero w₁)
  rcases ap with k|⟨j, l, tv, b⟩
  · exact .inl k
  refine .inr ⟨j, _, turn_add tv e, fun r p => ?_⟩
  rw [← add_assoc, mul_add, add_sub_add_right_eq_sub]
  refine (b r p).trans (add_le_add_left ?_ _)
  unfold Dial.edge
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num) t.delta_pos.le) _

open Filter
section
variable [ArcTheory]

/-- Every point on the flag support with margins sees one chart, giving the
phase on a disc including all depths to the fine scale. -/
theorem reads (x : Price t.fine (q 2)) (w : t.Seen a i (q 3)) :
    let g := t.pane (t.S.onRay a)
    ∃ z, Releasing.ReadsAt t g (t.S.wave a i) (t.sign i) (n.k a i) (t.front n a i) z q ∧
      ExactPrice 0 (g.α*t.S.vx a i - 2*g.κ*z 3) := by
  intro G
  obtain ⟨y, v, w, e, d⟩ := sheet w
  let p := q - Pi.single 3 (t.b.a*v)
  have x' : Price t.fine (p 2) := by simpa [p] using x
  have wp : t.Hit a i (p 3) := by simpa [p, d] using w
  have m := h.window_hit x' wp
  have l := h.ray (t.S.onRay a)
  rw [← sub_add_cancel q (Pi.single 3 (t.b.a*v))]
  refine ⟨_, l.deck m e ?_, h.normal (l.into_back m) ?_⟩
  · filter_upwards [disc_mem_nhdsZ t.fine] with u d
    have du := (mem_disc.mp d).price
    exact (h.phase_deck n e a i u).trans
      (h.play_hit n (by simpa using (du.apply 2).add x') (h.move_hit wp (du.apply 3)))
  · rw [l.right m]
    exact wp

theorem ray_ok (x : Price t.fine (q 2)) (w : t.Seen a i (q 3)) :
    (t.front n a i).RayAt t.chance q := by
  obtain ⟨z, r, d⟩ := h.reads n x w
  exact (h.release n a i).ray r (h.bank.plane a i) (h.co_close _ r.patch) d

variable [ElemTheory]

theorem front_ok (a i) : (t.front n a i).Sound t.chance where
  freq_pos := h.freq_pos a i
  freq_int := h.freq_int a i
  tone_pos := (h.release n a i).tone_pos
  tone_int := (h.release n a i).tone_int h.cast.clock
  pitch := (h.release n a i).pitch
  gate_price := Aim.gate_price t a i
  gate_hol x y := (h.gate_hol a i (x, y)).mono (by
    intro z d
    exact High.pair ((mem_disc.mp d.1).mono t.fine_eta)
      ((mem_disc.mp d.2).mono t.fine_flag))
  gate_deck u v := h.gate_deck u v a i
  flag_price := Aim.spot_price t _ a i
  flag_hol y := (h.hol_spot t.wide_pos t.wide_small a i y).mono (disc_anti t.fine_flag)
  flag_deck {v} e Y := by rw [t.turn_by]; exact h.spot_deck t.wide_pos a i Y e
  marked := fun ⟨_, d, r⟩ => h.marked d r
  aperture f := h.admitted (h.sense n _ f).2
  space_hol f := (h.space_hol n (h.sense n _ f).1 (h.sense n _ f).2).mono (disc_anti t.fine_flag)
  space_deck v := h.space_deck n v a i
  ray f := h.ray_ok n (h.sense n _ f).1 (h.sense n _ f).2

theorem external (b : t.Base) : (t.chorus n).External t.chance where
  toLiftable := h.liftable n b
  valid _ := h.front_ok n _ _
  solo := by
    rintro ⟨a, i⟩ ⟨b, j⟩ z ⟨_, d, x⟩ ⟨_, e, y⟩
    obtain ⟨u, v⟩ := h.solo (a:=a) (i:=i) (b:=b) (j:=j) d x e y
    exact Prod.ext u v
  card := by
    change Price (-t.η) (tabCard (t.S.Tx × Leg))
    rw [tabCard_prod, tabCard_fin]
    exact (h.count_tx.mul (.natCast _)).mono
      (by linarith [t.eta_gt, t.old_gt, t.db_pos])
  ratios := by
    choose u v r using h.ratio
    exact ⟨_, _, lift_vox n (fun i _ => u i) (fun _ => .const _),
      lift_vox n (fun i _ => v i) (fun _ => .const _), fun _ => r _ _⟩
  comparable _ := h.comparable _ _
  unique := by
    rintro ⟨a, i⟩ ⟨b, j⟩ _ _ x y z e
    obtain ⟨u, v⟩ := h.freq_unique (a:=a) (i:=i) (b:=b) (j:=j) x y z e
    exact Prod.ext u v
  hole := by
    refine ⟨_, h.guide, ?_⟩
    rintro z d ⟨a, i⟩
    by_contra e
    have w := h.seen (a:=a) (i:=i) t.wide_pos e
    have f := h.move_seen w (d.sub_symm.mono (by
      linarith [t.fine_eta, t.old_pos, t.eta_gt]))
    obtain ⟨j, v, w⟩ := f
    rw [sub_eq_add_neg, ← mul_neg, t.by_turn] at w
    exact h.hole a i (turn v.neg) w

end

/-! ## Exiting phase -/

variable {c : t.S.Clause} {N : ℤ} {ξ η : K}

/-- At fine depth with a pure leg present. -/
theorem here_leg (l : t.S.Pure c a i N) (e : t.At c ξ η q)
    (x : Price t.fine (q 2)) :
    Price (loose t.y) (t.alt a i (q 3)) ∧
    |ξ - t.C.slot (t.S.onRay a)| ≤ 0.91*pulse t.y ∧
    Price (slit t.y) (η - t.S.slot a) := by
  obtain ⟨w, z⟩ := e
  rw [(h.roster.new l.1.1).1] at w z
  rw [← h.eye_eq] at w
  have r := h.ray (t.S.onRay a)
  have p := r.into_back w
  have f := (h.book.live_pure l (h.complete p)).mp z
  refine ⟨?_, ?_, f.foot.slot₂⟩
  · have v := h.exiting p (fresh_price f) (by rwa [r.right w])
    rwa [r.right w] at v
  · have d := f.foot.slot 0.91 ((radius i).2.trans_lt (by norm_num))
    norm_num at d ⊢
    rw [map_ofNat, map_ofNat] at d
    exact d

/-- Release on the original sheet, then put back a bounded twist
per harmonic. -/
theorem echo (l : t.S.Pure c a i N) (e : t.At c ξ η q)
    (x : Price t.fine (q 2)) (v : IntK (ξ - t.l.χ q)) :
    KC.wave ((t.phase c).value t.l (t.pane (t.S.ray c)) ξ q) =
      KC.phase ((N*t.sign i)*(t.front n a i).phase t.chance 0 q) *
        KC.wave (N*n.k a i*ξ) := by
  rw [phase, h.book.pure_phase l, (h.roster.new l.1.1).1,
    h.play_hit n x ((h.here_leg l e x).1.high t.loose_pos)]
  let y := (t.pane (t.S.onRay a)).back q
  have f : (N:K)*t.sign i*t.play n a i q =
      2*K.pi*(N*((t.S.wave a i).base y - n.k a i*t.l.χ q)) := by
    unfold play Theater.release active y
    rcases t.sign_eq i with s|s <;> rw [s] <;> ring
  rw [f, ← KC.wave, ← KC.wave_add, KC.wave_eq_wave_iff]
  rw [Phase.value]
  have p : (N • t.S.wave a i).base y = N*(t.S.wave a i).base y :=
    (map_zsmul (Phase.baseHom y) _ _).trans (zsmul_eq_mul _ _)
  have k : (N • t.S.wave a i).k = N*(t.S.wave a i).k :=
    (map_zsmul Phase.kHom _ _).trans (zsmul_eq_mul _ _)
  rw [p, k]
  convert (IntK.intCast N).mul ((n.int a i).mul v) using 1
  ring

variable [ArcTheory] [ElemTheory]

theorem send (b : t.Base) (eq : t.choir = t.chorus n) : t.Out := by
  refine ⟨eq.symm ▸ h.external n b, ?_, fun e => h.exit h.book e, ?_⟩
  · rw [eq]
    rintro ⟨a, i⟩ u z F v m
    dsimp only
    rintro ⟨_, d, e⟩
    have w : t.Seen a i (u 3) :=
      h.seen t.wide_pos ((h.marked (a:=a) (i:=i) d e).trans_ne one_ne_zero)
    obtain ⟨_, s, _⟩ := h.reads n
      (m.2.mono (t.fine_flag.trans (t.flag_exit.trans (by
        linarith [t.freq_eq, t.fast_pos, t.db_pos])))) w
    exact fun u => (h.release n a i).heading_at s u
  · rw [eq]
    intro c a i N l
    obtain ⟨m, u, d⟩ : ∃ m : ℤ, (m=N ∨ m= -N) ∧ (m:K) = (N:K)*t.sign i := by
      rcases t.sign_eq i with v|v
      · exact ⟨_, .inr rfl, by simp [v]⟩
      · exact ⟨_, .inl rfl, by simp [v]⟩
    refine ⟨(a, i), m, (N:K)*n.k a i, u,
      by simpa using (Price.intCast N).mul (n.price a i), ?_, ?_⟩
    · change t.S.ax c = _ * t.freq a i
      rw [l.2, d, freq]
      rcases t.sign_eq i with v|v <;> simp [v]
    · intro ξ η q v u x e
      have y := x.mono (t.fine_flag.trans t.flag_exit)
      obtain ⟨alt, b, g⟩ := h.here_leg l e y
      rw [d]
      exact ⟨fun _ d => h.open_gate y d v u b g alt, h.echo n l e y v⟩

end Company

theorem emit [Tree.Theory] [Gen.Frame] [ArcTheory] [ElemTheory] :
    Next Company (fun t _ => t.Ready) := by
  intro t g h
  obtain ⟨n⟩ := h.key
  let t' := { t with choir := t.chorus n }
  let n' : t'.Key := { n with }
  have h' : t'.Company g := h.change _
  exact ⟨_, _, h'.ready (h'.send n' h'.base rfl)⟩

end Theater

/-- Build the whole arrangement. -/
public theorem makePrep [Request] [Design] [Forecast] [Block]
    [Gen.Planar] [Gen.Frame] [E.Place.Chirp] [Tree.Theory]
    [ArcTheory] [ElemTheory] : Prep where
  prepare v c := by
    obtain ⟨s, w, _, r⟩ := (Theater.dawn.step Theater.aim |>.step Theater.price
      |>.step Theater.tuning |>.step Theater.company |>.step Theater.emit)
      _ _ _ v c
    exact ⟨s, w, r⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.makePrep

/-- Spark from geometric preparation and its resolution. -/
public theorem ignite [Request] [Design] [Forecast] [Block]
    [Prep] [BoothTheory] : Spark where
  split {_} {b} {w} {C} v c := by
    obtain ⟨S, choir, r⟩ := Prep.prepare v.chance c.cast
    let p : SetUp := ⟨b, w, C, S, choir⟩
    exact BoothTheory.rise (p := p) ⟨v, c, r⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.ignite

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
