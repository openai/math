module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunDrive

/-!
# Final fan: Quotes, residuals and the return link

Part of ADS demit.
* Quote: The hard-sector solve: leading quotes
* Rear: The hard-sector solve: paired operations and residual tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
# Quote: The hard-sector solve: leading quotes

Compare against the first iterate. Here we prove the price formulas
for metric output and seal.
* Pure transmitter leg with no source: the TT lanes transport the
  launch to good accuracy wherever bright, and give a high-accuracy
  representation even where we might have tapered.
* Mixed chord: the virtual inverse on the principal plane momenta.
* Coatom clause: a TT response to the source; we quote this **after**
  multiplying by an exact frequency ratio, crucial since there is a
  cancellation at the atom and a further large frequency payment
  before that cancellation is used.
* Old seal formula: the obstruction in the incident lanes, with
  frequencies, row multipliers, and the extra normalization to be
  appropriate for a final control step. Quoted in terms of the wind,
  i.e. the forcing **mean** with its own additional normalization.

Prices are relative to the inputs at that clause; we can afford these
formulas even on clauses where a source is very small. This is why
keeping the contraction diagonal on the full hard sector matters.
-/

section
open scoped DPrice

open ZoomCalc T.Glide E.Place
open scoped Matrix

section

open Pane Pin

section
variable [Zoom]

theorem purePol_ray (z x : K) : purePol (rayMom z x) =
    fun j => cm (Gen.pol 1 1 ![-z, -x] j) := by
  have h : pureCo (rayMom z x) = SW.Rosen.co 1 1 ![-z, -x] := by
    funext i
    fin_cases i <;>
      simp [pureCo, rayMom, SW.Rosen.co, SW.Rosen.vec, Matrix.one_apply,
        dotProduct]
  funext j
  rw [purePol, h, Gen.pol]
  ext : 1
  by_cases e : j = 0 <;> simp [cv, cm, SW.pols, e, EE.sym, Matrix.vecMulVec]

variable {a q : ℝ} {h k : Fin 2 → KM} {x y F : KM} {z : Lane}

theorem quote_pair (hx : Price a x) (f : Price q F) : Price (a+q) (EE.pair x F) :=
  .sum fun i _ => .sum fun j _ => (hx i j).mul (f i j)

theorem quote_pair_sub (e : Price a (x-y)) (f : Price q F) :
    Price (a+q) (EE.pair x F - EE.pair y F) := by
  simpa only [EE.pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] using quote_pair e f

theorem quote_tt (u : Price a h) (v : Price q z) : Price (q+a) (SW.writeTT h z) :=
  .sum fun j _ => (v j).smul (u j)

theorem quote_tt_sub (u : Price a (h-k)) (v : Price q z) :
    Price (q+a) (SW.writeTT h z - SW.writeTT k z) := by
  simpa only [SW.writeTT, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib] using quote_tt u v

end

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Addressing the hard solve on a physical forcing table. -/
def takeOne (f : Braid) (a : p.Launch) : p.Trolley :=
  ⟨0, p.codeF f, fun c => p.kindle c a⟩

variable {p}

structure Trolley.Bid (b : p.Trolley) (f : Braid) (a : p.Launch) : Prop
    extends b.Tour (p.takeOne f a) where
  launch : p.Launched a

variable {b : p.Trolley} {f : Braid} {a : p.Launch} {q : ℝ}
  {c : p.S.Clause} {t : p.S.Tx} {i : Leg} {n : ℤ} {w : Air}

theorem Trolley.Bid.feed (g : b.Bid f a) : p.DiscWax (p.codeF f) := g.direct.s

theorem bonus_small (p : SetUp) : p.bonus ≤ p.refund ∧ p.bonus ≤ p.legAngle := by xpay p.t.y.pos []

variable [Factory]

namespace Dressed

variable (h : p.Dressed)
include h

theorem oldPol (e : p.role c = .old) (o : p.OnAir c w) :
    Price p.oldAngle ((p.needle c w).h -
      fun j => cm (Stage.screen p.C (p.S.ray c) j)) := by
  have d := ((h.face_old e).aim h.toOK (h.loop_patch c) o.1).1
  rw [purePol_ray] at d
  exact d

theorem legPol (e : p.S.Along c t i n) (o : p.OnAir c w) :
    Price p.legAngle ((p.needle c w).h - p.pol t i) := by
  have d := ((h.face_along e).aim h.toOK (h.loop_patch c) o.1).1
  rw [purePol_ray] at d
  exact d

theorem render_pol {l : Stereo} (s : p.Wax c l) (v : Price q l)
    (e : p.S.Along c t i n) (w) :
    Price (q+p.bonus) (p.render c l w - SW.writeTT (p.pol t i) (l w)) := by
  by_cases o : p.OnAir c w
  · exact quote_tt_sub ((h.legPol e o).mono p.bonus_small.2) (v w)
  rw [render, s.dark o, (Flag.lin_render _).map_zero, (SW.lin_writeTT _).map_zero, sub_zero]
  exact .zero

end Dressed

theorem Heavy.tt_rep [ArcTheory] {y : Surface} (d : p.Heavy c q y)
    (h : p.Dressed) (s : p.Wax c y) (e : p.S.Along c t i n) (w) :
    Price (q+p.bonus) (y w - SW.writeTT (p.pol t i) (p.tt c y w)) := by
  have u := (d.rest w).mono (show q+p.bonus ≤ p.surcharge c + q by
    rw [add_comm]; exact add_le_add_left (p.surcharge_bonus (h.face_along e).sec) _)
  exact Price.sub_trans u (h.render_pol (s.tt h) (s.price_tt h d.price) e w)

namespace Trolley

omit [Factory] in
theorem Direct.whole_new (g : b.Direct) (new : p.role c ≠ .old) :
    b.whole c = b.k c + p.rewind c (-p.make c (b.S c)) := by
  rw [b.whole_new new, wire, g.fault, matte_id new]

namespace Bid

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
         [TransferTheory] [FilterTheory] [SW.Theory] [Axis.Booster]
         (g : b.Bid f a)
include g

theorem tail_tt (v : p.Heavy c q (b.Y c)) (s : p.sec c = true) :
    Price (p.advance c+q) (p.tt c (b.Y c) - (p.takeOne f a).whole c) := by
  rw [← g.direct.tt_out s, ← tt_sub]
  exact ((g.y.sub g.direct.outDisc).wax c).price_tt g.toDressed (g.tail v).price

/-- Positive pure launch quote. -/
theorem pure (u : p.S.Pure c t i 1) (r : p.codeF f c = 0) (k : Price q (a t i)) (w) :
    Price q (b.Y c w) ∧
      ∃ z : Lane, Price q z ∧ Price (q+p.bonus) (b.Y c w - SW.writeTT (p.pol t i) z) ∧
        (p.Bright c w → Price (q + 0.2 * tilt p.t.y) (z - a t i (p.startRow t i w))) := by
  have e := g.play_leg u
  change (p.takeOne f a).S c = 0 at r
  have d := g.sharp (price_kindle_leg e k) (by rw [r]; exact .zero)
  have s := g.y.wax c
  refine ⟨d.price w, _, s.price_tt g.toDressed d.price w,
    d.tt_rep g.toDressed s u.1 w, fun v => ?_⟩
  have z := g.tail_tt d (g.face_along u.1).sec
  rw [g.direct.whole_new (by simp [e]), r, make_zero, neg_zero, rewind_zero, add_zero] at z
  rw [← g.launch.kindle_bright g.toOK e v]
  exact (z w).mono (by
    rw [add_comm]
    exact add_le_add_left ((le_trans (by xpay p.t.y.pos []) (p.advance_range c).1)) _)

end Bid
end Trolley

/-! ## Common scaling -/

variable (p)

/-- Clipping stub coordinates to get a joint lift. -/
def payVol (c : p.S.Clause) (w : Air) : KC := (p.carrierPlate c).vol (p.haloStub w)

def ΩLog (c : p.S.Clause) : ℝ := logPitch (p.Ω c)

def paySrc (c : p.S.Clause) (w : Air) : KC := (p.Ω c : KC)^2 * p.payVol c w

omit [Factory] in
theorem payVol_cue (c w η) : p.payVol c (cue w η) = p.payVol c w := by
  simp [payVol, haloStub, cue_ne]

variable {p}

omit [Factory] in
theorem OK.exact_Ω (h : p.OK) (c) : ExactPrice (-p.ΩLog c) (p.Ω c) :=
  exact_pitch (h.scale _).ne

namespace Dressed

variable (h : p.Dressed)
include h

omit [Factory] in
theorem lift_payVol (c) : Lifts (p.payVol c) :=
  (h.volume.comp ((LiftsOn.const c).pair p.lift_halo) fun _ _ => h.halo_patch _).ofK

omit [Factory] in
theorem payVol_eq (o : p.OnAir c w) : p.payVol c w = (p.vol c w : KC) := by
  rw [payVol, h.held o]; rfl

theorem exact_payVol (c w) : ExactPrice 0 (p.payVol c w) :=
  (h.tuned _ (h.halo_patch w)).vol.ofK

theorem paySrc_ne (c w) : p.paySrc c w ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (h.exact_Ω c).ofK.ne_zero) (h.exact_payVol c w).ne_zero

end Dressed

namespace Trolley.Bid

variable (g : b.Bid f a)
include g

omit [Factory] in
theorem due_dark (d : ¬p.OnAir c w) : p.due f c w = 0 := by
  rw [due, (g.feed.wax c).dark d, smul_zero]

omit [Factory] in
theorem due_eq (c w) : p.due f c w = (p.paySrc c w)⁻¹ • p.codeF f c w := by
  by_cases o : p.OnAir c w
  · rw [due, paySrc, g.payVol_eq o]
  rw [g.due_dark o, (g.feed.wax c).dark o, smul_zero]

theorem due_lifts (c) : Lifts (p.due f c) := by
  rw [funext (g.due_eq c)]
  have v : Lifts (p.paySrc c) := (LiftsOn.const _).mul (g.lift_payVol c)
  exact (v.inv fun _ _ => g.paySrc_ne c _).smul (g.feed.lift c)

theorem feed_eq (c w) : p.codeF f c w = p.paySrc c w • p.due f c w := by
  rw [g.due_eq, smul_inv_smul₀ (g.paySrc_ne c _)]

theorem price_feed (x : ExactPrice (-p.speedLog c) (p.Ω c)) (u : Price q (p.due f c)) :
    Price (q - 2*p.speedLog c) (p.codeF f c) := by
  intro w
  rw [g.feed_eq, paySrc, pow_two]
  exact ((((x.ofK.mul x.ofK).mul (g.exact_payVol c w)).price).smul (u w)).mono (by linarith only)

/-! ## Mixed chords -/

theorem pay_mix (e : p.S.Mixed c) (tx : p.S.atTx c = some t)
    (u : Price q (p.due f c)) (w) :
    Price (q+p.bonus)
      (-p.lead c (p.codeF f c) w - p.counter t (p.S.key c) (p.due f c w)) := by
  unfold counter lead
  dsimp only
  by_cases o : p.OnAir c w
  · rw [neg_sub_neg]
    have d := g.toDressed.mixed e tx o.1 (p.codeF f c w) (u w)
    exact d.diff.sub_symm.mono (add_le_add_right p.bonus_small.2 q)
  rw [g.due_dark o, (g.feed.wax c).dark o,
    (SW.lin_virtual ..).map_zero, (Flag.lin_lead _).map_zero, sub_self]
  exact .zero

omit g [Factory] in
theorem mix_k (e : p.role c = .mix) (f a) : (p.takeOne f a).k c = 0 := by
  change p.kindle c a = 0
  rw [kindle, e]

variable [ArcTheory]

theorem mix_out (e : p.role c = .mix) :
    (p.takeOne f a).out c = -p.lead c (p.codeF f c) := by
  rw [out, g.direct.other, g.direct.whole_new (by simp [e]), mix_k e,
    (g.direct.s.wax c).empty_make g.toDressed (sec_mix e), neg_zero,
    rewind_zero, zero_add, render_zero, add_zero]
  rfl

variable [ElemTheory] [IntegrationTheory] [GenericTheory]
         [TransferTheory] [FilterTheory] [SW.Theory] [Axis.Booster]

theorem mixed (m : p.S.Mixed c) (tx : p.S.atTx c = some t) (u : Price q (p.due f c)) (w) :
    Price q (b.Y c w) ∧
      Price (q+p.bonus) (b.Y c w - p.counter t (p.S.key c) (p.due f c w)) := by
  have e := play_mix m
  have d : p.Heavy c q (b.Y c) := by
    apply g.sharp
    · rw [mix_k e]; exact .zero
    · simp only [boostLog, sec_mix e, Bool.false_eq_true, ↓reduceIte]
      exact g.price_feed (g.exact_mix e) u
  have v := (g.tail d).price
  rw [g.mix_out e] at v
  exact ⟨d.price w,
    Price.sub_trans ((v w).mono (by
      simp only [advance, e]; rw [add_comm]
      exact add_le_add_left p.bonus_small.1 _))
      (g.pay_mix m tx u w)⟩

end Trolley.Bid

/-! ## Coatom clauses -/

section
omit [Factory]

theorem Wax.neg_make {y} (s : p.Wax c y) (h : p.Dressed) (w j) :
    (-p.make c y) w j =
      KC.I / 4 * ((p.tuning c : KC) * p.payVol c w)⁻¹ *
        EE.pair ((p.needle c w).h j) (y w) := by
  change -(-(KC.I / 4) * ((p.tuning c : KC) * (p.vol c w : KC))⁻¹ *
    EE.pair ((p.needle c w).h j) (y w)) = _
  by_cases o : p.OnAir c w
  · rw [neg_mul, neg_mul, neg_neg, h.payVol_eq o]
  rw [s.dark o, (SW.lin_pair _).map_zero, mul_zero, neg_zero, mul_zero]

theorem ratio_over (e : p.role c = .side t i (-1)) :
    p.ratio c t i = dial (p.over c) / p.Ω c := by
  rw [over, leadPhase_side e, neg_smul, one_smul, sub_neg_eq_add]
  rfl

def ratioLog (p : SetUp) (c : p.S.Clause) := p.motorLog c + p.speedLog c

namespace OK
variable (h : p.OK)
include h

theorem exact_ratio (e : p.role c = .side t i (-1)) :
    ExactPrice (p.ratioLog c) (p.ratio c t i) := by
  rw [ratio_over e, ratioLog, ← sub_neg_eq_add]
  exact (h.dial_exact e).div (h.exact_side e)

theorem co_tuning (e : p.role c = .side t i (-1)) :
    p.tuning c = -(p.kilo t i * p.Ω c) := by
  rw [tuning, leadPhase_side e, neg_smul, one_smul, kilo, Ω, (h.book.roster.new (played_side e).1.1).1,
    div_mul_cancel₀ _ (h.scale _).ne]
  exact mul_neg _ _

theorem exact_delta4 (t i) : ExactPrice 0 (4 * (p.S.delta t i : KC)) := by
  simpa using (show ExactPrice 0 (4:KC) by dprice []).mul
    (h.ready.stage.gaps.delta t i).ofK

end OK

def kiloAdj (p : SetUp) (t : p.S.Tx) (i : Leg) : KC :=
  (p.S.weight i : KC) / (p.kilo t i : KC)

theorem OK.kilo_adj (h : p.OK) (t i) : Price p.legAngle (p.kiloAdj t i - 1) := by
  have x := (h.kilo_exact t i).ofK
  rw [kiloAdj, div_sub_one x.ne_zero]
  have y := (h.kilo_close t i).sub_symm.ofK
  rw [KC.ofK_sub] at y
  exact (y.div x.low).mono (by rw [sub_zero]; exact le_rfl)

end

omit [Factory] [Request] [Design] [Forecast] in
private theorem co_algebra {d Ω δ s k v : KC} (hd : d ≠ 0) (hΩ : Ω ≠ 0)
    (hδ : δ ≠ 0) (hs : s ≠ 0) (hk : k ≠ 0) (hv : v ≠ 0) (z : KC) :
    (d / Ω) * ((KC.I * d * (-δ / s))⁻¹ *
      (KC.I / 4 * ((-(k * Ω)) * v)⁻¹ * ((Ω^2 * v) * z))) =
    ((s / k) * z) / (4 * δ) := by
  have hI := KC.I_ne_zero
  field_simp

namespace Trolley.Bid
variable (g : b.Bid f a)
include g

omit g [Factory] in
theorem co_k (e : p.role c = .side t i (-1)) (f a) : (p.takeOne f a).k c = 0 := by
  change p.kindle c a = 0
  rw [kindle, e]

theorem co_lane (e : p.role c = .side t i (-1)) (w j) :
    (p.ratio c t i : KC) * ((p.takeOne f a).whole c w j) =
      (p.kiloAdj t i * EE.pair ((p.needle c w).h j) (p.due f c w)) /
        (4 * (p.S.delta t i : KC)) := by
  rw [g.direct.whole_new (by simp [e]), co_k e, zero_add, rewind_side e]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [(g.direct.s.wax c).neg_make g.toDressed]
  rw [show (p.takeOne f a).S = p.codeF f from rfl, g.feed_eq,
    (SW.lin_pair _).map_smul, ratio_over e, motor_side e, g.dot_eq, g.co_tuning e]
  simp only [KC.ofK_div, KC.ofK_neg, KC.ofK_mul]
  exact co_algebra (g.dial_exact e).ofK.ne_zero (g.exact_Ω c).ofK.ne_zero
    (g.ready.stage.gaps.delta t i).ofK.ne_zero (g.ready.stage.bank.weight i).ofK.ne_zero
    (g.kilo_exact t i).ofK.ne_zero (g.exact_payVol c w).ne_zero _

theorem co_pol (e : p.S.Along c t i n) (o : p.OnAir c w) : Price 0 (p.pol t i) := by
  have d : Price 0 (p.needle c w).h := (g.tuned c o.1).h
  simpa using d.sub ((g.legPol e o).mono (by xpay p.t.y.pos []))

theorem lane_est (e : p.role c = .side t i (-1)) (o : p.OnAir c w)
    (u : Price q (p.due f c w)) (j) :
    Price (q+p.bonus)
      ((p.ratio c t i : KC) * ((p.takeOne f a).whole c w j) -
        EE.pair (p.pol t i j) (p.due f c w) / (4 * (p.S.delta t i : KC))) := by
  rw [g.co_lane e, ← sub_div]
  have d : Price 0 (p.needle c w).h := (g.tuned c o.1).h
  have v := (quote_pair (d j) u).mono (zero_add _).ge
  have k := (g.kilo_adj t i).mul v
  rw [sub_mul, one_mul] at k
  have z := k.sub_trans (quote_pair_sub (g.legPol (played_side e).1 o j) u)
  exact (z.div (g.exact_delta4 t i).low).mono (by linarith only [p.bonus_small.2])

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
         [TransferTheory] [FilterTheory] [SW.Theory] [Axis.Booster]

theorem aligned (e : p.S.Along c t i (-1)) (s : ¬p.S.Pure c t i (-1))
    (u : Price q (p.due f c)) (w) :
    Price q ((p.ratio c t i : KC) • b.Y c w) ∧
      Price (q+p.bonus) ((p.ratio c t i : KC) • b.Y c w - p.uptick t i (p.due f c w)) := by
  have side := g.play_side e s
  have sec := (g.face_along e).sec
  have d : p.Heavy c (q-p.ratioLog c) (b.Y c) := by
    apply g.sharp
    · rw [co_k side]; exact .zero
    · rw [boostLog, ite_eq_left sec, ratioLog]
      exact (g.price_feed (g.exact_side side) u).mono (by linarith only)
  have r := (g.exact_ratio side).ofK.price
  refine ⟨(r.smul (d.price w)).mono (by linarith only), ?_⟩
  by_cases o : p.OnAir c w
  · have x := r.smul (d.tt_rep g.toDressed (g.y.wax c) e w)
    rw [smul_sub, ← (SW.lin_writeTT _).map_smul] at x
    apply (x.mono (show q+p.bonus ≤ _ by linarith only)).sub_trans
    rw [uptick, ← (SW.lin_writeTT _).map_sub]
    rw [← add_zero (q+p.bonus)]
    apply quote_tt (g.co_pol e o)
    intro j
    have z := r.mul (g.tail_tt d sec w j)
    rw [Pi.sub_apply, Pi.sub_apply, mul_sub] at z
    exact Price.sub_trans (z.mono (by simp only [advance, side]; linarith only [p.bonus_small.1]))
      (g.lane_est side o (u w) j)
  rw [g.due_dark o, (g.y.wax c).dark o]
  simp [uptick, EE.pair, SW.writeTT]

end Trolley.Bid
end

open Pane Pin
open scoped Classical

/-! ## Seal and receipt -/

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Additional normalization for mean forcing on old clauses. -/
def press (c : p.S.Clause) := p.kRate * p.tuning c / p.Ω c ^ 3

def rowLog (j : Fin 2) : ℝ := if j = 0 then 2 * tilt p.t.y else tilt p.t.y

/-- Normalization for obstructions. -/
def stamp (c : p.S.Clause) (j : Fin 2) :=
  p.press c * p.tuning c / p.S.payRow (p.S.ray c) j

def bookLog (c : p.S.Clause) : ℝ :=
  -extra p.t.y - slit p.t.y - 2*p.speedLog c + 3*p.ΩLog c

theorem rowLog_range (j) : 0 ≤ p.rowLog j ∧ p.rowLog j ≤ 2 * tilt p.t.y := by
  unfold rowLog
  split <;> xpay p.t.y.pos []

variable {p} {c : p.S.Clause} {q : ℝ}

namespace OK
variable (h : p.OK)
include h

theorem exact_row (r j) : ExactPrice (p.rowLog j) (p.S.payRow r j) := by
  unfold rowLog Stage.payRow
  have g := h.ready.sound.yaw r
  split
  · simpa using g.pow 2
  · exact g

theorem exact_press (c) : ExactPrice (p.bookLog c + p.speedLog c) (p.press c) := by
  rw [press, kRate]
  convert ((ExactPrice.mon _).mul (h.tuning_exact c)).div ((h.exact_Ω c).pow 3) using 1
  rw [bookLog]; ring

theorem exact_stamp (c j) : ExactPrice (p.bookLog c - p.rowLog j) (p.stamp c j) := by
  simpa [stamp] using ((h.exact_press c).mul (h.tuning_exact c)).div (h.exact_row (p.S.ray c) j)

theorem stamp_range (c j) :
    0 ≤ p.bookLog c - p.rowLog j ∧ p.bookLog c - p.rowLog j ≤ 4 * fast p.t.y := by
  have u : 0.99*fast p.t.y ≤ p.ΩLog c ∧ p.ΩLog c ≤ 1.01*fast p.t.y := (h.scale _).pitch
  rw [bookLog]
  xpay p.t.y.pos [h.speed_range c, u, p.rowLog_range j]

theorem lift_press : Lifts p.press := by
  have u : Lifts p.Ω := h.lift_ray.post h.ready.stage.public_.scale
  exact ((LiftsOn.const _).mul h.lift_tuning).div (u.pow _)
    (fun c _ => pow_ne_zero _ (h.exact_Ω c).ne_zero)

theorem lift_stamp (j) : Lifts (fun c => p.stamp c j) := by
  have u : Lifts (fun r => p.S.payRow r j) := by
    unfold Stage.payRow
    by_cases e : j = 0
    · simp only [ite_eq_left e]; exact h.lift_yaw.pow 2
    · simp only [ite_eq_right e]; exact h.lift_yaw
  exact (h.lift_press.mul h.lift_tuning).div (h.lift_ray.post u)
    (fun c _ => (h.exact_row _ j).ne_zero)

theorem stamp_flip (c j) : p.stamp (p.S.flip c) j = p.stamp c j := by
  simp [stamp, press, Ω, h.speed_flip, h.book.roster.flip_ray, neg_div]

end OK

namespace Trolley

variable (b : p.Trolley)

/-- Obstruction record. -/
def imprint : p.Seal := fun c =>
  if p.role c = .old then
    fun z j => (p.stamp c j : KC) * p.memoOld c (b.fault c) z j
  else 0

theorem imprint_old (e : p.role c = .old) (z j) :
    b.imprint c z j = (p.stamp c j : KC) * p.memoOld c (b.fault c) z j := by
  rw [imprint, ite_eq_left e]

theorem imprint_new (e : p.role c ≠ .old) : b.imprint c = 0 := ite_eq_right e

theorem imprint_zero (s : b.fault c = 0) : b.imprint c = 0 := by
  have k : p.memoOld c 0 = 0 := by simpa using p.memo_sub c 0 0
  unfold imprint
  split
  · funext z j
    simp [s, k]
  · rfl

variable {b}

variable [Factory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
         [TransferTheory] [FilterTheory]

namespace Well
variable (g : b.Well)
include g

theorem imprint_price (r : Price (p.motorLog c+q) (b.fault c)) :
    Price q (b.imprint c) := by
  by_cases e : p.role c = .old
  · rw [motorLog, e] at r
    simp only [zero_add] at r
    intro z j
    rw [b.imprint_old e]
    have f := g.faultDisc
    exact ((g.exact_stamp c j).ofK.price.mul
      ((f.wax c).price_memo (f.lift c) r z j)).mono
      (le_add_of_nonneg_left (g.stamp_range c j).1)
  rw [b.imprint_new e]; exact .zero

theorem imprint_lifts : Lifts (Function.uncurry b.imprint) := by
  apply g.glue_old (.fst .id)
  · intro V e
    refine .pi fun j => ?_
    have r := ((g.faultDisc.lift_memo g.toOK).apply j).mono (Set.subset_univ V)
    exact ((LiftsOn.id.fst.post (g.lift_stamp j)).ofK.mul r).congr
      fun _ hx => (b.imprint_old (e _ hx) _ _).symm
  · intro V e
    exact (LiftsOn.const 0).congr fun _ hx =>
      (congrFun (b.imprint_new (e _ hx)) _).symm

theorem sealed (bd : ∃ q, Price q b.imprint) : p.Sealed b.imprint where
  bounded := bd
  lifts := g.imprint_lifts
  support {c z} v := by
    by_cases e : p.role c = .old
    · refine ⟨played_old e, (g.faultDisc.wax c).memo_support e (fun k => v ?_)⟩
      funext j; simp [b.imprint_old e, k]
    · rw [b.imprint_new e] at v; exact (v rfl).elim
  refrain h c z := by
    by_cases e : p.role c = .old
    · funext j; rw [b.imprint_old e, b.imprint_old e, (g.faultDisc.wax c).memo_refrain h]
    · simp [b.imprint_new e]
  hol c z := by
    unfold imprint
    split
    next e =>
      intro γ a m j
      have f := g.faultDisc
      exact (Arc.const _).mul ((f.wax c).memo_hol g.toOK e (f.lift c) z a m j)
    exact .const _

end Well

namespace Bid
variable {f : Braid} {a : p.Launch} (g : b.Bid f a)
variable [Axis.Booster] [SW.Theory]
include g

theorem price (u : Price q (p.codeF f)) (k : Price q a) :
    Price q b.Y ∧ Price q b.imprint := by
  have r (c) : Price q ((p.takeOne f a).k c) := price_kindle k
  have v (c) : Price (q-p.boostLog c) ((p.takeOne f a).S c) :=
    (u c).mono (sub_le_self q (g.boost_pair c).1)
  exact ⟨fun c => (g.sharp (r c) (v c)).price,
    fun c => g.imprint_price (g.fault_price (r c) (v c))⟩

theorem sealed (bd : ∃ q, Price q (p.codeF f)) : p.Sealed b.imprint := by
  obtain ⟨_, u⟩ := bd
  obtain ⟨_, v⟩ := g.launch.bounded
  exact g.toWell.sealed ⟨_, (g.price (u.mono (min_le_left ..)) (v.mono (min_le_right ..))).2⟩

theorem quiet (u : p.codeF f c = 0) (k : p.Quiet a c) :
    b.Y c = 0 ∧ b.imprint c = 0 :=
  ⟨(g.silent k.kindle u).1, b.imprint_zero (g.silent k.kindle u).2⟩

end Bid
end Trolley

/-! ## The old receipt -/

theorem energy_old (e : p.role c = .old) : p.t.energy c = p.tuning c := by
  rw [tuning, leadPhase_old e]; rfl

omit [Request] [Design] [Forecast] in
theorem mul_into (x : KC) (F : K → KC) :
    x * integralZ volumeZ F = ∫ᶻ s, x * F s ∂volumeZ :=
  integral_mapC volumeZ F (op := fun y => x * y) ⟨mul_add x, fun _ _ => mul_left_comm _ _ _⟩

namespace Trolley.Bid
variable {b : p.Trolley} {f : Braid} {a : p.Launch} (g : b.Bid f a)
include g

theorem wind_eq (e : p.role c = .old) (z s η) :
    p.wind f c z s = ((p.press c : KC) / p.payVol c (p.redeem c z s η)) •
      p.matte c (p.codeF f c) (p.redeem c z s η) := by
  rw [wind, energy_old e, matte_old e, dust]
  let k := (p.press c : KC) / p.payVol c (p.redeem c z s η)
  have lin : IsLinearMap KC (fun y : KM => k • y) := ⟨smul_add _, fun _ _ => smul_comm ..⟩
  refine Eq.trans ?_ (integral_mapC _ _ lin).symm
  refine integralZ_congr fun t _ => ?_
  rw [g.due_eq, ← p.redeem_cue c z s η t, smul_smul, paySrc, payVol_cue]
  congr 1
  simp only [k, press, KC.ofK_mul, KC.ofK_inv, KC.ofK_pow, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

variable [Factory]

theorem wind_pay (e : p.role c = .old) (u : Price q (p.wind f c)) :
    Price (q-p.bookLog c-p.boostLog c) (p.matte c ((p.takeOne f a).S c)) := by
  rw [boostLog, ite_eq_left (g.face_old e).sec, motorLog, e]
  intro w
  have d := u (p.punchAt c w) (w 5)
  rw [g.wind_eq e _ _ (w 3), punch_same] at d
  have k := (g.exact_press c).ofK.div (g.exact_payVol c w)
  have z := k.inv.price.smul d
  rw [inv_smul_smul₀ k.ne_zero] at z
  exact z.mono (by dsimp only; linarith only)

variable [IntegrationTheory] [GenericTheory]

theorem lift_wind (e : p.role c = .old) (z) : Lifts (p.wind f c z) := by
  rw [funext (fun s => g.wind_eq e z s 0)]
  have m := (g.feed.matte g.toOK).lift c
  have v : Lifts (fun s => p.redeem c z s 0) :=
    g.lift_redeem (.const _) (.const _) .id (.const _)
  exact ((LiftsOn.const _).div (v.post (g.lift_payVol c))
    (fun _ _ => (g.exact_payVol c _).ne_zero)).smul (v.post m)

omit [Factory] in
theorem wind_dark (e : p.role c = .old) {z s}
    (h : ¬p.OnAir c (p.redeem c z s 0)) : p.wind f c z s = 0 := by
  rw [g.wind_eq e z s 0, ((g.feed.matte g.toOK).wax c).dark h, smul_zero]

omit [Factory] [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory] g in
private theorem receipt_algebra {n : KC} (h : n ≠ 0) (p y v F : KC) :
    (p * n / y) * (KC.I / 4 * (n * v)⁻¹ * F) =
      KC.I / (4 * y) * (p / v * F) := by field_simp

omit [Factory] in
theorem wind_pair (e : p.role c = .old) (z s j) :
    (p.stamp c j : KC) * ((p.takeOne f a).fault c (p.redeem c z s 0) j) =
      KC.I / (4 * p.S.payRow (p.S.ray c) j) *
      EE.pair ((p.needle c (p.redeem c z s 0)).h j) (p.wind f c z s) := by
  have n := (g.tuning_exact c).ofK.ne_zero
  have y := (g.direct.s.matte g.toOK).wax c
  rw [g.direct.fault, y.neg_make g.toDressed, g.wind_eq e z s 0, (SW.lin_pair _).map_smul,
    show (p.takeOne f a).S = p.codeF f from rfl,
    stamp, KC.ofK_div, KC.ofK_mul, smul_eq_mul]
  exact receipt_algebra n ..

variable [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory] [SW.Theory] [Axis.Booster]

theorem slip_price (e : p.role c = .old) (u : Price q (p.wind f c)) (z s j) :
    Price (q + 5 * tilt p.t.y)
      ((p.stamp c j : KC) * b.fault c (p.redeem c z s 0) j -
        KC.I / (4 * p.S.payRow (p.S.ray c) j) *
        EE.pair (cm (Stage.screen p.C (p.S.ray c) j)) (p.wind f c z s)) := by
  have d := g.fault_tail (by rw [g.direct.mute e]; exact .zero) (g.wind_pay e u)
  simp only [motorLog, advance, e, zero_add] at d
  have r := (g.exact_stamp c j).ofK.price.mul (d (p.redeem c z s 0) j)
  rw [Pi.sub_apply, Pi.sub_apply, mul_sub, g.wind_pair e] at r
  have le := p.rowLog_range j
  refine (r.mono (by unfold oldGain; linarith only [le])).sub_trans ?_
  by_cases o : p.OnAir c (p.redeem c z s 0)
  · rw [← mul_sub]
    have w : Price 0 KC.I := by dprice []
    have y := (show ExactPrice 0 (4:KC) by dprice []).mul
      (g.exact_row (p.S.ray c) j).ofK
    exact ((w.div y.low).mul (quote_pair_sub (g.oldPol e o j) (u z s))).mono (by
      have : 8 * tilt p.t.y ≤ p.oldAngle := by xpay p.t.y.pos []
      linarith only [this, le])
  · simp only [g.wind_dark e o, (SW.lin_pair _).map_zero, mul_zero, sub_zero]
    exact .zero

theorem receipt (old : p.S.atTx c = none) (u : Price q (p.wind f c)) (z) :
    Price (q + 5 * tilt p.t.y)
      (b.imprint c z - p.returns (p.S.ray c) (p.wind f c z)) := by
  intro j
  have e := play_old old
  rw [Pi.sub_apply, b.imprint_old e, memo_total, integralZ_apply, mul_into, returns, mul_into,
    ← integralZ_sub]
  refine Primer.Short.price_total ?_ ?_ (fun s => g.slip_price e u z s j)
  · intro s k
    by_cases o : p.OnAir c (p.redeem c z s 0)
    · exact o.1.2
    · simp [(g.faultDisc.wax c).dark o, g.wind_dark e o, (SW.lin_pair _).map_zero] at k
  · have v : Lifts (fun s => p.redeem c z s 0) :=
      g.lift_redeem (.const _) (.const _) .id (.const _)
    have k := v.post ((g.faultDisc.lift c).apply j)
    exact ((LiftsOn.const _).mul k).sub
      (.mul (.const _) (.sum (fun i _ => .sum fun l _ =>
        .mul (.const _) ((g.lift_wind e z).entry i l))))

end Trolley.Bid

end

/-!
# Rear: The hard-sector solve: paired operations and residual tests

* Compatibility with conjugation and the flip of clauses, all
  through the formulas. Notice we flip the signed carrier but not
  the normalized covector. Also the tertiary quantities like the two
  coupon multipliers need the correct parity.
* A *linear* predicate on the source table and seal, which entails
  recovery on ROI under smallness of divergence and seals. Thanks to
  linearity we can retain information on the residual after summing
  solve outputs.
* Link calibration at mics to physical modes, including an average
  over passive-clock translates to isolate the traveling wave on
  each old clause. We have to show the mean of the equation in our
  Air coordinates corresponds to that physical mean, and commute
  the latter with L.
-/

open ZoomCalc T.Glide E.Place
open scoped Matrix

section

open scoped ComplexConjugate
open Primer Pin

section
variable [Zoom]

theorem star_lane_int (μ : MeasureZ K) (f : K → Lane) :
    star (integralZ μ f) = ∫ᶻ t, star (f t) ∂μ := map_integralZ μ f starLane

theorem star_replay (v l) : star (replay v l) = replay v (star l) :=
  funext fun _ => star_lane_int ..

theorem star_deltaTape (v l) : star (deltaTape v l) = deltaTape v (star l) :=
  funext fun _ => star_lane_int ..

theorem star_whirl (l : Stereo) : star (whirl l) = whirl (star l) := by
  funext w
  unfold whirl pit
  rw [Pi.star_apply, star_lane_int]
  simp

theorem conj_scalar_int (μ : MeasureZ K) (f : K → KC) :
    conj (integralZ μ f) = ∫ᶻ t, conj (f t) ∂μ :=
  map_integralZ μ f (starLinearEquiv K (A := KC)).toLinearMap

end

variable [Request] [Design] [Forecast] [Zoom] {p : SetUp}

theorem Wax.star_jog [ArcTheory] [ElemTheory] {c l} (s : p.Wax c l) (h : p.OK) (v) :
    star (SetUp.jog v l) = SetUp.jog v (star l) :=
  funext fun w => ((s.center h w).difZ_linear starLane v).symm

def Answer (p : SetUp) (l k : p.S.Clause → Stereo) :=
  ∀ c, star (l c) = k (p.S.flip c)

namespace OK
variable (h : p.OK)
include h

theorem flip_old (c) : p.role (p.S.flip c) = .old ↔ p.role c = .old := by
  rw [h.role_flip]
  cases p.role c <;> simp [VoiceAct.flip]

theorem aperture_flip (c) : p.aperture (p.S.flip c) = p.aperture c := by
  unfold aperture apertureP pane
  rw [h.book.roster.flip_ray]

theorem star_taper (c l) : star (p.taper c l) = p.taper (p.S.flip c) (star l) := by
  funext w
  rw [Pi.star_apply, SetUp.taper, SetUp.taper, star_smul, star_trivial, h.aperture_flip]
  rfl

theorem star_fillOld (c l) : star (p.fillOld c l) = p.fillOld (p.S.flip c) (star l) := by
  funext w
  unfold fillOld hingeOld pivot oldVel
  rw [h.book.roster.flip_ray, ← star_replay, ← star_deltaTape]
  simp

theorem star_fillLeg (c v l) :
    star (p.fillLeg c v l) = p.fillLeg (p.S.flip c) v (star l) := by
  rw [fillLeg, fillLeg, h.star_taper, star_replay]

theorem star_memo (c l z) :
    star (p.memoOld c l z) = p.memoOld (p.S.flip c) (star l) z := by
  unfold memoOld oldVel redeem
  rw [h.book.roster.flip_ray, ← star_deltaTape]
  rfl

theorem star_rewind (c l) :
    star (p.rewind c l) = p.rewind (p.S.flip c) (star l) := by
  unfold rewind
  rewrite [h.role_flip, h.slideVel_flip, h.motor_flip]
  have i : star ((p.motor c)⁻¹ • l) = (conj (p.motor c))⁻¹ • star l := by
    rw [star_smul, star_inv₀]
    rfl
  cases p.role c <;> dsimp only [VoiceAct.flip]
  · exact h.star_fillOld c l
  · exact h.star_fillLeg c _ l
  · exact i
  · exact i

theorem star_recoil (c l) :
    star (p.recoil c l) = p.recoil (p.S.flip c) (star l) := by
  by_cases e : p.role c = .old
  · rw [recoil_old e, recoil_old ((h.flip_old _).mpr e), h.tickSlip_flip,
      star_smul, star_whirl, star_inv₀, show star (↑(p.tickSlip c) : KC) = _ from KC.conj_ofK _]
  · rw [recoil_new e, recoil_new (mt (h.flip_old _).mp e), star_zero]

omit h in
theorem star_attack (a : p.Launch) (t i n) :
    star (p.attackLeg a t i n) = p.attackLeg a t i (-n) :=
  funext fun _ => star_leg ..

theorem answer_kindle (a) :
    p.Answer (fun c => p.kindle c a) (fun c => p.kindle c a) := by
  intro c
  dsimp only
  unfold kindle
  rewrite [h.role_flip]
  cases p.role c <;> dsimp only [VoiceAct.flip]
  · exact star_zero _
  · rw [h.star_taper, star_attack]
  · exact star_zero _
  · exact star_zero _

end OK

abbrev twoSides {A : Type} (x y : A) : Bool → A := fun b => if b then y else x

namespace OK
variable (h : p.OK)
include h

theorem facing_flip (c w) :
    Flag.Tint (Ink.conjugate false true) 0 0
      (twoSides (p.needle c w) (p.needle (p.S.flip c) w)) :=
  h.spindle_flip c (stub w)

variable [ArcTheory] [ElemTheory]

theorem star_motion {c l} (s : p.Wax c l) :
    star (p.motion c l) = p.motion (p.S.flip c) (star l) := by
  unfold motion
  rewrite [h.role_flip, h.slideVel_flip, h.motor_flip]
  cases p.role c <;> dsimp only [VoiceAct.flip]
  · exact s.star_jog h _
  · exact s.star_jog h _
  · exact star_smul _ _
  · exact star_smul _ _

theorem star_flutter {c l} (s : p.Wax c l) :
    star (p.flutter c l) = p.flutter (p.S.flip c) (star l) := by
  rw [flutter, flutter, star_smul, s.star_jog h, h.tickSlip_flip,
    show star (↑(p.tickSlip c) : KC) = _ from KC.conj_ofK _]

end OK

variable {A A' : p.Amp} {l l' : p.S.Clause → Stereo}

namespace Pair

variable (v : p.Pair A A')
include v

theorem plus_table {B B'} (s : p.Pair B B') : p.Pair (A+B) (A'+B') := by
  intro c w i j
  simp [v c w i j, s c w i j]

theorem minus_table {B B'} (s : p.Pair B B') : p.Pair (A-B) (A'-B') := by
  intro c w i j
  simp [v c w i j, s c w i j]

theorem ink_mat (c w) : (Ink.conjugate false true).M 0
    (twoSides (A c w) (A' (p.S.flip c) w)) := fun i j => (v c w i j).symm

variable (h : p.OK)
include h

theorem matte : p.Pair (fun c => p.matte c (A c)) (fun c => p.matte c (A' c)) := by
  intro c w i j
  dsimp only
  by_cases e : p.role c = .old
  · rw [matte_old e, matte_old ((h.flip_old _).mpr e), dust, dust,
      integral_entries, integral_entries, conj_scalar_int]
    exact integralZ_congr fun _ _ => v ..
  · rw [matte_id e, matte_id (mt (h.flip_old _).mp e)]
    exact v ..

theorem tt : p.Answer (fun c => p.tt c (A c)) (fun c => p.tt c (A' c)) := by
  intro c
  funext w j
  exact Eq.symm ((h.facing_flip c w).label (v.ink_mat c w) j)

theorem make : p.Answer (fun c => p.make c (A c)) (fun c => p.make c (A' c)) := by
  intro c
  funext w j
  exact Eq.symm ((h.facing_flip c w).make (v.ink_mat c w) j)

theorem lead : p.Pair (fun c => p.lead c (A c)) (fun c => p.lead c (A' c)) :=
  fun c w i j => Eq.symm ((h.facing_flip c w).lead (v.ink_mat c w) i j)

theorem rest : p.Pair (fun c => p.rest c (A c)) (fun c => p.rest c (A' c)) :=
  fun c w i j => Eq.symm ((h.facing_flip c w).rest (v.ink_mat c w) i j)

end Pair

namespace Answer
variable (v : p.Answer l l')
include v

theorem add {k k'} (s : p.Answer k k') : p.Answer (l+k) (l'+k') := by
  intro c
  rw [Pi.add_apply, Pi.add_apply, star_add, v c, s c]

theorem sub {k k'} (s : p.Answer k k') : p.Answer (l-k) (l'-k') := by
  intro c
  rw [Pi.sub_apply, Pi.sub_apply, star_sub, v c, s c]

theorem ink_lane (c w) : (Ink.conjugate false true).L 0
    (twoSides (l c w) (l' (p.S.flip c) w)) :=
  fun i => congrFun (congrFun (v c).symm w) i

variable (h : p.OK)
include h

theorem render : p.Pair (fun c => p.render c (l c)) (fun c => p.render c (l' c)) :=
  fun c w i j => Eq.symm ((h.facing_flip c w).render (v.ink_lane c w) i j)

theorem rewind : p.Answer (fun c => p.rewind c (l c)) (fun c => p.rewind c (l' c)) :=
  fun c => (h.star_rewind c _).trans (congrArg _ (v c))

theorem recoil : p.Answer (fun c => p.recoil c (l c)) (fun c => p.recoil c (l' c)) :=
  fun c => (h.star_recoil c _).trans (congrArg _ (v c))

variable [ArcTheory] [ElemTheory]

theorem motion (s : p.DiscWax l) :
    p.Answer (fun c => p.motion c (l c)) (fun c => p.motion c (l' c)) :=
  fun c => (h.star_motion (s.wax c)).trans (congrArg _ (v c))

theorem flutter (s : p.DiscWax l) :
    p.Answer (fun c => p.flutter c (l c)) (fun c => p.flutter c (l' c)) :=
  fun c => (h.star_flutter (s.wax c)).trans (congrArg _ (v c))

end Answer

namespace Trolley

structure Matched (b b' : p.Trolley) : Prop extends b.Well where
  met : p.Pair b.Y b'.Y
  src : p.Pair b.S b'.S
  ans : p.Answer b.k b'.k

namespace Matched
variable {b b' : p.Trolley} (g : b.Matched b')
include g

theorem other : p.Pair b.other b'.other :=
  (g.met.rest g.toOK).minus_table (g.src.lead g.toOK)

open Pane
variable [Factory] [ElemTheory] [ArcTheory]

theorem wobble : p.Answer b.wobble b'.wobble :=
  ((g.met.tt g.toOK).flutter g.toOK (g.y.tt g.toDressed)).sub (g.src.make g.toOK)

variable [IntegrationTheory] [GenericTheory]

theorem fault : p.Answer b.fault b'.fault :=
  (((g.met.matte g.toOK).tt g.toOK).motion g.toOK
    ((g.y.matte g.toOK).tt g.toDressed)).sub ((g.src.matte g.toOK).make g.toOK)

theorem whole : p.Answer b.whole b'.whole :=
  (g.ans.add (g.fault.rewind g.toOK)).add (g.wobble.recoil g.toOK)

theorem out : p.Pair b.out b'.out :=
  g.other.plus_table (g.whole.render g.toOK)

theorem imprint : p.SealPair b.imprint b'.imprint := by
  intro c z j
  by_cases e : p.role c = .old
  · have k := g.star_memo c (b.fault c) z
    rw [g.fault c] at k
    rw [b.imprint_old e, b'.imprint_old ((g.flip_old _).mpr e),
      map_mul, KC.conj_ofK, g.stamp_flip, ← k]
    rfl
  · rw [b.imprint_new e, b'.imprint_new (mt (g.flip_old _).mp e)]
    exact map_zero _

end Matched
end Trolley
end

section
open Pane Pin
variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Sector lemmas we use to link the solve back to the physical operator. -/
structure RunDesk : Prop extends p.Library, p.Dressed where
  Lsub {y z} : p.AxHard y → p.AxHard z → p.L (y-z) = p.L y - p.L z
  Lpair {y z} : p.AxHard y → p.AxHard z → Pict.Pair y z → Pict.Pair (p.L y) (p.L z)
  joint {f} : p.AxHard f → ∀ v j, UniformZ p.t.F75
    (fun y : KV 2 × K4 => orbit f 0 v y.1 j y.2)
  fixedReg {f} : p.AxHard f → ∀ {c} (m : p.Mic c), UniformZ p.t.F75 (m.voice f)
  neat {f} : p.AxHard f → ∀ {c} (m : p.Mic c) x, (m.voice f x).IsSymm
  limited {f} : p.AxHard f → ∀ {c} (m : p.Mic c), ∃ q, Price q (m.voice f)
  voiceL {f} : p.AxHard f → ∀ {c} (m : p.Mic c),
    m.voice (p.L f) = Raw.L p.s.Λ p.house (m.voice f)
  divPrice {q f} : p.AxHard f → p.Div q f → ∀ {c} (m : p.Mic c),
    Raw.PriceOn p.b.roi q (Raw.div p.house (m.voice f))

/-- Balance sheet. -/
structure Accounted (r : p.Amp) (s : p.Seal) : Prop where
  lead (c) : p.lead c (r c) = 0
  new {c w} : p.role c ≠ .old → p.sec c = true → p.OnAir c w → p.Bright c w →
    p.make c (r c) w = 0
  old {c} : p.role c = .old → ∀ w j,
    (p.stamp c j : KC) * p.make c (r c) w j =
      -(p.clickOld c (w 5) : KC) * s c (p.punchAt c w) j

def Booked (f : Braid) (s : p.Seal) : Prop :=
  p.AxHard f ∧ p.Accounted (p.codeF f) s

variable {p} {r : p.Amp} {s : p.Seal} {f : Braid} {c : p.S.Clause} {q : ℝ}

theorem Accounted.zero : p.Accounted 0 0 where
  lead _ := p.lead_zero _
  new _ _ _ _ := by simp [make_zero]
  old _ _ _ := by simp [make_zero]

theorem Accounted.add (u : p.Accounted r s) {r' s'} (v : p.Accounted r' s') :
    p.Accounted (r+r') (s+s') where
  lead c := by rw [Pi.add_apply, lead_add, u.lead, v.lead, add_zero]
  new e k o b := by
    rw [Pi.add_apply, make_add, Pi.add_apply, u.new e k o b, v.new e k o b, add_zero]
  old e w j := by simp only [Pi.add_apply, make_add, mul_add, u.old e, v.old e]

namespace RunDesk

variable (h : p.RunDesk)
include h

theorem booked_zero : p.Booked 0 0 := by
  refine ⟨h.ax.zero, ?_⟩
  rw [codeF, (h.law .source).zero]; exact .zero

theorem booked_add (u : p.Booked f s) {f' s'} (v : p.Booked f' s') :
    p.Booked (f+f') (s+s') := by
  refine ⟨h.ax.add u.1 v.1, ?_⟩
  rw [codeF, (h.law .source).add]; exact u.2.add v.2

end RunDesk

variable [ArcTheory] [ElemTheory]

theorem Accounted.price_old (u : p.Accounted r s) (h : p.OK) (e : p.role c = .old)
    (v : Price (q+10*p.t.f) s) (w) :
    Price (p.speedLog c+q) (p.make c (r c) w) := by
  intro j
  have g := (h.price_clickOld c (w 5)).ofK.neg.mul (v c (p.punchAt c w) j)
  rw [← u.old e] at g
  have k := (h.exact_stamp c j).ofK
  have m := k.inv.price.mul g
  rw [inv_mul_cancel_left₀ k.ne_zero] at m
  have le : 4 * fast p.t.y + 1.01*fast p.t.y ≤ 10*p.t.f := by xpay p.t.y.pos []
  exact m.mono (by linarith only [le, h.speed_range c, h.stamp_range c j])

variable [Factory] [SW.Theory]

theorem Accounted.check (u : p.Accounted r s) (h : p.Dressed) (v : Price (q+10*p.t.f) s)
    {w} (o : p.OnAir c w) (b : p.Bright c w) : Price q (p.checkAir c (r c) w) := by
  apply (h.needle_clear o).tested (congrFun (u.lead c) w)
  intro k
  change Price _ (p.make c (r c) w)
  by_cases e : p.role c = .old
  · exact u.price_old h.toOK e v w
  · rw [u.new e k o b]; exact .zero

theorem Trolley.Well.accounted [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]
    {b : p.Trolley} (g : b.Well) (k : b.Steady) : p.Accounted b.S b.imprint where
  lead := g.lead_zero_at k
  new e s := g.make_new k e s
  old e w j := by
    rw [b.imprint_old e, g.make_old k e, Pi.neg_apply, Pi.smul_apply, KC.smul_def]
    ring

namespace RunDesk
variable (h : p.RunDesk)
include h

theorem priced_tests (u : p.Booked f s) (v : Price (q+10*p.t.f) s)
    (m : p.Mic c) (x) (hx : x ∈ m.dom) (roi : m.win.chart x ∈ p.b.roi) :
    Price q (m.win.tested (m.voice f) x) := by
  have l := h.live m
  rw [l.tested (l.density (h.law .source) u.1) hx]
  exact m.priced.mpr (u.2.check h.toDressed v (l.loc hx) (l.bright hx roi))

variable [Axis.Booster]

theorem mic_recovery (u : p.Booked f s) (v : Price (q+10*p.t.f) s) (d : p.Div q f) (m : p.Mic c)
    (roi : m.win.chart m.z ∈ p.b.roi) :
    Price (q-200*p.t.f) (p.codeF f c m.seat) := by
  have l := h.live m
  have eq := l.density (h.law .source) u.1
  apply m.priced.mp
  rw [← eq m.center]
  refine l.recover_F roi (h.fixedReg u.1 m) (h.neat u.1 m) (h.limited u.1 m)
    (h.priced_tests u v m) (h.divPrice u.1 d m) ?_
  exact (l.strike_reg (l.airy_hol ((h.law .source).packed u.1) c _)).congr (Set.EqOn.symm eq)

theorem recovery (u : p.Booked f s) (v : Price (q+10*p.t.f) s) (d : p.Div q f) :
    p.ROI (q-200*p.t.f-p.freight) f := by
  apply (h.law .source).cost_roi u.1
  intro c w roi
  by_cases o : p.OnAir c w
  · obtain ⟨m, rfl⟩ := h.mic o
    exact h.mic_recovery u v d m (((h.live m).at_roi m.center).mp roi)
  · rw [(((h.law .source).packed u.1).wax c).dark o]
    exact .zero

theorem cover (u : p.Booked f s) (d : p.Div (q+100*p.b.tax) f) (v : Price (q+100*p.b.tax) s) :
    p.ROI (q+p.b.tax) f := by
  have k : 211*p.t.f + p.freight ≤ p.b.tax := by xpay p.t.y.pos []
  have t : 0 ≤ p.freight ∧ 0 ≤ p.t.f := by xpay p.t.y.pos []
  have r : p.Div (q+2*p.b.tax) f := fun _ _ x => (d _ _ x).mono (by linarith only [k, t])
  exact fun _ _ x => (h.recovery u (v.mono (by linarith only [k, t])) r _ _ x).mono
    (by linarith only [k, t])

end RunDesk
end

/-! ## Link back including the old η mean -/

open Primer Pane

variable [Request] [Design] [Forecast] [Zoom] {p : SetUp} {c : p.S.Clause}

theorem Wax.cued_mean [IntegrationTheory] {y : Surface} (s : p.Wax c y) (lf : Lifts y)
    (e : p.role c = .old) (w η) :
    p.matte c y w = ∫ᶻ t, y (cue w (t+η)) ∂unitZ := by
  rw [matte_old e]
  exact (unitZ_translate η (s.per_cue e w) (lift_cued lf w)).symm

namespace Mic
variable (m : p.Mic c)

def swapR (t : K) : KV 2 := ![m.r 0, t]

theorem swap_loc (t z) :
    p.listenAt c (m.swapR t) m.v z = cue (m.loc z) (t + p.clock ((p.pane c).port z) 1) := by
  funext i
  fin_cases i <;> simp [cue, loc, listenAt, air, ells, swapR]

def band (f : Braid) (t : K) := orbit f 0 m.v (m.swapR t) (p.S.ax c)

def toneMean (f : Braid) : MF := fun x => ∫ᶻ t, m.band f t x ∂unitZ

theorem lift_swap : Lifts m.swapR := by
  refine .pi fun i => ?_
  fin_cases i
  · exact .const _
  · exact .id

theorem arc_swap {t : K → K} (a : Arc t) : Arc (m.swapR ∘ t) := by
  intro i
  fin_cases i
  · exact .const _
  · exact a

theorem high_swap {r : ℝ} {t s} (a : High r (t-s)) :
    High r (m.swapR t - m.swapR s) := by
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · simp [swapR]
  · exact a

def swap (h : p.OK) (e : p.role c = .old) (t : K) : p.Mic c where
  r := m.swapR t
  z := m.z
  v := m.v
  here := by rw [← h.listen_on m.v, m.swap_loc, on_cue e]; exact (h.listen_on m.v).mpr m.here

theorem wide_swap {q} {g : KV 2 × K4 → KM} (w : UniformZ q g) :
    UniformZ q (fun x : K × K4 => g (m.swapR x.1, x.2)) where
  lifts := ((LiftsOn.id.fst.post m.lift_swap).pair (.snd .id)).post w.lifts
  hol x _ a d :=
    w.hol (m.swapR x.1, x.2) ((m.arc_swap a.fst).pair a.snd) fun _ t =>
      let k := mem_disc.mp (d t)
      (m.high_swap k.fst).pair k.snd

end Mic

namespace RunDesk
variable (h : p.RunDesk) (m : p.Mic c) {f : Braid} (hf : p.AxHard f)
include h hf

theorem wide_band : UniformZ p.t.F75 (Function.uncurry (m.band f)) := by
  have w := m.wide_swap (h.joint hf m.v (p.S.ax c))
  exact w

theorem band_symm (e : p.role c = .old) (x) : (m.toneMean f x).IsSymm := by
  ext i j : 1
  rw [Matrix.transpose_apply, Mic.toneMean, integral_entries, integral_entries]
  exact integralZ_congr fun t _ => h.neat hf (m.swap h.toOK e t) x |>.apply i j

theorem bandL (e : p.role c = .old) (t) :
    m.band (p.L f) t = Raw.L p.s.Λ p.house (m.band f t) :=
  h.voiceL hf (m.swap h.toOK e t)

variable [IntegrationTheory] [ClockTheory]

theorem wide_tone : UniformZ p.t.F75 (m.toneMean f) := by
  have k := uniformModeK (h.wide_band m hf) 0
  simp only [fourierCoeffZ_zero_index] at k
  exact k

theorem toneL (e : p.role c = .old) :
    m.toneMean (p.L f) = Raw.L p.s.Λ p.house (m.toneMean f) := by
  let F := Function.uncurry (m.band f)
  have step t : Raw.L p.s.Λ p.house (freeze F t) = m.band (p.L f) t :=
    (h.bandL m hf e t).symm
  have lift x : Lifts (fun t => Raw.L p.s.Λ p.house (freeze F t) x) := by
    simp only [step]
    exact (LiftsOn.id.pair (.const x)).post (h.wide_band m (h.ax.lin hf)).lifts
  have k := linModeK (F := F) (h.wide_band m hf) lift 0
  simp only [step, fourierCoeffZ_zero_index] at k
  exact k

end RunDesk

section
omit [Request] [Design] [Forecast]

theorem sandwich_int (A B : KM) (f : K → KM) :
    A * integralZ unitZ f * B = ∫ᶻ t, A * f t * B ∂unitZ :=
  integral_mapC unitZ f (op := fun x => A * x * B)
    ⟨fun _ _ => by rw [mul_add, add_mul],
     fun _ _ => by rw [mul_smul_comm, smul_mul_assoc]⟩

theorem scale_int (a : KC) (f : K → KM) :
    a • integralZ unitZ f = ∫ᶻ t, a • f t ∂unitZ :=
  integral_mapC unitZ f (op := fun x => a • x) ⟨smul_add _, smul_comm _⟩

end

namespace Mic
variable (m : p.Mic c)

theorem Ymean (f z) : m.win.Y (m.toneMean f) z =
    ∫ᶻ t, m.win.Y (m.band f t) z ∂unitZ := by
  rw [Axis.Window.Y, Axis.Window.metric, toneMean, sandwich_int, scale_int, scale_int]
  rfl

theorem Fmean (f z) : m.win.F (m.toneMean f) z =
    ∫ᶻ t, m.win.F (m.band f t) z ∂unitZ := by
  rw [Axis.Window.F, toneMean, sandwich_int, scale_int]
  rfl

theorem strike_mean [IntegrationTheory] (h : p.OK) (e : p.role c = .old) {y : Surface}
    (s : p.Wax c y) (lf : Lifts y) (z) :
    m.strike (p.matte c y) z = ∫ᶻ t, (m.swap h e t).strike y z ∂unitZ := by
  rw [strike, s.cued_mean lf e _ (p.clock ((p.pane c).port z) 1), scale_int]
  refine integralZ_congr fun _ _ => ?_
  rw [← m.swap_loc]
  rfl

end Mic

namespace RunDesk
variable (h : p.RunDesk) {f : Braid} (g : p.AxHard f)
include h g

theorem yPacked : p.Packed (p.codeY f) := (h.law .metric).packed g

theorem fPacked : p.Packed (p.codeF f) := (h.law .source).packed g

variable [Factory] [ArcTheory]

theorem wired (y : p.trimmed c (p.codeY f c)) :
    p.Wired c (p.codeY f c) (p.codeF (p.L f) c) where
  wax := (h.yPacked g).wax c
  trim := y
  feed := (h.fPacked (h.ax.lin g)).wax c
  link m := by
    have l := h.live m
    refine ⟨_, ⟨_, h.fixedReg g m⟩, h.neat g m, l.bead (h.law _) g, ?_⟩
    rw [← h.voiceL g m]
    exact l.density (h.law _) (h.ax.lin g)

variable [IntegrationTheory]

theorem metric_mean (e : p.role c = .old) (m : p.Mic c) :
    m.Metric (m.toneMean f) (p.matte c (p.codeY f c)) := by
  intro z hz
  have s := (h.yPacked g).discWax
  rw [m.Ymean, m.strike_mean h.toOK e (s.wax c) (s.lift c)]
  exact integralZ_congr fun t _ =>
    (h.live (m.swap h.toOK e t)).bead (h.law _) g hz

theorem source_mean (e : p.role c = .old) (m : p.Mic c) :
    m.Source (m.toneMean f) (p.matte c (p.codeF f c)) := by
  intro z hz
  have s := (h.fPacked g).discWax
  rw [m.Fmean, m.strike_mean h.toOK e (s.wax c) (s.lift c)]
  exact integralZ_congr fun t _ =>
    (h.live (m.swap h.toOK e t)).density (h.law _) g hz

theorem wired_matte [GenericTheory] [ClockTheory] (y : p.trimmed c (p.codeY f c)) :
    p.Wired c (p.matte c (p.codeY f c)) (p.matte c (p.codeF (p.L f) c)) := by
  by_cases e : p.role c = .old
  · have r := h.ax.lin g
    refine ⟨((h.yPacked g).discWax.matte h.toOK).wax c,
      by rw [matte_old e]; exact trim_dust y,
      ((h.fPacked r).discWax.matte h.toOK).wax c,
      fun m => ⟨_, ⟨_, h.wide_tone m g⟩, h.band_symm m g e, h.metric_mean g e m, ?_⟩⟩
    rw [← h.toneL m g e]
    exact h.source_mean r e m
  · rw [matte_id e, matte_id e]
    exact h.wired g y

end RunDesk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
