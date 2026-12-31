module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Recipe
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Stability of the activation recipes

A stability calculus used here and in `Deploy`. Verification of the
two `StabilityOfActivationRecipes` claims.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Short plays

Aperture-safe stability bookkeeping for short simulations, to prove
that actual-input recipes qualify. Instead of many successive radii,
all defects are controlled by powers of a single cost. This can matter
for code: we don't need a numerical price check for each call.

`Warmth`, `Near`:
* `size`: incoming defect
* `factor`: amplification allowed for any primitive
* budget depth 12 (and one extra step for amplification at that depth)

A replay rung `Near ... n` bounds defects at depth `n`.
Also first-order `Shadow`: propagation of tangents along a play.
-/

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages

structure Warmth where
  size : ℝ
  factor : ℝ
  nonneg : 0 ≤ size
  one : 1 ≤ factor
  safe : size * factor ^ 13 ≤ 1

namespace Warmth
variable (t : Warmth)

abbrev width (n : ℕ) := t.size * t.factor ^ n

lemma width_zero : t.width 0 = t.size := by rw [width, pow_zero, mul_one]

lemma width_step (n) : t.width (n + 1) = t.factor * t.width n := by
  rw [width, pow_succ, ← mul_assoc, ← width, mul_comm]

lemma width_mono : Monotone t.width :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one h) t.nonneg

lemma width_nonneg (n) : 0 ≤ t.width n :=
  mul_nonneg t.nonneg (pow_nonneg (zero_le_one.trans t.one) _)

end Warmth

open scoped FastCol

variable [Scale]

def Near (t : Warmth) (A : VS) (n : ℕ) (x x' : A.X) : Prop :=
  ‖x' - x‖ ≤ t.width n

namespace Near
variable {t : Warmth} {A B : VS}
  {n m : ℕ} {x x' : A.X}

lemma mono (h : Near t A n x x') (hn : n ≤ m) : Near t A m x x' :=
  h.trans (t.width_mono hn)

lemma pair (h : Near t A n x x') {y y' : B.X} (k : Near t B m y y') :
    Near t (A ×ₚ B) (max n m) (x, y) (x', y') :=
  max_le (h.mono (le_max_left ..)) (k.mono (le_max_right ..))

lemma fst {x x'} (h : Near t (A ×ₚ B) n x x') : Near t A n x.1 x'.1 :=
  (max_le_iff.mp h).1
lemma snd {x x'} (h : Near t (A ×ₚ B) n x x') : Near t B n x.2 x'.2 :=
  (max_le_iff.mp h).2

lemma same (t : Warmth) (A : VS) (x : A.X) : Near t A 0 x x := by
  unfold Near; rw [sub_self, norm_zero]; exact t.width_nonneg _

lemma add (h : Near t A n x x') {y y'} (k : Near t A m y y') :
    Near t A (max n m) (x + y) (x' + y') := by
  unfold Near
  rw [add_sub_add_comm]
  exact um_add (h.mono (le_max_left ..)) (k.mono (le_max_right ..))

lemma small (h : Near t A n x x') (hn : n ≤ 12) :
    ‖x' - x‖ ≤ t.factor⁻¹ := by
  refine le_trans (h.mono hn) ?_
  rw [← one_div, le_div_iff₀ (zero_lt_one.trans_le t.one), mul_comm, ← t.width_step]
  exact t.safe

lemma stay_one (h : Near t A n x x') (hx : ‖x‖ ≤ 1) (hn : n ≤ 12 := by decide) :
    ‖x'‖ ≤ 1 := um_transfer hx (h.small hn) (inv_le_one_of_one_le₀ t.one)

lemma call (h : Near t A n x x')
    {a : A ⇝ B} {y : B.X}
    (k : Call a x y)
    (r : a.Reg t.factor) (hn : n ≤ 12 := by decide) :
    ∃ y', Call a x' y' ∧ Near t B (n + 1) y y' := by
  have d := h.small hn
  obtain ⟨ok, rfl⟩ := k
  refine ⟨_, ⟨r.safe ok d, rfl⟩, (r.lip ok d).trans ?_⟩
  rw [Warmth.width_step]
  exact mul_le_mul_of_nonneg_left h (zero_le_one.trans t.one)

end Near

variable {t : Warmth} {A B : VS} {n m : ℕ}

lemma Near.eq_of_zero {x x'} (h : Near t A n x x') (z : t.size = 0) : x' = x := by
  simpa only [Near, Warmth.width, z, zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- The tangent predicts with quadratic error. -/
structure Shadow (t : Warmth) (A : VS) (n : ℕ) (x : Dot A.X) (x' : A.X) : Prop where
  near : Near t A n x.val x'
  error : ‖x' - x.val - x.vel‖ ≤ t.width n ^ 2

lemma Near.shadow {x x'} (h : Near t A n x x') :
    Shadow t A n (x, x' - x) x' :=
  ⟨h, by change ‖x' - x - (x' - x)‖ ≤ _; rw [sub_self]; exact norm_zero.trans_le (sq_nonneg _)⟩

lemma Shadow.correct {x dx x' : A.X}
    (e : x' - x = dx) (h : ‖dx‖ ≤ t.width n) : Shadow t A n (x, dx) x' := by
  subst dx
  exact Near.shadow h

lemma Shadow.same (t : Warmth) (A : VS) (n : ℕ) (x : A.X) :
    Shadow t A n (x, 0) x :=
  correct (sub_self _) (norm_zero.trans_le (t.width_nonneg _))

namespace Shadow
variable {x : Dot A.X} {x' : A.X}

lemma mono (h : Shadow t A n x x') (p : n ≤ m) : Shadow t A m x x' :=
  ⟨h.near.mono p, h.error.trans (pow_le_pow_left₀ (t.width_nonneg _) (t.width_mono p) _)⟩

lemma pair (h : Shadow t A n x x') {y y'} (k : Shadow t B m y y') :
    Shadow t (A ×ₚ B) (max n m) ⦗x, y⦘ (x', y') :=
  ⟨h.near.pair k.near,
   max_le (h.mono (le_max_left ..)).error (k.mono (le_max_right ..)).error⟩

lemma call (h : Shadow t A n x x') {a : A ⇝ B} {y}
    (k : a.At x y) (r : a.Reg t.factor) (hn : n ≤ 12 := by decide) :
    Shadow t B (n + 1) y (a.out x') := by
  obtain ⟨-, ⟨-, rfl⟩, ne⟩ := h.near.call ⟨k.ok, k.val⟩ r hn
  refine ⟨ne, ?_⟩
  rw [← k.val, ← k.vel]
  rw [Warmth.width_step, mul_pow]
  refine um_via (a.push x.val (x' - x.val)) ?_ ?_
  · exact (r.taylor k.ok (h.near.small hn)).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.near 2) (sq_nonneg _)
  · obtain ⟨L, e, d⟩ := r.slope k.ok
    rw [e, ← map_sub]
    have d' : ‖L‖ ≤ t.factor ^ 2 := d.trans (le_self_pow₀ t.one (by decide))
    exact (L.le_of_opNorm_le d' _).trans (mul_le_mul_of_nonneg_left h.error (sq_nonneg _))

end Shadow

/-! Our two additional operations: post a queue update, and scale a pilot packet by
the quantity being sent. Both operations have cheap calls (at bounded inputs for scaling). -/

open Width CapsuleExposure CascadeTransport

variable [Params] [Width]

abbrev publish : Y panel ×ₚ U panel ×ₚ Tape panel ⇝ Tape panel :=
  Arrow.clm (shift panel)

omit [Params] in
lemma publish_reg (t : Warmth) : publish.Reg t.factor :=
  Arrow.reg_clm _ t.one (shift_desc _).ni ((shift_desc _).norm.trans t.one)

variable {d : Dock} {k : Crew}

def imprint (t : Warmth) (d : Dock) (k : Crew) : Qty k ×ₚ Batch d k ⇝ Batch d k :=
  Arrow.bi t.factor (fun x y => send k x y)

lemma imprint_reg (t : Warmth) (d k) : (imprint t d k).Reg t.factor := by
  have b := Arrow.bi_clm (A := Qty k) (B := Batch d k) (C := Batch d k)
    (send k) le_rfl ni_chad norm_chad
  exact (b.reg t.one).mono (one_mul _).le

lemma Near.scale {x x' y y'} (a : Near t (Qty k) n x x') (b : Near t (Batch d k) m y y')
    (hx : ‖x‖ ≤ t.factor) (hy : ‖y‖ ≤ t.factor)
    (hn : max n m ≤ 12 := by decide) :
    Near t (Batch d k) (max n m + 1) (send k x y) (send k x' y') := by
  obtain ⟨-, ⟨-, rfl⟩, ne⟩ := (a.pair b).call ⟨max_le hx hy, rfl⟩ (imprint_reg ..) hn
  exact ne

end StableCascade.ControllerOperation

/-!
## Reheating recipes

Re-bake on slightly perturbed inputs. Uses `Warmth`.
-/

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages
open scoped FastCol

variable [Scale]

open CapsuleExposure Budget

/-- Package norm estimates without opening the VS. -/
def Tab (A : VS) (M : ℝ) (x : A.X) : Prop := ‖x‖ ≤ M

variable {A B : VS}
namespace Tab

variable {M M' : ℝ} {x : A.X} {z : (A ×ₚ B).X}

lemma pair (h : Tab A M x) {y} (k : Tab B M y) : Tab (A ×ₚ B) M (x, y) :=
  max_le h k
lemma fst (h : Tab (A ×ₚ B) M z) : Tab A M z.1 := (max_le_iff.mp h).1
lemma snd (h : Tab (A ×ₚ B) M z) : Tab B M z.2 := (max_le_iff.mp h).2
lemma mono (h : Tab A M x) (le : M ≤ M') : Tab A M' x :=
  le_trans h le

end Tab

variable [p : Params]

lemma Call.tab {a : A ⇝ B} {x y} (h : Call a x y) (p : Allowance a) :
    Tab B (fee 929.34) y := by
  obtain ⟨ok, rfl⟩ := h
  exact p.bound ok

lemma Near.gate {t : Warmth} {n x x'}
    (h : Near t A n x x') {a : A ⇝ B} {y : B.X}
    (k : Call a x y) (p : Allowance a) (p₀ : fee 929.34 ≤ t.factor) (hn : n ≤ 12 := by decide) :
    ∃ y', Call a x' y' ∧ Near t B (n + 1) y y' :=
  h.call k (p.reg.mono p₀) hn

/-- Depth 12 suffices in both chambers; `a` pays for an op and `b` a play. -/
private lemma simmer [Separated p] (A B : VS) (cook : A.X → B.X → Prop) (a b : ℚ)
    {i i' o η} (h : cook i o) (hη : η ≤ (fee 950)⁻¹) (hi : ‖i' - i‖ ≤ η)
    (h₁ : fee 929.39 ≤ fee a) (price : fee a ^ 13 ≤ fee b) (h₃ : fee b ≤ fee 950)
    (warm : ∀ {t : Warmth}, fee 929.34 ≤ t.factor → fee 929.39 ≤ t.factor →
      fee a ≤ t.factor → cook i o → Near t A 0 i i' →
      ∃ o', cook i' o' ∧ Near t B 12 o o') :
    ∃ o', cook i' o' ∧ ‖o' - o‖ ≤ η * fee b := by
  have nn := (norm_nonneg _).trans hi
  let t : Warmth := ⟨η, fee a, nn, one_le_fee _, by trop [nn, hη, price, h₃]⟩
  have p₀ : fee 929.34 ≤ fee a := by trop [h₁]
  have d : Near t A 0 i i' := by unfold Near; rw [t.width_zero]; exact hi
  obtain ⟨o', w, s⟩ := warm (t := t) p₀ h₁ le_rfl h d
  exact ⟨_, w, le_trans (s.mono (by decide : 12 ≤ 13)) (mul_le_mul_of_nonneg_left price nn)⟩

namespace Minus
open Width

variable [Width] [Gates] [Regular]

/-- The signal equations qualify as cheap calls; discipline for sizes comes from
regular hall gates, and smallness of the emitted signals comes from `Fired`. -/
private lemma signals [HookRating] [Separated p] {s i w}
    (h : Fired s i w) :
    Call (emit panel) w.dial.1 w.e ∧
    Call (sense panel) (w.dial.1, w.tray.2.1, w.r) w.y ∧
    Call (control panel) (w.dial.1, w.y, w.q) w.u ∧
    Call (drive panel) (w.dial.1, w.tray.2.2, fullStatic, w.u) w.v ∧
    Call publish (w.y, w.u, w.q) w.x := by
  have a := (h.knob.tab (Regular.dial ..)).fst
  have b := (h.gain.tab (Regular.tray ..)).snd
  have c := h.backlog.tab (Regular.read ..)
  have d := a.pair (b.fst.pair (h.reading.tab (Regular.read ..)))
  refine ⟨⟨trivial, h.e⟩, ⟨d, h.y⟩, ⟨?_, h.u⟩, ⟨?_, h.v⟩, ⟨trivial, h.x⟩⟩
  · have y : Tab (Y panel) (fee 929.35) w.y := by
      rw [← h.y]
      exact (HookRating.bill.sound d :)
    have p₀ : fee 929.34 ≤ fee 929.9 := by trop []
    exact (a.mono p₀).pair ((y.mono (by trop [])).pair (c.mono p₀))
  · have stat : Tab VS.r (fee 929.34) fullStatic :=
      le_trans (norm_cpowN _).le (by trop [])
    exact a.pair (b.snd.pair (stat.pair
      (h.actuator.trans (one_le_fee _))))

private lemma bake [HookRating] [Separated p]
    {s i i' o}
    {t : Warmth} (p₀ : fee 929.34 ≤ t.factor)
    (p₁ : fee 929.39 ≤ t.factor) (p₂ : fee 939.1 ≤ t.factor)
    (h : Bake s i o) (d : Near t Inp 0 i i') :
    ∃ o', Bake s i' o' ∧ Near t Out 12 o o' := by
  obtain ⟨w, w₀, rfl⟩ := h
  -- Tune in the second bake. Each step pairs a call proof (h) and a defect bound (d).
  have f := d.fst
  obtain ⟨first, h₀, d₀⟩ :=
    (f.pair d.snd.fst.snd.snd).gate w₀.entrance (Regular.enter _) p₀
  have dg := d.snd.fst.fst
  obtain ⟨l, hL, dl⟩ := (f.pair (d₀.pair dg.fst)).gate w₀.αL (Regular.survey ..) p₀
  obtain ⟨e, hE, de⟩ := (f.pair (d₀.pair dg.snd.fst)).gate w₀.αE (Regular.survey ..) p₀
  obtain ⟨b, hD, db⟩ := (f.pair (d₀.pair dg.snd.snd)).gate w₀.αD (Regular.survey ..) p₀
  obtain ⟨cast, hc, dc⟩ :=
    (f.pair (dl.pair (de.pair db))).gate w₀.restore (Regular.flash ..) p₀
  obtain ⟨r, hr, dr⟩ :=
    (f.pair (d₀.pair (dc.pair d.snd.fst.snd.fst))).gate w₀.reading (Regular.read ..) p₀
  obtain ⟨q, hq, dq⟩ :=
    (f.pair (d₀.pair (dc.pair d.snd.snd))).gate w₀.backlog (Regular.read ..) p₀
  obtain ⟨tray, ht, dt⟩ := (f.pair dc).gate w₀.gain (Regular.tray ..) p₀
  obtain ⟨dial, hd, dd⟩ := (f.pair dc).gate w₀.knob (Regular.dial ..) p₀

  -- Construct signals, including the queue post.
  obtain ⟨he₀, hy₀, hu₀, hv₀, hx₀⟩ := signals w₀
  obtain ⟨pig, hp, dp⟩ := dd.fst.call he₀ (HookRating.bill.emits.mono t.one)
  obtain ⟨y, hy, dy⟩ :=
    (dd.fst.pair (dt.snd.fst.pair dr)).call hy₀ (HookRating.bill.senses.mono p₁)
  obtain ⟨u, hu, du⟩ :=
    (dd.fst.pair (dy.pair dq)).call hu₀ (HookRating.bill.controls.mono p₂)
  obtain ⟨v, hv, dv⟩ :=
    (dd.fst.pair (dt.snd.snd.pair ((Near.same t VS.r fullStatic).pair du))).call hv₀
      (HookRating.bill.drives.mono p₁)
  obtain ⟨x, hx, dx⟩ := (dy.pair (du.pair dq)).call hx₀ (publish_reg t)

  -- The sign report and all departures are new as well.
  obtain ⟨last, hs, ds⟩ := (f.pair dp).gate w₀.sign Regular.expose p₀
  have m := f.pair (dc.pair ds.fst)
  obtain ⟨pkt0, h0, d0⟩ := m.gate w₀.sideL (Regular.mint ..) p₀
  obtain ⟨pkt1, h1, d1⟩ := m.gate w₀.sideE (Regular.mint ..) p₀
  obtain ⟨pkt2, h2, d2⟩ := m.gate w₀.sideD (Regular.mint ..) p₀
  obtain ⟨pkt3, h3, d3⟩ := m.gate w₀.mic (Regular.mint ..) p₀
  obtain ⟨pkt4, h4, d4⟩ := m.gate w₀.queue (Regular.mint ..) p₀
  obtain ⟨pkt5, h5, d5⟩ := m.gate w₀.directE (Regular.mint ..) p₀
  obtain ⟨pkt6, h6, d6⟩ := m.gate w₀.directD (Regular.mint ..) p₀
  obtain ⟨pkt7, h7, d7⟩ := m.gate w₀.analog (Regular.mint ..) p₀
  obtain ⟨pkt8, h8, d8⟩ := m.gate w₀.seed (Regular.mint ..) p₀

  let w' : Course := {
    first := first, cast := cast, last := last.1, α := (l, e, b), r, q, tray, dial
    e := pig, y, u, v, x
    side := (((pkt0, pkt1, pkt2), pkt3, last.2), pkt4)
    direct := ((pkt5, pkt6), pkt7, pkt8)
  }
  refine ⟨_, ⟨w', ⟨h₀, hL, hE, hD, hc, hr, hq, ht, hd,
    hp.2, hy.2, hu.2, hv.2, hx.2, hs, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    du.stay_one w₀.actuator,
    dv.stay_one w₀.send_direct, dx.stay_one w₀.send_side⟩, rfl⟩, ?_⟩

  -- Scale the analog and queue packets by the signals; sum the report.
  have qp := Near.scale (k := .queue) dx d4
    (w₀.send_side.trans t.one) ((w₀.queue.tab (Regular.mint ..)).mono p₀)
  have ap := Near.scale (k := .analog) dv d7
    (w₀.send_direct.trans t.one) ((w₀.analog.tab (Regular.mint ..)).mono p₀)
  have fax := (d₀.add dc).add ds.fst
  have side := ((d0.pair (d1.pair d2)).pair (d3.pair ds.snd)).pair qp
  have direct := (d5.pair d6).pair (ap.pair d8)
  exact (fax.pair (side.pair direct)).mono (by decide)

end Minus
end StableCascade.ControllerOperation

namespace StableCascade.ControllerOperation.Minus
open Analysis.AsymptoticField

theorem make : WStep (CapsuleExposure.Regular HookRating) (: Reheat) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro s i o i' η h hη hi
  exact simmer Inp Out (Bake s) 939.1 942 h hη hi
    (by trop []) (by trop []) (by trop []) bake

end StableCascade.ControllerOperation.Minus

namespace StableCascade.ControllerOperation.Main
open Analysis.AsymptoticField RegularStages CapsuleExposure Width Activation Budget
open scoped FastCol

variable [Scale] [p : Params] [Width] [Screens] [Gates] [Regular] [WakeConstruction.Palette]
  [HookRating] [Separated p]

private lemma bake
    {t : Warmth} (p₀ : fee 929.34 ≤ t.factor)
    (p₁ : fee 929.39 ≤ t.factor) (brush : WakeConstruction.Palette.run.Reg t.factor)
    {s i i' o} (h : Bake s i o) (d : Near t Inp 0 i i') :
    ∃ o', Bake s i' o' ∧ Near t Out 12 o o' := by
  obtain ⟨w, w₀, rfl⟩ := h
  have f := d.fst
  obtain ⟨first, h₀, d₀⟩ := (f.pair d.snd.snd.snd).gate w₀.entrance (Regular.enter _) p₀
  have dg := d.snd.fst
  obtain ⟨e, hE, de⟩ := (f.pair (d₀.pair dg.fst)).gate w₀.αE (Regular.survey ..) p₀
  obtain ⟨b, hD, db⟩ := (f.pair (d₀.pair dg.snd)).gate w₀.αD (Regular.survey ..) p₀
  obtain ⟨cast, hc, dc⟩ :=
    (f.pair (de.pair db)).gate w₀.restore (Regular.flash ..) p₀
  obtain ⟨dial, hd, dd⟩ := (f.pair dc).gate w₀.knob (Regular.dial ..) p₀
  have packet := d.snd.snd.fst
  obtain ⟨a, ha, da⟩ :=
    (f.pair (d₀.pair (dc.pair packet))).gate w₀.reading (Regular.read ..) p₀
  obtain ⟨wand, hw, dw⟩ := (f.pair dc).gate w₀.copy (Regular.wand ..) p₀

  -- Launch here on actual analog arrival (v=ones), not on a pilot.
  have α : Tab (U panel) (fee 929.34) cones :=
    LaneUnit.ones.norm.le.trans (one_le_fee _)
  have hz₀ : Call (launch panel none) (w.dial.1, w.a, cones) w.z := by
    have ok := (w₀.knob.tab (Regular.dial ..)).fst.pair
      ((w₀.reading.tab (Regular.read ..)).pair α)
    exact ⟨ok.mono (by trop []), (launch_light ..).trans w₀.z⟩
  obtain ⟨z, hz, dz⟩ := (dd.fst.pair (da.pair (Near.same t (U panel) cones))).call hz₀
    ((HookRating.bill.lights _).mono p₁)

  obtain ⟨r, hr, dr⟩ := (f.pair (dw.pair dz)).call w₀.write brush
  let w' : Course := ⟨first, cast, r.1, (e, b), dial, a, wand, z, r.2⟩
  refine ⟨_, ⟨w',
    ⟨h₀, hE, hD, hc, hd, ha, hw, (launch_light ..).symm.trans hz.2, hr⟩, rfl⟩, ?_⟩
  exact (((d₀.add dc).add dr.fst).pair dr.snd).mono (by decide)

end StableCascade.ControllerOperation.Main

namespace StableCascade.ControllerOperation.Main
open Analysis.AsymptoticField

theorem make : WStep (CapsuleExposure.Regular HookRating WakeConstruction.Cheap) (: Reheat) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro s i o i' η h hη hi
  refine simmer Inp Out (Bake s) 929.5 929.6 h hη hi
    (by trop []) (by trop []) (by trop []) ?_
  intro t p₀ p₁ _
  exact bake p₀ p₁ (WakeConstruction.Cheap.reg.mono (by trop [p₀]))

end StableCascade.ControllerOperation.Main

end

end OAI.MathematicalPhysics.NavierStokes
