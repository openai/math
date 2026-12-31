module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Pulse
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.StabilityOfActivationRecipes
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ClampProbe.Pass
import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Feedback
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Deployment at GP

First, the wired stability estimate (GL.v1) abstractly.
Then, the near-station pulse and its first-order prediction. Construction
of the full local return system (`Saddle`, `Rider`).
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped AsymptoticField.Hyperfinite NormEstimates
open scoped VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section


namespace StableCascade.Boot

/-! ### Queue error -/

namespace Queue

variable {𝕜 Y U Q : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}

variable [NormedAddCommGroup Y] [NormedAddCommGroup U]

lemma norm_head_sub {y y' : Y} {r r' : Tape Y U d} {c : ℝ}
    (hy : ‖y - y'‖ ≤ c) (hr : ‖r - r'‖ ≤ c) : ‖head y r - head y' r'‖ ≤ c := by
  simp only [pi_norm_le_iff_of_nonempty, Prod.norm_def, max_le_iff] at hr ⊢
  intro j
  refine ⟨?_, (hr j).2⟩
  cases j using Fin.cases with
  | zero => exact hy
  | succ j => exact (hr j.castSucc).1

variable [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
variable (A : Queue 𝕜 Y U Q d)

/-- The queue equation with allowed additive residual. Histories by lag; thus
`i + 1` is one epoch *older*. -/
def Tracks (p : ℕ → Y × U) (q : ℕ → Q) (δ : ℝ) : Prop :=
  ∀ i, ‖q i - A.next (p (i + 1)) (q (i + 1))‖ ≤ δ

/- Bundled versions of the wiring operations. -/
def pushL : (Y × U) × Tape Y U d →L[𝕜] Tape Y U d where
  toFun x := push x.1 x.2
  map_add' x y := by funext j; cases j using Fin.cases <;> rfl
  map_smul' c x := by funext j; cases j using Fin.cases <;> rfl
  cont := by
    refine continuous_pi fun j => ?_
    cases j using Fin.cases <;> simp only [push, Fin.cases_zero, Fin.cases_succ] <;> fun_prop

def headL : Y × Tape Y U d →L[𝕜] Tape Y U d where
  toFun x := head x.1 x.2
  map_add' x y := by funext j; cases j using Fin.cases <;> rfl
  map_smul' c x := by funext j; cases j using Fin.cases <;> rfl
  cont := by
    refine continuous_pi fun j => ?_
    cases j using Fin.cases <;> simp only [head, Fin.cases_zero, Fin.cases_succ] <;> fun_prop

variable {A} {p : ℕ → Y × U} {q : ℕ → Q} {δ B : ℝ}

lemma Tracks.nn (hq : A.Tracks p q δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (hq 0)

variable [IsUltrametricDist (Y × U)]

/-- Read errors, despite arbitrary packet residuals, cost one read gain. -/
lemma Tracks.read (hq : A.Tracks p q δ) (hb : ‖A.read‖ ≤ B) (i : ℕ) :
    ‖A.read (q i) - (fun j => p (i + j.val + 1))‖ ≤ B * δ := by
  have one (i : ℕ) : ‖A.read (q i) - push (p (i + 1)) (A.read (q (i + 1)))‖ ≤ B * δ := by
    rw [← A.thru (push _ _), ← map_sub]
    exact A.read.le_of_opNorm_le_of_le hb (hq i)
  simp only [pi_norm_le_iff_of_nonempty, Pi.sub_apply] at one ⊢
  intro j
  induction j using Fin.induction generalizing i with
  | zero => exact one i 0
  | succ j ih =>
    rw [show i + j.succ.val = i + 1 + j.castSucc.val from Nat.add_right_comm i j.val 1]
    exact AsymptoticField.um_trans (one i j.succ) (ih (i + 1))

lemma Tracks.law (hq : A.Tracks p q δ) (hb : ‖A.read‖ ≤ B)
    {L : Tape Y U d →L[𝕜] U} (hL : ‖L‖ ≤ B) (i : ℕ) :
    ‖L (head (p i).1 (A.read (q i))) -
      L (fun j => ((p (i + j.val)).1, (p (i + j.val + 1)).2))‖ ≤ B * (B * δ) := by
  have past : head (d := d) (p i).1 (fun j => p (i + j.val + 1)) =
      fun j => ((p (i + j.val)).1, (p (i + j.val + 1)).2) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [← past, ← map_sub]
  have h := hq.read hb i
  apply L.le_of_opNorm_le_of_le hL
  apply norm_head_sub _ h
  simpa only [sub_self, norm_zero] using (norm_nonneg _).trans h

variable [IsUltrametricDist Q]

lemma Tracks.bound (hq : A.Tracks p q δ)
    (hr : ‖A.read‖ ≤ B) (hw : ‖A.write‖ ≤ B)
    {m} (hp : ∀ i, ‖p i‖ ≤ m) (hm : B * δ ≤ m) (hδ : δ ≤ B * m) :
    ‖q 0‖ ≤ B * m := by
  apply AsymptoticField.um_pass ((hq 0).trans hδ)
  apply A.write.le_of_opNorm_le_of_le hw
  have he := (pi_norm_le_iff_of_nonempty _).mp ((hq.read hr 1).trans hm)
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  cases j using Fin.cases with
  | zero => exact hp 1
  | succ j => exact AsymptoticField.um_pass (he j.castSucc) (hp _)

end Queue

open AsymptoticField DelayedFeedback
open scoped FastCol FastGL
open Real (exp)

/-! ### Wiring with queue -/

section
/- Adding the queue to a port. `discard` and `state` are the two projections. -/

variable {w : ℕ} {K J B Q : Type*}

def withState (x : ZPort w K J B) (q : Q) : ZPort w K J (B × Q) := ZPort.mk x.k x.j (x.b, q)
def discard (x : ZPort w K J (B × Q)) : ZPort w K J B := ZPort.mk x.k x.j x.b.1
def state (x : ZPort w K J (B × Q)) : Q := x.b.2

variable [NormedAddCommGroup K] [NormedAddCommGroup J]
  [NormedAddCommGroup B] [NormedAddCommGroup Q]

lemma full_norm_le (x : ZPort w K J (B × Q)) {c : ℝ} :
    ‖x‖ ≤ c ↔ ‖discard x‖ ≤ c ∧ ‖state x‖ ≤ c := by
  simp only [Prod.norm_def, max_le_iff, and_assoc]
  exact Iff.rfl

lemma full_norm_sub_le (x y : ZPort w K J (B × Q)) {c : ℝ} :
    ‖x - y‖ ≤ c ↔ ‖discard x - discard y‖ ≤ c ∧ ‖state x - state y‖ ≤ c :=
  full_norm_le _
end

section
variable [Scale] {S : Setup} {d : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace 𝓡 Q]

variable (P : Plant S) (T : Sensor S) (L : Law S d) (A : Register S d Q)

abbrev Full (S : Setup) (Q : Type) := ZPort S.W S.K S.J (S.B × Q)

def projections : Full S Q →L[𝓡] S.Z × Q where
  toFun x := (discard x, state x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    change Continuous fun x : Full S Q => ((x.1, x.2.1, x.2.2.1), x.2.2.2)
    fun_prop

def join : S.Z × Q →L[𝓡] Full S Q where
  toFun x := withState x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    change Continuous fun x : S.Z × Q => (x.1.1, x.1.2.1, x.1.2.2, x.2)
    fun_prop

open ContinuousLinearMap (fst snd)
abbrev clip : Full S Q →L[𝓡] S.Z := (fst _ _ _).comp projections
abbrev past : Full S Q →L[𝓡] Tape S.Y S.U d := A.read.comp ((snd _ _ _).comp projections)

/-- Clamp and actuator signals as functions of the slot inputs, including arriving packets. -/
def inject : Full S Q →L[𝓡] S.V :=
  let clamp := P.embed.comp (P.pull.comp clip)
  let tape := Queue.headL.comp (((tap T).comp clip).prod (past A))
  clamp.prod (L.comp tape)

/-- Closed-loop supply: executes the sensor, law, plant, and queue update.

The fictitious clamp cancels because we always set it to the actual extraction.
This is intended for linearization at the tuned reference; the downstream physical
tests compare to `wired` only to a specified accuracy. -/
def wired : Full S Q →L[𝓡] Full S Q :=
  let v := inject P T L A
  let z := P.dyn.comp (v.prod clip)
  let yu := ((tap T).comp clip).prod ((snd _ _ _).comp v)
  let q := A.write.comp (Queue.pushL.comp (yu.prod (past A)))
  join.comp (z.prod q)

/-! ### Projection of the supply

All clamp, sensor, actuator and queue-update inputs come from age 0, so reading
them on each lag of the history is consistent with slotting by age.
-/

section
variable (f : S.Age → Full S Q)

omit [NormedAddCommGroup Q] [NormedSpace 𝓡 Q] in
lemma birth (i : S.Age) : (ZPort.take i f).k 0 = (f i).k 0 := by
  change (if 0 ≤ i.val then (f (ZPort.lag i 0)).k 0 else 0) = _
  rw [ite_eq_left (Nat.zero_le _)]
  rfl

lemma inject_take (i : S.Age) :
    inject P T L A (ZPort.take i f) = inject P T L A (f i) := by
  have e (x) : inject P T L A x = (P.embed (P.extract (x.k 0)),
    L (Queue.head (T (x.k 0, x.b.1)) (A.read x.b.2))) := rfl
  rw [e, e]
  rw [birth]
  rfl

lemma discard_assemble :
    discard (ZPort.assemble (wired P T L A) f) =
      P.epoch (fun i => inject P T L A (f i)) (fun i => discard (f i)) := by
  change ZPort.give (fun i =>
    P.dyn (inject P T L A (ZPort.take i f), discard (ZPort.take i f))) = _
  simp only [inject_take]
  rfl

lemma state_assemble :
    state (ZPort.assemble (wired P T L A) f) =
      A.next (tap T (discard (f 1)), (inject P T L A (f 1)).2) (state (f 1)) := by
  change A.next (T ((ZPort.take 1 f).k 0, (f 1).b.1),
    (inject P T L A (ZPort.take 1 f)).2) (state (f 1)) = _
  rw [birth, inject_take]
  rfl

end

/-! ### Bookkeeping

Specified single-map costs and GL closed cost to be ≤ a common `C`.
-/

variable {P T L A} {C : ℝ}

lemma tap_le (ht : ‖T‖ ≤ C) (z : ZPort S.W S.K S.J S.B) {d : ℝ} (hz : ‖z‖ ≤ d) :
    ‖T (z.k 0, z.b)‖ ≤ C * d :=
  T.le_of_opNorm_le_of_le ht (max_le ((z.norm_k _).trans hz) (z.norm_b.trans hz))

/-- Memory does not lose one packet conversion per step. -/
lemma wired_coercive [IsUltrametricDist Q] (one : 1 ≤ C)
    (sensor : ‖T‖ ≤ C) (law : ‖L‖ ≤ C) (read : ‖A.read‖ ≤ C) (write : ‖A.write‖ ≤ C)
    {r} {c} (stable : (P.full T (CausalAutonomousOperators.ofWindow L)).Stable r c) (hcost : exp c ≤ C) :
    ZPort.Coercive (wired P T L A) (C ^ 5) := by
  intro f hb δ hr
  let z i := discard (f i)
  let v i := inject P T L A (f i)
  let p i := (tap T (z i), (v i).2)
  let q i := state (f i)
  have hq : A.Tracks p q δ := by
    intro i
    have h' := ((full_norm_sub_le _ _).mp (hr i)).2
    rw [state_assemble] at h'
    exact h'
  -- After eliminating the queue, law residual costs ≤ C² times port residual.
  let e := C * (C * δ)
  have inc {x} (h : 0 ≤ x) : x ≤ C * x := le_mul_of_one_le_left h one
  have h₁ := inc hq.nn
  have he : C * δ ≤ e := inc (hq.nn.trans h₁)
  have h₂ := h₁.trans he
  have nn := hq.nn.trans h₂
  -- Thus field/packet port (sans queue) and actuation bounded by m (C³ times residual).
  let m := C * e
  have sol : ∀ i, ‖(v i, z i)‖ ≤ m := by
    let D := (inject P T L A).prod clip
    obtain ⟨M, hm⟩ := hb
    have hm (i) : ‖(v i, z i)‖ ≤ ‖D‖ * M := D.le_of_opNorm_le_of_le le_rfl (hm i)
    let u : Hist S.Joint := Hist.mk _ _ hm
    have herr : ‖(P.full T (CausalAutonomousOperators.ofWindow L)).run u‖ ≤ e := by
      refine Hist.norm_le_iff.mpr fun i => ?_
      rw [P.full_run]
      refine max_le (max_le ?_ (hq.law read law i)) ?_
      · change ‖(v i).1 - (v i).1‖ ≤ e
        simpa using nn
      · have h' := ((full_norm_sub_le _ _).mp (hr i)).1
        rw [discard_assemble] at h'
        exact h'.trans h₂
    refine Hist.norm_le_iff.mp (show ‖u‖ ≤ m from ?_)
    rw [← stable.run_left u]
    exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (stable.cost.norm_run.trans hcost) herr
  have h₃ := inc nn
  have h₄ := inc (nn.trans h₃)
  have h₅ := h₄.trans (inc ((nn.trans h₃).trans h₄))
  have hz (i) : ‖z i‖ ≤ m := (max_le_iff.mp (sol i)).2
  have hu (i) : ‖(v i).2‖ ≤ m :=
    (max_le_iff.mp ((max_le_iff.mp (sol i)).1)).2
  -- Add the sensor: C⁴. Recover queue with one write: C⁵.
  have hp (i) : ‖p i‖ ≤ C * m :=
    max_le (tap_le sensor (z i) (hz i)) ((hu i).trans h₄)
  have scalar : C ^ 5 * δ = C * (C * m) := by simp [pow_succ, mul_assoc, m, e]
  rw [scalar, full_norm_le]
  refine ⟨(hz 0).trans h₅, ?_⟩
  exact hq.bound read write hp (he.trans (h₃.trans h₄)) (h₂.trans (h₃.trans h₅))

end

end StableCascade.Boot

/-!
## Pulse budget at and near a station

The slot will run twice analytically, once to sense and once with
actuation. Delivery causality ensures that the readings for
choosing actuation haven't changed. This file pays the price
of the controller calls and pulse cargo.

`Grounded`: static station facts and empty pocket.
`Shot`: nearby slot-film with slope prediction of y.
`Pocket`: through-arrival price and reading.
-/

namespace StableCascade.ControllerOperation.Pulse

open AsymptoticField RegularStages CapsuleExposure CascadeTransport Width Budget
open scoped FastCol

variable [p : Params]

abbrev fare := fee 940

lemma blank_send [Scale] [Width] {i} (p : (Batch i .queue).X) :
    send .queue 0 p = 0 := by
  rw [map_zero]; rfl

wvariable Activation.Screens Express Fleet Gates

structure Grounded (f : Film) : Prop extends Empty f where
  v_small : ‖f.v.val‖ ≤ 1
  l : ‖f.lit.val‖ ≤ fee 929.9

section
wvariable Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
  WakeConstruction.Palette Activation.Engine PortObservation.Op
  FleetLaw Bid Legacy

lemma grounded [Separated p] {m f} (h : Valid m f)
    (u : f.u.val = 0) (pow : f.power.val = fullStatic) : Grounded f := by
  have l : ‖f.lit.val‖ ≤ fee 929.34 := (max_le_iff.mp h.y.ok).1
  refine ⟨empty h, ?_, l.trans (by trop [])⟩
  rw [← h.v.val]
  change ‖chad _ f.u.val + f.power.val • static panel f.lit.val‖ ≤ _
  rw [u, pow, map_zero, zero_add, norm_smul]
  have bound := ((static_desc panel).bound _).trans l
  refine (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans ?_
  rw [fullStatic, norm_cpowN]
  trop []

end

wvariable Running

/-- Nearby on taps; predicted y. The sensed and actual shots
will both have these properties. -/
structure Shot (t : Warmth) (n : ℕ) (m : Mode) (f f' : Film) (y : Mic.X) : Prop where
  tap {A g} : Offered m A g → Near t A n (g f).val (g f').val
  y : Shadow t Mic n (0, y) f'.y.val

variable {t : Warmth} {n : ℕ} {m : Mode} {f f' : Film} {y : Mic.X} {u : Act.X} {x : Store.X}

structure Pocket (t : Warmth) (n : ℕ) (f f' : Film) (p : Store.X) : Prop
    extends Peek f' p where
  amount : Shadow t (Tape panel) n (0, unzip f p) (unzip f' p)

variable [Separated p] [FleetLaw] [CapsuleExposure.Regular]
variable (d : Grounded f) (hx : Shadow t Store 0 (0, x) x) (hf : fare ≤ t.factor)
include d hx hf

lemma pocket (s : Shot t n m f f' y) (hn : n ≤ 6) :
    Pocket t (n + 2) f f' x := by
  have ha := s.tap air0_offer
  have hit := (ha.shadow.pair hx).mono (m := n) (by omega)
  have ride := (FleetLaw.a.reg .queue).mono
    (le_trans (by trop []) hf)
  have through : Shadow t (Batch .accept .queue) (n + 1) (0, load f x) (load f' x) :=
    hit.call (d.arrival ..) ride (by omega)
  have air := (s.tap (Running.offers _).fog).shadow
  have e := (s.tap (Running.offers _).enter).shadow
  have c := (s.tap (Running.offers _).flash).shadow
  have atop := (air.pair (e.pair (c.pair through))).mono (m := n + 1) (by omega)
  have read := (Regular.read .late .queue).reg.mono
    (le_trans (by trop []) hf)
  exact ⟨⟨ride.safe (d.arrival 0 x).ok (hit.near.small (by omega)),
          read.safe (d.reading 0 0 0 x).ok (atop.near.small (by omega))⟩,
    atop.call (d.reading ..) read (by omega)⟩

/-- Through action. Used in the preliminary, sensing-only take. -/
lemma act [HookRating] (s : Shot t 2 m f f' y) :
    Shadow t Act 5 (0, command panel f.lit.val y (unzip f x)) (action f' x) := by
  have r := pocket d hx hf s (by decide)
  have top := (s.tap (Running.offers _).lit).shadow.pair
    (s.y.pair r.amount)
  have reg := HookRating.bill.controls.mono (le_trans (by trop []) hf)
  have zero (v) : cmat (ctrl panel v) (head panel 0) = 0 := by rw [map_zero, map_zero]
  refine top.call ⟨?_, Prod.ext ?_ ?_⟩ reg
  · exact max_le d.l (max_le (norm_zero.trans_le (Real.exp_pos _).le)
      (norm_zero.trans_le (Real.exp_pos _).le))
  · exact (congrArg (controlGain • ·) (zero _)).trans (smul_zero _)
  · exact congrArg (controlGain • ·) ((congrArg (_ + ·) (zero _)).trans (add_zero _))

/-- Through packet issue in the second take. -/
lemma packet (s : Shot t 6 m f f' y) (hu : Shadow t Act 5 (0, u) f'.u.val) :
    Peek f' x ∧ Live f' x ∧
    Shadow t Store 10
      (0, send .queue (shift panel (y, u, unzip f x)) f.issue.r.val) (ship f' x).qIssued := by
  have r := pocket d hx hf s (by decide)
  have z : shift panel (0, 0, 0) = 0 := map_zero _
  have posted : Shadow t (Tape panel) 9 (0, shift panel (y, u, unzip f x)) (post f' x) := by
    refine (s.y.pair (hu.pair r.amount)).call ?_ (publish_reg t)
    exact ⟨trivial, Prod.ext z rfl⟩
  refine ⟨r.toPeek, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hu.near.stay_one (norm_zero.trans_le zero_le_one)
  · exact (s.tap (Running.offers _).v).stay_one d.v_small
  · exact posted.near.stay_one (norm_zero.trans_le zero_le_one)
  have top := posted.pair (s.tap (Running.offers _).issue).snd.shadow
  refine top.call ⟨?_, Prod.ext ?_ ?_⟩ (imprint_reg t .issue .queue)
  · exact max_le (norm_zero.trans_le (zero_le_one.trans t.one)) (d.issue.trans hf)
  · exact blank_send _
  · exact (congrArg (_ + ·) (blank_send _)).trans (add_zero _)

end StableCascade.ControllerOperation.Pulse

/-!
## Deployment of an installed station

Paper IV, GP. Closed-loop epoch operator with memory; stability
via GL on the calibrated plant. Cargo shipments at the deployed
station meet a Taylor test against this operator. Here we work
all the way through pulses, including actualization of analog packets.

In play, we must use the actuator command computed from this very slot.
So first make a provisional run without actuating. Listening to it,
we select the command; delivery timing ensures consistency. The
budget includes both runs.
-/

namespace StableCascade.ControllerOperation.Deploy

open AsymptoticField RegularStages CapsuleExposure Width Budget ClampProbe
open Real (exp)
open Boot (discard state withState wired inject)
open scoped FastCol DelayedFeedback.FastGL

variable [p : Params]
wvariable Mounted

abbrev still := installed.tape 0
abbrev plant := installed.plant
abbrev mic := installed.mic
abbrev anchor := installed.panel.2.2

def listen (x : Freight) : Mic.X := DelayedFeedback.tap mic (discard x)
def clamp (x : Freight) : Act.X := plant.embed (pull (discard x))
def row (x : Freight) (u : Act.X) : RowVS.X := ((clamp x, u), discard x)
def aim (x : Freight) : Act.X :=
  command panel still.lit.val (listen x) (unzip still (state x))

/-- Linear prediction of the augmented supply. -/
def predict (x : Freight) : Freight :=
  withState (plant.dyn (row x (aim x)))
    (send .queue (shift panel (listen x, aim x, unzip still (state x))) still.issue.r.val)

def spot : Freight := withState anchor 0

variable [Separated p]

/-- Stability at GP constants, including memory. -/
lemma stable :
    ∃ S : Freight →L[𝓡] Freight, predict = ⇑S ∧
    ZPort.Coercive S (exp (radiusLog / 20)) := by
  obtain ⟨L, l, c, A, ra, wa, h, g⟩ := Mounted.stable
  have eq (x : Freight) : predict x = wired plant mic L A x := by
    have p : aim x = L (Boot.Queue.head (listen x) (A.read (state x))) := h ..
    rw [predict]
    refine (congrArg (withState _) (g (listen x) (aim x) (state x))).trans ?_
    rw [p]
    rfl
  refine ⟨_, funext eq, ?_⟩
  let C := exp (radiusLog / 100)
  have one : 1 ≤ C := by trop []
  have b : exp glp.B ≤ C := Real.exp_le_exp.mpr (show vp 931 ≤ _ by separate)
  have d : exp glp.cost ≤ C := Real.exp_le_exp.mpr
    (show 100 * (vp 931 + vp 938.5) ≤ _ by separate)
  have mem : fee 940 ≤ C := by trop []
  have pow : exp (radiusLog / 20) = C ^ 5 := by trop []
  rw [pow]
  exact Boot.wired_coercive one
    (Mounted.platform.opened.sensor_bound.trans b) (l.1.trans d) (ra.trans mem) (wa.trans mem)
    (c.stable_full Mounted.platform.opened) d

/-- Film with actuator u, at zero offset, receiving perturbed port x. -/
structure Take (x : Freight) (f : Film) (u : Act.X) : Prop where
  valid : Valid installed.mode f
  vis : f.vis.val = cpowN (-vp 936)
  power : f.power.val = fullStatic
  offset : f.x.val = 0
  u : f.u.val = u
  port : f.port.val = gatherPorts (anchor + (show Rack.X from discard x))

section
variable [Running] {x : Freight} {f g : Film} {u v : Act.X}

omit [Mounted] [Separated p] [Width.Poly] in
lemma agree (a : Take x f u) (b : Take x g v) (s) :
    Pulse.action f s = Pulse.action g s := by
  have ep := a.port.trans b.port.symm
  have ek : f.head.val.2.2.1 = g.head.val.2.2.1 := congrArg (fun p : Port.X => p.1) ep
  have d := Running.delivery a.valid b.valid ⟨a.vis.trans b.vis.symm,
    congrArg (fun x : Port.X => x.2.2) ep, by rw [ek]; exact fun _ _ => rfl⟩
  unfold Pulse.action unzip Pulse.load
  rw [d.lit, d.y, d.fog, d.enter, d.flash, d.air0]

end

section Sample

variable {t : Warmth} {x : Freight} (hx : ‖x‖ ≤ t.size) (hf : Pulse.fare ≤ t.factor)
include hx hf

lemma near_clamp : ‖clamp x‖ ≤ t.width 1 := by
  obtain ⟨k⟩ := Mounted.platform.opened.clamp
  let B := fee 931
  have d : ‖clamp x‖ ≤ B * (B * t.size) :=
    plant.embed.le_of_opNorm_le_of_le k.embed_bound
      (plant.extract.le_of_opNorm_le_of_le k.extract_bound ((x.norm_k 0).trans hx))
  have b : B * B ≤ Pulse.fare := by trop []
  rw [t.width_step 0, t.width_zero]
  rw [← mul_assoc] at d
  exact d.trans (mul_le_mul_of_nonneg_right (b.trans hf) t.nonneg)

variable [PanelLaw] [ProbeLaw] [Running]

/-- A single take with externally chosen actuator and predicted panel response. -/
lemma run {n} (n₁ : 1 ≤ n) (n₂ : n ≤ 12)
    {u v} (hu : Shadow t Act n (0, v) u) :
    ∃ f, Take x f u ∧ Pulse.Shot t (n + 1) installed.mode still f (listen x) ∧
      Shadow t Rack (n + 1) (anchor, plant.dyn (row x v)) (splitPorts f.give.val) := by
  -- Build the incoming shadow, including the clamp that makes x (offset) zero.
  let q : Fixture := ⟨installed.mode,
    installed.panel.1, (clamp x, u), anchor + (show Rack.X from discard x)⟩
  have z : ‖discard x‖ ≤ t.width 0 := by
    rw [t.width_zero]
    exact ((Boot.full_norm_le _).mp hx).1
  have x₀ : Shadow t Rack 0 (anchor, discard x) (anchor + (show Rack.X from discard x)) :=
    .correct (add_sub_cancel_left ..) z
  have x₁ : Shadow t Act 1 (0, clamp x) (clamp x) := .correct (sub_zero _) (near_clamp hx hf)
  have x₂ := Shadow.same t Switch 0 installed.panel.1
  have st := Mounted.station
  have ex : installed.panel = (installed.panel.1, ((0 : Act.X), (0 : Act.X)), anchor) :=
    Prod.ext rfl (Prod.ext st.levers rfl)
  let dr := row x v
  have hit : Shadow t RegularStages.Panel n (installed.panel, injectRow dr) q.panel := by
    rw [ex]
    exact (x₂.pair ((x₁.pair hu).pair x₀)).mono (by omega)
  -- Push through. Ports close in the queue-free plant at station; stacked
  -- queue traffic is handled separately by Pulse.
  have pr : panelFee ≤ t.factor := by trop [hf]
  have reg := (PanelLaw.regulated installed.mode).mono pr
  have g : q.Good := reg.safe st.good (hit.near.small n₂)
  have hq : q.head = (installed.panel.1, (0, u), gatherPorts
    (anchor + (show Rack.X from discard x))) := by
    rw [Fixture.head, chart_apply]
    have b : pull (anchor + (show Rack.X from discard x)) = pull (discard x) :=
      (map_add pull _ _).trans (by rw [show pull anchor = 0 from st.pulled, zero_add])
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
    change clamp x - Tests.embed (pull (anchor + (show Rack.X from discard x))) = 0
    rw [b, sub_eq_zero]; rfl
  have hh : (q.tape 0).head.val =
      ((cpowN (-vp 936), fullStatic), (0, u), gatherPorts
        (anchor + (show Rack.X from discard x))) := by
    rw [g.head, hq, st.switch]
  have tap {A k} (h : Offered installed.mode A k) :
      Shadow t A (n + 1) ((k still).val, (k (installed.tape dr)).vel) (k (q.tape 0)).val := by
    have r := (PanelLaw.tap h).mono pr
    have a := st.good.hit h (injectRow dr)
    have b := st.good.hit h (injectRow (0 : RowVS.X))
    have o : (panelTap installed.mode A k).out q.panel = (k (q.tape 0)).val :=
      (g.hit h (injectRow (0 : RowVS.X))).val
    rw [← o]
    exact hit.call ⟨a.ok, Prod.ext b.val a.vel⟩ r n₂
  have z : (supply installed.mode).At (installed.panel, injectRow dr)
      (anchor, plant.dyn dr) :=
    ⟨st.good, Prod.ext st.tie
      (congrFun ((PanelLaw.regulated installed.mode).push st.good) (injectRow dr))⟩
  have y : listen x = (installed.tape dr).y.vel := ProbeLaw.tap_mic st.good dr
  refine ⟨q.tape 0, ⟨g.valid _,
      congrArg (fun p : Head.X => p.1.1) hh, congrArg (fun p : Head.X => p.1.2) hh,
      congrArg (fun p : Head.X => p.2.1.1) hh, congrArg (fun p : Head.X => p.2.1.2) hh,
      congrArg (fun p : Head.X => p.2.2) hh⟩, ⟨fun h => (tap h).near, ?_⟩, ?_⟩
  · rw [y, ← Mounted.null]
    exact tap (Running.offers _).y
  · rw [← g.tape_out]
    exact hit.call z reg n₂

end Sample

/-- Budgeted shipment, Taylor test at depth 10. -/
structure Sent (t : Warmth) (x : Freight) (c : Cargo) : Prop where
  actual : Actualized installed.mode c
  vis : c.film.vis.val = cpowN (-vp 936)
  offset : c.film.offset.val = 0
  recv : c.recv = Ball.gather _ (spot + x)
  tap {A k} : Offered installed.mode A k →
    Near t A 6 (k still).val (k c.film).val
  give : ‖(show Freight from Ball.dispatch _ c.supply) - spot - predict x‖ ≤ t.width 10 ^ 2

lemma small {t x c} (h : Sent t x c) (hx : ‖x‖ ≤ exp (-radiusLog)) :
    ‖c.film.poseIn.val‖ ≤ exp (-0.5 * vp 936) := by
  let r := exp (-0.5 * vp 936)
  have hn := (Real.exp_pos (-0.5 * vp 936)).le
  let z : Freight := (spot.1, spot.2.1, 0)
  have hz : ‖z‖ ≤ r :=
    let e := max_le_iff.mp Mounted.station.small
    max_le e.1 (max_le e.2 (norm_zero.trans_le hn))
  have zx : ‖z + x‖ ≤ r :=
    um_add hz (hx.trans (by trop []))
  have b := (Ball.gather _).le_of_opNorm_le_of_le
    (Ball.norm_gather (CascadeTransport.SideQ .issue)) zx
  rw [one_mul] at b
  have field : ‖(c.recv.1, c.recv.2.1)‖ ≤ r := by
    rw [h.recv]
    rw [Ball.gather_apply] at b ⊢ -- avoid expensive conversion in kernel replay
    exact max_le (max_le_iff.mp b).1 (max_le_iff.mp (max_le_iff.mp b).2).1
  have off : ‖c.film.offset.val‖ ≤ r := by
    rw [h.offset, norm_zero]
    exact hn
  obtain ⟨k, g⟩ := max_le_iff.mp field
  obtain ⟨j, d⟩ := max_le_iff.mp g
  exact max_le k (max_le (max_le_iff.mp d).1 (max_le j off))

wvariable Running PanelLaw ProbeLaw CascadeTransport.FleetLaw CascadeTransport.ExpressLaw
  Bid Legacy CapsuleExposure.Regular HookRating

lemma send (t : Warmth) (x : Freight)
    (hx : ‖x‖ ≤ t.size) (hf : Pulse.fare ≤ t.factor) :
    ∃ c, Sent t x c := by
  have st := Mounted.station
  have d : Pulse.Grounded still :=
    Pulse.grounded (st.good.valid 0) (st.u 0) (st.power 0)
  have packet : Shadow t Store 0 (0, state x) (state x) := by
    refine .correct (sub_zero _) ?_
    rw [t.width_zero]
    exact ((Boot.full_norm_le _).mp hx).2
  -- The sensing take, no actuation. Response predicted through the action.
  have hu := Shadow.same t Act 1 0
  obtain ⟨g, hg, sg, -⟩ := run hx hf le_rfl (by decide) hu
  let u := Pulse.action g (state x)
  have hs : Shadow t Act 5 (0, aim x) u :=
    Pulse.act d packet hf sg
  -- The action take has the same needed readings, so it is consistent.
  obtain ⟨f, h, shot, rows⟩ := run hx hf (by decide) (by decide) hs
  obtain ⟨peek, live, pkt⟩ := Pulse.packet d packet hf shot (u := aim x) (by rw [h.u]; exact hs)
  have confirmed : Pulse.action f (state x) = f.u.val :=
    (agree h hg (state x)).trans h.u.symm
  refine ⟨_, ⟨Pulse.go h.valid Mounted.knobs Mounted.override h.power confirmed peek live,
    h.vis, ?_, ?_, shot.tap, ?_⟩⟩
  · change f.offset.val = 0
    rw [← h.valid.offset.val]
    change Tests.offset f.x.val = 0
    rw [h.offset, map_zero]
  · have e := h.port
    exact Prod.ext (congrArg (fun x : Port.X => x.1) e)
      (Prod.ext (congrArg (fun x : Port.X => x.2.1) e)
        (Prod.ext (congrArg (fun x : Port.X => x.2.2) e) (zero_add (state x)).symm))
  · exact (Boot.full_norm_le _).mpr ⟨(rows.mono (m := 10) (by decide)).error, pkt.error⟩

lemma deploy : ∃ _ : Saddle, Rider := by
  classical
  obtain ⟨S, lin, coercive⟩ := stable
  let size (x : Freight) := min ‖x‖ (exp (-radiusLog))
  have bound (x) : size x * Pulse.fare ^ 13 ≤ exp (-0.9 * radiusLog) := by
    unfold size
    trop []
  -- At zero defect, a shipment is necessarily exact by quadratic error.
  let t (x : Freight) : Warmth :=
    ⟨size x, Pulse.fare,
      le_min (norm_nonneg _) (Real.exp_pos _).le, Budget.one_le_fee _,
      (bound x).trans (by trop [])⟩
  have width (x : Freight) : (t x).width 10 ≤ exp (-0.9 * radiusLog) :=
    ((t x).width_mono (by decide : 10 ≤ 13)).trans (bound x)
  have near (x : Freight) : (t x).width 10 ≤ exp (-vp 951.9) :=
    (width x).trans (by trop [])
  have err (x : Freight) : (t x).width 10 ^ 2 ≤ exp (-1.8 * radiusLog) := by
    trop [(t x).width_nonneg 10, width x]
  have tz : (t 0).size = 0 := by simp [t, size, (Real.exp_pos _).le]

  have all (x : Freight) : ∃ c, ‖x‖ ≤ exp (-radiusLog) → Sent (t x) x c := by
    by_cases h : ‖x‖ ≤ exp (-radiusLog)
    · obtain ⟨c, hc⟩ := send (t x) x (le_min le_rfl h) le_rfl
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Pulse.ship still 0, fun hx => (h hx).elim⟩
  choose park spec using all
  let saddle : Saddle := ⟨installed.mode, spot, S, park⟩
  have st := spec 0 (norm_zero.trans_le (Real.exp_pos _).le)
  refine ⟨saddle, ⟨by separate, coercive, ?_, ?_⟩⟩
  · have e := st.give
    rw [lin, map_zero, sub_zero, Warmth.width, tz, zero_mul, sq, zero_mul, norm_le_zero_iff,
      sub_eq_zero] at e
    exact e
  · intro x hx
    have r := spec x hx
    refine ⟨r.actual, r.vis, r.offset, small r hx, r.recv, lin ▸ r.give.trans (err x), ?_⟩
    intro A k h
    change ‖_ - (k (park 0).film).val‖ ≤ _
    rw [(st.tap h).eq_of_zero tz]
    exact ((r.tap h).mono (m := 10) (by decide)).trans (near x)

end StableCascade.ControllerOperation.Deploy

namespace StableCascade.ControllerOperation.Deploy
open AsymptoticField RegularStages CapsuleExposure ClampProbe

public theorem deploy_step : WStep (Mounted Running PanelLaw ProbeLaw
    CascadeTransport.FleetLaw CascadeTransport.ExpressLaw
      Bid Legacy CapsuleExposure.Regular HookRating)
    (Saddle : Rider) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact deploy

end StableCascade.ControllerOperation.Deploy

end

end OAI.MathematicalPhysics.NavierStokes
