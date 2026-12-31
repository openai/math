module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineStarJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# Taylor for the actual feedback: staging the readings

How metric changes propagate through settings and jets. After tuning
and near nominal; identities on the working cylinder (as germs).

The key construction here is a probe jet: the nominal (`jetStar`) plus
the launch jet of a metric perturbation, including feedback to the
auxiliary field but leaving the f-slot free. The constraint
ignores that slot. Thus:

* send the resulting constraint increment through the feedback circuit;
* the reply gives the actual f-slot increment;
* probe with that increment (filled probe) is the actual perturbed jet!

First-order version: from the *linear* constraint variation using the
launch, recover also linearized feedback, hence full jet variation.

We develop this calculus including cap and low-order estimates near
nominal, quadratic error estimates for first-order formulas, and causality.
See LawAPI (uses this to prove LawKit), Feedback (second variations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Filter Topology
open ER
open ER.Inp hiding p q r

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] section

/-- Setting packet with no cosmological term. -/
def slots (a : AuxF) (f : TenF) : Frozen := ⟨a, 0, f⟩

/-- Jet with only an f-slot. -/
def pad (f : TenF) : X 4 → Inp ℝ := (slots 0 f).input 0

variable [Epoch] [Cur]

-- The two feedback operators.

def drive (h : TenF) : AuxF := varA h (scaleCoeff h)
def tap (c : VecF) : TenF := -law.ic c

-- Metric perturbed and f-slot increment freely chosen.

def launch (h f : TenF) : X 4 → Inp ℝ := (slots (drive h) f).input h
def probe (h f : TenF) : X 4 → Inp ℝ := jetStar + launch h f

-- Discovering the f-slot at metric perturbation h.
-- Could put any f-slot in the probe when computing send: same defeq.

def send (h : TenF) : VecF := fun x => localC (probe h 0 x) - localC (jetStar x)
def reply (h : TenF) : TenF := tap (send h)
def filled (h : TenF) : X 4 → Inp ℝ := probe h (reply h)

-- Linearization. Base jet j (e.g. probe), metric variation v.
-- dSend ignores f-slots in both base jet and launch, also defeq.

def dSend (j : X 4 → Inp ℝ) (v : TenF) : VecF :=
  fun x => (j x).linC (j x).u (launch v 0 x)

def dReply (j : X 4 → Inp ℝ) (v : TenF) : TenF := tap (dSend j v)
def tangent (j : X 4 → Inp ℝ) (v : TenF) : X 4 → Inp ℝ := launch v (dReply j v)

-- Linearization at nominal. Here line v is varJet v (scaleCoeff v),
-- and (drive v, linReply v) the linChanges, again definitionally.

abbrev linReply := dReply jetStar
def line (v : TenF) : X 4 → Inp ℝ := tangent jetStar v
def blemish (h : TenF) : TenF := reply h - linReply h

def dStar (φ : Inp ℝ → E) (j : X 4 → Inp ℝ) (x : X 4) : E :=
  fderiv ℝ φ (jetStar x) (j x)

end

open Lab (tf)

variable {h h' f v : ℋ TenF} {a : ℋ AuxF} {j : ℋ (X 4 → Inp ℝ)}
  {φ : Inp ℝ → E} {d : View K (X 4)} {x : ℋ (X 4)}
  {n : ℕ} {r y : ℝ}

/-! ## Some packaging -/

lemma lowCOn {F : ℋ (X 4 → E)} {S : ℋ (Set (X 4))}
    (h : (View.of K S).Low n y F) : Ev (COn n F S) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => h.uc x hx n le_rfl

lemma lowCont {F : ℋ (X 4 → E)} {S : ℋ (Set (X 4))}
    (h : (View.of K S).Low n y F) : Ev (ContinuousOn F S) :=
  (lowCOn h).mono fun hg _ hx => (hg _ hx).continuousAt.continuousWithinAt

lemma bandSlots (ha : d.Band (n+1) r y a) (hf : d.Band n r y f) :
    d.Band n r y (slots a f).data :=
  View.Band.data ha .zero hf

lemma bandPad (hf : d.Band n r y f) :
    d.Band n r y (pad f) :=
  View.Band.input .zero (bandSlots .zero hf)

/-! ## Pure f-slots, probe errors, and dStar/dSend calculations -/

lemma pad_zero : pad 0 = 0 := Frozen.input_zero

lemma pad_diff (a : AuxF) (h f g : TenF) :
    pad (f - g) = (slots a f).input h - (slots a g).input h := by
  funext x i
  have p := congrFun (congrFun pad_zero x) i
  cases i with
  | data j =>
    cases j with
    | f => rfl
    | _ => exact p.trans (sub_self _).symm
  | _ => exact p.trans (sub_self _).symm

lemma pad_sub (f g : TenF) : pad (f - g) = pad f - pad g := pad_diff _ _ _ _

private lemma slots_smul (t : ℝ) (a : AuxF) (h f : TenF) :
    (slots (t • a) (t • f)).input (t • h) = t • (slots a f).input h := by
  have hd := Frozen.data_smul t (slots a f)
  simp only [slots, smul_zero] at hd
  change withData _ _ = _
  rw [slots, hd, withData_smul]
  rfl

lemma pad_smul (t : ℝ) (f : TenF) : pad (t • f) = t • pad f := by
  simpa only [smul_zero] using! slots_smul t 0 0 f

variable [Epoch]

lemma probe_sub [Cur] (h f : TenF) :
    probe h f - jetStar = launch h f :=
  add_sub_cancel_left ..

lemma launch_sub_f [Cur] (h f g : TenF) :
    launch h f - launch h g = pad (f - g) :=
  (pad_diff _ _ _ _).symm

/-- Quadratic error of the filled probe, purely in the f-slot. -/
lemma errorJet [Cur] (h : TenF) :
    filled h - jetStar - line h = pad (blemish h) := by
  rw [filled, probe_sub]
  exact launch_sub_f ..

/-- The nominal derivatives recover the field-theoretic variations. -/
lemma dStar_F [Lab] (s : ℋ Frozen) (v : ℋ TenF) :
    Ev (dStar localF (s.input v) = frozenStar.varF gStar s v) :=
  Lab.good.mono fun g => funext fun x => fderiv_localF (g x) _

lemma dStar_C [Lab] (s : ℋ Frozen) (v : ℋ TenF) :
    Ev (dStar localC (s.input v) = frozenStar.varC gStar s v) :=
  Lab.good.mono fun g => funext fun x => fderiv_localC (g x).1 _

lemma dStar_Ein [Lab] (s : ℋ Frozen) (v : ℋ TenF) :
    Ev (dStar localEin (s.input v) = frozenStar.varEin gStar s v) :=
  Lab.good.mono fun g => funext fun x => fderiv_localEin (g x).1 _

lemma dSend_eq [Cur] {j : X 4 → Inp ℝ} {x : X 4} (hj : (j x).Good) (v f : TenF) :
    dSend j v x = fderiv ℝ localC (j x) (launch v f x) :=
  (fderiv_localC hj.1 (launch v f x)).symm

lemma probe_C [Cur] (h f : TenF) (x : X 4) :
    localC (probe h f x) = localC (probe h 0 x) := rfl

/-- Send error formula. Valid *whatever* f-slot we insert into the probe.
Below we use zero; later, to price the error through second order,
we will insert the linear response. -/
lemma send_error [Cur] {x : X 4} (hj : (jetStar x).Good) (h f : TenF) :
    localC (probe h f x) - localC (jetStar x) -
      fderiv ℝ localC (jetStar x) (probe h f x - jetStar x) =
      (send h - dSend jetStar h) x := by
  rw [Pi.sub_apply, dSend_eq hj h f, probe_C h f]
  have e : probe h f x - jetStar x = launch h f x := add_sub_cancel_left ..
  rw [e, send]

lemma Ready.goodNear {S : ℋ (Set (X 4))} (hj : Ready S n r j) (hx : Ev (x ∈ S)) :
    Ev (∀ᶠ z in 𝓝 x, (j z).Good) := by
  evt [(hj.at_point x hx).good, hj.band.uc x hx 0 le_top] with hg hc
  exact hc.continuousAt.eventually (good_eventually hg)

/-! ## Both feedback operators have FIR bounds -/

variable [Lab]

lemma driveFIR : FIR K Δ readPatch drive where
  exact := (tf.now.and tf.ia.exact).mono fun h => (show law.ia = drive from funext h.1.ia) ▸ h.2
  sym hu := (tf.ia.sym hu).congr (tf.now.mono fun h => .of_eq (h.ia _).symm)

lemma tapFIR : FIR K Δ readPatch tap where
  exact := by
    evt [tf.ic.exact] with h
    exact
      { cd u := (h.cd u).neg
        echo m u := congrArg Neg.neg (h.echo m u)
        smul r u := by rw [tap, tap, h.smul, smul_neg]
        germ_add hu hv := (h.germ_add hu hv).neg.trans (.of_eq (neg_add ..))
        germ_congr he := (h.germ_congr he).neg }
  sym hu := (tf.ic.sym hu).neg

lemma drive_band (hh : w20.Bd y h) : allV.Band 0 0 y (drive h) :=
  driveFIR.band (samples allV) (hh.restrict Lab.patch20)

lemma tap_patch {c : ℋ VecF} (hc : patchV.Bd y c) : allV.Band 0 0 y (tap c) :=
  tapFIR.band (samples allV) hc

lemma tap_band {c : ℋ VecF} (hc : w20.Bd y c) : allV.Band 0 0 y (tap c) :=
  tap_patch (hc.restrict Lab.patch20)

/-- Continuity needed to use sensor linearity. -/
lemma patchCont {F : ℋ (X 4 → E)} (h : w20.Low n y F) :
    Ev (ContinuousOn F readPatch) :=
  lowCont (h.restrict Lab.patch20)

/-! ## Launch jet -/

lemma drive_add {y' : ℝ} (hh : w20.Low 2 y h) (hv : w20.Low 2 y' v) :
    Ev (drive (h+v) = drive h + drive v) := by
  evt [driveFIR.exact, patchCont hh, patchCont hv] with ha hh hv
  exact ha.add hh hv

lemma launch_add {y' : ℝ} (hh : w20.Low 2 y h) (hv : w20.Low 2 y' v)
    (hx : w20.has x) (f g : ℋ TenF) :
    Ev (launch (h+v) (f+g) =ᶠ[𝓝 x] launch h f + launch v g) := by
  evt [driveFIR.exact, drive_add hh hv, hh.uc x hx 2 le_rfl, hv.uc x hx 2 le_rfl]
    with ha he hh hv
  apply Filter.EventuallyEq.trans _ (withData_add hh hv _ _)
  unfold launch
  rw [he]
  refine withData_congr .rfl ?_
  have a := Frozen.data_add
    (s := slots (drive h) f) (t := slots (drive v) g) (x := x)
    (CAt.lower (ha.cd h).contDiffAt le_top)
    (CAt.lower (ha.cd v).contDiffAt le_top)
  simpa only [slots, add_zero] using a

lemma launch_smul (t : ℋ ℝ) (h f : ℋ TenF) :
    Ev (launch (t • h) (t • f) = t • launch h f) := by
  evt [driveFIR.exact] with ha
  unfold launch
  rw [ha.smul]
  exact slots_smul ..

/-- Value-level low launch bound: two derivatives in exchange for a
continuous launch. -/
lemma launch_low (hh : w20.Low 2 y h) : w20.Low 0 y (launch h 0) :=
  hh.input (View.Low.data
    (View.band_slow_iff.mp ((drive_band hh.bd).restrict View.of_sub_all) _) .zero .zero)

-- Cost when the slot has paid a jet cost.

lemma drive_loss (hh : w20.Bd y h) : allV.Band 0 0 (y+outLoss) (drive h) :=
  (drive_band hh).grow (le_add_of_nonneg_right outLoss_pos.le)

lemma slots_loss (hh : w20.Bd y h) (hf : allV.Band 0 0 (y+outLoss) f) :
    allV.Band 0 0 (y+outLoss) (slots (drive h) f).data :=
  bandSlots (drive_loss hh).of_slow hf

lemma launch_band (hh : w20.Band (n+2) r y h)
    (hf : allV.Band 0 0 (y+outLoss) f) :
    w20.Band n r (y+outLoss) (launch h f) :=
  (hh.grow (le_add_of_nonneg_right outLoss_pos.le)).input
    ((slots_loss hh.bd hf).restrict View.of_sub_all).of_slow

/-! ## Linearized feedback

Linearization of the constraint from launch, then sending it through
the tap. Low-order bounds valid at any ready base jet; in particular
`dSend_low` gives continuity for tap linearity.
-/

section Linear

lemma dSend_low (hj : Ready (work 20) n r j) (hv : w20.Low 2 y v) :
    w20.Low 0 (y+outLoss) (dSend j v) := by
  rw [add_comm]
  have hd := (Lab.rC.grad.band hj).low.lower (Nat.zero_le _)
  apply ((launch_low hv).apply hd).germ
  intro x hx
  evt [hj.goodNear hx] with hg
  exact hg.mono fun _ hz => (dSend_eq hz ..).symm

lemma dReply_band (hj : Ready (work 20) n r j) (hv : w20.Low 2 y v) :
    allV.Band 0 0 (y+outLoss) (dReply j v) :=
  tap_band (dSend_low hj hv).bd

lemma dReply_smul (t : ℋ ℝ) (h : ℋ TenF) (j : ℋ (X 4 → Inp ℝ)) :
    Ev (dReply j (t • h) = t • dReply j h) := by
  evt [tapFIR.exact, launch_smul t h 0] with ht he
  rw [smul_zero] at he
  rw [dReply, dReply, ← ht.smul]
  congr 1
  funext x
  rw [dSend, he, Pi.smul_apply, (Inp.linC_linear ..).map_smul]
  rfl

lemma dReply_add {y' : ℝ} (hj : Ready (work 20) n r j)
    (hh : w20.Low 2 y h) (hv : w20.Low 2 y' v) :
    Ev (dReply j (h+v) = dReply j h + dReply j v) := by
  have he : Ev (Set.EqOn (dSend j (h+v)) (dSend j h + dSend j v) readPatch) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [launch_add hh hv (Lab.patch20 x hx).1 0 0] with he
    rw [add_zero] at he
    rw [dSend, he.self_of_nhds, Pi.add_apply, (Inp.linC_linear ..).map_add]
    rfl
  evt [tapFIR.exact, he, patchCont (dSend_low hj hh), patchCont (dSend_low hj hv)]
    with ht he hh hv
  exact (ht.congr he).trans (ht.add hh hv)

/-! ### Specialize to nominal -/

omit [Lab] in
lemma linChanges_eq [Cur] (h : TenF) :
    linChanges h = fun x => (drive h x, dReply jetStar h x) := rfl

lemma line_smul (t : ℋ ℝ) (h : ℋ TenF) :
    Ev (line (t • h) = t • line h) := by
  evt [dReply_smul t h jetStar, launch_smul t h (linReply h)] with he hl
  rw [line, tangent, he]
  exact hl

lemma line_zero : Ev (line 0 = 0) := by
  simpa only [zero_smul] using line_smul 0 0

lemma linChanges_smul (t : ℋ ℝ) (h : ℋ TenF) :
    Ev (linChanges (t • h) = t • linChanges h) := by
  evt [driveFIR.exact, dReply_smul t h jetStar] with hd he
  rw [linChanges_eq, hd.smul, he]
  rfl

variable [Ladder]

lemma line_add {y' : ℝ} (hh : w20.Low 2 y h) (hv : w20.Low 2 y' v) (hx : w20.has x) :
    Ev (line (h+v) =ᶠ[𝓝 x] line h + line v) := by
  evt [dReply_add Lab.star20 hh hv, launch_add hh hv hx (linReply h) (linReply v)] with he hl
  rw [line, tangent, he]
  exact hl

lemma linChanges_add {y' : ℝ} (hh : w20.Low 2 y h) (hv : w20.Low 2 y' v) :
    Ev (linChanges (h+v) = linChanges h + linChanges v) := by
  evt [drive_add hh hv, dReply_add Lab.star20 hh hv] with hd he
  rw [linChanges_eq, hd, he]
  rfl

lemma line_band (hh : w20.Band (n+2) r y h) :
    w20.Band n r (y+outLoss) (line h) :=
  launch_band hh (dReply_band Lab.star20 (hh.low.lower (Nat.le_add_left ..)))

lemma linChanges_band (hh : w20.Low 2 y h) :
    allV.Band 0 0 (y+outLoss) (linChanges h) :=
  (drive_loss hh.bd).prod (dReply_band Lab.star20 hh)

lemma dStar_band (hd : Rate (fderiv ℝ φ))
    (hj : w20.Band n r y j) (hn : n ≤ root) (hr : 2*p ≤ r) :
    w20.Band n r (outLoss+y) (dStar φ j) :=
  hj.apply (hd.band (Lab.star20.mono hn hr))

end Linear

/-! ## Feedback and quadratic error

Use the value estimates to control the constraint
increment sent from the probe. Thus the reply and its quadratic
error satisfy the corresponding slow-band estimates (`reply_band`,
`blemish_band`).
-/

structure Mild (y : ℝ) (h : ℋ TenF) : Prop where
  low : w20.Low 2 y h
  neg : y < 0

section Feedback
namespace Mild

variable (s : Mild y h)
include s

lemma probeBd (hx : w20.has x) :
    K.Bd y (probe h 0 x - jetStar x) :=
  ((launch_low s.low).bd.of_val x hx).congr
    (Ev.all (congrFun (probe_sub h 0).symm x))

variable [Ladder]

lemma value (hx : w20.has x) : Value (probe h 0 x) :=
  (Lab.star20.at_point x hx).step (s.probeBd hx) s.neg

omit s in
private lemma star_cont :
    Ev (ContinuousOn (fun x => localC (jetStar x)) readPatch) :=
  patchCont (Lab.rC.expr.band Lab.star20).low

private lemma probe_cont :
    Ev (ContinuousOn (fun x => localC (probe h 0 x)) readPatch) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hx' := (Lab.patch20 x hx).1
  evt [(s.value hx').good, Lab.star20.band.uc x hx' 0 le_top,
    (launch_low s.low).uc x hx' 0 le_rfl] with hj hs hl
  exact ((vreg_localC.cAt hj).continuousAt.comp
    (hs.continuousAt.add hl.continuousAt)).continuousWithinAt

lemma send_cont : Ev (ContinuousOn (send h) readPatch) :=
  (s.probe_cont.and star_cont).mono fun a => a.1.sub a.2

lemma blemish_eq : Ev (blemish h = tap (send h - dSend jetStar h)) := by
  evt [tapFIR.exact, s.send_cont, patchCont (dSend_low Lab.star20 s.low)] with ht a b
  exact (ht.sub a b).symm

lemma reply_band : allV.Band 0 0 (y+outLoss) (reply h) :=
  tap_band (View.bd_of.mpr fun x hx =>
    Lab.rC.expr.diff_bd (Lab.star20.at_point x hx) (s.probeBd hx) s.neg)

lemma blemish_band : allV.Band 0 0 (2*y+outLoss) (blemish h) := by
  refine View.Band.congr ?_ (s.blemish_eq.mono fun e => e.symm)
  apply tap_band
  refine View.bd_of.mpr fun x hx => ?_
  have v := Lab.star20.at_point x hx
  exact (Lab.rC.expr.quad_bd v (s.probeBd hx) s.neg).congr
    (v.good.mono fun hj => send_error hj ..)

lemma error_band : w20.Band n r (2*y+outLoss) (filled h - jetStar - line h) :=
  (bandPad (s.blemish_band.restrict View.of_sub_all).of_slow).congr (Ev.all (errorJet h).symm)

end Mild

variable [Ladder]

lemma filled_band (hh : w20.Band (n+2) r y h) (hy : y < 0) :
    w20.Band n r (y+outLoss) (filled h - jetStar) := by
  have s : Mild y h := ⟨hh.low.lower (Nat.le_add_left ..), hy⟩
  exact (launch_band hh s.reply_band).congr (Ev.all (probe_sub h (reply h)).symm)

/-! ## Bridge to the actual law

Suppose we pack the slots from our staging. We verify these settings
agree with law.freeze. First try with the *actual* f-slot increment:
the other slots match by linearity/tuning and the resulting whole jet
is the probe as a germ (hence constraint insensitive to this slot).
Identify the slot increment as the reply via this constraint calculation.
-/

/-- Settings on moving by h with f-slot change f. -/
@[expose] def packSlots [Cur] (h f : TenF) : Frozen :=
  slots (frozenStar.a + drive h) (frozenStar.f + f)

omit [Ladder] in
lemma packSlots_data (h f : ℋ TenF) (hx : w55.has x) :
    Ev ((packSlots h f).data =ᶠ[𝓝 x] frozenStar.data + (slots (drive h) f).data) := by
  evt [Lab.aux.uc _ hx 1 le_top, driveFIR.exact, tf.now] with hs hd ht
  have ha := Frozen.data_add hs (t := slots (drive h) f) (CAt.lower (hd.cd h).contDiffAt le_top)
  rw [show frozenStar.lam = 0 from ht.freeze_lam _, zero_add] at ha
  exact ha

namespace Mild

variable (s : Mild y h)
include s

lemma pack_probe (f : ℋ TenF) (hx : w20.has x) :
    Ev ((packSlots h f).input (gStar+h) =ᶠ[𝓝 x] probe h f) := by
  have hx' := (Lab.nest x hx).1
  evt [packSlots_data h f hx', Lab.g.uc x hx' 2 le_top, s.low.uc x hx 2 le_rfl] with he hg hh
  exact (withData_congr .rfl he).trans (withData_add hg hh _ _)

private def actualSlot [Cur] (h : TenF) : TenF := (law.freeze (gStar+h)).f - frozenStar.f

private lemma freeze_actualSlot : Ev (law.freeze (gStar+h) = packSlots h (actualSlot h)) := by
  evt [tf.now, tf.ia.exact, patchCont ((Lab.g.restrict Lab.nest).low), patchCont s.low]
    with ht hd hg hh
  have a : (law.freeze (gStar+h)).a = frozenStar.a + drive h := by
    change law.base.a + law.ia (gStar+h) = _
    rw [hd.add hg hh, ht.ia h, ← add_assoc]
    rfl
  rw [packSlots, ← a, slots, ← ht.freeze_lam (gStar+h), actualSlot, add_sub_cancel]

private lemma actualSlot_eq : Ev (actualSlot h = reply h) := by
  have he : Ev (Set.EqOn (law.C (gStar+h)) (fun x => localC (probe h 0 x)) readPatch) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [s.freeze_actualSlot, s.pack_probe (actualSlot h) (Lab.patch20 x hx).1] with he hp
    rw [← he] at hp
    exact (congrArg localC hp.self_of_nhds).trans (probe_C ..)
  evt [tapFIR.exact, tf.now, he, s.probe_cont, star_cont] with ht hn he ha hb
  rw [actualSlot, frozenStar, hn.freeze_f, hn.freeze_f]
  exact (congrArg (· - _) (ht.congr he)).trans (ht.sub ha hb).symm

lemma freeze_eq : Ev (law.freeze (gStar+h) = packSlots h (reply h)) := by
  evt [s.freeze_actualSlot, s.actualSlot_eq] with he hc
  rw [he, hc]

lemma filled_eq (hx : w20.has x) :
    Ev ((law.freeze (gStar+h)).input (gStar+h) =ᶠ[𝓝 x] filled h) := by
  evt [s.freeze_eq, s.pack_probe (reply h) hx] with he hp
  rw [he]
  exact hp

lemma lawF_eq (hx : w20.has x) :
    Ev ((fun z => localF (filled h z)) =ᶠ[𝓝 x] law.F (gStar+h)) := by
  evt [s.filled_eq hx] with he
  refine he.symm.mono fun z ez => ?_
  dsimp only
  rw [ez]
  rfl

lemma changes_eq : Ev (changes h = fun x => (drive h x, reply h x)) := by
  evt [s.freeze_eq] with he
  funext x
  simp only [changes, he, packSlots, slots, Pi.add_apply, add_sub_cancel_left]

lemma data_band : w55.Band 0 0 (y+outLoss) ((law.freeze (gStar+h)).data - frozenStar.data) := by
  apply ((slots_loss s.low.bd s.reply_band).restrict View.of_sub_all).germ
  intro x hx
  evt [s.freeze_eq, packSlots_data h (reply h) hx] with he hd
  rw [he]
  exact hd.mono fun _ hz => (sub_eq_of_eq_add' hz).symm

lemma changes_band : allV.Band 0 0 (y+outLoss) (changes h) :=
  ((drive_loss s.low.bd).prod s.reply_band).congr
    (s.changes_eq.mono fun e => e.symm)

lemma quadratic : allV.Band 0 0 (2*y+outLoss) (changes h - linChanges h) := by
  have hz : allV.Band 0 0 (2*y+outLoss) (fun _ => (0 : Aux ℝ)) := .zero
  apply (hz.prod s.blemish_band).congr
  evt [s.changes_eq] with he
  rw [he, linChanges_eq]
  exact funext fun _ => Prod.ext (sub_self _).symm rfl

end Mild
end Feedback

/-! ## Causality and patch comparisons

Null versions over e.g. the past: since that contains every
sample point needed by a FIR reading there, the same estimates
compare two histories in powers. Important that we can compare
histories agreeing in powers only on the patch. We do not assume the
patch supports interpolation. On launch we do not lose this agreement
(because input agrees to all derivative orders there). Then the
constraints still agree _in value_ by Taylor, and this suffices.
-/

section Causal
open scoped Price

/-- An input test domain and apparatus output domain, e.g. a patch
and the whole, or past strips. For null comparison on these domains
we ignore weights. -/
structure Port (d u : View K (X 4)) : Prop where
  work : d.bare.Sub w20
  whole : d.bare.Sub u.bare
  samples : Samples Δ readPatch u.bare d.bare

omit [Lab] in
lemma Rate.diff_negl {s t : ℋ (Inp ℝ)} (hf : Rate φ) (ht : Value t)
    (hn : K.Negl (s-t)) : K.Negl (φ s - φ t) := by
  intro c
  exact (hf.diff_bd ht (hn (min (-1) (c-outLoss))) (by price only)).mono (by price only)

omit [Lab] [Epoch] in
lemma neglVal {F : ℋ (X 4 → E)}
    (hn : d.bare.Null F) (hx : d.has x) : K.Negl (F x) :=
  fun c => View.bd_bare.mp (hn.bd c) x hx

namespace Port

variable {u : View K (X 4)} (g : Port d u)

lemma patch : Port patchV allV := ⟨Lab.patch20, View.of_sub_all, ER.samples allV⟩

lemma full : Port w20 allV :=
  ⟨.refl, View.of_sub_all, fun _ _ y hy =>
    Lab.patch20 y (hy.mono fun h => h.1)⟩

include g

section
omit [Lab]

lemma view (τ : RefTime) : Port (τ.view d) (τ.view u) where
  work := fun x hx => g.work x hx.1
  whole := fun x hx => ⟨⟨(g.whole x hx.1).1, hx.2⟩, .refl⟩
  samples := fun x hx y hy => ⟨⟨(g.samples x hx.1 y hy).1,
    hx.2.mono (hy.mono fun h => h.2.2)⟩, .refl⟩

lemma past : Port d.past u.past := by
  simpa [RefTime.view, RefTime.has, RefTime.test, View.past] using g.view RefTime.test

end

lemma driveNull (hn : d.bare.Null h) : u.bare.Null (drive h) :=
  driveFIR.null g.samples hn.bd

lemma driveDiff (hh : w20.Low 2 y h) (hh' : w20.Low 2 y h') (hn : d.bare.Null (h-h')) :
    u.bare.Null (drive h - drive h') := by
  apply (g.driveNull hn).congr
  evt [patchCont hh, patchCont hh', driveFIR.exact] with hh hh' hd
  exact hd.sub hh hh'

lemma tapNull {c : ℋ VecF} (hn : ∀ x : ℋ (X 4), d.has x → K.Negl (c x)) :
    u.bare.Null (tap c) :=
  tapFIR.null g.samples fun y => View.bd_bare.mpr fun x hx => hn x hx y

lemma tapDiff {a b : ℋ VecF}
    (ha : Ev (ContinuousOn a readPatch)) (hb : Ev (ContinuousOn b readPatch))
    (hn : ∀ x : ℋ (X 4), d.has x → K.Negl (a x - b x)) :
    u.bare.Null (tap a - tap b) := by
  apply (g.tapNull (c := a-b) hn).congr
  evt [tapFIR.exact, ha, hb] with hi ha hb
  exact hi.sub ha hb

lemma launchNull (hn : d.bare.Null h) (hf : d.bare.Null f) :
    d.bare.Null (launch h f) :=
  hn.input (View.Null.data ((g.driveNull hn).restrict g.whole) .zero hf)

lemma launchDiff {f' : ℋ TenF}
    (hh : w20.Low 2 y h) (hh' : w20.Low 2 y h')
    (hn : d.bare.Null (h-h')) (hf : d.bare.Null (f-f')) :
    d.bare.Null (launch h f - launch h' f') := by
  apply (g.launchNull hn hf).germ
  intro x hx
  evt [launch_add (hh.sub hh') hh' (g.work x hx).1 (f-f') f'] with ha
  rw [show (fun z => h z - h' z) + h' = h from sub_add_cancel h h', sub_add_cancel] at ha
  exact ha.mono fun _ he => (sub_eq_iff_eq_add.mpr he).symm

lemma probeDiff (hh : w20.Low 2 y h) (hh' : w20.Low 2 y h')
    (hn : d.bare.Null (h-h')) : d.bare.Null (probe h 0 - probe h' 0) := by
  simp only [probe, add_sub_add_left_eq_sub]
  exact g.launchDiff hh hh' hn (by simp only [sub_self]; exact .zero)

variable [Ladder]

lemma linNull (hn : d.bare.Null h) : u.bare.Null (linChanges h) := by
  have ht : u.bare.Null (linReply h) := by
    apply g.tapNull
    intro x hx c
    have v := Lab.star20.at_point x (g.work x hx).1
    have hl := neglVal (g.launchNull hn (f := 0) .zero) hx (c-outLoss)
    rw [← add_sub_cancel outLoss c]
    exact ((Lab.rC.grad.bd v).clm_apply hl).congr (v.good.mono fun hj => (dSend_eq hj ..).symm)
  exact (g.driveNull hn).prod ht

lemma linDiff (hh : w20.Low 2 y h) (hh' : w20.Low 2 y h')
    (hn : d.bare.Null (h-h')) :
    u.bare.Null (linChanges h - linChanges h') := by
  apply (g.linNull hn).congr
  evt [linChanges_add (hh.sub hh') hh'] with he
  exact (sub_eq_iff_eq_add.mpr
    ((congrArg linChanges (sub_add_cancel h h').symm).trans he)).symm

lemma replyDiff (s : Mild y h) (t : Mild y h') (hn : d.bare.Null (h-h')) :
    u.bare.Null (reply h - reply h') :=
  g.tapDiff s.send_cont t.send_cont fun x hx =>
    (Lab.rC.expr.diff_negl (t.value (g.work x hx).1)
      (neglVal (g.probeDiff s.low t.low hn) hx)).congr
      (Ev.all (sub_sub_sub_cancel_right ..).symm)

lemma changesDiff (s : Mild y h) (t : Mild y h') (hn : d.bare.Null (h-h')) :
    u.bare.Null (changes h - changes h') := by
  apply ((g.driveDiff s.low t.low hn).prod (g.replyDiff s t hn)).congr
  evt [s.changes_eq, t.changes_eq] with he he'
  rw [he, he']
  rfl

lemma filledDiff (s : Mild y h) (t : Mild y h') (hn : d.bare.Null (h-h')) :
    d.bare.Null (filled h - filled h') := by
  simp only [filled, probe, add_sub_add_left_eq_sub]
  exact g.launchDiff s.low t.low hn ((g.replyDiff s t hn).restrict g.whole)

end Port
end Causal

/-! ## Echo equivariance -/

section Echo

lemma workEcho (m : ℋ ℤ) (hx : w20.has x) :
    w20.has (x + X.cons (mark m) 0) := by
  change Ev (x ∈ work 20) at hx
  change Ev (_ ∈ work 20)
  evt [Lab.workEcho, hx] with he hx
  exact (congrFun (shift_periods he m) x).mpr hx

/-- Shift commutations, pointwise identities of functions, not
requiring smooth histories. -/
structure Echo [Cur] (t : ℝ) : Prop where
  star : shift t jetStar = jetStar
  changes (h : TenF) : shift t (changes h) = changes (shift t h)
  lin (h : TenF) : shift t (linChanges h) = linChanges (shift t h)
  lawF (h : TenF) : shift t (law.F (gStar + h)) = law.F (gStar + shift t h)
  line (h : TenF) : shift t (line h) = line (shift t h)

lemma echo (m : ℋ ℤ) : Ev (Echo (mark m)) := by
  evt [tf.now] with ht
  have hl : LawLink Set.univ (mark m) law law := ht.periodic.move 0 Δ_pos m
  have hj : shift (mark m) jetStar = jetStar :=
    shift_periods (funext ht.periodic_jet) m
  have hs : Match Set.univ (mark m) gStar gStar :=
    (Match.of_eq hj).map Inp.g
  have hh (h : TenF) : Match Set.univ (mark m) h (shift (mark m) h) := .of_eq rfl
  have hv (h : TenF) := hl.varFreeze hs (hh h)
  simp only [ht.var_freeze] at hv
  apply Echo.mk hj
  · intro h
    have a := hl.freeze (hs.add (hh h))
    have b := hl.freeze hs
    exact ((a.a.sub b.a).pair (a.f.sub b.f)).shift_eq
  · intro h
    exact ((hv h).a.pair (hv h).f).shift_eq
  · intro h
    exact (hl.F (hs.add (hh h))).shift_eq
  · intro h
    exact ((hv h).input (hh h)).shift_eq

lemma echoBand (m : ℋ ℤ) (hh : w20.Band n r y h) :
    w20.Band n r y (shift (mark m) h) :=
  hh.translate fun _ hx => ⟨workEcho m hx, .refl⟩

end Echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst
