module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.StepKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineCross
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineClean
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthOuterConstraint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The Taylor remainder in the tuning

Feedback lemmas needed in the step accounting argument: a cubic error
through the full derivative reserve, after subtracting half the cross;
and a way to turn a small linearized acceleration residual into
cleanliness, using the rough constraint estimate.

We can compute both first and second order terms using *exact* scale,
then go back in powers (`varGap`, `crossGap`). For state u, then,
use sensitivity of the actual feedback:

* linear response of the whole jet = `line u.h` = `varJet` for `sync u`;
* constraint readings: first-order input to the channel is `dSend`;
  the local Hessian on two synced variations gives double
  `sendSecond`; `blemish` is the beyond-linear reply.

Here `today% varF_congr` (in `hcVar`) is the property inside the
corresponding usual statement: first variation respects agreement
in powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Price Tactic.Generic

open JetEst ER Filter Topology
open ER.Inp hiding p q r

abbrev half := (2 : ℝ)⁻¹

section
variable [Epoch]

/-- Fix scale by exact reading. -/
def sync [Cur] (u : XState) : XState :=
  (u.h, u.F, scaleCoeff u.h)

/-- Regime for the nonlinear term. -/
structure Trial (r : ℝ) (u : ℋ XState) : Prop where
  lo : eps0 ≤ r
  hi : r ≤ 0.05
  band : engineV.Band root r (-1.69*b) u
  balance : Balanced u

variable {u : ℋ XState} {r : ℝ}

namespace Trial
open scoped Epoch

variable (g : Trial r u)
include g

/-! ## Exact vs in-powers scale -/

lemma gap : engineV.Null (u - sync u) where
  h := by change w20.Null (u.h - u.h); simp only [sub_self]; exact .zero
  F := by change engineV.frame.Tiny (u.F - u.F); simp only [sub_self]; exact .zero
  M := g.balance

lemma synced : engineV.Band root r (-1.69*b) (sync u) :=
  (g.band.sub g.gap.band).congr (.all (sub_sub_cancel ..))

lemma varGap (hcVar : today% varF_congr) :
    w20.Null (varF u.h u.M - varF u.h (scaleCoeff u.h)) :=
  hcVar (g.band.h.cap.mono (by price only [g.hi])) g.gap.h g.balance

variable [Ladder]

lemma slope : 2*p ≤ r := by price only [g.lo]

lemma crossGap (w : CrossRules engineV 1) :
    w20.Band root r (-5*b) (crossF u u - crossF (sync u) (sync u)) := by
  have l := w.add_left g.gap.cap g.synced.cap g.band.cap
  have q := w.add_right g.synced.cap g.gap.cap g.synced.cap
  simp only [sub_add_cancel] at l q
  have d : engineV.Band root r (-10*b) (u - sync u) := g.gap.band
  have p := (w.band g.slope d g.band).grow (show _ ≤ -5*b by price only [g.hi])
  have p' := (w.band g.slope g.synced d).grow (show _ ≤ -5*b by price only [g.hi])
  have a := ((p.add p').add l.band).add q.band
  exact (a.congr (v := crossState u u - crossState (sync u) (sync u)) (by evt []; abel)).h

/-! ## First order -/

lemma mild : Mild (-1.69*b) u.h :=
  ⟨g.band.h.low.lower (by price only), by price only⟩

variable [Lab]

lemma nominal : Ready (work 20) root r jetStar :=
  Lab.star20.mono le_rfl g.slope

lemma move : w20.Band root r (-1.6*b) (filled u.h - jetStar) :=
  (filled_band (boost g.band.h g.hi) (by price only)).grow (by price only)

lemma straight : w20.Band root r (-1.6*b) (line u.h) :=
  (lineBand g.band.h g.hi).grow (by price only)

lemma bend : w20.Band root r (-3.2*b) (filled u.h - jetStar - line u.h) :=
  g.mild.error_band.grow (by price only)

/-! ## The reply through second order

In computing the constraint reading we are free to insert the *linear*
slot, so its Taylor formula is particularly simple: exact line as jet
increment. Thus the true slot has quadratic term given by half the
cross reply, with cubic remainder.
-/

def sendSecond [Cur] (u : XState) : VecF :=
  half • mix localC (sync u) (sync u)

lemma replyCubic : allV.Band 0 0 (-4.7*b) (blemish u.h - half • crossReply (sync u) (sync u)) := by
  have hl : w20.Band root r (-1.6*b) (probe u.h (linReply u.h) - jetStar) :=
    g.straight.congr (.all (probe_sub ..).symm)
  have b₃ := Lab.rC.expr.cubic g.nominal hl (by price only)
  have h₃ : w20.Bd (-4.7*b) (send u.h - dSend jetStar u.h - sendSecond u) := by
    apply (b₃.bd.mono (by price only)).congr
    evt [Lab.good] with hj
    funext x
    rw [send_error (hj x), probe, Pi.add_apply, add_sub_cancel_left]
    rfl
  have hlc := patchCont (dSend_low g.nominal g.mild.low)
  have hc : Ev (ContinuousOn (sendSecond u) readPatch) := by
    have d := d2Band Lab.nest le_rfl g.slope Lab.rC g.straight g.straight
    exact (patchCont d.low).mono fun e => e.const_smul half
  apply (tap_band h₃).congr
  evt [tapFIR.exact, g.mild.blemish_eq, g.mild.send_cont, hlc, hc] with ht he hs hd hc
  rw [ht.sub (hs.sub hd) hc, he, sendSecond, crossReply, ht.smul]

lemma bendCubic : w20.Band root r (-4.7*b)
    (filled u.h - jetStar - line u.h - half • pad (crossReply (sync u) (sync u))) := by
  apply (bandPad (g.replyCubic.restrict View.of_sub_all).of_slow).congr
  evt []
  rw [errorJet, pad_sub, pad_smul]

/-! ## Taylor for F

At the filled jet. Replace its increment by the line in the quadratic
term; in the linear term we need instead the second-order replacement
above. Its extra piece is exactly the back reaction.
-/

lemma mixedError : w20.Band root r (-4.7*b)
    (d2Star localF (filled u.h - jetStar) (filled u.h - jetStar) -
      mix localF (sync u) (sync u)) := by
  apply (((d2Band Lab.nest le_rfl g.slope Lab.rF g.move g.bend).grow (by price only)).add
    ((d2Band Lab.nest le_rfl g.slope Lab.rF g.bend g.straight).grow (by price only))).congr
  evt []
  funext x
  change _ = d2Star _ _ _ x - d2Star localF (line u.h) (line u.h) x
  simp only [d2Star, Pi.sub_apply, map_sub, sub_apply]
  abel

omit g [Ladder] in
lemma lineF (h : ℋ TenF) :
    Ev (dStar localF (line h) = varF h (scaleCoeff h)) :=
  dStar_F (varFreeze h (scaleCoeff h)) h

lemma cubic : w20.Band root r (-4*b)
    (law.F (gStar+u.h) - law.F gStar - varF u.h (scaleCoeff u.h) -
      half • crossF (sync u) (sync u)) := by
  have q := Lab.rF.expr.cubic g.nominal g.move (by price only)
  have l := dStar_band Lab.rF.grad g.bendCubic le_rfl g.slope
  have ht : K.Bd 0 half := K.const_bd _
  apply (((q.grow (by price only)).add (l.grow (by price only))).add
    ((g.mixedError.const_smul ht).grow (by price only))).germ
  intro x hx
  evt [g.mild.lawF_eq hx, lineF u.h, react_eq (crossReply (sync u) (sync u))] with he hv hr
  filter_upwards [he] with z he
  have hs : law.F gStar z = localF (jetStar z) := rfl
  simp only [crossF_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [← hr, hs, ← hv, ← he]
  simp only [d2Star, dStar, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_add, smul_sub]
  abel

lemma remainder (w : CrossRules engineV 1) (hcVar : today% varF_congr) : w20.Band root r (-4*b)
    (nonlinear u - half • crossF u u) := by
  have ht : K.Bd 0 half := K.const_bd _
  apply ((g.cubic.sub (g.varGap hcVar).band).sub
    (((g.crossGap w).const_smul ht).grow (by price only))).congr
  evt []
  funext x
  simp only [nonlinear, Pi.sub_apply, Pi.smul_apply, smul_sub]
  abel

/-! ## Clean output from a value bound

The engine's cost analysis gives a gain in the linearized acceleration
residual. Apply quadratic Taylor at nominal to pass to the actual metric's
residual. Thus the gauge quantity and Einstein residual are comparably
small by the rough constraint bound. Taylor again, and scale.
-/

lemma residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Inp ℝ → E} (hp : Rated φ)
    (hs : w55.Low (root/8) (-80*theta) (fun x => φ (jetStar x)))
    {c : ℝ} (hc : -2*b ≤ c) :
    w20.Bd c (fun x => φ ((law.freeze (gStar+u.h)).input (gStar+u.h) x)) ↔
    w20.Bd c (dStar φ (line u.h)) := by
  have d := compare_line (g.band.h.widen g.hi)
    (g.bend.mono (Nat.div_le_self ..) g.hi (by price only)) hp hs
  have a : w20.Bd c (fun x =>
      φ ((law.freeze (gStar+u.h)).input (gStar+u.h) x) - dStar φ (line u.h) x) := by
    intro x hx
    apply (d.bd.mono hc x hx).congr
    evt [g.mild.filled_eq hx] with he
    rw [he.self_of_nhds]
  exact ⟨fun h => (h.sub a).congr (.all (funext fun _ => sub_sub_cancel ..)),
    fun h => (a.add h).congr (.all (funext fun _ => sub_add_cancel ..))⟩

omit [Ladder] in
lemma linear (hcVar : today% varF_congr) (hf : w20.Bd (-1.97*b) (varF u.h u.M)) :
    w20.Bd (-1.97*b) (dStar localF (line u.h)) := by
  apply (hf.sub ((g.varGap hcVar).bd (-1.97*b))).congr
  evt [lineF u.h] with he
  rw [he]
  exact sub_sub_cancel ..

end Trial
end

public theorem feedback : Usually Feedback := by
  generic e =>
    have hcVar := demand% varF_congr
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    constructor
    · intro r u lo hi band bal
      exact Trial.remainder ⟨lo, hi, band, bal⟩ (demand% cross_bounds 1 one_pos).work hcVar
    intro u band bal hf
    have g : Trial 0.05 u :=
      ⟨by price only, le_rfl, band.grow (by price only), bal⟩
    have f := g.linear hcVar hf
    have f' : w20.Bd (-1.97*b) (law.F (gStar+u.h)) :=
      (g.residual Lab.rF Lab.starF (by price only)).mpr f
    have hcap : w20.Cap 1 (gStar+u.h) :=
      ((Lab.g.restrict Lab.nest).cap.mono (by price only)).add
        (band.h.cap.mono (by norm_num))
    have hbd : w20.Bd (-0.1*b) ((gStar+u.h) - gStar) := by
      simp only [add_sub_cancel_left]
      exact band.h.bd.mono (by price only)
    obtain ⟨c, ein⟩ := (demand% constraint_bd) hcap hbd f'
    have gau := (g.residual Lab.rC Lab.starC (by price only)).mp c
    have einLin := (g.residual Lab.rEin Lab.starEin (by price only)).mp ein
    have w : Washed (-(uBudget - 0.061)) u.h :=
      ⟨band.h, f.mono (by price only), gau.mono (by price only), einLin.mono (by price only)⟩
    apply washed_zero_iff.mp
    simpa only [add_neg_cancel] using w.smul (K.pow_mag (uBudget - 0.061)).bd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine
