module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineLawGround -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Proof of the law kit, including arc tests

Continuing LawGround. Here:

* `Rough` (the rough near-nominal regime): preservation of agreement,
  acceleration band bound, first variations computed;
* local plots and first coefficients (`Near`: jet curve near
  nominal at a point; chain lemma uses tiny parameters);
* plot regularity through the probe circuit;
* identification of first coefficients;
* kit.

Plots go through the same staging as in LawGround. For identifying first
coefficients, use exact commutations as much as possible: a first coefficient
is a weighted sum, hence commutes with derivatives and with channel maps (in
the regularity regime here). Thus, apart from an elementary chain rule on bounded
plots of jet values, we can reason with such coefficients much as with actual
variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Tactic.Generic

-- begin internal

namespace JetEst
open scoped Price
open ER
open ER.Inp hiding p q r

open Lab (tf)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Regime of the closing comparisons

The rough band regime is comfortably enough for re-centering any
jet estimate. We collect estimates in it, including preservation of
`Agrees`: exact echo followed by a Null comparison.
-/

section
open Filter Topology

variable [Epoch] [Lab] {h h' v : ℋ TenF} {r : ℝ} {x : ℋ (X 4)}
variable {τ : RefTime}

private lemma compare_reg : (τ.view w20).Reg 0 := by
  -- As in LF-extension calculation of Part V.
  rcases τ with ⟨past, _⟩
  cases past
  · simpa [RefTime.view, View.restrict, RefTime.has] using Lab.reg20
  · simpa [RefTime.view, View.restrict, RefTime.has, View.past] using Lab.reg20.past

private lemma agreesNull (hh : w20.Cap 1.01 h)
    (hh' : w20.Cap 1.01 (shift τ.seconds h')) (he : τ.Agrees w20 h h') :
    (τ.view w20).Null (h - shift τ.seconds h') :=
  (compare_reg.mono (by norm_num)).null ((hh.sub hh').restrict View.restrict_sub)
    (fun c => (View.bd_bare (d := τ.view w20)).mpr fun x hx => he x hx.1 hx.2 c)

abbrev Rough (h : ℋ TenF) : Prop := w20.Band 0 1.01 (-10) h

omit [Lab] in
lemma Rough.mild (hh : Rough h) : Mild (-7) h :=
  ⟨(hh 2).grow (by price only), by norm_num⟩

lemma Rough.shift (hh : Rough h) (τ : RefTime) : Rough (shift τ.seconds h) :=
  echoBand τ.epochs hh

omit [Lab] in
private lemma agrees_of_null {S : View K (X 4)} {a b v : ℋ (X 4 → E)}
    (hn : (τ.view S).bare.Null (a-v)) (he : Ev (shift τ.seconds b = v)) :
    τ.Agrees S a b :=
  fun _ hx hp => (neglVal hn ⟨hx, hp⟩).congr
    (he.mono fun he => congrArg (_ - ·) (congrFun he.symm _))

variable [Ladder]

lemma changes_agrees (hh : Rough h) (hh' : Rough h') (he : τ.Agrees w20 h h') :
    τ.Agrees allV (changes h) (changes h') := by
  have hs := hh'.shift τ
  exact agrees_of_null
    ((Port.full.view τ).changesDiff hh.mild hs.mild (agreesNull hh.cap hs.cap he))
    ((echo τ.epochs).mono fun e => e.changes h')

lemma linChanges_agrees (hh : w20.Cap 1.01 h) (hh' : w20.Cap 1.01 h')
    (he : τ.Agrees w20 h h') : τ.Agrees allV (linChanges h) (linChanges h') := by
  obtain ⟨c, hh⟩ := hh
  obtain ⟨c', hh'⟩ := hh'
  have hs := echoBand τ.epochs hh'
  exact agrees_of_null
    ((Port.full.view τ).linDiff ((hh.grow (le_max_left c c')) 2)
      ((hs.grow (le_max_right c c')) 2) (agreesNull hh.cap hs.cap he))
    ((echo τ.epochs).mono fun e => e.lin h')

lemma filled_close (hh : w20.Band 0 r (-10) h) (hr : r ≤ 1.01) :
    w20.Band 0 r (-6) (filled h - jetStar) :=
  (filled_band (y := -7) ((hh.trade (0+2)).grow (by price only [hr])) (by norm_num)).grow
    (by price only)

lemma filled_ready (hh : w20.Band 0 r (-10) h) (hr : eps0 ≤ r) (hr' : r ≤ 1.01) :
    Ready (work 20) 0 r (filled h) :=
  (Lab.star20.mono (Nat.zero_le _) (by price only [hr])).step (filled_close hh hr') (by norm_num)

lemma Rough.ready (hh : Rough h) : Ready (work 20) 0 1.01 (filled h) :=
  filled_ready hh (by price only) le_rfl

lemma lawF_band (hh : w20.Band 0 r (-10) h) (hr : eps0 ≤ r) (hr' : r ≤ 1.01) :
    w20.Band 0 r 1 (law.F (gStar+h)) :=
  ((Lab.rF.expr.band (filled_ready hh hr hr')).grow (by price only)).germ
    fun _ hx => (Rough.mild (hh.widen hr')).lawF_eq hx

lemma lawF_agrees (hh : Rough h) (hh' : Rough h') (he : τ.Agrees w20 h h') :
    τ.Agrees w20 (law.F (gStar+h)) (law.F (gStar+h')) := by
  have hs := hh'.shift τ
  have hn := (Port.full.view τ).filledDiff hh.mild hs.mild
    (agreesNull hh.cap hs.cap he)
  intro x hx hp
  have ha := Lab.rF.expr.diff_negl (hs.ready.at_point x hx) (neglVal hn ⟨hx, hp⟩)
  apply ha.congr
  evt [hh.mild.lawF_eq hx, hs.mild.lawF_eq hx, echo τ.epochs] with he he' e
  exact congrArg₂ (· - ·) he.self_of_nhds
    (he'.self_of_nhds.trans (congrFun (e.lawF h').symm x))

/-! ## Linearization also at the filled jet

Here dSend on that jet is just the law's linC (on the working region).
Thus the dReply computes the variable f-slot.
-/

omit [Ladder] in
lemma varPre (g v : ℋ TenF) : Ev (law.varPre g v = slots (drive v) 0) := by
  evt [tf.now] with ht
  have hl : (law.pre g).lam = 0 := ht.freeze_lam g
  rw [Law.varPre, hl, ht.cap_zero, ht.ia]
  simp only [Pi.zero_apply, mul_zero, zero_mul]
  rfl

omit [Epoch] [Lab] [Ladder] in
private lemma varC_replace (s t : Frozen) (f g v : TenF) (x : X 4) :
    s.varC g t v x = ({s with f} : Frozen).varC g t v x := by rfl

lemma Rough.var (hh : Rough h) (v : ℋ TenF) :
    Ev (law.varFreeze (gStar+h) v = slots (drive v) (dReply (filled h) v)) := by
  have he : Ev (Set.EqOn (law.linC (gStar+h) v) (dSend (filled h) v) readPatch) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [hh.mild.filled_eq (Lab.patch20 x hx).1, varPre (gStar+h) v] with he hp
    rw [Law.linC, hp, dSend, ← he.self_of_nhds]
    exact varC_replace _ _ (law.freeze (gStar+h)).f ..
  evt [tf.now, tf.ic.exact, he, varPre (gStar+h) v] with ht hi he hp
  rw [Law.varFreeze, hp, hi.congr he, ht.cap_zero, Pi.zero_apply, zero_sub]
  rfl

lemma Rough.linF_eq (hh : Rough h) (v : ℋ TenF) (hx : w20.has x) :
    Ev ((fun z => fderiv ℝ localF (filled h z) (tangent (filled h) v z)) =ᶠ[𝓝 x]
      law.linF (gStar+h) v) := by
  evt [hh.mild.filled_eq hx, hh.ready.goodNear hx, hh.var v] with he hg hv
  filter_upwards [he, hg] with z he hg
  rw [fderiv_localF hg, ← he, Law.linF, hv]
  rfl

lemma Rough.linF_cap (hh : Rough h) (hv : w20.Cap r v) :
    w20.Cap (max r 1.01) (law.linF (gStar+h) v) := by
  obtain ⟨_, hv⟩ := hv
  have t : w20.Cap r (tangent (filled h) v) :=
    (launch_band (hv.trade (0+2)) (dReply_band hh.ready (hv 2))).cap
  apply ((t.mono (le_max_left r 1.01)).apply
    ((Lab.rF.grad.band hh.ready).cap.mono (le_max_right ..))).germ
  exact fun _ hx => hh.linF_eq v hx

lemma Rough.varData (hh : Rough h) (hv : w20.Cap r v) :
    allV.Cap 0 (law.varFreeze (gStar+h) v).data := by
  obtain ⟨_, hv⟩ := hv
  apply (slots_loss (hv 2).bd (dReply_band hh.ready (hv 2))).cap.congr
  evt [hh.var v] with he
  rw [he]

end

/-! ## Local expressions on plots

All our jets stay in a tiny neighborhood of nominal.
There is a symbol bound for any regular expression on jet space there,
so we can evaluate on plots.
-/

section Local

variable [Epoch]

structure Near (j : ℋ (ℝ → Inp ℝ)) (u : ℋ (Inp ℝ)) : Prop where
  plot : K.Plot .arc j
  base : Value u
  diff (t : ℋ ℝ) : K.Bd 0 t → K.Bd (-6) (j t - u)

namespace Near

variable {j : ℋ (ℝ → Inp ℝ)} {u : ℋ (Inp ℝ)} (hj : Near j u)

include hj

lemma val {t : ℋ ℝ} (ht : K.Bd 0 t) : Value (j t) :=
  hj.base.step (hj.diff t ht) (by norm_num)

lemma through [FiniteDimensional ℝ E] {f : Inp ℝ → E} (hf : VReg f) :
    K.Plot .arc (fun t => f (j t)) := by
  obtain ⟨N, h⟩ := hf.sym (E := Inp ℝ)
  have s (y : ℋ (Inp ℝ)) (hy : K.Fine 0 (y-u)) : K.Sym 0 (inLoss*N) f y := by
    obtain ⟨e, he, hd⟩ := hy.exists_bd
    have v := hj.base.step hd (neg_lt_zero.mpr he)
    have size := ((K.const_bd (1 : ℝ)).mono inLoss_pos.le).dom
    have power [Cur] : K.val ^ (inLoss*N) = (K.val ^ inLoss)^N := Real.rpow_mul_natCast K.pos.le ..
    simp only [Scale.Sym, Real.rpow_zero, power]
    refine h (p := fun z => z) ⟨size, (Gauge.Drift.id.mono size).sym v.bd.dom, ?_, v.cv⟩
    obtain ⟨_, cv, _⟩ := v.cv
    exact (Gauge.Drift.id.clm metricCLM).sym cv.dom.of_ordinary
  exact K.plot_eval (fs := fun _ => f) (fun _ _ => s)
    (fun y hy => .const_bd (.of_dom (s y hy).val))
    (hj.plot.sub (.const_bd hj.base.bd))
    (fun t ht => (hj.diff t ht).fine (by norm_num))

end Near

/-- Chain rule at the base: identifying first coefficient in powers.
Compare at small parameters. -/
lemma Near.chain [Ladder] [FiniteDimensional ℝ E] {j : ℋ (ℝ → Inp ℝ)} {s v : ℋ (Inp ℝ)}
    (hj : Near j s)
    (h1 : K.Negl (K.pcoeff .arc j 1 - v))
    {f : Inp ℝ → E} (hf : Rated f) :
    K.Negl (K.pcoeff .arc (fun t => f (j t)) 1 - fderiv ℝ f (j 0) v) := by
  apply (hj.through hf.expr.vreg).pcoeff_one_of_linear (-1) 1
  intro r hr
  let t : ℋ ℝ := K.val ^ r
  have hr' : r ≤ 0 := by price only [hr]
  have ht : K.Bd r t := (K.pow_mag _).bd
  have dx := hj.plot.lip (fun _ h => (hj.val h).bd)
    (ht.mono hr') .zero (ht.sub .zero)
  have lin : K.Bd (inLoss+2*r) (j t - j 0 - t • v) := by
    have l := hj.plot.linear (fun _ h => (hj.val h).bd) ht hr'
    apply (l.add ((ht.smul (h1 (inLoss+r))).mono (by price only))).congr
    evt []
    rw [smul_sub, sub_add_sub_cancel]
  have q := hf.expr.quad_bd (hj.val .zero) dx (by price only [hr])
  apply ((q.mono (by price only)).add
    (((hf.grad.bd (hj.val .zero)).clm_apply lin).mono (by price only))).congr
  evt []
  dsimp only [t]; rw [map_sub _ (_ - _), sub_add_sub_cancel, map_smul]

end Local

/-! ## Passing through a reading

Plot detection after finite linear combinations pulls back to the
inputs. All coefficients also commute with the reading, exactly.
-/

local notation "pc(" t ")" => (K.pcoeff PlotKind.arc t 1)

section FIR

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma readSum {T : ℝ} {W : Set (X 4)} {R : (X 4 → E) → X 4 → F}
    (h : ExactFIR T W R) {ι : Type} (s : Finset ι)
    (r : ι → ℝ) {f : ι → X 4 → E} (hc : ∀ i ∈ s, ContinuousOn (f i) W) :
    ContinuousOn (∑ i ∈ s, r i • f i) W ∧
      R (∑ i ∈ s, r i • f i) = ∑ i ∈ s, r i • R (f i) := by
  refine sum_induction₂ (fun g v => ContinuousOn g W ∧ R g = v)
    ?_ ⟨continuousOn_const, h.zero⟩ (fun i hi => ⟨(hc i hi).const_smul _, h.smul ..⟩)
  rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a.add b, h.add a b⟩

variable [Epoch]
  {R : ℋ ((X 4 → E) → X 4 → F)}
  {f : ℋ (ℝ → X 4 → E)}
  (hr : FIR K Δ readPatch R)
  (hc : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (ContinuousOn (f t) readPatch))
include hr hc

lemma readPlot [Lab] (hp : w20.Plot .arc f) :
    allV.Plot .arc (fun t => R (f t)) := by
  intro x hx
  apply PowerBall.Plot.normed
  have hp' : patchV.Plot .arc f := hp.mono fun x hx => (Lab.patch20 x hx).1
  refine PowerBall.plot_of_control (.ev (· ∈ readPatch))
    (fun y t => f t y) hp' (fun b => ⟨b, ?_⟩)
  intro n t r ht _ hw
  have hb : patchV.Bd b (∑ i, r i • f (t i)) := by
    refine View.bd_of.mpr fun y hy => ?_
    simpa only [Finset.sum_apply] using! hw y hy
  refine (View.bd_bare.mp (hr.band (samples allV) hb).bd x hx).congr ?_
  have c : Ev (∀ i, ContinuousOn (f (t i)) readPatch) :=
    Filter.eventually_all.mpr fun i => hc _ (ht i)
  evt [hr.exact, c] with he c
  rw [(readSum he _ _ (fun i _ => c i)).2, Finset.sum_apply]
  rfl

lemma readCoeff :
    Ev (ContinuousOn pc(f) readPatch ∧ R pc(f) = pc(fun t => R (f t))) := by
  have c : Ev (∀ t ∈ K.plotNodes, ContinuousOn (f t) readPatch) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
      hc _ (Scale.plotNodes_dom (m := .arc) ht)
  evt [hr.exact, c] with he c
  exact readSum he _ _ c

end FIR

/-! ## Plot regularity of the law -/

variable [Epoch] [Lab]
  {h f : ℋ (ℝ → TenF)}

structure InputPlot (h : ℋ (ℝ → TenF)) : Prop where
  plot : w20.Plot .arc h
  cap (t : ℋ ℝ) : K.Bd 0 t → w20.Cap 1.01 (h t)

namespace InputPlot

variable (hh : InputPlot h)
include hh

lemma cont (t : ℋ ℝ) (ht : K.Bd 0 t) : Ev (ContinuousOn (h t) readPatch) := by
  obtain ⟨_, hb⟩ := hh.cap t ht
  exact patchCont hb.low

lemma drivePlot : allV.Plot .arc (fun t => drive (h t)) :=
  readPlot driveFIR hh.cont hh.plot

lemma launchPlot (hf : allV.Plot .arc f) :
    w20.Plot .arc (fun t => launch (h t) (f t)) := by
  have a : w20.Plot .arc (fun t => drive (h t)) :=
    hh.drivePlot.mono fun x hx => (View.of_sub_all x hx).1
  have ca (t : ℋ ℝ) (ht : K.Bd 0 t) : w20.Cap 0 (drive (h t)) := by
    obtain ⟨_, hb⟩ := hh.cap t ht
    exact (drive_band hb.bd).cap.restrict View.of_sub_all
  have sat : Sat w20.has := .ev _
  have hd := hh.plot.pds hh.cap sat (Lab.reg20.mono (by norm_num))
  intro x hx
  refine .pi ?_
  intro i
  cases i with
  | g i => exact (hh.plot x hx).eval i
  | p k i => exact (hd [k] x hx).eval i
  | q k l i => exact (hd [k, l] x hx).eval i
  | data i =>
    cases i with
    | a i => exact (a x hx).eval i
    | da k i => exact (a.pds ca sat Lab.reg20 [k] x hx).eval i
    | lam => exact .zero
    | f i => exact (hf x (View.of_sub_all x hx).1).eval i

variable [Ladder]

lemma probePlot (hf : allV.Plot .arc f) :
    w20.Plot .arc (fun t => probe (h t) (f t)) :=
  fun x hx => .add (.const_bd (Lab.star20.at_point x hx).bd) (hh.launchPlot hf x hx)

lemma lin : allV.Plot .arc (fun t => linChanges (h t)) := by
  have p : w20.Plot .arc (fun t => dSend jetStar (h t)) := by
    intro x hx
    have v := Lab.star20.at_point x hx
    exact ((hh.launchPlot .zero x hx).clm (Lab.rC.grad.bd v).modt).congr fun t _ =>
      v.good.mono fun hj => (dSend_eq hj ..).symm
  have c (t : ℋ ℝ) (ht : K.Bd 0 t) : Ev (ContinuousOn (dSend jetStar (h t)) readPatch) := by
    obtain ⟨_, hb⟩ := hh.cap t ht
    exact patchCont (dSend_low Lab.star20 (hb 2))
  exact hh.drivePlot.prodMk (readPlot tapFIR c p)

end InputPlot

variable [Ladder]

structure RoughPlot (h : ℋ (ℝ → TenF)) : Prop where
  plot : w20.Plot .arc h
  rough (t : ℋ ℝ) : K.Bd 0 t → Rough (h t)

variable {x : ℋ (X 4)}

namespace RoughPlot

variable (hh : RoughPlot h)
include hh

omit [Lab] [Ladder] in
lemma input : InputPlot h := ⟨hh.plot, fun t ht => (hh.rough t ht).cap⟩

lemma probeNear (hx : w20.has x) :
    Near (fun t => probe (h t) 0 x) (jetStar x) where
  plot := hh.input.probePlot .zero x hx
  base := Lab.star20.at_point x hx
  diff t ht := ((hh.rough t ht).mild.probeBd hx).mono (by norm_num)

lemma replyPlot : allV.Plot .arc (fun t => reply (h t)) := by
  have s : w20.Plot .arc (fun t => send (h t)) := fun x hx =>
    ((hh.probeNear hx).through vreg_localC).sub (.const_bd (Lab.rC.expr.bd (Lab.star20.at_point x hx)))
  unfold reply
  exact readPlot tapFIR (fun t ht => (hh.rough t ht).mild.send_cont) s

lemma changesPlot : allV.Plot .arc (fun t => changes (h t)) :=
  (hh.input.drivePlot.prodMk hh.replyPlot).congr fun t ht x _ =>
    (hh.rough t ht).mild.changes_eq.mono fun e => congrFun e.symm x

lemma filledNear (hx : w20.has x) :
    Near (fun t => filled (h t) x) (jetStar x) where
  plot := hh.input.probePlot hh.replyPlot x hx
  base := Lab.star20.at_point x hx
  diff t ht := (filled_close (hh.rough t ht) le_rfl).bd.of_val x hx

lemma lawFPlot : w20.Plot .arc (fun t => law.F (gStar + h t)) :=
  fun _ hx => ((hh.filledNear hx).through vreg_localF).congr fun t ht =>
    ((hh.rough t ht).mild.lawF_eq hx).mono fun e => e.self_of_nhds

end RoughPlot

/-! ## First coefficients -/

section Const
omit [Lab] [Ladder] [Epoch]
variable [Cur] {A : Type} [AddCommGroup A] [Module ℝ A]

lemma pcAdd (a : A) (v : ℝ → A) : pc(fun t => a + v t) = pc(v) := by
  rw [Scale.pcoeff_add, Scale.pcoeff_const, ite_eq_right one_ne_zero, zero_add]

lemma pcSub (v : ℝ → A) (a : A) : pc(fun t => v t - a) = pc(v) := by
  rw [Scale.pcoeff_sub, Scale.pcoeff_const, ite_eq_right one_ne_zero, sub_zero]

end Const

omit [Lab] [Ladder] [Epoch] in
-- Use without expected type; avoid matching defeq jets with metavariables.
lemma pcEval {ι : Type} {u : ℋ (ι → ℝ)} {q : ℋ (ℝ → ι → ℝ)} (i : ι) (e : Ev (u = pc(q))) :
    Ev (pc(fun t => q t i) = u i) :=
  e.mono fun e => ((congrFun e i).trans (K.pcoeff_apply ..)).symm

namespace RoughPlot

variable (hh : RoughPlot h)
include hh

omit [Ladder] in
lemma pcDrive : Ev (pc(fun t => drive (h t)) = drive pc(h)) :=
  (readCoeff driveFIR hh.input.cont).mono fun e => e.2.symm

omit [Ladder] in
lemma pcProbe (hx : w20.has x) (f : ℋ (ℝ → TenF)) :
    Ev (pc(fun t => probe (h t) (f t) x) = launch pc(h) pc(f) x) := by
  simp only [probe, Pi.add_apply, pcAdd]
  have hd (w) := Scale.pds_pcoeff (m := .arc)
    (fun t ht => (hh.rough t ht).uc x hx) 1 w le_top
  have ad (w) : Ev (pds w (drive pc(h)) x = pc(fun t => pds w (drive (h t)) x)) := by
    evt [hh.pcDrive, Scale.pds_pcoeff (m := .arc) (f := fun t => drive (h t))
      (fun t ht => (drive_band (hh.rough t ht).bd).uc x (View.of_sub_all x hx).1) 1 w le_top]
      with ha hd
    rw [← ha, hd]
  suffices s : Ev (∀ i, pc(fun t => launch (h t) (f t) x i) = launch pc(h) pc(f) x i) by
    evt [s] with s
    exact funext fun i => (K.pcoeff_apply ..).trans (s i)
  refine Filter.eventually_all.mpr ?_
  intro i
  cases i with
  | g i => exact (pcEval i (hd []) :)
  | p k i => exact (pcEval i (hd [k]) :)
  | q k l i => exact (pcEval i (hd [k, l]) :)
  | data i =>
    cases i with
    | a i => exact (pcEval i (ad []) :)
    | da k i => exact (pcEval i (ad [k]) :)
    | lam => exact Ev.all (K.pcoeff_zero ..)
    | f i => exact (pcEval i (.all (K.pcoeff_apply _ _ f x)) :)

end RoughPlot

/-- Given an arc h with expected first coefficient on the past.
The identification propagates through each step of staging. -/
structure Test (h : ℋ (ℝ → TenF)) (v : ℋ TenF) (R : ℋ ℝ) (r : ℝ) : Prop where
  input : RoughPlot h
  cap : w20.Cap r v
  modt : K.Modt R
  coeff : w20.past.Null (pc(h) - R • v)

namespace Test

variable {v : ℋ TenF} {R : ℋ ℝ} {r : ℝ} (s : Test h v R r)
include s

omit [Lab] [Ladder] in
lemma base : Rough (h 0) := s.input.rough _ .zero

omit [Ladder] in
lemma probeCoeff {w : ℋ TenF} (hx : w20.past.has x) (hf : w20.past.Null (pc(f) - R • w)) :
    K.Negl (pc(fun t => probe (h t) (f t) x) - R • launch v w x) := by
  have hh : Rough pc(h) := View.Band.pcoeff (m := .arc) s.input.rough 1
  obtain ⟨_, hv⟩ : w20.Cap r (R • v) := s.cap.const_smul s.modt
  apply (neglVal (Port.full.past.launchDiff (hh.mild.low.grow (le_max_left ..))
    ((hv 2).grow (le_max_right ..)) s.coeff hf) hx).congr
  evt [s.input.pcProbe hx.1 f, launch_smul R v w] with he hl
  rw [he, hl]
  rfl

-- To compute pc(send), we first only need the probes with zero
-- f-slot increment. Yet dSend is insensitive to that slot even in
-- its jet argument (by defeq), so we get the formula at the filled
-- probe. This coefficient passes through the reading, allowing us to
-- go back through the probe argument now with the actual slot.

lemma sendCoeff (hx : w20.past.has x) :
    K.Negl (pc(fun t => send (h t)) x - R • dSend (filled (h 0)) v x) := by
  have n := s.input.probeNear hx.1
  have hp := s.probeCoeff (w := 0) (f := fun _ => 0) hx
    (by simp only [Scale.pcoeff_zero, smul_zero, sub_self]; exact .zero)
  apply (n.chain hp Lab.rC).congr
  evt [(s.base.mild.value hx.1).good] with hj
  rw [map_smul, ← dSend_eq hj, Scale.pcoeff_apply]
  simp only [send, pcSub]
  rfl

lemma replyCoeff : allV.past.Null (pc(fun t => reply (h t)) - R • dReply (filled (h 0)) v) := by
  have ha := readCoeff tapFIR (f := fun t => send (h t))
    fun t ht => (s.input.rough t ht).mild.send_cont
  have hb : Ev (ContinuousOn (R • dSend (filled (h 0)) v) readPatch) := by
    obtain ⟨_, hv⟩ := s.cap
    exact (patchCont (dSend_low s.base.ready (hv 2))).mono fun c => c.const_smul _
  apply (Port.full.past.tapDiff (ha.mono And.left) hb (fun _ hx => s.sendCoeff hx)).congr
  evt [ha, tapFIR.exact] with ha ht
  rw [ha.2, ht.smul]
  rfl

lemma lawFCoeff (hx : w20.past.has x) :
    K.Negl (pc(fun t => law.F (gStar+h t)) x - R • law.linF (gStar+h 0) v x) := by
  have n := s.input.filledNear hx.1
  have hp : K.Negl (pc(fun t => filled (h t) x) - R • tangent (filled (h 0)) v x) :=
    s.probeCoeff hx (s.replyCoeff.restrict Port.full.past.whole)
  apply (n.chain hp Lab.rF).congr
  have he := Scale.pcoeff_congr (m := .arc)
    (f := fun t => localF (filled (h t) x))
    (g := fun t => law.F (gStar+h t) x)
    (fun t ht => ((s.input.rough t ht).mild.lawF_eq hx.1).mono fun e => e.self_of_nhds)
  evt [he, s.base.linF_eq v hx.1] with he hl
  rw [he, Scale.pcoeff_apply, map_smul, ← hl.self_of_nhds]

lemma lawF :
    w20.past.Null (pc(fun t => law.F (gStar+h t)) - R • law.linF (gStar+h 0) v) := by
  have ca : w20.Cap 1.01 pc(fun t => law.F (gStar+h t)) :=
    (View.Band.pcoeff (m := .arc) (f := fun t => law.F (gStar+h t))
      (fun t ht => lawF_band (s.input.rough t ht) (by price only) le_rfl) 1).cap
  have cb := s.base.linF_cap s.cap
  have c := (ca.mono (le_max_right ..)).sub (cb.const_smul s.modt)
  have reg := Lab.reg20.past
  apply (reg.mono (le_trans (by norm_num) (le_max_right r 1.01))).null
    (c.restrict Port.full.past.work)
  exact fun b => View.bd_bare.mpr fun _ hx => s.lawFCoeff hx b

end Test

/-! ## Packaging -/

lemma linChangesKit : LinChangesKit where
  rough hh := (linChanges_band (hh 2)).grow (by price only)
  band hh := (linChanges_band hh).grow (by price only)
  add hh hh' := by
    obtain ⟨_, hh⟩ := hh
    obtain ⟨_, hh'⟩ := hh'
    exact linChanges_add (hh 2) (hh' 2)
  smul _ _ := linChanges_smul ..
  agrees := linChanges_agrees
  plot hh hp := InputPlot.lin ⟨hp, hh⟩

lemma changesKit : ChangesKit where
  lam := tf.now.mono fun h => h.freeze_lam
  zero := by
    evt []
    funext x
    simp only [changes, add_zero, frozenStar, sub_self]
    rfl
  rough hh hy := (Mild.changes_band ⟨hh 2, by price only [hy]⟩).grow (by price only)
  band hh hy := (Mild.changes_band ⟨hh, by price only [hy]⟩).grow (by price only)
  quadratic hh hy := (Mild.quadratic ⟨hh 2, by price only [hy]⟩).grow (by price only)
  agrees := changes_agrees
  plot hh hp := RoughPlot.changesPlot ⟨hp, hh⟩
  patch hh hh' := Port.patch.changesDiff (Rough.mild hh) (Rough.mild hh')

lemma lawFKit : LawFKit where
  rough := lawF_band
  agrees := lawF_agrees
  plot hh hp := RoughPlot.lawFPlot ⟨hp, hh⟩

lemma lawArcKit : LawArcKit where
  data {y} {_} hg hy := by
    simpa only [add_sub_cancel] using
      (Mild.data_band ⟨hg 2, by price only [hy]⟩).grow (show _ ≤ y+3 by price only)
  varData hg hh := by simpa only [add_sub_cancel] using Rough.varData hg hh
  freeze hg hg' he := by
    have h := changesKit.patch hg hg' (by simpa only [sub_sub_sub_cancel_right])
    simpa only [changes, add_sub_cancel, Pi.sub_apply, Prod.mk_sub_mk,
      sub_sub_sub_cancel_right] using! And.intro h.fst h.snd
  F_arc {G v R r} hG hp hv hR h1 := by
    have hs : w20.Plot .arc (fun _ => gStar) := fun x hx =>
      .const_bd (Lab.g.bd.of_val x (Lab.nest x hx).1)
    have s : Test (fun t => G t - gStar) v R r :=
      ⟨⟨hp.sub hs, hG⟩, hv, hR, by simpa only [pcSub]⟩
    simpa only [add_sub_cancel] using s.lawF

end JetEst

-- end internal

open JetEst -- internal

/-- Regularity of the tuned feedback law, as in LawKit. -/
public theorem lawKit : Usually LawKit := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    exact ⟨changesKit, linChangesKit, lawFKit, lawArcKit⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
