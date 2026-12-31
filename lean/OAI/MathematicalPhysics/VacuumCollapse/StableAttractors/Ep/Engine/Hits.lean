module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.StepKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineBlind
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineAngle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineSilence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineCross
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.WKB
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# No second long launch

EHits tests, on a spot where a long-duration launch is at stake.
We test a Hessian interaction at such an entry phase.

Peeling replaces one factor by waves of transverse covectors.
The test on the remaining factor thus becomes a test at an
elliptic sum phase. Even if admitting its own cascades, this factor
can't respond: it obeys a local wave equation. If it was itself
peeled (so not presumed to satisfy a PDE), peel it too; this case is
three-wave exclusion.

We include the readings and the feedback via the constraint in
this calculation. The location property of the peeled factor
protects even spots with exceptionally fast geometry or resonant
incidence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Epoch Tactic.Generic
open Fourth Fourth.WTest ER
open JetEst hiding rate
open ER.Inp hiding p q r
open scoped Filter Topology

private abbrev G [Epoch] [Cur] := tensor gStar
local notation "σ" => (bendRadius)
private abbrev peels [Epoch] := PeelWave 1.025
private abbrev entry [Epoch] := EntryWave 1.04

-- `today%` takes a typical conclusion as our epoch's hypothesis.

private class Run [Epoch] : Prop extends Lab, Ladder where
  area : Scope (work 20) 1
  bends : BendZones
  blind : today% peel_blind
  angle : today% entry_angle

private lemma run : Usually Run := by
  generic e =>
    have h : Lab := demand% Lab.usually
    exact {
      toLab := h
      toLadder := demand% ladder
      area := ⟨Lab.wedge20, Lab.nest, demand% variationBounds _ zero_lt_one, zero_lt_one⟩
      bends := demand% bendZones
      blind := fun h => (demand% peel_blind) h
      angle := fun h => (demand% entry_angle) h
    }

section
open scoped Price VDom VPrice
variable [Epoch] [Run]
variable {u : ℋ XState} {v f : ℋ TenF} {x : ℋ (X 4)}
variable {φ ψ : ℋ (X 4 → ℝ)}

/-! ## Metric and jet rates -/

omit [Run] in
private lemma inv_star [Cur] (y : X 4) : unpack (jetStar y).u = (G y).inv :=
  invTen_unpack _

private lemma metric (h : ClearIn x) : SlowMetric x G := by
  intro i j
  simp_rw [← inv_star, unpack]
  exact (Spot.spot_band h vreg_u).eval _

private lemma duo (h : ClearIn x) (hf : entry x φ) (hg : peels x ψ) :
    Duo x G φ ψ :=
  ⟨metric h, .all (fun _ => Mat.Symm.inv (unpack_swap _)), hf.1, hg.1, Run.angle hf hg⟩

private lemma jet_cap (hu : engineV.Cap 1 u) : w20.Cap 1 (varJet u.h u.M) := by
  obtain ⟨_, hu⟩ := hu.band root
  exact (Run.area.through hu zero_le_one).cap

private lemma jet_tame (h : ClearIn x) (hu : engineV.Cap 1 u) :
    Tame x (varJet u.h u.M) :=
  ⟨_, (jet_cap hu).restrict (h.spot_sub_work Lab.inside)⟩

private lemma spot_smooth (h : ClearIn x) (hu : w20.Cap 1 v) : Smooth x v :=
  (hu.restrict (h.spot_sub_work Lab.inside)).uc

private lemma settings_amp (x : ℋ (X 4)) (hu : engineV.Cap 1 u) :
    Amp x (varFreeze u.h u.M).data := by
  obtain ⟨_, hu⟩ := hu.band 2
  have k := Run.area.data hu.h.low hu.M
  exact ((k.widen ampRate_pos.le).restrict View.of_sub_all).cap

/-! ## Principal wave equation for the unpeeled input -/

private def lowerJet [Cur] (u : XState) (y : X 4) : Inp ℝ :=
  Inp.mk (u.h y) (grad4 u.h y) 0 ((varFreeze u.h u.M).data y)

omit [Run] in
private lemma principal_ident [Cur] (u : XState) (i : IdS) (y : X 4)
    (hc : CAt 2 u.h y) (hg : (jetStar y).Good) :
    principal G (fun z => u.h z i) y =
      (G y).inv 0 0 * ((varF u.h u.M y i : ℂ) - dStar localF (lowerJet u) y i) := by
  let j := jetStar y
  have jet : varJet u.h u.M y = lowerJet u y + mk 0 0 (hes4 u.h y) 0 := by
    funext l
    cases l with
    | q => exact (zero_add _).symm
    | _ => exact (add_zero _).symm
  have inj : unpack j.u 0 0 * j.r = 1 := mul_inv_cancel₀ hg.2
  have e : Raw.wave j.u (hes4 u.h y) i =
      (G y).inv 0 0 * (varF u.h u.M y i - dStar localF (lowerJet u) y i) := by
    rw [← inv_star, dStar, fderiv_localF hg]
    change _ = unpack j.u 0 0 * (j.linF j.u j.r (varJet u.h u.M y) i -
      j.linF j.u j.r (lowerJet u y) i)
    rw [jet, linF_add_q, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, inj, one_mul]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← e]
  have dd (a b) : pd a (pd b (fun z => u.h z i)) y = hes4 u.h y a b i :=
    pds_apply [a, b] hc i
  simp only [WTest.principal, pd_ofReal, dd, ← inv_star, Raw.wave, Complex.ofReal_sum,
    Complex.ofReal_mul, j]

/-- At a noncharacteristic test phase, the principal equation
gives quietness: settings are slow, the residual is slow, and
lower jet entries cost ≤ one differentiation. -/
private lemma nonchar_jet (h : ClearIn x)
    {m d : ℝ} (hp : Nonchar x G φ m d)
    (hu : engineV.Cap 1 u) (hv : Amp x (varF u.h u.M)) :
    ∀ i, Quiet x φ (fun y => varJet u.h u.M y i) := by
  have data (i) : Quiet x φ (fun y => (varFreeze u.h u.M).data y i) :=
    hp.quiet_amp ((settings_amp x hu).cap.eval i).complex
  have s := spot_smooth h hu.h
  have t (i) : Tame x (fun y => Complex.ofReal (u.h y i)) :=
    ⟨_, ((hu.h.restrict (h.spot_sub_work Lab.inside)).eval i).complex⟩
  refine Quiet.input s (hp.quiet _ t ?_) data
  intro c hc i
  have lo (a) : Mic x φ (c + m) (fun y => lowerJet u y a) := by
    cases a with
    | g j => exact (hc j).mono (le_add_of_nonneg_right (ampRate_pos.trans hp.freq.lt).le)
    | p k j => exact (hc j).eval_pd hp.freq s k
    | q =>
      change Mic x φ (c + m) (fun _ => Complex.ofReal 0)
      rw [Complex.ofReal_zero]
      exact .zero
    | data j => exact (data j).mic
  have rhs : Mic x φ (c + m) (fun y => varF u.h u.M y i) :=
    (hp.quiet_amp (hv.cap.eval i).complex).mic
  have lower : Mic x φ (c + m) (fun y => dStar localF (lowerJet u) y i) :=
    Mic.eval_map lo ((Spot.spot_band h Lab.rF.grad.vreg).widen slow_lt.le) i
  have u00 := ((hp.metric 0 0).widen slow_lt.le).complex
  refine (((rhs.sub lower).mul u00).mono (by price only [ampRate_pos])).replace
    ((t i).principal hp.metric).smooth fun y hy => ?_
  evt [s y hy 2 le_top, Lab.good] with r g
  exact (principal_ident u i y r (g y)).symm

/-! ## Peel geometry -/

private lemma spot_dist {y : ℋ (X 4)} (h : (spot x).has y) : Ev (dist x y < σ / 2) := by
  change Ev (y ∈ Metric.closedBall x (K.val ^ (-rate))) at h
  vdom [Run.bends.margin.1, Run.bends.margin.2, h, ampRate_pos]

/-- If peel zone appears on the spot, a bend within σ of the center
must have short remaining duration (by separation of bends). -/
private lemma short_bend (hn : NearAny σ x)
    {y : ℋ (X 4)} (hy : (spot x).has y) (zone : PeelZone σ y) :
    NearBend 1.025 σ x := by
  unfold NearAny at hn
  have pos := Run.bends.margin.1
  have hd := spot_dist hy
  have hn' : NearAny (3 * σ) y := by
    unfold NearAny
    evt [hn, hd, pos]
    obtain ⟨w, hw, e⟩ := hn
    exact ⟨w, hw, by vprice only [hd, pos, e]⟩
  have near := zone.2.2.2 hn'
  unfold NearBend at near ⊢
  evt [pos, hd, hn, near, Run.bends.separate] with pos hd hn near sep
  obtain ⟨w, hw, d⟩ := hn
  obtain ⟨z, hz, m, e⟩ := near
  have eq : w = z := by
    by_contra ne
    vprice only [sep _ hw _ hz ne, d, e, hd, pos]
  subst z
  exact ⟨w, hw, m, d⟩

private lemma gap (hp : entry x φ) : ¬ NearBend 1.025 σ x := by
  have h : Ev (∀ z ∈ bendGoal 1.025, σ ≤ dist x z) :=
    Run.bends.entryGap (x := testPose x φ) hp.2 (by norm_num)
  apply Ev.not_iff.mp
  evt [h, Run.bends.margin.1] with h pos
  rintro ⟨w, hw, m, d⟩
  vprice only [pos, h x ⟨w, hw, m, .inl (by price only [pos, d])⟩]

private lemma protect (loc : Located (PeelZone σ) f)
    (h : ∀ i (x : ℋ (X 4)), ClearIn x → ¬ NearAny σ x →
      ∀ φ : ℋ (X 4 → ℝ), entry x φ → Quiet x φ (fun y => f y i)) :
    NoLaunch f where
  loc := loc.mono fun x _ hz => by
    by_cases hn : NearAny σ x
    · exact .inr (short_bend hn (spot_self x) hz)
    · exact .inl (hz.2.2.1 hn)
  quiet i x hx φ hp := by
    by_cases hn : NearAny σ x
    · have z : (spot x).Null f :=
        View.Null.restrict loc fun y hy =>
          ⟨⟨(hx.spot_sub_work Lab.inside y hy).1, mt (short_bend hn hy) (gap hp)⟩, .refl⟩
      exact .ofReal_null (z.eval i)
    · exact h i x hx hn φ hp

/-! ## The Hessian interaction -/

omit [Run] in
private lemma peel_loc (hv : Peel v) : Located (PeelZone σ) v :=
  View.Null.pi fun i => (hv i).loc

private lemma peel_test (hv : Peel v) : NoLaunch v :=
  protect (peel_loc hv) fun i x hx hn _ hp =>
    ((hv i).span x hx hn).quiet (fun _ => duo hx hp)

private lemma peel_jet (hc : w20.Cap 1 v) (hv : Peel v)
    (hx : ClearIn x) (hn : ¬ NearAny σ x) :
    ∀ i, Span x (peels x) (fun y => varJet v 0 y i) :=
  Span.input (spot_smooth hx hc) (fun i => (hv i).span x hx hn)
    ((Run.blind hc hv).data.restrict View.of_sub_all)

private lemma mix_loc (hc : w20.Cap 1 v) (hv : Peel v) (hu : engineV.Cap 1 u) :
    Located (PeelZone σ) (mix localF (State.field v) u) := by
  let W := w20.restrict (fun x : ℋ (X 4) => ¬ PeelZone σ x)
  have sub : W.Sub w20 := View.restrict_sub
  have j : W.Null (varJet v 0) := View.Null.input (peel_loc hv)
    ((Run.blind hc hv).data.restrict (sub.trans View.of_sub_all))
  have : Ladder := inferInstance -- local, for price
  obtain ⟨c, h⟩ := (jet_cap hu).restrict sub
  refine (View.null_iff_band 0 1).mpr fun b =>
    (d2Band (a := b-c-outLoss) (sub.trans Lab.nest) (Nat.zero_le _) (by price only) Lab.rF
      j.band h).grow (by price only)

private lemma reaction {s : ℋ XState} (hs : engineV.Cap 1 s) (hu : engineV.Cap 1 u) :
    NoLaunch (react (crossReply s u)) := by
  obtain ⟨_, hs⟩ := hs.band root
  obtain ⟨_, hu⟩ := hu.band root
  have a : allV.Cap rate (react (crossReply s u)) :=
    (backSoft (Run.area.replyBand hs hu)).cap.mono (Spot.soft_le.trans slow_lt.le)
  constructor
  · exact View.Null.of_off fun x hx => Ev.not_iff.mpr fun h =>
      hx.2 (.inl (Lab.patch x (((back_support s u).and h).mono fun p => p.1 p.2)).1)
  · exact fun i _ _ _ hp => hp.1.quiet_amp ((a.restrict View.of_sub_all).eval i).complex

omit [Run] in
private lemma NoLaunch.add (hv : NoLaunch v) (hf : NoLaunch f) : NoLaunch (v + f) :=
  ⟨hv.loc.add hf.loc, fun i => (hv.quiet i).add (hf.quiet i)⟩

private lemma interact (hc : w20.Cap 1 v) (hv : Peel v) (hu : engineV.Cap 1 u)
    (h : ∀ x : ℋ (X 4), ClearIn x → ¬ NearAny σ x →
      ∀ φ ψ : ℋ (X 4 → ℝ), entry x φ → peels x ψ →
        ∀ i, Quiet x (φ + ψ) (fun y => varJet u.h u.M y i)) :
    NoLaunch (crossF (State.field v) u) := by
  refine NoLaunch.add (protect (mix_loc hc hv hu) ?_) (reaction (.field hc) hu)
  intro i x hx hn φ hp
  have B := (Spot.spot_band hx Lab.rF.hess.vreg).widen slow_lt.le
  exact bilinear_quiet (peel_jet hc hv hx hn) (jet_tame hx hu) (fun ψ => h x hx hn φ ψ hp) B.cap i

private lemma twice (hc : w20.Cap 1 v) (hv : Peel v) :
    NoLaunch (crossF (State.field v) (State.field v)) :=
  interact hc hv (.field hc) fun _ hx hn _ _ hp hψ i =>
    (peel_jet hc hv hx hn i).quiet_sum_phase (fun _ => duo hx hp) hψ

private lemma mixed (hc : w20.Cap 1 v) (hv : Peel v) (hu : engineV.Cap 1 u)
    (hf : Still (varF u.h u.M)) :
    NoLaunch (crossF (State.field v) u) :=
  interact hc hv hu fun x hx hn _ _ hp hψ => by
    obtain ⟨_, _, k⟩ := (duo hx hp hψ).nonchar
    exact nonchar_jet hx k hu (hf x hx hn)

/-! ## Primary forcing and splitting -/

private lemma primary (hf : Primary σ (@f)) : Still f := by
  intro x hx hn
  induction hf with
  | clear _ _ h =>
    exact (h.mono slow_lt.le).restrict (hx.spot_sub Lab.inside)
  | bend _ _ _ _ h =>
    refine (View.Null.restrict h (fun y hy =>
      ⟨⟨(hx.spot_sub_work Lab.inside y hy).1, ?_⟩, .refl⟩)).cap
    intro g
    apply hn
    unfold NearBend at g
    unfold NearAny
    evt [g, spot_dist hy] with g d
    obtain ⟨w, hw, -, e⟩ := g
    exact ⟨w, hw, by vprice only [d, e]⟩
  | add _ _ a b => exact a.cap.add b.cap

/-- Split into near-bend and clear pieces by cutoff (`fog`).
On the clear piece need to preserve NoEntry, OK since cutoff is slow. -/
private lemma split_test {c : ℝ} (h : w20.Band root 0.053 c f) (hf : NoLaunch f) :
    ∃ g : ℋ TenF, w20.Band root 0.053 c g ∧
      EntrySave 1.025 g ∧ EntrySave 1.04 (f - g) := by
  let S : ℋ (Set (X 4)) := {x | ∃ w ∈ bends,
    w.remaining ≤ 1.025 * b * Real.log K.val ∧ x = w.pt}
  let a : ℋ (X 4 → ℝ) := fog S σ
  have pos : Ev (0 < σ) := Run.bends.margin.1.mono fun h => h.1
  have aU : allV.Band 0 0 0 a := fog_band pos (by rw [neg_zero]; exact Run.bends.margin.2) S
  have aD := aU.restrict (View.of_sub_all (s := work 20))
  let g : ℋ TenF := fun y => a y • f y
  refine ⟨g, ?_, .inr ?_, .inl ⟨?_, ?_⟩⟩
  · simpa only [zero_add] using h.smul_left aD.of_slow
  · apply View.Null.zero.germ
    intro x hx
    have hn := Ev.not_iff.mpr hx.2
    evt [pos, hn]
    have z : a =ᶠ[𝓝 x] fun _ => 0 := by
      refine fog_eventually_zero pos ?_
      rintro _ ⟨w, hw, m, rfl⟩
      by_contra! d
      exact hn ⟨w, hw, m, by price only [d, pos]⟩
    filter_upwards [z] with y e
    change 0 = a y • f y; rw [e, zero_smul]
  · have diff := View.Null.sub hf.loc (hf.loc.smul aD.cap)
    intro n d x hx
    by_cases p : NearBend 1.025 σ x
    · apply Gauge.Sym.zero.congr
      unfold NearBend at p
      evt [pos, p]
      obtain ⟨w, hw, m, e⟩ := p
      have z : a =ᶠ[𝓝 x] fun _ => 1 := fog_eventually_one pos ⟨w, hw, m, rfl⟩ e
      filter_upwards [z] with y q
      change f y - a y • f y = 0; rw [q, one_smul, sub_self]
    · exact diff n d x ⟨hx.1, not_or.mpr ⟨hx.2, p⟩⟩
  · intro i
    change NoEntry _ (fun y => f y i - a y * f y i)
    conv => enter [2, _, y]; rw [mul_comm, sub_eq_add_neg]
    have cap := aU.cap.mono ampRate_pos.le
    exact (hf.quiet i).add (NoEntry.neg (fun x hx φ hp =>
      (hf.quiet i x hx φ hp).ofReal_mul (cap.restrict View.of_sub_all)))

end

public theorem hits : Usually Hits := by
  generic e =>
    have : Run := demand% run
    exact {
      peel := peel_test
      mixed := mixed
      twice := twice
      primary := primary
      split := split_test
    }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine
