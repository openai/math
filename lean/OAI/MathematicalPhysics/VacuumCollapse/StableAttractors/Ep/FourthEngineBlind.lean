module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineSilence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.WKB -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

-- internal

/-!
# Blindness of readings to peeled waves (EHits)

Sensors test on the clear patch away from all bends, so
there a peeled field is tested as if it were a sum of peel waves,
all at high frequency. Thus:

* Setting variations (scale setting variation taken zero)
  negligible, even including feedback through constraint;
* Scale variation from reading negligible as well.

Also the field is negligible on points near the axis by peel location.

Here in the **unweighted** setting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic VDom
open ER

public structure BlindReadings [Epoch] (h : ℋ TenF) : Prop where
  a : (View.all K (X 4)).Null (varFreeze h 0).a
  f : (View.all K (X 4)).Null (varFreeze h 0).f
  data : (View.all K (X 4)).Null (varFreeze h 0).data
  scale : (View.all K ℤ).Tiny (scaleCoeff h)
  slot : ((workV 20).restrict nearSlot).Null h

-- begin internal

namespace Spot

open Fourth.WTest Filter Topology MeasureTheory

section
variable [Epoch] {x : ℋ (X 4)}
variable {ι : Type} [Fintype ι] {u : ℋ (X 4 → ι → ℝ)}

private lemma pair_amp {f a : ℋ (X 4 → ℂ)}
    (h : Span x (PeelWave 1.025 x) f) (k : Amp x a) (s : Tight x a) :
    Cancels (fun y => a y * f y) := by
  refine h.pair _ k.tame s fun φ p t b hb => ?_
  -- Needs compact amplitude in wave, so absorb both amplitudes.
  have c := (p.1.quiet_amp (amp_const 1)).pair t _ (k.mul hb) s.left
  simpa only [one_mul, wave_mul] using c

private lemma quiet_test
    (h : ∀ x : ℋ (X 4), Ev (x ∈ readPatch) →
      ∀ i, Span x (PeelWave 1.025 x) (fun y => u y i)) : QuietTest K readPatch u where
  continuous := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have e : Ev (∀ i, ContinuousAt (fun y => u y i) x) := Ev.forall_finite.mpr fun i =>
      ((h x hx i).smooth x (spot_self _) 0 le_top).mono fun c =>
        Complex.continuous_re.continuousAt.comp c.continuousAt
    exact e.mono fun e => (continuousAt_pi.mpr e).continuousWithinAt
  quiet φ z i hp hs := by
    -- Slow test as amplitude. Localize pairing at centers on the
    -- patch; there apply pair_amp.
    have c : Cancels (fun y => Complex.ofReal (φ y) * u y i) := by
      have sp : Ev (Function.support (fun y => Complex.ofReal (φ y) * u y i) ⊆
          readPatch ∩ Metric.closedBall z K.val) := hs.mono fun s _ hy =>
        s (subset_tsupport _ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hy)))
      refine Cancels.localize (z := z) (L := K.val) (by vdom)
        (sp.mono fun s _ hy => (s hy).2) fun x hx => ?_
      have k := h x ((sp.and hx).mono fun p => (p.1 p.2).1) i
      have m : Amp x (fun y => Complex.ofReal (φ y)) :=
        ((hp.restrict View.of_sub_all).mono ampRate_pos.le).complex
      simp_rw [← mul_assoc]
      exact ⟨m.smooth.mul k.smooth, fun _ ha s => pair_amp k (ha.mul m) s.left⟩
    simp only [Cancels, ← Complex.ofReal_mul, integral_complex_ofReal] at c
    intro b d hd
    simpa only [Complex.norm_real] using c b d hd

end

private lemma far_patch :
    Usually (∀ x : ℋ (X 4), Ev (x ∈ readPatch) → ¬ NearAny bendRadius x) := by
  generic e =>
    obtain ⟨C, pos, g⟩ := (demand% Kit.spacing).atlas_pos
    have small : Ev (bendRadius < C⁻¹) :=
      (demand% bendZones).cv (gt_mem_nhds (inv_pos.mpr pos))
    intro x hx
    apply Ev.not_iff.mp
    evt [g, small, hx]
    rintro ⟨w, hw, d⟩
    obtain ⟨l, hl, rfl⟩ := mem_bends.mp hw
    rw [dist_comm] at d
    exact (d.trans_lt small).not_ge ((g.knot (k := .bend l) hl).fir x hx)

open JetEst
open ER.Inp hiding p q r

variable [Epoch] [Lab] [Ladder] {x : ℋ (X 4)}

private lemma c_span (h : ClearIn x) {u : ℋ TenF}
    (hu : Smooth x u) (k : ∀ i, Span x (PeelWave 1.025 x) (fun y => u y i))
    (hn : allV.Null (varA u 0)) :
    ∀ i, Span x (PeelWave 1.025 x) (fun y => varC u 0 y i) := by
  -- Given nullity after the gauge reading, all input variation
  -- components here still in the peel span.
  let s : ℋ Frozen := ⟨varA u 0, 0, 0⟩
  have data : allV.Null s.data := hn.data .zero .zero
  have j := Span.input hu k (data.restrict View.of_sub_all)
  have b := (spot_band h Lab.rC.grad.vreg).widen slow_lt.le
  intro i
  refine (Span.eval_map j b.cap i).ofReal_germ fun _ _ => ?_
  evt [Lab.good] with g
  exact .of_forall fun z => congrFun (fderiv_localC (g z).1 (s.input u z)) i

end Spot

-- end internal

public theorem axis_clear_not_nearSlot :
    Usually (∀ x : ℋ (X 4), AxisClear x → ¬ nearSlot x) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have w := demand% wedges
    intro x h
    unfold nearSlot
    vdom [(w.off_actual x).mp ((w.axis_clear_iff x).mp h)]

public theorem peel_blind :
    Usually (∀ {h : ℋ TenF} {x : ℝ}, (workV 20).Cap x h →
      (∀ i, Peeled bendRadius (fun y => h y i)) → BlindReadings h) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : JetEst.Lab := demand% JetEst.Lab.usually
    have tf := JetEst.Lab.tf
    have far := demand% Spot.far_patch
    have axis := demand% axis_clear_not_nearSlot
    intro h b hh hp
    have span := fun (x : ℋ (X 4)) (hx : Ev (x ∈ readPatch)) (i : IdS) =>
      (hp i).span x (JetEst.Lab.patch x hx) (far x hx)
    have k := Spot.quiet_test span
    have a : (View.all K (X 4)).Null (varA h 0) := by
      simpa only [varA, scaleAux_zero, add_zero] using tf.gauge.sensitive k
    have kc : QuietTest K readPatch (varC h 0) := Spot.quiet_test fun x hx => by
      have c := JetEst.Lab.patch x hx
      exact Spot.c_span c (hh.restrict (c.spot_sub_work JetEst.Lab.inside)).uc (span x hx) a
    have f := (tf.ic.sensitive kc).neg
    refine ⟨a, f, a.data .zero f, fun c => View.bd_all.mpr (fun i => tf.quiet k i c), ?_⟩
    exact View.Null.pi fun i => View.Null.restrict (hp i).loc fun x hx =>
      ⟨⟨hx.1, fun z => axis x z.2.1 hx.2⟩, .refl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
