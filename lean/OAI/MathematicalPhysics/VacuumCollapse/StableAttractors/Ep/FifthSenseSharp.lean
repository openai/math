module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQSense
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Sense
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlanner -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

-- internal

/-!
# Static planning

Both planner guarantees.

* `SharpTest`: sharp inputs (magnifying onto the Clean ball).
  Planner chosen at epoch zero: note here that sharp inputs can be shifted
  back to epoch zero and the sample pair matches.
* `Cancellation.reconstruct`: the linear reconstruction argument. Use it
  for frame gaps here; also in delivery (`Line.Stem`) to cancel emission errors.
* `PlanProof`: analysis of `Sense.Planner` (via near-maximal-volume
  compression of the *combined* sample vector). Magnify and shift to use on
  actual sharp inputs at any epoch. Given single-session SZ recovery and
  edge detection this one choice solves both planning problems.
* Next: install all the inputs, completing Sense.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price
open ER

variable [Epoch]

public section

namespace SharpTest

variable {h : ℋ TenF}

@[expose] def panTime (n : ℋ ℤ) : RefTime := ⟨false, n⟩

omit [Epoch] in
theorem panTime_has {n : ℋ ℤ} {t : ℋ ℝ} : (panTime n).has t :=
  fun h => Bool.noConfusion h

@[expose] def pan (n : ℋ ℤ) (h : ℋ TenF) : ℋ TenF :=
  fun x => h (x + (panTime n).offset)

theorem pan_agrees (n : ℋ ℤ) (h : ℋ TenF) :
    (panTime n).Agrees (workV 20) (pan n h) h := by
  intro x _ _
  simp only [pan, sub_self]
  exact .zero

theorem echo (hh : SharpTest h) (c : CleanKit) (n : ℋ ℤ) : SharpTest (pan n h) :=
  c.echo n hh

theorem sample [SenseQ] [Ladder] (hh : SharpTest h) (c : CleanKit) (n : ℋ ℤ) :
    K.Negl (samplePair (sampleQ (pan n h)) 0 - samplePair (sampleQ h) n) := by
  have he := SenseQ.sync (hh.echo c n).ok hh.ok (pan_agrees n h)
  intro r
  apply Scale.Bd.pi
  rintro (_ | _)
  · refine (he (0 + probeLag) panTime_has r).congr (Ev.all ?_)
    intro
    rw [show 0 + probeLag + (panTime n).epochs = n + probeLag by dsimp [panTime]; omega]
    rfl
  · refine (he (0 - 1 + probeLag) panTime_has r).congr (Ev.all ?_)
    intro
    rw [show 0 - 1 + probeLag + (panTime n).epochs = n - 1 + probeLag by dsimp [panTime]; omega]
    rfl

variable [Ladder] {G : ℋ (TenF → ℤ → FVec)}

theorem ready_clean (hh : Clean h) : PrintReady h :=
  hh.band.lower (by price only)

theorem resetEcho (hh : SharpTest h) (c : CleanKit) (m : ResetMap G) (n : ℋ ℤ) :
    K.Negl (G (pan n h) 0 - G h n) := by
  have a {h : ℋ TenF} (hh : SharpTest h) : PrintReady h :=
    hh.actualBand.mono (by price only) le_rfl (by price only)
  simpa only [panTime, zero_add] using
    m.sync (a (hh.echo c n)) (a hh) (pan_agrees n h) 0 panTime_has

end SharpTest

namespace Cancellation
open Fifth.Sense (Pack Feasible feasible_measured)
variable [Ladder]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a linear observable is also small on this residual,
the planner reconstructs the observable on the original input. -/
theorem reconstruct {h : ℋ TenF} {y : ℋ Pack}
    (ok : Cancellation h y) (k : CleanKit) (basis : ∀ i, Clean (planBasis i))
    (g : ℋ (TenF → E))
    (add : ∀ h h' : ℋ TenF, Clean h → Clean h' → K.Negl (g (h+h') - (g h + g h')))
    (smul : ∀ (c : ℋ ℝ) (h : ℋ TenF), K.Bd 0 c → Clean h → K.Negl (g (c • h) - c • g h))
    (small : K.Bd (-0.42) (g (planResid h y))) :
    K.Bd (-uBudget-0.30) (g h - ∑ i, planRead y i • g (planBasis i)) := by
  let fits (x : ℋ TenF) (a : ℋ E) := Clean x ∧ K.Bd (-uBudget-0.30) (g x - a)
  have H : Feasible K fits := feasible_measured Clean g k.zero
    (fun _ _ h h' => ⟨k.add h h', add _ _ h h' _⟩)
    (fun _ _ c h => ⟨k.smul c h, smul _ _ c h _⟩)
  -- Reconstruct by columns, plus residual.
  have base (x : ℋ TenF) (hx : Clean x) : fits x (g x) :=
    ⟨hx, by simp only [sub_self]; exact .zero⟩
  have hc (i) : fits (planRead y i • planBasis i) (planRead y i • g (planBasis i)) :=
    H.smul ((ok.coeff.coord i).mono (by price only)) (base _ (basis i))
  have cg : K.Mag _ cancelGain := (K.pow_mag _).mul planGain_mag
  have hr := H.smul (cg.inv.bd.mono (by price only)) (base _ ok.clean)
  have he := (H.add hr (H.sum hc)).2
  refine (he.add ((cg.inv.bd.smul small).mono (by price only))).congr ?_
  evt [cg.lo.ne_zero] with hn
  rw [add_comm (cancelGain⁻¹ • g _), ← sub_sub, sub_add_cancel, planResid,
    inv_smul_smul₀ hn, sub_add_cancel]

end Cancellation

end

-- begin internal

namespace PlanProof
open Fifth.Sense

theorem basis : Nonempty (Module.Basis Fifth.Sense.Cell ℝ Pack) := by
  have hr : Module.finrank ℝ Pack = Fintype.card Fifth.Sense.Cell := by
    simp [Pack, Fifth.Sense.Cell, Module.finrank_pi_fintype,
      Module.finrank_eq_card_basis Complex.basisOneI]
  exact ⟨(Module.finBasis ℝ Pack).reindex
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, hr]))⟩

theorem gHat_apply [Cur] (y : Pack) :
    gHat y = ∑ i, planRead y i • frameGap (planBasis i) 0 := by
  rw [gHat, sum_apply]
  rfl

variable (k : CleanKit) [SenseQ]
include k

theorem feasible : Feasible K Fits := by
  apply feasible_measured Clean samples k.zero
  · exact fun x x' h h' => ⟨k.add h h', .pi fun _ => (SenseQ.add h h' _).mono (by price only)⟩
  · exact fun a x ha h => ⟨k.smul ha h, .pi fun _ => (SenseQ.smul h ha _).mono (by price only)⟩

theorem compressed : Compressed K (-0.45) 0.001 Fits planBasis planRead := by
  have hb : ∀ (x : ℋ TenF) (y : ℋ Pack), Fits x y → K.Bd 1e6 y := by
    rintro x y ⟨hx, hy⟩
    have h : K.Bd 1e6 (samples x) := .pi fun _ => SenseQ.unit hx _
    simpa only [sub_sub_cancel] using h.sub (hy.mono (by price only))
  have hn : ∀ y : ℋ Pack, K.Bd (-0.45) y → Fits 0 y := by
    intro y hy
    obtain ⟨hx, h0⟩ := (feasible k).zero
    exact ⟨hx, (show K.Bd (-0.45) (samples 0) by simpa using h0).sub hy⟩
  obtain ⟨e⟩ := basis
  obtain ⟨v, w, h⟩ := compress e (slack := 0.001) (by price only) (feasible k) hn hb
  exact Classical.epsilon_spec (p := Function.uncurry
    (Compressed (ι := Fifth.Sense.Cell) K (-0.45) 0.001 Fits)) ⟨(v, w), h⟩

theorem clean (i : Fifth.Sense.Cell) : Clean (planBasis i) :=
  ((compressed k).column i).choose_spec.1

open SharpTest (ready_clean)
open ResetKit (frameGap_ok)
variable [Ladder] [ResetKit]

theorem hat_bd : K.Bd 100 gHat := by
  apply Scale.Bd.of_clm
  intro y hy
  simp only [gHat_apply]
  apply Scale.Bd.sum
  intro i _
  exact ((((compressed k).bd.clm_apply hy).coord i).smul
    (frameGap_ok.bd (ready_clean (clean k i)) _)).mono (by price only)

variable
  (quiet : ∀ (i : ℋ ℤ) {h : ℋ TenF}, Clean h → K.Bd (-0.45) (unitSample h i) →
    SZ (-0.44) i (linLowLF h))
include quiet

/-- Apply the normalized estimates to actual data at epoch zero. -/
theorem base {h : ℋ TenF} (hh : SharpTest h) {y : ℋ Pack}
    (hy : K.Negl (samplePair (sampleQ h) 0 - y)) :
    Cancellation h y ∧
      K.Bd (-uBudget-0.30) (gHat y - frameGap h 0) := by
  have fit : Fits (planGain • h) (planGain • y) := by
    refine ⟨hh, ((planGain_mag.bd.smul (hy (-uBudget-1))).mono (by price only)).congr (Ev.all ?_)⟩
    intro
    rw [smul_sub]
    congr 1
    funext prev
    dsimp only [Pi.smul_apply, samples, unitSample]
    rw [planGain_cancel]
    cases prev <;> rfl
  have hc := (compressed k).coeff fit
  have hr : Fits (planResid h y) 0 := by
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub,
      planResid, cancelGain] using (compressed k).residual fit
  have hs : K.Bd (-0.45) (samples (planResid h y)) := by simpa only [sub_zero] using hr.2
  have ok : Cancellation h y := by
    refine ⟨?_, hr.1, quiet 0 hr.1 (hs.coord false)⟩
    simp only [map_smul] at hc
    simpa only [planGain_cancel] using (inv_planGain.smul hc).mono (by price only)
  -- Edge test detects the gap on the residual; reconstruct at actual scale.
  have edge := SenseQ.edge 0 _ hr.1 (hs.coord false) ok.sz (quiet _ hr.1 (hs.coord true))
  have he := ok.reconstruct k (clean k) (fun x => frameGap x 0)
    (fun _ _ h h' => frameGap_ok.add (ready_clean h) (ready_clean h') 0)
    (fun _ _ c h => frameGap_ok.smul (ready_clean h) c 0) edge
  exact ⟨ok, by simpa only [gHat_apply, neg_sub] using he.neg⟩

/-- Both guarantees follow from single-session inference. -/
theorem result : SamplePlan where
  clean := clean k
  read_bd := (compressed k).bd.mono (by price only)
  hat_bd := hat_bd k
  cancel hh _ hy := (base k quiet hh hy).1
  -- For estimation at another epoch: shift input, apply base estimate.
  estimate hh i := by
    have hb := (base k quiet (hh.echo k i) (hh.sample k i)).2
    exact (hb.add (hh.resetEcho k frameGap_ok i _)).congr (Ev.all (sub_add_sub_cancel ..))

end PlanProof

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
