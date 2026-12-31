module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Shelf
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra

/-!
# Commissioning the K cups

Script of pure single-angle slots, through the end in dark mode.
Particularly: construct the masked projectors at each prefix and
run the sharper traces *while* building the cups, so the sharp-slot
licences (det, tangent nullity, space/time guards) always apply.

Price the exact same cups in both schedules, although the single
angle geometry law is only needed here in the dark schedule.
The stock flattening at K allows even a vertical dual in the final cup.

Output: [Shelf](Shelf.lean), ready for K. Proof in order:

* Charges. We can pay for fixed mask, carrier and launches.
* Normal geometry, and choice of dual (horizontal slots: keep the
  horizontal components; last: instead the vertical).
* `Through`: induction condition at a node, in particular alignment
  with sharp trace. Hence can issue the next cup by
  sharp slot facts — the masked projector is allowed and tangent
  beta tests pass. Apply this cup to advance the leading deformation.
  See `Through.placed` for the exact bridge (angular forcing, normal,
  pointwise traces, and stroke).
* The resulting 15 cups and 16 leaders are exactly the required script.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open Real (exp)
open FinalInsertion NonlinearStack SymbolAlgebra DifferentialLayer
open scoped FastCol Matrix Matrix.Norms.Elementwise

-- Private assembly, statements using the common package available at each stage.

namespace Factory

variable [Scale] [p : Params] [Separated p]

/-! ## Slot bookkeeping and fee escalation

The cup script starts at slot 2 and is charged p.B 812 initially.
Escalate by the fee multiplier each slot, ending well within
the unseeded through-script allowance p.B 812.55. The script
uses the full ring at K (with slot indices already allowing
for the preparatory slots 0,1), but does *not* insert the
preparatory deformation here. On selling islands that deformation
will not change a prefix trace. -/

def fee (n : Fin 16) := 1000000 ^ n.val * p.B 812

omit [Scale] in
lemma fee_base (n) : p.B 812 ≤ fee n :=
  le_mul_of_one_le_left (by separate) (one_le_pow₀ (by norm_num))

omit [Scale] in
lemma fee_pos (n) : 0 < fee n := (lt_of_lt_of_le (by separate) (fee_base n))

omit [Scale] [Separated p] in
lemma fee_succ (i : Fin 15) : tax (fee i.castSucc) = fee i.succ := by
  simp [tax, fee, pow_succ', mul_assoc]

omit [Scale] in
lemma fee_le (n) : fee n ≤ p.B 812.1 := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (show n.val ≤ 15 by omega)) (by separate)) ?_
  separate

omit [Scale] in
lemma fee_cap (i : Fin 15) : tax (fee i.castSucc) ≤ p.B 812.55 :=
  (fee_succ i).le.trans ((fee_le _).trans (by separate))

/-! ## Flat stock, and through-prefix pricing -/

wvariable Opened PantryAPI

omit [Separated p] in
lemma kit (d) : (pantry d).Kit := (Opened.pantry_ok d).kit

open FinalInsertion.Rehearsal (test_eqv dark_indep)

omit [Separated p] in
lemma dF {d F a} (h : (stock d).dF.B F a) : (stock d).F.B F a :=
  ⟨fun i j => test_eqv (h.1 i j), fun i j => test_eqv (h.2 i j)⟩

abbrev paid (d) := ((stock d).test 0 0).B

section

omit [Separated p]

lemma product (d) :
    let g := (stock d).test 0 0
    g.Product g g :=
  ⟨fun _ _ _ _ hx hy => (kit d).stockOK.mul hx hy⟩

lemma ready {d x a} (h : paid d x a) : (pantry d).Ready x :=
  ((kit d).test.mp h).toReady

lemma lab {d F a b} {k : DifferentialLayer.Vec Room.world.Sym} (h : (stock d).F.B F a)
    (hk : ∀ i, paid d (k i) b) :
    DifferentialLayer.VPred (pantry d).Ready (Sharp.projectee F k) := by
  have hf : ((stock d).test 0 0).mat3.B F.1 a :=
    fun i j => test_eqv (h.1 i j)
  exact fun i => ready ((product d).mulVec ((product d).adjugate hf).transpose hk i)

end

wvariable FinalInsertion.Tuned

abbrev fit := (Tuned.heading true).fits
abbrev prefixAt := (score true).stack.pref

omit [Separated p] [PantryAPI] in
/-- Probe-angle independence gives tameness; dark gating gives
this independence even *through* the final slot. -/
lemma tame {j x} (h : prefixAt j x) (d) : (pantry d).tame x :=
  (Asymptotic.Prism.safeKit Opened.ok 18).indep (dark_indep h)

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] in
lemma nice {d f} (h : (flag d).Nice f) (d') : (flag d').Nice f :=
  ⟨h.reg, h.loops, h.jet⟩

omit [Separated p] in
lemma staticPay {f n} (hf : (flag true).Nice f) (hp : prefixAt n (Room.world.printZ f))
    {P} (hn : ‖Room.world.printZ f‖ ≤ exp P) (d) :
    paid d (Room.world.printZ f) P :=
  (kit d).static ((Tuned.heading d).ready (nice hf _) (tame hp d)) (fit.static hf) hn

omit [Separated p] [Opened] [PantryAPI] in
lemma stamp {f n} (hf : (flag true).Nice f) (he : (flag true).Early n f)
    (hg : (flag true).Gated f) : prefixAt n (Room.world.printZ f) :=
  ⟨(fit.early _ hf).mpr he, (fit.gated _ hf).mpr hg⟩

/-! ## Carrier normal -/

wvariable Location

omit [InsertionBounds] [Opened] [PantryAPI] [Stage] [Gates] [Tuned] in
lemma freq (k) : ‖Room.world.da k‖ ∈ Icc 1 (cap 805) := by
  rw [Location.norm_da]
  split <;>
    exact ⟨Real.one_le_exp (by separate), Real.exp_le_exp.mpr (by separate)⟩

abbrev wave (i) := (score true).wave (tick i)

lemma carrier (i j) :
    prefixAt (slot i).castSucc (wave i j) ∧ A.Static (wave i j) ∧
    ∀ d, paid d (wave i j) (p.B 805) := by
  have hn : ‖wave i j‖ ≤ cap 805 :=
    (le_mul_of_one_le_right (norm_nonneg _) (freq (tick i)).1).trans
      ((Tuned.cost true _).fast _ _ (slot_tick i))
  let c := (score true).ell ((score true).slot (tick i)).castSucc * (score true).diag j
  have hc : (flag true).Nice (fun _ => c) :=
    ⟨.const _, fun _ _ _ => rfl, _, fun _ _ => .const _⟩
  have nice := hc.mul (fit.ok.grad_nice (tick i) j)
  have hp := stamp (n := (slot i).castSucc) nice (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
  have e : wave i j = Room.world.printZ (fun z => c * (flag true).grad (tick i) z.1 j) := by
    apply Opened.ok.ext
    intro z hz
    rw [fit.printZ nice hz]
    exact fit.wave 1 _ _ hz
  rw [e] at hn ⊢
  exact ⟨hp, fit.static nice, staticPay nice hp hn⟩

/-! ## Masks and active apertures -/

wvariable Keeper

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] [Recipe] [Marker] [Keeper] in
lemma darken {f n} (he : (flag false).Early n f) (hn : n ≤ 16)
    (hg : (flag false).Gated f) : (flag true).Gated f := by
  rintro z hz i a (h | ⟨_, h⟩)
  · exact hg z hz i a h
  · apply he _ hz.1
    intro k hk
    have : k ≠ 18 := by
      rintro rfl
      exact (lt_irrefl _) (lt_of_lt_of_le hk hn)
    rw [Pi.add_apply, h _ this, add_zero]

abbrev lit (i) := Room.world.printZ (Recipe.lit i)

omit [Separated p] [Opened] [PantryAPI] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma lit_pref (i) : prefixAt (slot i).castSucc (lit i) :=
  let m := Keeper.lights i
  stamp (nice m.nice _) m.early (darken m.early (Fin.le_last (slot i)) m.gated)

omit [Separated p] [Opened] [PantryAPI] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] [Recipe] [Marker] [Keeper] in
lemma printed {f} (hf : (flag false).Nice f) :
    Sharp.HasMask f (Room.world.printZ f) :=
  fun _ => (Tuned.heading false).fits.printZ hf

omit [Separated p] [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Encore] [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma lit_cost (i d) : paid d (lit i) 0 := by
  have m := Keeper.lights i
  apply staticPay (nice m.nice _) (lit_pref i)
  rw [(Tuned.heading false).fits.norm_printZ m.nice, Real.exp_zero]
  intro z hz
  simpa only [norm_one] using norm_mono (m.value z hz).1 (m.value z hz).2

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] [Recipe] [Marker] [Keeper] in
lemma active {i z d} (ha : (score d).Active (slot i) z) : Active i z := by
  obtain ⟨a, h, e⟩ := ha
  refine ⟨a, h, fun g => e ?_⟩
  cases d
  · exact g
  · exact .inl g

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
/-- All our dark slots are single-angle. Even at the final slot, the
probe can be shifted away by dark gating. -/
lemma solo (i) {z} (hz : z ∈ (flag false).S)
    (a) (ha : (score true).Here (slot i) a) (ht : a (tick i) = 0) :
    z ∈ (score true).gate (slot i) a := by
  induction i using Fin.lastCases
  · refine .inr ⟨rfl, fun k hk => ?_⟩
    by_cases e : k = 17
    · subst k; exact ht
    · exact ha k (fun h => e ((Master.slot_eq_last.mp h).resolve_right hk))
  · rename_i i
    have : a = 0 := by
      funext k
      by_cases e : k = tick i.castSucc
      · subst k; exact ht
      · exact ha k ((slot_single _).not.mpr e)
    rw [this]
    exact .inl (Keeper.zero_shift _ z hz)

/-! ## Emissions -/

wvariable Profiled

def vowel : Fin 15 → Position → 𝓡 :=
  Fin.lastCases EdgeProfile.voice Recipe.voice

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma song (i) : (flag true).Voice (slot i) (vowel i) := by
  induction i using Fin.lastCases
  · rw [vowel, Fin.lastCases_last]
    exact Profiled.voice
  · rename_i i
    rw [vowel, Fin.lastCases_castSucc]
    have h := Keeper.voices i
    have le : (slot i.castSucc).succ ≤ 16 := slot_strict (Fin.castSucc_lt_last i)
    exact ⟨nice h.toNice _, h.compact, darken h.early le h.gated, h.early, h.mean⟩

omit [InsertionBounds] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma size (i) {z} (hz : z ∈ (flag true).S) : ‖vowel i z‖ ≤ cap 806 := by
  induction i using Fin.lastCases
  · rw [vowel, Fin.lastCases_last]
    exact Profiled.size z hz
  · rw [vowel, Fin.lastCases_castSucc]
    exact (Keeper.bound _ _ hz).trans (Real.exp_le_exp.mpr (by separate))

abbrev m (i) := Room.world.vertical (vowel i)

omit [Separated p] [Opened] [PantryAPI] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma launch (i) : SingleAngleGeometry.Launch (score true) (slot i) (m i) :=
  fit.vertical_launch (song i)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Encore] [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location] in
lemma voiceCost (i d j) : paid d (m i j) (p.B 806) :=
  have hn := (song i).toNice
  World.vertical_all (P := fun x => paid d x _)
    (staticPay hn (fit.voice 1 (song i)).1
      ((fit.norm_printZ hn).mpr (fun _ => size _)) d)
    (Gauge.zero _) j

omit [Separated p] [InsertionBounds] [Room] [Opened] [PantryAPI] [Stage] [Gates] [Tuned]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Encore] [Cadence.Act] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Location] [Keeper] [Profiled] in
lemma amplitude (i z) :
    (Sharp.roll strength z).g i =
    dirDerivWithin univ (Banner.e (tick i)) (vowel i) z • asymptoticUnitVec 2 := by
  induction i using Fin.lastCases
  · rw [Sharp.Address.g, vowel, Fin.lastCases_last, Fin.lastCases_last]
    change ((α₂ * _) / α₂) • _ = _
    rw [mul_div_cancel_left₀ _ α₂_pos.ne']
    rfl
  · rw [Sharp.Address.g, vowel, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    change - -_ • asymptoticUnitVec 2 = _
    rw [neg_neg]

wvariable Sharp.Aligned StationLaw Zoned Master.Law Issued LongitudeLaw
open Sharp (Aligned)

omit [Aligned] [Zoned] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet]
  [Issued] [LongitudeLaw] [Separated p] [Opened] [PantryAPI] in
lemma drive (i) : Sharp.Drive strength i (Room.world.daAngle (tick i) ∘ m i) := by
  intro j z hz t ht
  have hp : (t, z) ∈ Room.world.S :=
    Sharp.place hz ht
  rw [amplitude]
  funext l
  change Room.world.daAngle (tick i) (m i l) (Room.world.here (t, z)) = _
  by_cases el : l = 2
  · rw [el, m, World.vertical, Pi.single_eq_same, fit.da_printZ (song i).toNice _ hp]
    simp [asymptoticUnitVec]
  · rw [m, World.vertical, Pi.single_eq_of_ne el, map_zero]
    simp [asymptoticUnitVec, el]

/-! ## Pointwise geometry; dual -/

omit [Separated p] [Opened] [PantryAPI] [Keeper] [EdgeProfile] [Profiled] [Aligned] [Zoned] in
lemma normal (i) : Sharp.Normal i (wave i) := Sharp.tuning i true

omit [Separated p] [InsertionBounds] [Opened] [PantryAPI] [Tuned] [EdgeProfile] [Profiled] [Aligned]
  [StationLaw] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma knowsPort {i z} (hz : z ∈ (flag false).S) (ha : Active i z) :
    ∃ j, z.1 ∈ Sharp.U j :=
  Sharp.mask_port (i := i) hz (by rw [Keeper.lights_active i z hz ha]; exact one_ne_zero)

def axis (i : Fin 15) (l : Fin 3) :=
  decide (l = 2) == decide (i = Fin.last 14)

def dual (i l) := if axis i l then wave i l else 0

omit [Recipe] [Marker] [Keeper] [EdgeProfile] [Profiled] [Aligned] [StationLaw] [Zoned]
  [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma dual_pref (i l) : prefixAt (slot i).castSucc (dual i l) := by
  rw [dual]
  split
  · exact (carrier i l).1
  · exact (Stack.Structure.pref_inv ((Tuned.setup true)).toStructure _).zero

omit [Recipe] [Marker] [Keeper] [EdgeProfile] [Profiled] [Aligned] [StationLaw] [Zoned]
  [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma dual_cost (d i l) : paid d (dual i l) (p.B 805) := by
  rw [dual]
  split
  · exact (carrier i l).2.2 _
  · exact Gauge.zero _

omit [Separated p] [InsertionBounds] [Room] [Opened] [PantryAPI] [Stage] [Gates]
  [Tuned] [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore]
  [Location] [Keeper] [EdgeProfile] [Profiled] [Aligned] [Zoned] [Master.Law]
  [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma unit (j z i) :
    Sharp.normal j z i ⬝ᵥ (fun l => if axis i l then Sharp.normal j z i l else 0) = 1 := by
  induction i using Fin.lastCases
  · simp only [Sharp.normal, Sharp.Address.k, Fin.lastCases_last]
    simp [axis, dotProduct, Sharp.final, mk3]
  · have he : Sharp.e j ⬝ᵥ Sharp.e j = 1 := StationLaw.unit _
    rw [← he]
    rename_i i
    have hi : i.castSucc ≠ 14 := ne_of_lt (Fin.castSucc_lt_last i)
    simp [hi, Sharp.normal, Sharp.Address.k, axis, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, mk3]

omit [Separated p] [Opened] [PantryAPI] [EdgeProfile] [Profiled] [Aligned] in
lemma dual_unit {i z} (hz : z ∈ (flag false).S) (ha : Active i z) {t} (ht : t ∈ Room.world.U) :
    Room.world.pathV z (wave i) t ⬝ᵥ Room.world.pathV z (dual i) t = 1 := by
  obtain ⟨j, hj⟩ := knowsPort hz ha
  have hn := normal i j z hj t (Sharp.hours ▸ ht)
  have e : Room.world.pathV z (dual i) t =
      fun l => if axis i l then Room.world.pathV z (wave i) t l else 0 := by
    funext l; unfold World.pathV A.vec dual
    split <;> rfl
  rw [e, hn]
  exact unit j z i

/-! ## One single-angle commission from a through-prefix trace -/

structure Through (n : Fin 16) (F : DifferentialLayer.Defo Room.world.Sym) : Prop where
  pref : DifferentialLayer.DPred (prefixAt (n.addNat 2)) F
  align : Sharp.Align strength n F
  cost (d) : (stock d).F.B F (fee n)

def cup (i : Fin 15) (F : DifferentialLayer.Defo Room.world.Sym) : SingleAngleGeometry Room.world where
  tick := tick i
  k := wave i
  r := dual i
  F := F
  P := Shield.project (lit i) (Sharp.projectee F (wave i))
  small := 0

namespace Through

variable {i : Fin 15} {F} (h : Through i.castSucc F)
include h

omit [Separated p] [Opened] [PantryAPI] [Tuned] [Location] [Keeper] [Profiled] [Aligned] [StationLaw]
  [Zoned] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma aligned : Sharp.Align 0 i.castSucc F := h.align.change i 0

omit [Profiled] [Zoned] in
lemma projection (d) : Shield.Result (lit i) (cup i F).K (pantry d) 0 :=
  Shield.result (Opened.pantry_ok d)
    (Aligned.guards i h.aligned (normal i) (printed (Keeper.lights i).nice)
      (printed (Keeper.buffers i).nice) (lit_cost i d)
      ((Tuned.heading false).fits.static (Keeper.lights i).nice)
      (lab (h.cost d) (fun j => (carrier i j).2.2 d)))

omit [Profiled] [Zoned] in
lemma matrix : DifferentialLayer.MPred (prefixAt (slot i).castSucc) (cup i F).P := by
  apply (h.projection true).pref (Tuned.ok true) (lit_pref i)
  have t := Stack.Structure.pref_inv ((Tuned.setup true)).toStructure (slot i).castSucc
  exact t.mulVec (Cell.Inv.transpose (t.adjugate h.pref.1)) (fun j => (carrier i j).1)

omit [Profiled] in
lemma here {z} (hz : z ∈ (flag false).S) (ha : Active i z) :
    (cup i F).Here (score true) (slot i) z := by
  have hone := Keeper.lights_active i z hz ha
  have ready := Aligned.ready i h.aligned (normal i) z hz (by rw [hone]; exact one_ne_zero)
  constructor
  · refine ⟨Pi.single (tick i) 1, Pi.single_eq_same .., fun a h hg =>
      solo i hz a h (by simpa using hg), fun t _ => ?_⟩
    rw [Finset.sum_eq_single_of_mem (tick i)]
    · rw [Pi.single_eq_same, one_smul]; rfl
    · exact Score.mem_angles.mpr (slot_tick i)
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne, zero_smul]
  · exact fun t ht => dual_unit hz ha ht
  · exact fun t ht => (ready _ ht).1
  · intro t ht
    have hp : (t, z) ∈ Room.world.S := ⟨ht, hz⟩
    have e : lit i (Room.world.here (t, z)) = 1 :=
      (printed (Keeper.lights i).nice _ hp).trans hone
    exact ((h.projection true).eval _ hp).trans (by
      rw [Shield.value, e, one_smul]; rfl)
  · intro t ht a b ha hb
    refine Eq.trans ?_ ((ready t ht).2 a b ha hb).symm
    rw [show (cup i F).small = 0 from rfl, World.pathM, A.mat_zero,
      Matrix.zero_mulVec, dotProduct_zero]

omit [Profiled] in
lemma good : (cup i F).Good (score true) (slot i) :=
  ⟨slot_tick i, fun j => (carrier i j).1, funext (fun j => (carrier i j).2.1),
    dual_pref i, h.pref, h.matrix,
      fun _ _ => (Stack.Structure.pref_inv ((Tuned.setup true)).toStructure _).zero,
    fun hz ha => h.here ⟨hz, trivial⟩ (active ha)⟩

omit [Profiled] [Zoned] in
lemma priced (d) : (cup i F).Priced (stock d) (fee i.castSucc) (fee i.castSucc) := by
  have nn := (fee_pos i.castSucc).le
  have inc (r) : r + 0 ≤ r + fee i.castSucc := by gcongr
  have hi : p.B 805 ≤ fee i.castSucc := (fee_base _).trans' (by separate)
  have hP := (h.projection d).price (fun j k => tame (h.matrix j k) d)
  exact
    { stock := (kit d).stockOK
      pos := fee_pos _
      le := le_rfl
      k := fun j => Gauge.B.mono ((carrier i j).2.2 d) hi
      r := fun j => (test_eqv (dual_cost d i j)).mono hi
      F := h.cost d
      P := hP.mono nn
      mild := .inl rfl
      avg := fun _ _ => by intro _ _ g; exact ((kit d).avg _ _ _ g).mono (inc _)
      prim := fun _ _ hn => by intro _ _ g; exact ((kit d).prim _ _ hn g).mono (inc _)
      anti := fun _ _ => by intro _ _ g; exact ((kit d).anti _ _ _ g).mono (inc _)
      d := fun _ _ => (kit d).da _ _ _ ((freq _).2.trans (Real.exp_le_exp.mpr hi)) }

omit [Aligned] [StationLaw] [Zoned] [Master.Law]
  [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] h in
lemma cheap (d) : (cup i F).Cheap (stock d) (fee i.castSucc) (m i) := by
  constructor
  · exact fun j => (test_eqv (voiceCost i d j)).mono ((fee_base _).trans' (by separate))
  · intro j l
    have hp := (product d).mul ((carrier i j).2.2 d)
      ((kit d).da _ _ _ (freq (tick i)).2 (voiceCost i d l))
    exact (test_eqv hp).mono ((fee_base _).trans' (by separate))

lemma placed :
    Sharp.Align strength i.succ (F + (cup i F).offset (m i)) ∧
      Sharp.Placement strength i (cup i F) (m i) :=
  Aligned.step i (u := cup i F) h.align h.good (launch i) rfl (normal i) (drive i)

lemma succ : Through i.succ (F + (cup i F).offset (m i)) := by
  constructor
  · have out := SingleAngleGeometry.Station.slot
      ⟨h.good, Tuned.ok true, SingleAngleGeometry.settles_zero rfl⟩ (launch i)
    have t := Tuned.setup true
    exact (Stack.Structure.pref_inv t.toStructure (slot i).succ).addD
      (DPred.mono h.pref (fun _ => Stack.Structure.pref_succ t.toStructure (slot i)))
      (DPred.mono out.offset fun _ h => h.1)
  · exact h.placed.1
  · intro d
    rw [← fee_succ]
    have out := SingleAngleGeometry.Paid.bill ⟨h.priced d, Tuned.ok true, h.good⟩ (launch i) (Through.cheap d)
    exact Gauge.B.add ((h.cost d).mono (le_mul_of_one_le_left (fee_pos _).le (by norm_num)))
      (dF out.offset)

end Through

/-! ## Commissioning the script -/

def series : Fin 16 → DifferentialLayer.Defo Room.world.Sym :=
  Fin.induction root (fun i F => F + (cup i F).offset (m i))

omit [Separated p] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location]
  [Marker] [Keeper] [Profiled] [Aligned] [StationLaw] [Zoned] [Master.Law]
  [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma series_zero : series 0 = root := rfl

omit [Separated p] [Opened] [PantryAPI] [Tuned] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Location]
  [Marker] [Keeper] [Profiled] [Aligned] [StationLaw] [Zoned] [Master.Law]
  [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma series_add (i : Fin 15) :
    series i.succ = series i.castSucc + (cup i (series i.castSucc)).offset (m i) := rfl

attribute [irreducible] series

lemma through (n) : Through n (series n) := by
  induction n using Fin.induction
  · rw [series_zero]
    exact ⟨DPred.mono (Tuned.root_loc true) (fun _ =>
      Stack.Structure.pref_mono ((Tuned.setup true)).toStructure (Fin.zero_le _)), Sharp.align_root _,
      fun d => (Opened.root_fee d).mono (fee_base _)⟩
  · rename_i h
    rw [series_add]
    exact h.succ

omit [Scale] [Separated p] [InsertionBounds] [Room] [Opened] [PantryAPI] [Stage] [Gates] [Tuned]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Encore] [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Location] [Recipe] [Marker] [Keeper] [EdgeProfile] [Profiled] [Aligned] [StationLaw]
  [Zoned] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] p in
lemma sinceQ_add {n} (i : Fin (n + 1)) : sinceQ (i.addNat 2) = i :=
  Fin.ext (Nat.add_sub_cancel ..)

omit [Scale] [Separated p] [InsertionBounds] [Room] [Opened] [PantryAPI] [Stage] [Gates] [Tuned]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Encore] [Cadence.Act] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [Location] [Recipe] [Marker] [Keeper] [EdgeProfile] [Profiled] [Aligned] [StationLaw]
  [Zoned] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] p in
lemma sinceQ_slot (i : Fin 15) : sinceQ (slot i) = i := sinceQ_add i

local instance edition : Shelf where
  cup k := cup (sinceQ k) (series (sinceQ k).castSucc)
  vowel k := vowel (sinceQ k)
  lead k := series (sinceQ k)

lemma script (i b k) : letI := Shelf.bind b k; Writer.Script (slot i) := by
  let := Shelf.bind b k
  have h := through i.castSucc
  have eg : Writer.cup (slot i) = cup i (series i.castSucc) := by
    change cup (sinceQ _) _ = _
    rw [sinceQ_slot]
  have ev : Writer.vowel (slot i) = vowel i := congrArg vowel (sinceQ_slot i)
  have em : Writer.m (slot i) = m i := congrArg _ ev
  have ef : Writer.lead (slot i).castSucc = series i.castSucc :=
    congrArg series (sinceQ_add i.castSucc)
  constructor
  · rw [ev]; exact song i
  · rw [ev]; exact fun _ => size i
  · intro z hz ha
    exact mem_iUnion.mpr (knowsPort ⟨hz, trivial⟩ (active ha))
  · rw [eg]; exact h.good
  · rw [eg]; rfl
  · rw [ef, eg]; rfl
  · rw [ef, eg, em, ← series_add]
    exact congrArg series (sinceQ_add i.succ)
  · intro d
    rw [eg, em]
    exact ⟨_, fee_cap i, h.priced _, Through.cheap _⟩

lemma commissioned : Commissioned where
  script k hk := by
    obtain ⟨i, rfl⟩ := of_slot hk
    exact script i
  finale := by
    change vowel (Fin.last 14) = _
    rw [vowel, Fin.lastCases_last]
  base := series_zero
  rehearsal i := by
    change Sharp.Placement strength i
      (cup (sinceQ (slot i)) (series (sinceQ (slot i)).castSucc)) (m (sinceQ (slot i)))
    rw [sinceQ_slot]
    exact (through i.castSucc).placed.2
  trace n := by
    change Sharp.Align _ _ (series (sinceQ _))
    rw [sinceQ_add]; exact (through n).align
  cost n := by
    change (stock false).F.B (series (sinceQ _)) _
    rw [sinceQ_add]
    exact ((through n).cost false).mono (fee_le n)

end Factory

public theorem commission [PantryAPI] :
    WStep (Profiled Sharp.Aligned Keeper StationLaw FinalInsertion.Tuned Opened Location
      Zoned Master.Law Issued LongitudeLaw)
    (Shelf : Commissioned) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact ⟨Factory.edition, Factory.commissioned⟩

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
