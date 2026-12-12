module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TargetProfile
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import OAI.AlgebraicGeometry.ZilberPink.Availability.HigherRank

/-!
# Reading runs on a whole broadcast

High flag uses the low gauges; on low-depth picks, even the weight gauges.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport

variable [Tangent.Current]
variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open Period
open scoped LaurentSeries

omit M [Tangent.Current] [Arith M] [BandRules M] [AutWorld M] in
lemma sp_std {K : Type} [Field K] (d : i → ℤ) :
    ModuleFlag.sp (FlagInterpolation.std d : ModuleFlag K⸨X⸩ i) = FlagInterpolation.std d := by
  have h := ModuleFlag.sp_framed (K := K) 1 d
  simp [Matrix.map_one] at h
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [← push_one (FlagInterpolation.std d : ModuleFlag K⸨X⸩ i), ← push_one (FlagInterpolation.std d : ModuleFlag K i)]
  exact h

namespace Broadcast

variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} {b : Broadcast S v N}
variable {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K i} {D : S.Pick → GL i (★ℝ)}

variable [FrameIx i]

omit [Tangent.Current] in
lemma Read.absolute (h : b.Read X F D) (r : Both Limited (X.move b.refpt (0 : ★ℤ))) :
    b.station.Heard (fun s => scene X F D (b.visit s))
      (fun s => X.move (b.visit s) (0 : ★ℤ)) := by
  have k : b.station.Heard _ _ := h.audible
  have p := k.move r
  simpa [travel,ComparisonFamily.across] using p

lemma Whole.marker (h : b.Whole) (millRules : (mill S).Rules) {J} (w : Valid S.k J) :
    b.U.Sync (fun s => (b.meter s).run J (Case.marker i)) := by
  have still : (ComparisonFamily.unit S.diagram).Still := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have r := h (.sp (.fuel millRules.unit) still)
  rw [ModuleFlag.sp_jump] at r
  have p := r.absolute Both.one
  refine MeasurementSystem.marker (i := i) (s := b.station) ?_ w
  unfold scene at p
  simp only [ComparisonFamily.unit, Pi.one_apply, Units.val_one,push_one,FlagGeneration.scale_jump,quiescent_one] at p
  exact p

lemma Whole.reset (h : b.Whole)
    (r : Both Limited (X.move b.refpt (0 : ★ℤ)))
    {d : i → ℤ} (high : FlagInterpolation.std d ≤ F)
    (found : (mill S).CR X F)
    (low : (mill S).LReal X (FlagInterpolation.std d) D) (still : X.Still) :
    (∀ p, Both (Poly S.k) (X.H p)) ∧
    b.station.Heard (fun s => scene X F D (b.visit s))
      (fun s => X.move (b.visit s) (0 : ★ℤ)) := by
  obtain ⟨_,highSeed⟩ := found
  have lowRead := h (.sp low still)
  rw [sp_std] at lowRead
  refine ⟨lowRead.sound.H, ((h highSeed).absolute r).reset (lowRead.absolute r) ?_ (fun _ => le_rfl)⟩
  intro s a
  exact Submodule.map_mono ((vecSpan_le_vecSpan_iff _).mpr (high a))

omit [FrameIx i] [BandRules M] [AutWorld M] [Tangent.Current] in
/-- Replacing by the exact weight gauge at desired picks. -/
lemma exact_weight {m : ℕ} {w : i → ℤ}
    {P : S.Pick → Prop}
    (g : S.Good)
    (cost : ∀ p, Both (Cost S.k m) (D p))
    (match_ : ∀ p, P p → Matches S.dust (rootK S.k) (FlagInterpolation.std (-w)) (D p)) :
    ∃ E : S.Pick → GL i (★ℝ), (∀ p, GaugeClose S.dust (D p) (E p)) ∧
      (∀ p, Both (Cost S.k m) (E p)) ∧
      ∀ p, P p → E p = weightGauge S.k w := by
  classical
  have : Giant S.k := ⟨g.k⟩
  let E p := if P p then weightGauge S.k w else D p
  have e p : GaugeClose S.dust (D p) (E p) := by
    unfold E
    split
    · exact (match_ p ‹_›).like (matches_std ..) (rootK_ge_one _)
    · exact .refl _
  exact ⟨E,e,fun p => by simpa using (cost p).mul (e p).both,fun _ h => ite_eq_left h⟩

end Broadcast
end OAI.AlgebraicGeometry.ZilberPink.Availability
