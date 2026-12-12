module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Band
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RowProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Compare FullBand.Stitch. Adapt copZ calculation technique from Bands.Exchange.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Nonstandard ValuedLattice Filter

open StateSpace DigitWindows OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open Wire.Register Matrix

section
variable {I : Type} [Fintype I]

private theorem restrict_cfamily {a : Arena} [a.FlagInterpolation] [a.Fold] {t : Therm}
    (x : I → ComplexState a t Unit) (K : Region) :
    (cfamily x).restrict (K.all _) =
      run (K.familyCLabels I).symm.toEquiv (packPi fun i => (x i).restrict (K.all _)) := by
  rw [cfamily,creindex,cpile,restrict_reindex,restrict_reindex,restrict_pile,DigitBand.pile,
    ← run_seq,← run_seq]
  rfl

variable [DecidableEq I]

private theorem eye_copZ (K : Region) (i : I) (p : CTag I K) :
    copZ K (eye ℤ i) p = K.familyCLabels I p i := by
  funext ⟨_,b⟩
  erw [copZ_apply,mv_dbl,Region.familyCLabels_apply]
  simp [OAI.NumberTheory.Transcendence.mv_apply,eye_apply]

omit [Fintype I] in
private theorem pin_copZ (K : Region) (i : I) (p : CTag Unit K) :
    K.familyCLabels I (copZ K (pin ℤ i) p) = Pi.single i p := by
  funext j ⟨_,b⟩
  erw [Region.familyCLabels_apply,copZ_apply,mv_dbl]
  rcases eq_or_ne j i with rfl|h
  · erw [Pi.single_apply]
    simp [OAI.NumberTheory.Transcendence.mv_apply,pin_apply]
  · erw [Pi.single_apply]
    simp [OAI.NumberTheory.Transcendence.mv_apply,pin_apply,h]; rfl

private theorem fees {a : Arena} (K : Region) (i : I) (ys : I → a (CTag Unit K)) :
    let z := run (K.familyCLabels I).symm.toEquiv (packPi ys)
    defect (copZ K (eye ℤ i)) z (ys i) = Arena.D (ys i) (ys i) ∧
    defect (copZ K (pin ℤ i)) (ys i) z = Arena.D (ys i) (ys i) := by
  dsimp only
  constructor
  · refine (defect_run ..).trans (Eq.trans ?_ (defect_packPi_src i id ys (ys i)))
    refine congrArg (fun f => defect f (packPi ys) (ys i)) (funext fun p => ?_)
    change copZ K (eye ℤ i) ((K.familyCLabels _).symm p) = p i
    erw [eye_copZ,AddEquiv.apply_symm_apply]
  · refine (defect_run_target (K.familyCLabels I).symm ..).trans
      (Eq.trans ?_ (defect_packPi_tgt (Y := fun _ => CTag Unit K) i id (ys i) ys))
    refine congrArg (fun f => defect f (ys i) (packPi ys)) (funext fun p => ?_)
    exact pin_copZ K i p

end

@[implicit_reducible] def pinZ [M : World] (i : Ix) (j : i.E) : Band.IMat i .unit ℤ := ☆(pin ℤ j)
@[implicit_reducible] def eyeZ [M : World] (i : Ix) (j : i.E) : Band.IMat .unit i ℤ := ☆(eye ℤ j)

class StackData (M : World) [Arith M] : Prop where

  stack_viable {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x : Files a t i) (hx : ∀ j, (x j).Viable) : x.stack.Viable
  stack_fee {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x : Files a t i) (K : Band) (j : i.E) :
    let y := (x j).band K
    fee (K.mapZ (pinZ i j)) y (x.stack.band K) = fee (.id _) y y ∧
    fee (K.mapZ (eyeZ i j)) (x.stack.band K) y = fee (.id _) y y

theorem StackData.event : ∀ᵂ M, StackData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i
  · intro x hx
    exact ⟨localized_reindex (localized_reindex (localized_pile (fun j => (hx j).1)) _) _,
      Maxwell_creindex (Maxwell_cpile (fun j => (hx j).2)) _⟩
  · intro x K j
    rw [Band.rawZ,Band.rawZ,PairedData.tr_copZ,PairedData.tr_copZ,PairedData.tr_id,restrict_cfamily]
    exact fees K j (fun j => (x j).restrict (K.all _))

export StackData (
  stack_viable stack_fee)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
