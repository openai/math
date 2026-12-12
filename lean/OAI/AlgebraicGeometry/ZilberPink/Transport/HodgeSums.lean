module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LabelDisplacement
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs

/-! Coherence on sums. -/

public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid OAI.NumberTheory.Transcendence Groups PeriodBounds OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma renameP_sum (R : Region) (g : GL n ℤ_[2]) (h : GL m ℤ_[2])
    (x : DigitWindows.CTag (n ⊕ m) R) :
    R.sumCLabels n m (renameP R (glSum (g,h)) x) =
      (renameP R g (R.sumCLabels n m x).1, renameP R h (R.sumCLabels n m x).2) := by
  ext i
  · rcases i with ⟨i,b⟩
    change renameP R (glSum (g,h)) x (.inl i,b) =
      renameP R g (fun jb => x (.inl jb.1,jb.2)) (i,b)
    simp [renameP, reduceP, map_glSum, DigitWindows.ccontraAdd_apply,
      DigitWindows.ccontra_apply, Fintype.sum_sum_type, ← map_inv, glSum_val]
  · rcases i with ⟨i,b⟩
    change renameP R (glSum (g,h)) x (.inr i,b) =
      renameP R h (fun jb => x (.inr jb.1,jb.2)) (i,b)
    simp [renameP, reduceP, map_glSum, DigitWindows.ccontraAdd_apply,
      DigitWindows.ccontra_apply, Fintype.sum_sum_type, ← map_inv, glSum_val]

namespace Smooth
variable {x : Smooth n} {y : Smooth m}

lemma moveZ_sum (h : x.Regular) (k : y.Regular) :
    (x.sum y).moveZ = glSum (x.moveZ, y.moveZ) := by
  ext i j
  apply IsFractionRing.injective _ ℚ_[2]
  have e : (x.sum y).m = GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
      (glSum (x.moveZ, y.moveZ)) := by rw [map_glSum,h.move,k.move]; rfl
  exact congrArg (fun g => g.val i j) ((h.sum k).move.trans e)

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireBlockLaw.holds OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations.holds

variable {a : Arena} [a.FlagInterpolation] [a.Fold] [a.Spry] {t : Therm}
  {W : ℤ → ComplexState a t Unit}

lemma roll_frame {x : Smooth n} {p g} (h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F p g)
    (hw : ∀ i : ℤ, |i| ≤ x.B.L → (W i).Maxwell) :
    x.roll W = (StateSpace.cfamily (W ∘ p)).wire g := by
  refine Vec.Variations.assignment.choice h.positive (W := W) ?_ h
  intro i hi
  obtain ⟨j,rfl⟩ := (Vec.Variations.occurs h i).mp hi
  exact hw _ (abs_le.mpr (h.step_bounds j))

lemma roll_sum (h : x.Regular) (k : y.Regular)
    (hw : ∀ i : ℤ, |i| ≤ (x.sum y).B.L → (W i).Maxwell) :
    (x.sum y).roll W = (x.roll W).ctensor (y.roll W) := by
  obtain ⟨p,g,hg⟩ := Vec.Variations.frame h.positive
  obtain ⟨q,f,hf⟩ := Vec.Variations.frame k.positive
  have wx : (x.B.L : ℤ) ≤ (x.sum y).B.L := by exact_mod_cast le_max_left x.B.L y.B.L
  have wy : (y.B.L : ℤ) ≤ (x.sum y).B.L := by exact_mod_cast le_max_right x.B.L y.B.L
  rw [roll_frame (x := x.sum y) (hg.sum hf) hw, StateSpace.cfamily_sum,
    roll_frame hg (fun i e => hw _ (e.trans wx)), roll_frame hf (fun i e => hw _ (e.trans wy))]
  exact StateSpace.wire_ctensor ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit).ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hf.isUnit).ne_zero _ _

lemma rawSong_sum (h : x.Regular) (k : y.Regular)
    (hw : ∀ i : ℤ, |i| ≤ (x.sum y).B.L → (W i).Maxwell) (R : Region) :
    (x.sum y).rawSong W R = run (R.sumCLabels n m).symm.toEquiv
      (x.rawSong W R ⊠ y.rawSong W R) := by
  erw [rawSong, moveZ_sum h k, ← map_inv, roll_sum h k hw,
    HodgeBounds.ShearCalibration.restrict_zip, ← run_seq, rawSong, rawSong, ← run_par, ← run_seq]
  congr 1
  apply Equiv.ext; intro xy
  apply (R.sumCLabels n m).injective
  let e := R.sumCLabels n m
  change e (renameP R (glSum (x.moveZ⁻¹,y.moveZ⁻¹)) (e.symm xy)) =
    e (e.symm (renameP R x.moveZ⁻¹ xy.1, renameP R y.moveZ⁻¹ xy.2))
  erw [e.apply_symm_apply,renameP_sum,e.apply_symm_apply]
  rfl

end Smooth
end OAI.AlgebraicGeometry.ZilberPink.Transport
