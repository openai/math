module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact

/-! Heights in exact sequences. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
namespace BSD.P4.Primary
open Common

variable (A B C : Primary)

private lemma test (p : Nat.Primes) (a b : ℤ) :
    (A.obj.localRep p).DRWeights a b ↔
      Hodge.Weights (Hodge.base p) (A.obj.localRep p).V a b := by
  rw [MatRep.drWeights_iff, and_iff_right]
  exact ((MatRep.drWeights_iff ..).mp (A.height_spec.localRep p)).1

public lemma weights_iff_of_ses
    (i : A.obj ⟶ B.obj) (j : B.obj ⟶ C.obj)
    (h : Nonempty (Matrix.Splitting i.matrix j.matrix))
    {a b : ℤ} :
    B.obj.DRWeights a b ↔ A.obj.DRWeights a b ∧ C.obj.DRWeights a b := by
  simp only [Coeff.drWeights_iff, test, ← forall_and]
  refine forall_congr' fun p => ?_

  have hb := (MatRep.isDR_iff _).mp
    (((MatRep.drWeights_iff ..).mp (B.height_spec.localRep p)).1)
  let z := h.some.map (Int.castRingHom ℚ_[p])
  have hi : Injective (i.localV p).hom := z.injective
  have hj : Surjective (j.localV p).hom := z.surjective
  have he : Exact (i.localV p).hom (j.localV p).hom := z.exact_iff
  exact ⟨fun w => ⟨w.inj _ hi, w.surj hb.isDR _ hj⟩,
    fun w => Hodge.Weights.extension hb.isDR hi he hj w.1 w.2⟩

public lemma height_eq_max_of_ses
    (i : A.obj ⟶ B.obj) (j : B.obj ⟶ C.obj)
    (h : Nonempty (Matrix.Splitting i.matrix j.matrix)) :
    B.height = max A.height C.height := by
  have e (n : ℕ) (hn : 1 ≤ n) : B.height ≤ n ↔ max A.height C.height ≤ n := by
    rw [max_le_iff, B.height_le_iff hn, A.height_le_iff hn, C.height_le_iff hn]
    exact weights_iff_of_ses A B C i j h
  exact le_antisymm ((e _ (le_max_of_le_left A.one_le_height)).2 le_rfl)
    ((e _ B.one_le_height).1 le_rfl)

public lemma height_sum : (A.sum B).height = max A.height B.height :=
  height_eq_max_of_ses A (A.sum B) B (Coeff.inl ..) (Coeff.snd ..)
    ⟨Matrix.Splitting.standard ..⟩

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
