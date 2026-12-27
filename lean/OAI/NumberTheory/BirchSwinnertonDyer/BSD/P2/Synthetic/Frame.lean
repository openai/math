module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Ready.Serve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Read


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

/-- The compact-seam assertion for two axes. -/
theorem PairChart.realizes {I : Type} [Fintype I] {W : PairSheet C}
    {R : ChDiagram (Divisor I) (Ind C)} {e : Bool ≃ I} {c : ℝ}
    (K : PairChart W R e) (st : Stat R c) (hw : W.IsTight c) :
    K.Realizes := by
  exact (K.correct st hw).realizes st

variable [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
  {W : Wire C} {f : ℝ}

theorem System.realizes {I : Type} [Fintype I] (S : System W f I)
    (e : Bool ≃ I) (hs : W.square.IsSharp (f^2)) :
    (S.square e).Realizes := by
  apply PairChart.realizes _ S.stat
  rw [Fintype.card_congr e.symm, Fintype.card_bool]
  exact hs.toIsTight

/-- Divisor complexes from a sharp wire. -/
theorem exists_system [Length.Multiplicative C]
    (hf : 0 < f) (h : W.HasLengths f) (hs : W.square.IsSharp (f^2))
    (I : Type) [Fintype I] : Nonempty (System W f I) := by
  exact Ready.system ⟨hf,h,by simpa [pow_two] using hs⟩

end Synthetic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
