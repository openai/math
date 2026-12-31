module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Twist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.ColumnsTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Twisting a coding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable [SemilatticeSup P] [Nonempty P]

namespace Raw.Coding

open CategoryTheory.Langlands

variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
  (c : Coding a g) (Z : (U.ranked C).cat)

def twist : Coding (fun i => (a i).twist (Z.rep i)) (g.map _ (tLeft_exact Z)) where
  out p i := Z.rep i ◁ₐ c.out p i
  onto p := by
    filter_upwards [c.onto p] with i hi
    exact ⟨(tLeft_exact _).map_monic hi.1,
      ((tLeft_exact _).sub_range _).symm.trans (congrArg _ hi.2)⟩
  map {p q} h := by
    obtain ⟨f, hf, he⟩ := c.map h
    refine ⟨fun i => Z.rep i ◁ₐ f i, ?_, ?_⟩
    · exact ((U.ranked C).map_whiskerLeft Z _ _ f).trans (congrArg (tLeft Z).map hf)
    · filter_upwards [he] with i hi
      exact (wl_seq _ _ _).symm.trans (congrArg (tLeft _).map hi)

theorem twist_cols {J : Type*} [Finite J] (p) (s : ∀ i, Sb (copies J (a i).Y)) :
    (tLeft Z).columns (c.cols p s) =
      (c.twist Z).cols p (fun i => (tLeft (Z.rep i)).columns (s i)) := by
  unfold cols
  rw [← (U.ranked C).columns_tLeft]
  refine congrArg ((U.ranked C).columns (Z ⊗ₒ g.obj p)) (funext fun i => ?_)
  have h := ((tLeft (Z.rep i)).carries_map (c.out p i)).colVia_pull (tLeft_exact _) (s i)
  rw [AF.colVia_refl, AF.colVia_refl] at h
  exact h

end Raw.Coding

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
