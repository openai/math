module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ZMT.Global


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon.Land

variable {X Y : Land} {f : X ⟶ Y}

theorem dense_open_finite (hs : SepMap f) (ht : Ft f) (hq : LQF f) :
    ∃ (W : Land) (j : X ⟶ W) (k : W ⟶ Y),
      Op j ∧ IsDominant j.scm ∧ FinMap k ∧ j ≫ k = f := by
  obtain ⟨_,j,k,hj,hd,hk,h⟩ := ZMT.finite_compactification f.scm
  refine ⟨Y.over k,arrow j,arrow k,?_,?_,?_,arrow_ext ?_⟩
  · rwa [Op,arrow_scm]
  · rwa [arrow_scm]
  · rwa [FinMap,arrow_scm]
  · rwa [comp_scm,arrow_scm,arrow_scm]

theorem open_finite (hs : SepMap f) (ht : Ft f) (hq : LQF f) :
    ∃ (W : Land) (j : X ⟶ W) (k : W ⟶ Y),
      Op j ∧ FinMap k ∧ j ≫ k = f := by
  obtain ⟨W,j,k,hj,-,h⟩ := dense_open_finite hs ht hq
  exact ⟨W,j,k,hj,h⟩

end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
