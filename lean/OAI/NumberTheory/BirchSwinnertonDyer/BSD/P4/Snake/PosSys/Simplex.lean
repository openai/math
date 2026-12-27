module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.FacesBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Simplex

/-!
# Positive tuples resolve into total simplices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

namespace PosSys

lemma TermSES.faces {X Y Z : PosSys S C K} {f : Hom [] X Y} {g : Hom [] Y Z}
    (h : TermSES f g) : IsSES f.faces g.faces :=
  .of_app (fun s => h.slot (apex_in s) (forest_rays s))

lemma quasiIso_aug {D : Type*} [Category* D] [Abelian D]
    (X : PosSys S C K)
    (M : (T ⥤ C) ⥤ CochainComplex D ℤ)
    [PreservesFiniteLimits M] [PreservesFiniteColimits M] :
    QuasiIso (X.aug M) := by
  exact Impl.quasiIso_aug X M

end PosSys
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
