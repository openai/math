import OAI.CategoryTheory.DG.DGCat.Opposite
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Taking the opposite of a one-object category induces the corresponding operation on algebra
morphisms.
-/

/-! ## Vertical opposite on vacuum algebras -/

namespace OAI.CategoryTheory

noncomputable section

open DG _root_.CategoryTheory MonoidalCategory
open DGCat
set_option backward.isDefEq.respectTransparency false

namespace BigradedDG.Morita.DGAlgebra

def opp : DGAlgebra ⥤ DGAlgebra where
  obj a := a.op
  map f := DGCat.opp.map (asCategory.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma derives_opp : Homotopical opp := fun _ _ _ h => h

/-- The canonical binary tensorator of vertical opposite. -/
def oppPair (a b : DGAlgebra) : a.op ⊗ b.op ≅ (a ⊗ b).op :=
  let i := Functor.Monoidal.μIso DGCat.opp a.toCategory b.toCategory
  DGAlgebra.iso (atObj i.hom ((), ())) (atObj i.inv ((), ())) (Iso.refl _)

def oppUnit : scalarAlgebra ≅ scalarAlgebra.op :=
  let i := Functor.Monoidal.εIso DGCat.opp
  DGAlgebra.iso (atObj i.hom ()) (atObj i.inv ()) (Iso.refl _)

open Functor.LaxMonoidal

private def core : opp.CoreMonoidal where
  εIso := oppUnit
  μIso := oppPair
  μIso_hom_natural_left f x := asChain.map_injective
    (μ_natural_left (𝟭 _) (asChain.map f) x.complex)
  μIso_hom_natural_right x f := asChain.map_injective
    (μ_natural_right (𝟭 _) x.complex (asChain.map f))
  associativity x y z := asChain.map_injective
    (associativity (𝟭 _) x.complex y.complex z.complex)
  left_unitality x := asChain.map_injective (left_unitality (𝟭 _) x.complex)
  right_unitality x := asChain.map_injective (right_unitality (𝟭 _) x.complex)

instance : opp.Monoidal := core.toMonoidal

instance : opp.Braided where
  braided x y := asChain.map_injective
    (Functor.LaxBraided.braided (F := 𝟭 _) x.complex y.complex)

end BigradedDG.Morita.DGAlgebra

namespace DG.DerivedHom
variable {a b c d : BigradedDG.Morita.DGAlgebra}

def opp (f : DerivedHom a b) : DerivedHom a.op b.op :=
  BigradedDG.Morita.DGAlgebra.derives_opp.map f

lemma opp_ho (f : a ⟶ b) :
    opp (ho f) = ho (BigradedDG.Morita.DGAlgebra.opp.map f) :=
  BigradedDG.Morita.DGAlgebra.derives_opp.map_ho f

lemma opp_comp (f : DerivedHom a b) (g : DerivedHom b c) :
    opp (f ≫ g) = opp f ≫ opp g :=
  BigradedDG.Morita.DGAlgebra.derives_opp.map_comp f g

lemma opp_id (a : BigradedDG.Morita.DGAlgebra) : opp (𝟙 (Ho.of a)) = 𝟙 _ :=
  BigradedDG.Morita.DGAlgebra.derives_opp.map_id a

end DG.DerivedHom

end

end OAI.CategoryTheory
