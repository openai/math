module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelFun
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelRepresentableImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
namespace Sch.RelFun

variable {R : Type} [CommRing R] {X : Sch R} (F : X.RelFun)

/-- Relative representability (testing on affines) implies representability. -/
theorem representable (h : F.Representable) :
    Nonempty (SchemeModel (@F.pt) (@F.map)) := by
  exact F.representable_impl h

@[instance_reducible] def total (h : F.Representable) : Sch R where
  pt := F.pt
  map := F.map
  representable := F.representable h

def morphism (h : F.Representable) : F.total h ⟶ X where
  app _ := F.proj
  naturality := F.naturality

end Sch.RelFun
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
