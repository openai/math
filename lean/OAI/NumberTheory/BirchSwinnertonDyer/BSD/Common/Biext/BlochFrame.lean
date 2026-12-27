module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {R : Type} [CommRing R] {G H : GS R} {ι : Type} [Finite ι]
  (P : Biext G H) (q : ι → H.pts R)

@[instance_reducible]
def blochFrame (i : ι) : (P.bloch q).space ⟶ P.space where
  app _ x := x.frame i
  naturality _ _ _ := rfl

@[simp] theorem blochFrame_app (i : ι) {S : Type} [CommRing S] {f : R →+* S} (x) :
    (P.blochFrame q i).app f x = x.frame i := rfl

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
