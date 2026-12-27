module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
namespace LineBundle
variable {R : Type} [CommRing R] {X : Sch R} (L : LineBundle X)

theorem framesRepresentable :
    Nonempty (SchemeModel (fun f => L.Total f) (fun i h => L.mapTotal i h)) := by
  exact L.framesRepresentable_impl

/-- Frame bundle, the total punctured line. -/
@[instance_reducible]
def frames : Sch R where
  pt := L.Total
  map := L.mapTotal
  representable := L.framesRepresentable

@[instance_reducible]
def framesProj : L.frames ⟶ X where
  app _ x := x.point
  naturality _ _ _ := rfl

@[simp] theorem framesProj_app {S : Type} [CommRing S] {f : R →+* S} (x) : L.framesProj.app f x = x.point := rfl

theorem frames_bc {S : Type} [CommRing S] {f : R →+* S} :
    (L.bc f).frames = L.frames.bc f := rfl

theorem framesProj_bc {S : Type} [CommRing S] {f : R →+* S} :
    (L.bc f).framesProj = L.framesProj.bc f := rfl

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
