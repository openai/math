module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA Growth HX

set_option synthInstance.maxSize 4096

variable {plain : Bool} (z : Plates plain)
variable (s : Slot) (p : HPrime) {I : NSA.Obj.{0}}

/-- Incidence maps -/
def rayCanon (t : Slot) (A : z.localMat p) :
    z.Y s p .canon ⟶ₕ z.Y t p .canon :=
  (z.resY s t p .canon).comp (z.fly s p .canon .canon A)

@[legal] theorem legal_rayCanon : Legal z.rayCanon := by unfold rayCanon; legal

variable [z.G.Small I]

/-- Joint rank -/
def fluency (t : I → Slot) (A : I → z.localMat p) :=
  (Hom.pi (fun i => z.rayCanon s p (t i) (A i))).rank

end OAI.NumberTheory.RankCircuits.Square.Plates
