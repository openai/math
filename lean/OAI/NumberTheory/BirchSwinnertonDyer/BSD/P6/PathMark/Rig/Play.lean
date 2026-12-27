module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Encore

/-!
# Performance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open CategoryTheory Common Mesh TruncPath
open scoped Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] {m : ℤ}
variable {a : ℚ →+* R} {ha : a.Smooth}
variable {a' : Qbar →+* S} (ha' : a'.Smooth) [(QP.spec a' ha').AffCurve]

/-- Performance upon restriction to any pointed affine curve over Qbar. -/
theorem play {b : Beat m} {k : ℚ} {W U : Cord meshQ} {ι π test}
    (h : ReadyQ a ha b k W U ι π test)
    (r : BaseRect a a' (placeQ ())) (x : (Sch.spec a').pt (.id Qbar))
    (hm : 1 ≤ m.toNat)
    (d : Split (H := W.algRes) (U := U.algRes) (fun _ => ι) (fun _ => π)) :
    Audible (P := specPath a' ha' placeAlg m.toNat x x)
      b (fun _ => centered)
      (d.hue (fun v =>
        (Sing.head _ hm).flip ∘ₗ r.pullBase (show (arch (placeAlg v)).comp (placeQ ()) =
          archQ from Subsingleton.elim _ _) ∘ₗ test) k) := by
  exact playAux ha' h r x hm d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
