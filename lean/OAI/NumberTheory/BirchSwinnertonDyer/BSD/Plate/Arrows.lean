module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.GKit.Grades

/-!
# Diagram arrows are morphisms on geometric cords
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Mesh CategoryTheory

variable {R V : Type} [CommRing R]
variable {D E : Dia (QP R)} {i : ℤ}

namespace Dia.Hom

variable (f : D.Hom E i) (b : V → R →+* Qbar)

theorem cord_B :
    (E.cord b).Hom (D.cord b) (fun v => ((f.pt (arch (b v))).B ℚ).overQ) where
  comm {v w} e x := by
    apply inflate_injective
    rw [inflate_B, fly_cord, fly_cord, inflate_B, Actor.cross_natural]

theorem cord_B_sliceMap (j k : ℤ) (h : j+i=k) :
    (E.cordN b j).Hom (D.cordN b k)
      (fun v => ((f.pt (arch (b v))).B ℚ).sliceMapQ j k h) :=
  (E.cordKit b).sliceMapQ (D.cordKit b)
    (fun v => (f.pt (arch (b v))).B ℚ) (f.cord_B b) j k h

theorem cord_B_slice (f : D ⟶ᵈ E) (n) :
    (E.cordN b n).Hom (D.cordN b n)
      (fun v => ((f.pt (arch (b v))).B ℚ).sliceQ n) :=
  f.cord_B_sliceMap b n n (add_zero _)

end Dia.Hom

namespace QP.Hom
open Sing

variable {X Y : QP R} (f : X ⟶ Y) (b : V → R →+* Qbar)

theorem cord_bPull :
    (Y.cord b).Hom (X.cord b)
      (fun v => (bPull (f.pt (arch (b v))).hom.continuous ℚ).overQ) :=
  (Dia.ofHom f).cord_B b

theorem cord_bPull_slice (n) :
    (Y.cordN b n).Hom (X.cordN b n)
      (fun v => (bPull (f.pt (arch (b v))).hom.continuous ℚ).sliceQ n) :=
  (Y.cordKit b).sliceQ (X.cordKit b)
    (fun v => bPull (f.pt (arch (b v))).hom.continuous ℚ)
    (f.cord_bPull b) n

end QP.Hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
