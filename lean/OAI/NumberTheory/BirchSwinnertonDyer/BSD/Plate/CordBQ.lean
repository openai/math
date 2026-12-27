module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BQCone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup

/-!
# Cord morphisms on rational Betti

For diagrams of rational varieties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Cord Mesh

variable {X Y : Dia (QP ℚ)} {i : ℤ}

namespace Dia

/-- Total part on rational Betti as a Cord morphism. -/
lemma partQ (X : Dia (QP ℚ)) (i) :
    X.cordQ.HomQ X.cordQ (X.BQ.partLinear ℚ i) :=
  X.cord_part _ i

lemma inclQ (X : Dia (QP ℚ)) (i) :
    (X.cordNQ i).HomQ X.cordQ (into X.BQ i) :=
  X.cord_incl _ i

lemma projQ (X : Dia (QP ℚ)) (i) :
    X.cordQ.HomQ (X.cordNQ i) (X.BQ.sliceProjLinear ℚ i) :=
  X.cord_proj _ i

namespace Hom

/-- Rational Betti pull. -/
def BQL (u : X.Hom Y i) : Y.BQ →ₗ[ℚ] X.BQ :=
  u.BQ.toAddMonoidHom.toRatLinearMap

@[simp] lemma BQL_apply (u : X.Hom Y i) (x) : u.BQL x = u.BQ x := rfl

lemma cordBQL (u : X.Hom Y i) : Y.cordQ.HomQ X.cordQ u.BQL := by
  exact u.cord_B placeQ

def BQPiece (u : X.Hom Y i) (j k : ℤ) (h : j+i=k) :
    Y.BQ.slice j →ₗ[ℚ] X.BQ.slice k :=
  (u.BQ.sliceMap j k h).toRatLinearMap

@[simp] lemma BQPiece_apply (u : X.Hom Y i) (j k) (h) (x) :
    (u.BQPiece j k h x : X.BQ) = u.BQ x := rfl

lemma cordBQPiece (u : X.Hom Y i) (j k) (h) :
    (Y.cordNQ j).HomQ (X.cordNQ k) (u.BQPiece j k h) := by
  exact u.cord_B_sliceMap placeQ j k h

lemma coneSeq (u : X ⟶ᵈ Y) (h : u.BQ = 0) :
    X.cordQ.SeqQ u.cone.cordQ Y.cordQ u.π.BQL u.ι.BQL := by
  have s := u.lesBQ
  rw [h] at s
  refine ⟨u.π.cordBQL, u.ι.cordBQL, fun _ => ?_, fun _ => s.right, fun _ x => (s.left x).mp rfl⟩
  refine (injective_iff_map_eq_zero u.π.BQ).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (s.middle x).mp hx
  rfl

lemma coneSeqN (u : X ⟶ᵈ Y) (i j) (h : i+1=j)
    (hi : u.BQ.slice i = 0) (hj : u.BQ.slice j = 0) :
    (X.cordNQ i).SeqQ (u.cone.cordNQ j) (Y.cordNQ j)
      (u.π.BQPiece i j h) (u.ι.BQPiece j j (add_zero _)) := by
  have s := u.lesBQ
  refine ⟨u.π.cordBQPiece .., u.ι.cordBQPiece .., fun _ => ?_,
    fun _ => DG.exact_sliceMap s.right i j j h (add_zero _), fun _ x => ?_⟩
  · refine (injective_iff_map_eq_zero (u.π.BQ.sliceMap i j h)).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := (DG.exact_sliceMap s.middle i i j (add_zero _) h x).mp hx
    change u.BQ.slice i y = 0
    rw [hi]
    rfl
  · refine (DG.exact_sliceMap s.left j j j (add_zero _) (add_zero _) x).mp ?_
    change u.BQ.slice j x = 0
    rw [hj]
    rfl

lemma coneSeqN_full (u : X ⟶ᵈ Y) (hu : u.BQ = 0) (i j) (h : i+1=j) :
    (X.cordNQ i).SeqQ (u.cone.cordNQ j) (Y.cordNQ j)
      (u.π.BQPiece i j h) (u.ι.BQPiece j j (add_zero _)) := by
  exact u.coneSeqN i j h (by rw [hu]; rfl) (by rw [hu]; rfl)

end Hom
end Dia

namespace QP

lemma cordBQOne (X : QP ℚ) :
    ((Dia.of X).cordQ.Fixed fun _ => X.bqOne) :=
  X.cord_bOne placeQ

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
