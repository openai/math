module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.CrossZip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.GKit.Grades

/-!
# Cup products and units of geometric cords
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open ExtQ Sing

variable {R V : Type} [CommRing R]

namespace Dia
variable (D E : Dia (QP R)) (b : V → R →+* Qbar)

theorem cord_ptCup :
    (D.cord b).Pair (E.cord b) ((D.tensor E).cord b)
      (fun v => (D.ptCup E (arch (b v)) ℚ).overQ) where
  comm {v w} e x y := by
    -- As in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.inflate_ptCup`.
    have inflate (r x y) :
        ((D.tensor E).pt r).inflate ℂ (ext₂ ℂ (D.ptCup E r ℚ).overQ x y) =
          D.ptCup E r ℂ ((D.pt r).inflate ℂ x) ((E.pt r).inflate ℂ y) :=
      inflate_bilinear ℂ _ (D.ptCup_bilinear E r ℂ).map (D.extB_ptCup E r _) x y
    apply inflate_injective
    rw [inflate, fly_cord, fly_cord, fly_cord, inflate]
    simp only [Actor.cross_eq]
    let a : Mesh.Arrow b v w := e
    exact (Filter.eventually_pure.mp ((a.act.zip a.h.eq).cupping D E) _ _).symm

theorem cord_ptCup_slice (i j k) (h : i+j=k) :
    (D.cordN b i).Pair (E.cordN b j) ((D.tensor E).cordN b k)
      (fun v => (D.ptCup E (arch (b v)) ℚ).sliceProdQ i j k h) :=
  (D.cordKit b).sliceProdQ (E.cordKit b) ((D.tensor E).cordKit b)
    _ (D.cord_ptCup E b) i j k h

end Dia

namespace Cord

/-- A unit for an equivariant pairing is automatically invariant. -/
theorem Pair.fixed_unit {G : Mesh} {X : Cord G} {f} (hf : X.Pair X X f)
    (u) (l : ∀ v x, f v (u v) x = x) (r : ∀ v x, f v x (u v) = x) :
    X.Fixed u := by
  rw [← hf.curry.fixed_iff]
  · have e : (fun v => f v (u v)) = fun _ => LinearMap.id :=
      funext fun v => LinearMap.ext (l v)
    exact (congrArg (X.homObj X).Fixed e).mpr (hom_id X).fixed_map
  · intro v x y h
    exact (r v x).symm.trans ((LinearMap.congr_fun h (u v)).trans (r v y))

end Cord

namespace QP
open Dia

variable (X : QP R) (b : V → R →+* Qbar)

theorem cord_bCup :
    (X.cord b).Pair (X.cord b) (X.cord b)
      (fun v => (bCup (X.pt (arch (b v))) ℚ).overQ) :=
  let δ : of X ⟶ᵈ (of X).tensor (of X) := ofHom (ProdCat.diag X) ≫ᵈ (ofProd X X).inv
  (((of X).cord_ptCup (of X) b).compr₂ (δ.cord_B b)).congr_apply
    (fun v => diag_cupAlong X (ptFunctor (arch (b v))) ℚ)

theorem cord_bCup_slice (i j k) (h : i+j=k) :
    (X.cordN b i).Pair (X.cordN b j) (X.cordN b k)
      (fun v => (bCup (X.pt (arch (b v))) ℚ).sliceProdQ i j k h) :=
  (X.cordKit b).sliceProdQ (X.cordKit b) (X.cordKit b)
    (fun v => bCup (X.pt (arch (b v))) ℚ) (X.cord_bCup b) i j k h

theorem cord_bOne :
    (X.cord b).Fixed (fun v => bOne (X.pt (arch (b v))) ℚ) :=
  (X.cord_bCup b).fixed_unit _ (fun _ => bOne_bCup) (fun _ => bCup_bOne)

theorem cord_bOne_slice :
    (X.cordN b 0).Fixed (fun v => ⟨bOne (X.pt (arch (b v))) ℚ,deg_bOne (X.pt (arch (b v))) ℚ⟩) :=
  (((X.cordKit b).incl_via 0).fixed_iff (fun _ => DG.sliceIn_injective ..) _).mp
    (X.cord_bOne b)

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
