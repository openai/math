import OAI.Geometry.DiskEmbedding.CubicalCertificate

/-!
Removing three open tubular neighborhoods from the three-torus gives the exterior of two solid
tori inside a solid torus. Cubical decompositions identify their boundary markings.
-/

namespace OAI.Geometry.DiskEmbedding.ModelTorus

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open CubicalCertificate

abbrev TwoPlanes := Topology.Cell.Plane×Topology.Cell.Plane

abbrev ThreePlanes := TwoPlanes×Topology.Cell.Plane

def endpoints := negEnd∪posEnd

def square := interval ×ⁿ interval

def left := negEnd ×ⁿ interval

def right := posEnd ×ⁿ interval

def bottom := interval ×ⁿ negEnd

def top := interval ×ⁿ posEnd

def leftEnds := negEnd ×ⁿ endpoints

def rightEnds := posEnd ×ⁿ endpoints

def bottomEnds := endpoints ×ⁿ negEnd

def topEnds := endpoints ×ⁿ posEnd

def edges := left ∪ right ∪ bottom ∪ top

def seam := right ×ⁿ right \ ((right\rightEnds) ×ⁿ (right\rightEnds))

def puncturedTorus := edges ×ⁿ edges \ ((right\rightEnds) ×ⁿ (right\rightEnds))

def lowerDisk := puncturedTorus \ (edges ×ⁿ (left\leftEnds)) ∪ square ×ⁿ leftEnds

def upperDisk := puncturedTorus \ ((left\leftEnds) ×ⁿ edges) ∪ leftEnds ×ⁿ square

def verticalEdge (east : Bool) := if east then right else left

def lowerPoint (east : Bool) := (if east then posEnd else negEnd) ×ⁿ negEnd

def upperPoint (east : Bool) := (if east then posEnd else negEnd) ×ⁿ posEnd

def slab (east : Bool) :=
  puncturedTorus ×ⁿ verticalEdge east ∪ square ×ⁿ left ×ⁿ lowerPoint east ∪
    left ×ⁿ square ×ⁿ upperPoint east

def slabBoundary (east : Bool) :=
  lowerDisk ×ⁿ lowerPoint east ∪ upperDisk ×ⁿ upperPoint east ∪ seam ×ⁿ verticalEdge east

private theorem right_isCell :
    Topology.Cell.IsCell 3 (slab true).carrier (slabBoundary true).carrier := by
 let a := posCell ⊠ᵒ intervalCell ⊠ᵒ (negCell ⊠ᵒ intervalCell) ⊠ᵒ (posCell ⊠ᵒ intervalCell)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ posCell) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ negCell) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (intervalPosFace ▷ᵒ posCell ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ◁ᵒ intervalPosFace ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ posCell) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (posCell ◁ᵒ intervalPosFace) ▷ᵒ (posCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ ((intervalCell ◁ᵒ intervalNegFace).swap) ▷ᵒ
       (posCell ⊠ᵒ posCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (prod_faces (negCell ⊠ᵒ intervalCell) (intervalCell ⊠ᵒ negCell)
       (posCell ◁ᵒ intervalPosFace)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ posCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ posCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ posCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ
       (posCell ⊠ᵒ negCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((prod_faces (intervalCell ⊠ᵒ negCell) (negCell ⊠ᵒ intervalCell)
         ((posCell ◁ᵒ intervalNegFace).swap)).swap) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ negCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap ▷ᵒ
       (posCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 exact a.certify (slab true) (slabBoundary true) (by decide +kernel) (by decide +kernel)

private theorem left_isCell :
    Topology.Cell.IsCell 3 (slab false).carrier (slabBoundary false).carrier := by
 let a := posCell ⊠ᵒ intervalCell ⊠ᵒ (negCell ⊠ᵒ intervalCell) ⊠ᵒ (negCell ⊠ᵒ intervalCell)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ posCell) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ negCell) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (intervalPosFace ▷ᵒ posCell ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ◁ᵒ intervalPosFace ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (intervalNegFace ▷ᵒ posCell) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (posCell ◁ᵒ intervalPosFace) ▷ᵒ (negCell ⊠ᵒ intervalCell))
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ ((intervalCell ◁ᵒ intervalNegFace).swap) ▷ᵒ
       (negCell ⊠ᵒ posCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (prod_faces (negCell ⊠ᵒ intervalCell) (intervalCell ⊠ᵒ negCell)
       (negCell ◁ᵒ intervalPosFace)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ posCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ posCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ posCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ intervalCell) ▷ᵒ
       (negCell ⊠ᵒ negCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((prod_faces (intervalCell ⊠ᵒ negCell) (negCell ⊠ᵒ intervalCell)
         ((negCell ◁ᵒ intervalNegFace).swap)).swap) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ negCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap ▷ᵒ
       (negCell ⊠ᵒ intervalCell)) (by decide +kernel) (by decide +kernel)
 exact a.certify (slab false) (slabBoundary false) (by decide +kernel) (by decide +kernel)

theorem slab_isCell (east) :
    Topology.Cell.IsCell 3 (slab east).carrier (slabBoundary east).carrier := by
  cases east; exact left_isCell;exact right_isCell

theorem lowerDisk_isCell : Topology.Cell.IsCell 2 lowerDisk.carrier seam.carrier := by
 let a := posCell ⊠ᵒ intervalCell ⊠ᵒ (intervalCell ⊠ᵒ posCell)
 let a :=
   a.attach (intervalPosFace ▷ᵒ posCell ▷ᵒ (intervalCell ⊠ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (negCell ◁ᵒ intervalPosFace ▷ᵒ (intervalCell ⊠ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (posCell ◁ᵒ intervalPosFace)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ intervalCell ◁ᵒ (intervalPosFace ▷ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalNegFace ▷ᵒ posCell ▷ᵒ (intervalCell ⊠ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ◁ᵒ intervalPosFace ▷ᵒ (intervalCell ⊠ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ posCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ negCell).swap ▷ᵒ (posCell ⊠ᵒ intervalCell)).swap)
     (by decide +kernel) (by decide +kernel)
 exact a.certify lowerDisk seam (by decide +kernel) (by decide +kernel)

theorem upperDisk_isCell : Topology.Cell.IsCell 2 upperDisk.carrier seam.carrier := by
 let a := intervalCell ⊠ᵒ posCell ⊠ᵒ (posCell ⊠ᵒ intervalCell)
 let a :=
   a.attach (intervalCell ⊠ᵒ posCell ◁ᵒ (intervalPosFace ▷ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalCell ⊠ᵒ posCell ◁ᵒ (negCell ◁ᵒ intervalPosFace)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ◁ᵒ intervalPosFace ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalPosFace ▷ᵒ negCell ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalCell ⊠ᵒ negCell ◁ᵒ (intervalNegFace ▷ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalCell ⊠ᵒ negCell ◁ᵒ (posCell ◁ᵒ intervalPosFace)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((posCell ⊠ᵒ intervalCell ◁ᵒ ((intervalNegFace ▷ᵒ posCell).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ posCell ◁ᵒ ((intervalCell ◁ᵒ intervalNegFace).swap)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ posCell).swap ▷ᵒ (intervalCell ⊠ᵒ negCell)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (negCell ⊠ᵒ negCell ◁ᵒ ((intervalCell ◁ᵒ intervalNegFace).swap)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (((intervalNegFace ▷ᵒ negCell).swap ▷ᵒ (intervalCell ⊠ᵒ negCell)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((posCell ⊠ᵒ intervalCell ◁ᵒ ((intervalNegFace ▷ᵒ negCell).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 exact a.certify upperDisk seam (by decide +kernel) (by decide +kernel)

def lowerFaceBoundary := left ×ⁿ bottom \ ((left\leftEnds) ×ⁿ (bottom\bottomEnds))

def upperFaceBoundary := left ×ⁿ top \ ((left\leftEnds) ×ⁿ (top\topEnds))

def lowerMeridianDisk :=
  (edges ×ⁿ edges \ (edges ×ⁿ (top\topEnds))) \ ((left\leftEnds) ×ⁿ (bottom\bottomEnds)) ∪
    square ×ⁿ topEnds

def upperMeridianDisk :=
  (edges ×ⁿ edges \ (edges ×ⁿ (bottom\bottomEnds))) \ ((left\leftEnds) ×ⁿ (top\topEnds)) ∪
    square ×ⁿ bottomEnds

theorem lowerMeridianDisk_isCell :
    Topology.Cell.IsCell 2 lowerMeridianDisk.carrier lowerFaceBoundary.carrier := by
 let a := negCell ⊠ᵒ intervalCell ⊠ᵒ (posCell ⊠ᵒ intervalCell)
 let a :=
   a.attach (intervalNegFace ▷ᵒ posCell ▷ᵒ (posCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ◁ᵒ intervalPosFace ▷ᵒ (posCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalPosFace ▷ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (negCell ◁ᵒ intervalNegFace)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalPosFace ▷ᵒ posCell ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (negCell ◁ᵒ intervalPosFace ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (((intervalPosFace ▷ᵒ posCell).swap ▷ᵒ (intervalCell ⊠ᵒ negCell)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (posCell ⊠ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((posCell ◁ᵒ intervalPosFace).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((negCell ◁ᵒ intervalPosFace).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalPosFace ▷ᵒ negCell).swap ▷ᵒ (intervalCell ⊠ᵒ negCell)).swap)
     (by decide +kernel) (by decide +kernel)
 exact a.certify lowerMeridianDisk lowerFaceBoundary (by decide +kernel) (by decide +kernel)

theorem upperMeridianDisk_isCell :
    Topology.Cell.IsCell 2 upperMeridianDisk.carrier upperFaceBoundary.carrier := by
 let a := negCell ⊠ᵒ intervalCell ⊠ᵒ (posCell ⊠ᵒ intervalCell)
 let a :=
   a.attach (intervalNegFace ▷ᵒ posCell ▷ᵒ (posCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ◁ᵒ intervalPosFace ▷ᵒ (posCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (intervalPosFace ▷ᵒ posCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (posCell ⊠ᵒ intervalCell ◁ᵒ (negCell ◁ᵒ intervalPosFace)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (intervalPosFace ▷ᵒ posCell ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (negCell ◁ᵒ intervalPosFace ▷ᵒ (negCell ⊠ᵒ intervalCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach (((intervalPosFace ▷ᵒ posCell).swap ▷ᵒ (intervalCell ⊠ᵒ posCell)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (posCell ⊠ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((posCell ◁ᵒ intervalNegFace).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach ((intervalCell ◁ᵒ intervalNegFace).swap ▷ᵒ (negCell ⊠ᵒ negCell)) (by decide +kernel)
     (by decide +kernel)
 let a :=
   a.attach ((intervalCell ⊠ᵒ negCell ◁ᵒ ((negCell ◁ᵒ intervalNegFace).swap)).swap)
     (by decide +kernel) (by decide +kernel)
 let a :=
   a.attach (((intervalPosFace ▷ᵒ negCell).swap ▷ᵒ (intervalCell ⊠ᵒ posCell)).swap)
     (by decide +kernel) (by decide +kernel)
 exact a.certify upperMeridianDisk upperFaceBoundary (by decide +kernel) (by decide +kernel)

end

end OAI.Geometry.DiskEmbedding.ModelTorus

namespace OAI.Geometry.DiskEmbedding.ModelTorus

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open CubicalCertificate

def openSquare : Set OAI.Topology.Cell.Plane := square.carrier \ edges.carrier

@[simp] lemma square_eq_box : square.carrier = Topology.Cell.unitBox OAI.Topology.Cell.Plane := by
 ext x
 rw[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
 simp only[Real.norm_eq_abs, abs_le]
 rfl

namespace EncodedProduct

@[simp] lemma carrier_prod {X Y}[BitPartition X][BitPartition Y] (u : EncodedSet X)
    (v : EncodedSet Y) :
    (u ×ⁿ v).carrier = u.carrier×ˢv.carrier := rfl

@[simp] lemma carrier_diff {X}[BitPartition X] (u v : EncodedSet X) :
    (u\v).carrier = u.carrier\v.carrier := rfl

@[simp] lemma carrier_union {X}[BitPartition X] (u v : EncodedSet X) :
    (u∪v).carrier = u.carrier∪v.carrier := rfl

end EncodedProduct

@[simp] lemma edges_eq_boundary : edges.carrier = Topology.Cell.boxBoundary OAI.Topology.Cell.Plane := by
 have t := (intervalCell ⊠ᵒ intervalCell).boundary.eq_of_bits edges (by decide +kernel)
 rw [← t]
 change ((endpoints.carrier ×ˢ Icc _ _) ∪ (Icc _ _ ×ˢ endpoints.carrier)) =
   sphere ((0, 0) : Topology.Cell.Plane) 1
 have e : endpoints.carrier = sphere 0 1 := by
    ext; simp[endpoints]; change (_ = -1 ∨ _ = 1) ↔ _; grind
 have p : Icc (-1:ℝ) 1 = closedBall 0 1:=by ext; simp[abs_le]
 rw[e, p, sphere_prod]

@[simp] lemma openSquare_eq_ball : openSquare = ball 0 1 := by
 unfold openSquare
 rw [square_eq_box, edges_eq_boundary]
 ext; simp [Topology.Cell.unitBox, Topology.Cell.boxBoundary]

def solidTorus : EncodedSet TwoPlanes := square ×ⁿ edges

def boundaryTorus : EncodedSet TwoPlanes := edges ×ⁿ edges

def threeTorus : EncodedSet ThreePlanes := edges ×ⁿ edges ×ⁿ edges

@[simp] def leftPoint (s : ℝ) : OAI.Topology.Cell.Plane := (-1, s)

@[simp] def rightPoint (s : ℝ) : OAI.Topology.Cell.Plane := (1, s)

@[simp] def bottomPoint (s : ℝ) : OAI.Topology.Cell.Plane := (s, -1)

@[simp] def topPoint (s : ℝ) : OAI.Topology.Cell.Plane := (s, 1)

@[simp] def outerFaceMap (x : Topology.Cell.Plane) : TwoPlanes := (rightPoint x.1, rightPoint x.2)

@[simp] def lowerFaceMap (y : Topology.Cell.Plane) : TwoPlanes := (leftPoint y.2, bottomPoint y.1)

@[simp] def upperFaceMap (y : Topology.Cell.Plane) : TwoPlanes := (leftPoint y.2, topPoint (-y.1))

lemma negEnd_eq : negEnd.carrier = {-1} := rfl

lemma posEnd_eq : posEnd.carrier = {1} := rfl

lemma interval_eq : interval.carrier = Icc (-1) 1 := rfl

lemma outerFaceMap_injective : Injective outerFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp

lemma lowerFaceMap_injective : Injective lowerFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp [and_comm]

lemma upperFaceMap_injective : Injective upperFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp [and_comm]

lemma lowerFace_boundary : lowerFaceMap '' edges.carrier = lowerFaceBoundary.carrier := by
 unfold lowerFaceBoundary
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, edges, left, right, bottom, top, leftEnds, bottomEnds, endpoints, negEnd_eq,
     posEnd_eq, interval_eq]
 grind

lemma upperFace_boundary : upperFaceMap '' edges.carrier = upperFaceBoundary.carrier := by
 unfold upperFaceBoundary
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, edges, left, right, bottom, top, leftEnds, topEnds, endpoints, negEnd_eq,
     posEnd_eq, interval_eq]
 constructor; grind
 intro z; exact ⟨-v, by grind⟩

lemma outerFace_boundary : outerFaceMap '' edges.carrier = seam.carrier := by
 unfold seam
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, edges, left, right, bottom, top, rightEnds, endpoints, negEnd_eq, posEnd_eq,
     interval_eq]
 grind

lemma lowerFace_image : lowerFaceMap '' square.carrier = (left ×ⁿ bottom).carrier := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, left, bottom, negEnd_eq, interval_eq]
 grind

lemma upperFace_image : upperFaceMap '' square.carrier = (left ×ⁿ top).carrier := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, left, top, negEnd_eq, posEnd_eq, interval_eq]
 constructor; grind
 intro z; exact ⟨-v, by grind⟩

lemma outerFace_image : outerFaceMap '' square.carrier = (right ×ⁿ right).carrier := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, right, posEnd_eq, interval_eq]
 grind

def outerSlot (z : TwoPlanes) : ThreePlanes := (outerFaceMap z.1, z.2)

def lowerSlot (z : TwoPlanes) : ThreePlanes := ((z.1, (lowerFaceMap z.2).1), (lowerFaceMap z.2).2)

def upperSlot (z : TwoPlanes) : ThreePlanes := (((upperFaceMap z.2).1, z.1), (upperFaceMap z.2).2)

lemma injective_lowerSlot : Injective lowerSlot := by
  rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [lowerSlot]; tauto

lemma injective_upperSlot : Injective upperSlot := by
  rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [upperSlot]; tauto

lemma injective_outerSlot : Injective outerSlot := by
  rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [outerSlot]

@[fun_prop] lemma continuous_lowerSlot : Continuous lowerSlot := by
  unfold lowerSlot lowerFaceMap leftPoint bottomPoint; fun_prop

@[fun_prop] lemma continuous_upperSlot : Continuous upperSlot := by
  unfold upperSlot upperFaceMap leftPoint topPoint; fun_prop

def lowerTube (U : EncodedSet Topology.Cell.Plane) := U ×ⁿ left ×ⁿ bottom

def upperTube (U : EncodedSet Topology.Cell.Plane) := left ×ⁿ U ×ⁿ top

def outerTube := right ×ⁿ right ×ⁿ edges

def outerSide := seam ×ⁿ edges

def lowerSide (U) := lowerTube U \ (U ×ⁿ (left\leftEnds) ×ⁿ (bottom\bottomEnds))

def upperSide (U) := upperTube U \ ((left\leftEnds) ×ⁿ U ×ⁿ (top\topEnds))

def lowerFilling :=
  ((left ×ⁿ edges ×ⁿ edges \ (left ×ⁿ edges ×ⁿ (top\topEnds))) \ (left ×ⁿ (left\leftEnds) ×ⁿ
        (bottom\bottomEnds))
  ) ∪ left ×ⁿ square ×ⁿ topEnds

def upperFilling :=
  ((edges ×ⁿ left ×ⁿ edges \ (edges ×ⁿ left ×ⁿ (bottom\bottomEnds))) \
      ((left\leftEnds) ×ⁿ left ×ⁿ (top\topEnds))) ∪ square ×ⁿ left ×ⁿ bottomEnds

lemma image_outer_boundary : outerSlot '' boundaryTorus.carrier = outerSide.carrier := by
 change Prod.map outerFaceMap id '' (edges.carrier×ˢedges.carrier) = seam.carrier×ˢedges.carrier
 rw[prodMap_image_prod, outerFace_boundary, image_id]

lemma image_outer_solid : outerSlot '' solidTorus.carrier = outerTube.carrier := by
 change Prod.map outerFaceMap id '' (square.carrier×ˢedges.carrier) =
   (right×ⁿright).carrier×ˢedges.carrier
 rw[prodMap_image_prod, outerFace_image, image_id]

lemma mem_lowerSlot {U V : Set Topology.Cell.Plane} (z : ThreePlanes) :
  z ∈ lowerSlot '' (U ×ˢ V) ↔ z.1.1 ∈ U ∧ (z.1.2, z.2) ∈ lowerFaceMap '' V := by
  rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
  simp [lowerSlot, mem_image, and_assoc]

lemma mem_upperSlot {U V : Set Topology.Cell.Plane} (z : ThreePlanes) :
  z ∈ upperSlot '' (U ×ˢ V) ↔ z.1.2 ∈ U ∧ (z.1.1, z.2) ∈ upperFaceMap '' V := by
  rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
  simp [upperSlot, mem_image, and_assoc, exists_and_left]

lemma image_lower_tube (U) : lowerSlot '' (U.carrier×ˢsquare.carrier) = (lowerTube U).carrier := by
 ext z; rw [mem_lowerSlot, lowerFace_image]
 simp only [lowerTube, EncodedProduct.carrier_prod, mem_prod]
 tauto

lemma image_lower_side (U) : lowerSlot '' (U.carrier×ˢedges.carrier) = (lowerSide U).carrier := by
 ext z; rw [mem_lowerSlot, lowerFace_boundary]
 simp only [lowerFaceBoundary, lowerSide, lowerTube, EncodedProduct.carrier_prod,
     EncodedProduct.carrier_diff, mem_prod, Set.mem_sdiff]
 tauto

lemma mem_lowerFilling (u v t : Topology.Cell.Plane) :
 ((u, v), t) ∈ lowerFilling.carrier ↔ u ∈ left.carrier ∧ (v, t) ∈ lowerMeridianDisk.carrier := by
 simp only [lowerFilling, lowerMeridianDisk, EncodedProduct.carrier_prod,
     EncodedProduct.carrier_diff, EncodedProduct.carrier_union, mem_prod, mem_union, Set.mem_sdiff]
 tauto

lemma image_upper_tube (U) : upperSlot '' (U.carrier×ˢsquare.carrier) = (upperTube U).carrier := by
 ext z; rw [mem_upperSlot, upperFace_image]
 simp only [upperTube, EncodedProduct.carrier_prod, mem_prod]
 tauto

lemma image_upper_side (U) : upperSlot '' (U.carrier×ˢedges.carrier) = (upperSide U).carrier := by
 ext z; rw [mem_upperSlot, upperFace_boundary]
 simp only [upperFaceBoundary, upperSide, upperTube, EncodedProduct.carrier_prod,
     EncodedProduct.carrier_diff, mem_prod, Set.mem_sdiff]
 tauto

lemma mem_upperFilling (u v t : Topology.Cell.Plane) :
 ((u, v), t) ∈ upperFilling.carrier ↔ v ∈ left.carrier ∧ (u, t) ∈ upperMeridianDisk.carrier := by
 simp only [upperFilling, upperMeridianDisk, EncodedProduct.carrier_prod,
     EncodedProduct.carrier_diff, EncodedProduct.carrier_union, mem_prod, mem_union, Set.mem_sdiff]
 tauto

def holes : EncodedSet ThreePlanes :=
  outerTube \ outerSide ∪ (lowerTube edges \ lowerSide edges) ∪ (upperTube edges \ upperSide edges)

def complement : EncodedSet ThreePlanes := threeTorus \ holes

def filledComplement : EncodedSet ThreePlanes := complement ∪ lowerSide square ∪ upperSide square

lemma holes_eq :
   holes.carrier =
    outerSlot '' (openSquare ×ˢ edges.carrier) ∪ lowerSlot '' (edges.carrier ×ˢ openSquare) ∪
      upperSlot '' (edges.carrier ×ˢ openSquare) := by
 have h : openSquare×ˢedges.carrier = solidTorus.carrier\boundaryTorus.carrier := by
    ext; simp [openSquare, solidTorus, boundaryTorus]; grind
 rw [h, image_sdiff injective_outerSlot, image_outer_boundary, image_outer_solid]
 have k: edges.carrier×ˢopenSquare=edges.carrier×ˢsquare.carrier\(edges.carrier×ˢedges.carrier):= by ext;simp [openSquare]; grind
 rw [k, image_sdiff injective_lowerSlot, image_sdiff injective_upperSlot, image_lower_side edges,
     image_upper_side edges, image_lower_tube, image_upper_tube]
 rfl

lemma lowerSlot_subset : lowerSlot '' solidTorus.carrier ⊆ filledComplement.carrier := by
 rw [solidTorus, EncodedProduct.carrier_prod, image_lower_side square]
 exact (lowerSide square).subset_of_bits filledComplement (by decide +kernel)

lemma upperSlot_subset : upperSlot '' solidTorus.carrier ⊆ filledComplement.carrier := by
 rw [solidTorus, EncodedProduct.carrier_prod, image_upper_side square]
 exact (upperSide square).subset_of_bits filledComplement (by decide +kernel)

lemma disjoint_inner_slots :
    Disjoint (lowerSlot '' solidTorus.carrier) (upperSlot '' solidTorus.carrier) := by
 rw [disjoint_iff_inter_eq_empty, solidTorus, EncodedProduct.carrier_prod, image_lower_side,
     image_upper_side]
 exact (lowerSide square∩upperSide square).eq_of_bits (EncodedSet.empty ThreePlanes)
   (by decide +kernel)

lemma outer_disjoint_lower :
    Disjoint (outerSlot '' boundaryTorus.carrier) (lowerSlot '' solidTorus.carrier) := by
 rw [disjoint_iff_inter_eq_empty, image_outer_boundary, solidTorus, EncodedProduct.carrier_prod,
     image_lower_side]
 exact (outerSide∩lowerSide square).eq_of_bits (EncodedSet.empty ThreePlanes) (by decide +kernel)

lemma outer_disjoint_upper :
    Disjoint (outerSlot '' boundaryTorus.carrier) (upperSlot '' solidTorus.carrier) := by
 rw [disjoint_iff_inter_eq_empty, image_outer_boundary, solidTorus, EncodedProduct.carrier_prod,
     image_upper_side]
 exact (outerSide∩upperSide square).eq_of_bits (EncodedSet.empty ThreePlanes) (by decide +kernel)

lemma complement_eq :
    complement.carrier = filledComplement.carrier \ (lowerSlot ''
        (solidTorus.carrier\boundaryTorus.carrier) ∪ upperSlot ''
        (solidTorus.carrier\boundaryTorus.carrier)) := by
 rw [image_sdiff injective_lowerSlot, image_sdiff injective_upperSlot, solidTorus, boundaryTorus,
     EncodedProduct.carrier_prod, EncodedProduct.carrier_prod,
       image_lower_side, image_upper_side, image_lower_side, image_upper_side]
 exact complement.eq_of_bits (filledComplement \ (lowerSide square \ lowerSide edges ∪
       (upperSide square \ upperSide edges))) (by decide +kernel)

def cylinder : EncodedSet OAI.Topology.Cell.Space3 := square ×ⁿ interval

structure MeridianFamily (z : TwoPlanes→ThreePlanes) where
  chart : Topology.Cell.Space3→ThreePlanes
  mapsTo : MapsTo chart cylinder.carrier filledComplement.carrier
  cont : ContinuousOn chart cylinder.carrier
  inj : InjOn chart cylinder.carrier
  avoids_outer : Disjoint (chart '' cylinder.carrier) (outerSlot '' boundaryTorus.carrier)
  inter_subset : chart '' cylinder.carrier ∩ z '' solidTorus.carrier ⊆ z '' (left.carrier×ˢedges.carrier)
  boundary_marking (x) : ∀ s ∈ interval.carrier, x ∈ edges.carrier → chart (x, s) = z (leftPoint s, x)

lemma isCell_square : Topology.Cell.IsCell 2 square.carrier edges.carrier := by
 rw[square_eq_box, edges_eq_boundary]
 exact Topology.Cell.IsCell.unitBox_of_finrank (by simp)

theorem lower_meridian : Nonempty (MeridianFamily lowerSlot) := by
 let j := Topology.CompactGraph.ofContinuousOn isCell_square.compact_boundary lowerFaceMap (Continuous.continuousOn (by unfold lowerFaceMap leftPoint bottomPoint;fun_prop))
      lowerFace_boundary lowerFaceMap_injective.injOn
 obtain ⟨p, h⟩ := isCell_square.extend lowerMeridianDisk_isCell j
 let f : Topology.Cell.Space3→ ThreePlanes :=
   fun z => ((leftPoint z.2, (p.ambientFun z.1).1), (p.ambientFun z.1).2)
 have sub : f '' cylinder.carrier ⊆ lowerFilling.carrier := by
    rintro _ ⟨⟨x, s⟩, i, rfl⟩
    exact (mem_lowerFilling ..).mpr ⟨⟨rfl, i.2⟩, p.mapsTo i.1⟩
 refine ⟨f, (mapsTo_image ..).mono_right (sub.trans (lowerFilling.subset_of_bits filledComplement
         (by decide +kernel))),
      ?_, ?_, ?_, ?_, ?_⟩
 · have t :=
     p.continuousOn.comp (show ContinuousOn Prod.fst
         cylinder.carrier from continuous_fst.continuousOn)
        (fun _ i => i.1)
   exact ((continuousOn_const.prodMk continuous_snd.continuousOn).prodMk t.fst).prodMk t.snd
 · intro x i y u e; simp only[f, leftPoint, Prod.mk.injEq] at e
   exact Prod.ext (p.injOn i.1 u.1 (Prod.ext e.1.2 e.2)) e.1.1.2
 · rw [image_outer_boundary]
   apply Disjoint.mono_left sub
   rw [disjoint_iff_inter_eq_empty]
   exact (lowerFilling∩outerSide).eq_of_bits (EncodedSet.empty _) (by decide +kernel)
 · rw [solidTorus, EncodedProduct.carrier_prod, image_lower_side left, image_lower_side square]
   intro z a
   exact (lowerFilling∩lowerSide square).subset_of_bits (lowerSide left) (by decide +kernel)
      (show z ∈ (lowerFilling∩lowerSide square).carrier from ⟨sub a.1, a.2⟩)
 intro x s _ i
 have r := p.ambientFun_eq (h.maps (Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨i, rfl⟩))
 simp [f, lowerSlot, r]

theorem upper_meridian : Nonempty (MeridianFamily upperSlot) := by
 let j := Topology.CompactGraph.ofContinuousOn isCell_square.compact_boundary upperFaceMap (Continuous.continuousOn (by unfold upperFaceMap leftPoint topPoint;fun_prop))
      upperFace_boundary upperFaceMap_injective.injOn
 obtain ⟨p, h⟩ := isCell_square.extend upperMeridianDisk_isCell j
 let f : Topology.Cell.Space3→ ThreePlanes :=
   fun z => (((p.ambientFun z.1).1, leftPoint z.2), (p.ambientFun z.1).2)
 have sub : f '' cylinder.carrier ⊆ upperFilling.carrier := by
    rintro _ ⟨⟨x, s⟩, i, rfl⟩
    exact (mem_upperFilling ..).mpr ⟨⟨rfl, i.2⟩, p.mapsTo i.1⟩
 refine ⟨f, (mapsTo_image ..).mono_right (sub.trans (upperFilling.subset_of_bits filledComplement
         (by decide +kernel))),
      ?_, ?_, ?_, ?_, ?_⟩
 · have t :=
     p.continuousOn.comp (show ContinuousOn Prod.fst
         cylinder.carrier from continuous_fst.continuousOn)
        (fun _ i => i.1)
   exact (t.fst.prodMk (continuousOn_const.prodMk continuous_snd.continuousOn)).prodMk t.snd
 · intro x i y u e; simp only[f, leftPoint, Prod.mk.injEq] at e
   exact Prod.ext (p.injOn i.1 u.1 (Prod.ext e.1.1 e.2)) e.1.2.2
 · rw [image_outer_boundary]
   apply Disjoint.mono_left sub
   rw [disjoint_iff_inter_eq_empty]
   exact (upperFilling∩outerSide).eq_of_bits (EncodedSet.empty _) (by decide +kernel)
 · rw [solidTorus, EncodedProduct.carrier_prod, image_upper_side left, image_upper_side square]
   intro z a
   exact (upperFilling∩upperSide square).subset_of_bits (upperSide left) (by decide +kernel)
      (show z ∈ (upperFilling∩upperSide square).carrier from ⟨sub a.1, a.2⟩)
 intro x s _ i
 have r := p.ambientFun_eq (h.maps (Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨i, rfl⟩))
 simp [f, upperSlot, r]

end

end OAI.Geometry.DiskEmbedding.ModelTorus

namespace OAI

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

namespace Geometry.DiskEmbedding.CubicalCertificate
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y][BitPartition X][BitPartition Y]

abbrev Graph (p : EncodedSet X) (q : EncodedSet Y) := Topology.CompactGraph p.carrier q.carrier

lemma agrees_of_restriction {u u' u'' : EncodedSet X} {v v' v'' : EncodedSet Y} {p : Graph u v}
    {q : Graph u' v'}
    (t : Graph u'' v'')(a : Topology.CompactGraph.Enlarges p t)(b :
        Topology.CompactGraph.Enlarges q t)
    (h : (u∩u').bits = u''.bits) (k : (v∩v').bits = v''.bits) : Topology.CompactGraph.Agrees p q :=
  Topology.CompactGraph.agrees_compare p q t a b ((u∩u').eq_of_bits u'' h).le
    ((v∩v').eq_of_bits v'' k).le

lemma agrees_of_disjoint {u u' : EncodedSet X} {v v' : EncodedSet Y} (p : Graph u v)
    (q : Graph u' v')
    (h : (u∩u').bits = 0)(k : (v∩v').bits = 0) : Topology.CompactGraph.Agrees p q :=
   agrees_of_restriction (u := u) (v := v) (u' := u') (v' := v') (u'' := EncodedSet.empty _)
     (v'' := EncodedSet.empty _)
      (Topology.CompactGraph.empty X Y) (by rintro ⟨_, _⟩ t; cases t) (by rintro ⟨_, _⟩ t;cases t) h k

end Geometry.DiskEmbedding.CubicalCertificate

namespace Geometry.DiskEmbedding.ModelTorus
open CubicalCertificate

def seamGraph : Graph seam edges :=
  (Topology.CompactGraph.ofContinuousOn isCell_square.compact_boundary outerFaceMap
      (Continuous.continuousOn
      (by unfold outerFaceMap rightPoint;fun_prop)) outerFace_boundary outerFaceMap_injective.injOn).symm

variable {U V : EncodedSet TwoPlanes}

private def prodId {U : EncodedSet TwoPlanes} {p : EncodedSet Topology.Cell.Plane} (j : Graph U p)
    (q : EncodedSet Topology.Cell.Plane) (c : IsCompact q.carrier) :
    Graph (U ×ⁿ q) (p ×ⁿ q) :=
  j.prod (Topology.CompactGraph.refl c)

private lemma compact_verticalEdge (r) : IsCompact (verticalEdge r).carrier := by
 cases r
 · exact isCompact_singleton.prod isCompact_Icc
 exact isCompact_singleton.prod isCompact_Icc

private lemma compact_lowerPoint (r) : IsCompact (lowerPoint r).carrier := by
 cases r <;> exact isCompact_singleton.prod isCompact_singleton

private lemma compact_upperPoint (r) : IsCompact (upperPoint r).carrier := by
 cases r <;> exact isCompact_singleton.prod isCompact_singleton

private theorem extend_over_slab (r : Bool) (f : Graph lowerDisk square)
    (g : Graph upperDisk square)
    (α : f.Enlarges seamGraph)(β : g.Enlarges seamGraph) :
     ∃ W : Graph (slab r) (square ×ⁿ verticalEdge r),
        W.Enlarges (prodId f (lowerPoint r) (compact_lowerPoint r)) ∧
        W.Enlarges (prodId g (upperPoint r) (compact_upperPoint r)) ∧
        W.Enlarges (prodId seamGraph (verticalEdge r) (compact_verticalEdge r)) := by

 let bot := prodId f (lowerPoint r) (compact_lowerPoint r)
 let top := prodId g (upperPoint r) (compact_upperPoint r)
 let side := prodId seamGraph (verticalEdge r) (compact_verticalEdge r)
 have bs : bot.Agrees side :=
    CubicalCertificate.agrees_of_restriction (prodId seamGraph (lowerPoint r) (compact_lowerPoint r))
      (Topology.CompactGraph.enlarges_prod α (fun _ => id))
      (Topology.CompactGraph.enlarges_prod (fun _ => id) (Topology.CompactGraph.enlarges_refl ((lowerPoint r).subset_of_bits (verticalEdge r)
         (by cases r <;> decide +kernel))))
      (by cases r <;> decide +kernel)
      (by cases r <;> decide +kernel)
 have ts : top.Agrees side :=
    CubicalCertificate.agrees_of_restriction (prodId seamGraph (upperPoint r) (compact_upperPoint r))
      (Topology.CompactGraph.enlarges_prod β (fun _ => id))
      (Topology.CompactGraph.enlarges_prod (fun _ => id) (Topology.CompactGraph.enlarges_refl ((upperPoint r).subset_of_bits (verticalEdge r)
         (by cases r <;> decide +kernel))))
      (by cases r <;> decide +kernel)
      (by cases r <;> decide +kernel)

 have p := CubicalCertificate.agrees_of_disjoint bot top (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)
 have q := Topology.CompactGraph.agrees_paste_left p bs ts
 let rimW := (bot.paste top p).paste side q

 let boundary := (square ×ⁿ lowerPoint r ∪ square ×ⁿ upperPoint r) ∪ edges ×ⁿ verticalEdge r
 have k : Topology.Cell.IsCell 3 (square ×ⁿ verticalEdge r).carrier boundary.carrier := by
    cases r
    · exact ((intervalCell ⊠ᵒ intervalCell) ⊠ᵒ (negCell ⊠ᵒ intervalCell)).certify
        (square ×ⁿ verticalEdge false) boundary
        (by decide +kernel) (by decide +kernel)
    exact ((intervalCell ⊠ᵒ intervalCell) ⊠ᵒ (posCell ⊠ᵒ intervalCell)).certify
      (square ×ⁿ verticalEdge true) boundary
        (by decide +kernel) (by decide +kernel)
 obtain ⟨W, v⟩ := (slab_isCell r).extend k rimW
 exact ⟨W, v.trans fun _ t => Or.inl (Or.inl t),
       v.trans fun _ t => Or.inl (Or.inr t), v.trans fun _ t => Or.inr t⟩

private lemma compact_bottom : IsCompact bottom.carrier := isCompact_Icc.prod isCompact_singleton

private lemma compact_top : IsCompact top.carrier := isCompact_Icc.prod isCompact_singleton

private lemma agrees_bottom {r} {f : Graph lowerDisk square}
    {W : Graph (slab r) (square ×ⁿ verticalEdge r)}
   (t : W.Enlarges (prodId f (lowerPoint r) (compact_lowerPoint r))) :
   (prodId f bottom compact_bottom).Agrees W := CubicalCertificate.agrees_of_restriction
     (prodId f (lowerPoint r) (compact_lowerPoint r))
   (Topology.CompactGraph.enlarges_prod (by exact fun _ => id) (Topology.CompactGraph.enlarges_refl
       ((lowerPoint r).subset_of_bits bottom (by cases r <;>decide +kernel)))) t
   (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)

private lemma agrees_top {r} {f : Graph upperDisk square}
    {W : Graph (slab r) (square ×ⁿ verticalEdge r)}
   (t : W.Enlarges (prodId f (upperPoint r) (compact_upperPoint r))) :
   (prodId f top compact_top).Agrees W := CubicalCertificate.agrees_of_restriction
     (prodId f (upperPoint r) (compact_upperPoint r))
   (Topology.CompactGraph.enlarges_prod (by exact fun _ => id) (Topology.CompactGraph.enlarges_refl
       ((upperPoint r).subset_of_bits top (by cases r <;>decide +kernel)))) t
   (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)

/-- A solid torus model of the filled complement preserving the outer marking and horizontal
coordinate. -/
structure MarkedSolidModel where
  graph : Graph filledComplement solidTorus
  boundary_marking (w) : w ∈ boundaryTorus.carrier→ graph.rel (outerSlot w) w
  preserves_horizontal {z w} (e:graph.rel z w): w.2.1 = z.2.1 ∧ (|z.2.1|≠1 → w.2=z.2)

private lemma mem_verticalEdge {r} {x : ThreePlanes} (h : x ∈ (slab r).carrier) :
    x.2 ∈ (verticalEdge r).carrier :=
 (((slab r).subset_of_bits (square ×ⁿ square ×ⁿ verticalEdge r) (by cases r<;>decide +kernel)) h).2

private lemma horizontal_on_edge {r} {t u : Topology.Cell.Plane} (x : t ∈ (verticalEdge r).carrier)
    (y : u ∈ (verticalEdge r).carrier) :
 u.1=t.1 ∧ (|t.1|≠1 → u=t):=by
 cases r
 · have a : t.1 = -1 := x.1;have b : u.1 = -1 := y.1
   simp [a, b]
 have a : t.1 = 1 := x.1; have b : u.1 = 1 := y.1
 simp [a, b]

theorem exists_markedSolidModel : Nonempty MarkedSolidModel := by
 obtain ⟨f, α⟩ := lowerDisk_isCell.extend isCell_square seamGraph
 obtain ⟨g, β⟩ := upperDisk_isCell.extend isCell_square seamGraph
 obtain ⟨e, eb, et, er⟩ := extend_over_slab true f g α β
 obtain ⟨w, wb, wt, wr⟩ := extend_over_slab false f g α β
 let m := prodId f bottom compact_bottom
 let n := prodId g top compact_top
 have h := CubicalCertificate.agrees_of_disjoint m n (by decide +kernel) (by decide +kernel)
 have q := CubicalCertificate.agrees_of_disjoint e w (by decide +kernel) (by decide +kernel)
 let M := lowerDisk ×ⁿ bottom ∪ upperDisk ×ⁿ top ∪ (slab true ∪ slab false)
 let N :=
   square ×ⁿ bottom ∪ square ×ⁿ top ∪ (square ×ⁿ verticalEdge true ∪ square ×ⁿ verticalEdge false)
 let B : Graph M N := (m.paste n h).paste (e.paste w q)
     (Topology.CompactGraph.agrees_paste_right q (Topology.CompactGraph.agrees_paste_left h (agrees_bottom eb) (agrees_top et))
          (Topology.CompactGraph.agrees_paste_left h (agrees_bottom wb) (agrees_top wt)))
 refine ⟨B.cast (M.eq_of_bits filledComplement (by decide +kernel))
     (N.eq_of_bits solidTorus (by decide +kernel)), ?_, ?_⟩
 · intro p x
   have a : seamGraph.rel (outerFaceMap p.1) p.1 := ⟨p.1, x.1, rfl, rfl⟩
   have u : p.2 ∈ edges.carrier := x.2
   rcases u with ((v | v) |v )|v
   · exact Or.inr (Or.inr (wr.maps ⟨a, ⟨p.2, v, rfl, rfl⟩⟩))
   · exact Or.inr (Or.inl (er.maps ⟨a, ⟨p.2, v, rfl, rfl⟩⟩))
   · exact Or.inl (Or.inl ⟨α.maps a, ⟨p.2, v, rfl, rfl⟩⟩)
   exact Or.inl (Or.inr ⟨β.maps a, ⟨p.2, v, rfl, rfl⟩⟩)
 rintro z t ((l|l)|(l|l))
 · have H := ((Topology.CompactGraph.refl_rel (h := compact_bottom)).mp l.2).2
   exact ⟨congrArg Prod.fst H.symm, fun _ => H.symm⟩
 · have H := ((Topology.CompactGraph.refl_rel (h := compact_top)).mp l.2).2
   exact ⟨congrArg Prod.fst H.symm, fun _ => H.symm⟩
 · exact horizontal_on_edge (mem_verticalEdge (e.mem_dom l)) (e.mem_ran l).2
 exact horizontal_on_edge (mem_verticalEdge (w.mem_dom l)) (w.mem_ran l).2

end Geometry.DiskEmbedding.ModelTorus

end

end OAI
