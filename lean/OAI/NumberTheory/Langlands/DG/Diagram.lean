module

public import OAI.NumberTheory.Langlands.DG.DGCat.Reindex
public import OAI.NumberTheory.Langlands.DG.Shape.ConvUnit
public import OAI.NumberTheory.Langlands.DG.Shape.ConvD
public import OAI.NumberTheory.Langlands.DG.Shape.ConvAssoc
public import OAI.NumberTheory.Langlands.DG.DGCat.Twist

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace DGCat

/-- The underlying vector space of a morphism complex. -/
@[reducible] def homCarrier (C : DGCat) (x y : C.Obj) : Type :=
  (C.hom x y).carrier

/-- The underlying graded space of a morphism complex. -/
@[reducible] def gradedHom (C : DGCat) (x y : C.Obj) : Gr :=
  { (C.hom x y).toGr with carrier := C.homCarrier x y }

/-- The morphism complex, with the underlying graded space given by `gradedHom`. -/
@[reducible] def homComplex (C : DGCat) (x y : C.Obj) : Ch :=
  { C.hom x y with toGr := C.gradedHom x y }

end DGCat

namespace Shape

/-- Convolution DG category of assignments of objects to the vertices. -/
def convolution (K : Shape) (D : DGCat) : DGCat where
  Obj := K.Obj → D.Obj
  hom := K.Co D
  id := K.unitCo D
  comp := conv
  id_deg := K.unit_deg D
  d_id f := by
    have h := d_conv (K.unitCo D f) (K.unit_deg D f)
    rw [unit_conv,unit_conv,conv_unit,sign_zero,one_smul] at h
    exact (add_right_inj _).mp ((add_zero _).trans h) |>.symm
  comp_deg := conv_deg
  d_comp := d_conv
  id_comp := unit_conv
  comp_id := conv_unit
  assoc := conv_assoc

/-- Maurer–Cartan diagram. The marking property uses a degree-zero cycle;
`f.map` gives a cycle on any arrow. -/
@[ext (iff := false)]
structure MC (K : Shape) (D : DGCat) where
  obj : K.Obj → D.Obj
  tau : K.Co D obj obj
  deg : Deg 1 tau
  eqn : (K.Co D _ _).d tau + conv tau tau = 0
  point (i) : val tau (K.point i) = 0
  mark {i j} (x : K.edge i j) (hx : K.marked x) :
    ∃ a : D.Z (obj i) (obj j), a.1 = val tau x ∧ IsIso (D.π a)

abbrev MC.tw {K D} (f : MC K D) : (K.convolution D).Twist :=
  ⟨f.obj,f.tau,f.deg,f.eqn⟩

/-- DG-category of diagrams. Writing its morphism complex with the shared
head `DGCat.homComplex` lets Lean compare the objects without unfolding the complex. -/
def diag (K : Shape) (D : DGCat) : DGCat :=
  let C := (K.convolution D).twist.reindex (MC.tw (K := K) (D := D))
  { C with Obj := MC K D, hom := C.homComplex }

theorem diag_eq_reindex (K : Shape) (D : DGCat) :
    diag K D = (K.convolution D).twist.reindex MC.tw := rfl

end Shape

scoped infixr:25 " ⤇ " => Shape.diag

end OAI.NumberTheory.Langlands.DG
