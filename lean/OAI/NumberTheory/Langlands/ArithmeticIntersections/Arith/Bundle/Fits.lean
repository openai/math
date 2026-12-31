module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! # Generic isomorphisms fitting two bundles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B C D : R.Bundle}

/-- The generic isomorphism fits (is integral both ways). -/
structure Fits (A B : R.Bundle) (e : IsoA A.gen B.gen) : Prop where
  hom : A.Integral B e.hom
  inv : B.Integral A e.inv

namespace Fits

variable {e : IsoA A.gen B.gen}

theorem refl (A : R.Bundle) : A.Fits A (.refl _) :=
  ⟨A.integral_aid, A.integral_aid⟩

theorem symm (h : A.Fits B e) : B.Fits A e.symm := ⟨h.inv, h.hom⟩

theorem trans {d : IsoA B.gen C.gen} (h : A.Fits B e) (k : B.Fits C d) :
    A.Fits C (e.trans d) :=
  ⟨h.hom.seq k.hom, k.inv.seq h.inv⟩

theorem tensor {d : IsoA C.gen D.gen} (h : A.Fits B e) (k : C.Fits D d) :
    (A.tensor C).Fits (B.tensor D) (e.tensor d) :=
  ⟨h.hom.tensor k.hom, h.inv.tensor k.inv⟩

def lift (h : A.Fits B e) : IsoA A.obj B.obj :=
  h.hom.liftIso h.inv

@[simp] theorem map_lift_hom (h : A.Fits B e) :
    A.map B h.lift.hom = e.hom := h.hom.map_lift

@[simp] theorem map_lift_inv (h : A.Fits B e) :
    B.map A h.lift.inv = e.inv := h.inv.map_lift

end Fits

theorem fits_mapIso (A B : R.Bundle) (e : IsoA A.obj B.obj) :
    A.Fits B (A.mapIso B e) :=
  ⟨A.integral_map _ _, B.integral_map _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
