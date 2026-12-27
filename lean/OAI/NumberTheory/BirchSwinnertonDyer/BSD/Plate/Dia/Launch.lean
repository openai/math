module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Deformation.Deformation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease.ArcWind

/-!
# One-step suspension

Recovers arbitrary diagram cone cohomology relative to a smooth closed
subdiagram as a summand of cohomology of the deformation space.
This file exports just the injection statement.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory QP Resolve Resolve.Deformation

public theorem Dia.launch {k : Type} [Field k] {C : Type*} [Category C]
    {F G H : C ⥤ QP k}
    (i : F ⟶ G) (p : H ⟶ G) (t : H ⟶ (Functor.const C).obj (ga k))
    (h : ∀ a, ∃ I, Defines I (i.app a).hom ∧ Family I (p.app a) (t.app a))
    (D : Dia C) (b : k →+* Qbar) (m : ℤ) :
    ∃ f, ((D.nat i).cone.realizeN b m).Hom
      (((D.map H).realizeN b (m+1)).twist 1) f (seat b) ∧ Function.Injective f := by
  exact Lease.Step.launch ⟨F,G,H,i,p,t,h⟩ D b m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
