module

public import OAI.NumberTheory.Langlands.DG.Cat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Chain
variable {A B : Ch} (f : Chain A B)

def cycles (n : ℤ) : A.cycles n →ₗ[ℚ] B.cycles n :=
  f.val.restrict (by
    intro x h
    exact Ch.mem_cycles.mpr ⟨f.deg h.1,by rw [f.d,h.2,map_zero]⟩)

def homology (n : ℤ) : A.H n →ₗ[ℚ] B.H n :=
  Submodule.mapQ _ _ (f.cycles n) (by
    rintro x ⟨y,hy,e⟩
    exact ⟨f y,f.deg hy,by rw [f.d,e]; rfl⟩)

@[simp] theorem homology_π (n) (x) :
    f.homology n (A.π n x) = B.π n (f.cycles n x) := rfl

universe u v

variable {C : DGCat.{u}} {D : DGCat.{v}} {X Y : C.Obj} {U V : D.Obj}

/-- Induced linear map on homotopy category homs. -/
def arr (f : Chain (C.hom X Y) (D.hom U V)) : (X ⟶ Y) →ₗ[ℚ] (U ⟶ V) :=
  f.homology 0

@[simp] theorem arr_π (f : Chain (C.hom X Y) (D.hom U V)) (x : C.Z X Y) :
    f.arr (C.π x) = D.π (f.cycles 0 x) := rfl

end Chain
end OAI.NumberTheory.Langlands.DG
