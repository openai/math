module

public import OAI.NumberTheory.Langlands.DG.Linear
public import OAI.NumberTheory.Langlands.DG.Chain.Homology
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}

open CategoryTheory

variable (C : DGCat) {X Y Z : C.Obj}

theorem read_exists (X Y) :
    ∃ r : C.hom X Y →ₗ[ℚ] (X ⟶ Y), ∀ z : C.Z X Y, r z.1 = C.π z := by
  obtain ⟨g,e⟩ := (C.Z X Y).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective))
  exact ⟨C.π.comp g,fun z => congrArg C.π (LinearMap.congr_fun e z)⟩

def readH : C.hom X Y →ₗ[ℚ] (X ⟶ Y) :=
  (read_exists C X Y).choose

theorem read_z (z : C.Z X Y) : readH C z.1 = C.π z :=
  (read_exists C X Y).choose_spec z

theorem read_comp (g : C.Z Y Z) (f : C.Z X Y) :
    readH C (C.comp g.1 f.1) = C.π f ≫ C.π g :=
  read_z C (C.zcomp g f)

theorem read_zero_iff {x : C.hom X Y} (hx : Deg 0 x) (dx : (C.hom X Y).d x = 0) :
    readH C x = 0 ↔ ∃ t, Deg (-1) t ∧ (C.hom _ _).d t = x := by
  let z : C.Z X Y := ⟨x,hx,dx⟩
  change readH C z.1 = 0 ↔ _
  rw [read_z,← map_zero C.π,C.π_eq_iff]
  change (∃ t, _ ∧ _ = x - 0) ↔ _
  rw [sub_zero]

theorem read_d {x : C.hom X Y} (hx : Deg (-1) x) :
    readH C ((C.hom _ _).d x) = 0 :=
  (read_zero_iff C hx.d ((C.hom _ _).dd x)).mpr ⟨x,hx,rfl⟩

theorem write_exists (X Y) :
    ∃ w : (X ⟶ Y) →ₗ[ℚ] C.Z X Y, ∀ f, C.π (w f) = f := by
  obtain ⟨w,e⟩ := C.π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (C.π_surjective (X := X) (Y := Y)))
  exact ⟨w,fun f => LinearMap.congr_fun e f⟩

def writeZ : (X ⟶ Y) →ₗ[ℚ] C.Z X Y :=
  (write_exists C X Y).choose

theorem write_h (f : X ⟶ Y) : C.π (writeZ C f) = f :=
  (write_exists C X Y).choose_spec f

end Cell
end OAI.NumberTheory.Langlands.DG
