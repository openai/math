module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Cohomology of a fiber product sum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace fan

variable {X Y : Type} (f : Y → X) (S : Y → DG)

/-- Stalk cohomology biproduct comparison. -/
def co (x) : (fan f S x).H.Hom (fan f (fun y ↦ (S y).H) x) :=
  DG.prodAll.lift fun j ↦ (coord j.val j.property).H

variable {f S} {x : X}

theorem coord_co (y) (h : f y = x) (a) :
    coord y h (co f S x a) = (coord y h).H a := rfl

@[simp] theorem co_ins (y a) :
    co f S _ ((ins f S y).H a) = ins f (fun y ↦ (S y).H) y a := by
  refine ext fun z h ↦ ?_
  obtain ⟨b,c,rfl⟩ := DG.exists_cl _ a
  rw [coord_co,DG.Hom.H_cl,DG.Hom.H_cl]
  by_cases k : z = y
  · subst z
    rw [coord_ins_same (S := fun y ↦ (S y).H)]
    exact DG.cl_congr (coord_ins_same ..)
  · rw [coord_ins_ne (S := fun y ↦ (S y).H) k,DG.cl_eq_zero,coord_ins_ne k]
    exact ⟨0,map_zero _⟩

theorem co_bij (hf : FinFiber f) (x) :
    Function.Bijective (co f S x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a e
    obtain ⟨b,c,rfl⟩ := DG.exists_cl _ a
    have lift y (h : f y = x) : ∃ w, (S y).d w = coord y h b := by
      have z := congrArg (coord y h) e
      rw [map_zero,coord_co,DG.Hom.H_cl,DG.cl_eq_zero] at z
      exact z
    choose w hw using lift
    obtain ⟨t,r⟩ := exists_coords hf w
    rw [DG.cl_eq_zero]
    exact ⟨t,ext fun _ _ ↦ by rw [← DG.Hom.d_apply₀,r,hw]⟩
  · refine single_ind hf (fun x a ↦ a ∈ Set.range (co f S x))
      (fun _ ↦ ⟨0,map_zero _⟩) ?_ (fun y a ↦ ⟨_,co_ins y a⟩) x
    rintro _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,map_add ..⟩

end fan
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
