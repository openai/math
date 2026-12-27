module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coord

/-!
# Thin maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y Z W : Land} {f : Y ⟶ X} {g : Z ⟶ Y}

/-- Integral maps with finite geometric fibers. -/
structure Thin (f : Y ⟶ X) : Prop where
  intMap : IntMap f
  fin : FinFiber f

theorem FinMap.thin (h : FinMap f) : Thin f := ⟨h.intMap, h.fiber_finite⟩
theorem Cl.thin (h : Cl f) : Thin f := h.finMap.thin

namespace Thin

theorem uc (h : Thin f) : UC f := h.intMap.uc
theorem sepMap (h : Thin f) : SepMap f := h.intMap.sepMap

theorem id (X : Land) : Thin (𝟙 X) := (FinMap.id X).thin

theorem comp (h : Thin g) (k : Thin f) : Thin (g ≫ f) :=
  ⟨h.intMap.comp k.intMap, fun x ↦ by
    exact ((k.fin x).biUnion (fun y _ ↦ h.fin y)).subset (fun z hz ↦
      Set.mem_iUnion₂.mpr ⟨g z, hz, rfl⟩)⟩

theorem bc {a : W ⟶ Y} {b : Z ⟶ X} {p : W ⟶ Z} (h : Thin f)
    (pb : PB a p f b) : Thin p :=
  ⟨h.intMap.bc pb, fun z ↦ Set.Finite.of_finite_image
    (by rw [(pb.bijOn z).image_eq]; exact h.fin _) (pb.bijOn z).injOn⟩

theorem of_injective (h : IntMap f) (inj : Function.Injective f) : Thin f :=
  ⟨h, fun _ ↦ Set.Subsingleton.finite (fun _ a _ b ↦ inj (Eq.trans a (Eq.symm b)))⟩

end Thin

namespace Box

/-! ### The open extension-by-zero embedding -/

section
variable (hf : Et f) (inj : Function.Injective f) (A : Box X)
include hf

@[simp] theorem fromLeft_to (y a) :
    fromLeft hf A (f y) (toLeft hf (pull f A) y a) = a :=
  DFunLike.congr_fun (DFunLike.congr_fun (from_toLeft hf A) y) a

include inj

theorem to_fromLeft (y t) :
    toLeft hf (pull f A) y (fromLeft hf A (f y) t) = t := by
  obtain ⟨s,rfl⟩ := (bij_toLeft hf inj (pull f A) y).2 t
  rw [fromLeft_to]

theorem bij_fromLeft_at (y) : Function.Bijective (fromLeft hf A (f y)) :=
  ⟨Function.LeftInverse.injective (to_fromLeft hf inj A y),
    fun a ↦ ⟨_,fromLeft_to hf A y a⟩⟩

theorem monic_fromLeft : (fromLeft hf A).Monic := by
  intro x
  by_cases h : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := h
    exact (bij_fromLeft_at hf inj A y).1
  · exact fun _ _ _ ↦ (left_empty hf h _).trans (left_empty hf h _).symm

end
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
