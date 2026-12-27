module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory

/-- The preadditive category is (automatically) linear over ZMod n. -/
def CharBound (C : Type*) [Category* C] [Preadditive C] (n : ℕ) : Prop :=
  ∀ X : C, n • 𝟙 X = 0

namespace CharBound

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {m n : ℕ}

theorem nsmul (h : CharBound C n) {X Y : C} (f : X ⟶ Y) : n • f = 0 := by
  rw [← Category.id_comp f, ← Preadditive.nsmul_comp, h, Limits.zero_comp]

theorem of_dvd (h : CharBound C m) (hm : m ∣ n) : CharBound C n := by
  obtain ⟨k, rfl⟩ := hm
  intro X
  rw [mul_smul, h.nsmul]

theorem image (h : CharBound C n) (F : C ⥤ D) [F.Additive] (X : C) :
    n • 𝟙 (F.obj X) = 0 := by
  rw [← F.map_id, ← F.map_nsmul, h, F.map_zero]

theorem of_faithful (h : CharBound C n) (F : D ⥤ C) [F.Additive] [F.Faithful] :
    CharBound D n := by
  intro X
  apply F.map_injective
  rw [F.map_nsmul, h.nsmul, F.map_zero]

variable {J : Type*} [Category* J]

private theorem nat (F : J ⥤ C)
    (h : ∀ j, n • 𝟙 (F.obj j) = 0) : n • 𝟙 F = 0 := by
  ext j
  let e := (evaluation J C).obj j
  change e.map (n • 𝟙 F) = e.map 0
  rw [e.map_nsmul, e.map_id, e.map_zero]
  exact h j

variable (J) in
theorem functor (h : CharBound C n) : CharBound (J ⥤ C) n :=
  fun F => nat F (fun _ => h _)

variable (D) in
theorem additive (h : CharBound C n) : CharBound (C ⥤+ D) n := by
  intro F
  let e := AdditiveFunctor.forget C D
  apply e.map_injective
  rw [e.map_nsmul, e.map_id, e.map_zero]
  apply nat
  have : F.obj.Additive := F.property
  exact h.image F.obj

/-- Linearity, if wanted as an instance. -/
abbrev linear (h : CharBound C n) : Linear (ZMod n) C := by
  letI homModule (X Y : C) : Module (ZMod n) (X ⟶ Y) :=
    AddCommGroup.zmodModule h.nsmul
  refine ⟨homModule, ?_, ?_⟩
  · intro X Y Z r f g
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective r
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Preadditive.zsmul_comp]
  · intro X Y Z f r g
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective r
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Preadditive.comp_zsmul]

theorem of_linear [Linear (ZMod n) C] : CharBound C n := by
  intro X
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

end CharBound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
