module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Functor.Category

/-! Bare-Hom interface to powers of endomorphisms (vertical descent). -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

def power (f : X ⟶ X) (n : ℕ) : X ⟶ X := End.asHom (End.of f ^ n)

lemma power_zero (f : X ⟶ X) : power f 0 = 𝟙 _ := by
  simp [power, End.asHom]

lemma power_one (f : X ⟶ X) : power f 1 = f := by
  simp [power, End.asHom]

lemma power_add (f : X ⟶ X) (m n : ℕ) :
    power f (m + n) = power f m ≫ power f n := by
  unfold power
  rw [Nat.add_comm, pow_add]
  rfl

lemma power_succ (f : X ⟶ X) (n : ℕ) :
    power f (n + 1) = power f n ≫ f := by
  rw [power_add, power_one]

lemma map_power (F : C ⥤ D) (f : X ⟶ X) (n : ℕ) :
    F.map (power f n) = power (F.map f) n := by
  induction n with
  | zero => rw [power_zero, power_zero, F.map_id]
  | succ n ih => rw [power_succ, power_succ, F.map_comp, ih]

lemma power_sq {f : X ⟶ X} {g : Y ⟶ Y} {a : X ⟶ Y} (h : f ≫ a = a ≫ g)
    (n : ℕ) : power f n ≫ a = a ≫ power g n := by
  induction n with
  | zero => rw [power_zero, power_zero, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [power_succ, power_succ, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

lemma power_app {T : C ⥤ D} (g : T ⟶ T) (n : ℕ) (X : C) :
    (power g n).app X = power (g.app X) n := by
  induction n with
  | zero => rw [power_zero, power_zero]; rfl
  | succ n ih => rw [power_succ, power_succ, NatTrans.comp_app, ih]

lemma power_naturality {T : C ⥤ D} (g : T ⟶ T) (n : ℕ) (a : X ⟶ Y) :
    T.map a ≫ power (g.app Y) n = power (g.app X) n ≫ T.map a :=
  (power_sq (g.naturality a).symm n).symm

open Limits in
lemma power_eq_zero [HasZeroMorphisms C] {f : X ⟶ X} {m n : ℕ}
    (h : power f m = 0) (le : m ≤ n) : power f n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [power_add, h, zero_comp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
