module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Amp
public import OAI.GroupTheory.Langlands.GC.Cx.Exact
public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-! # Comparing compact complexes after amplification to a DC -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (Cx)
variable {R : Type} [Ring R]

lemma descends {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : A →ₗ[R] C)
    (surj : Surjective f) (ker : ∀ x, f x = 0 → g x = 0) :
    ∃ h : B →ₗ[R] C, ∀ x, h (f x) = g x := by
  have surj' := surj
  choose s hs using surj'
  let h := fun y ↦ g (s y)
  have eq (x : A) : h (f x) = g x := by
    apply sub_eq_zero.mp
    exact (map_sub g _ _).symm.trans (ker _ (by rw [map_sub, hs, sub_self]))
  refine ⟨⟨⟨h, ?_⟩, ?_⟩, eq⟩
  · intro x y
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    rw [← map_add, eq, eq, eq, map_add]
  · intro r x
    change h (r • x) = r • h x
    obtain ⟨x,rfl⟩ := surj x
    rw [← map_smul, eq, eq, map_smul]

structure Fold (F : Amp R) (X S : Cx) (Y : DC R) where
  bounded : ∀ i, Bound (X.X i)
  res : Cx.Hom X S
  quasi : ∀ i, Bijective (res.h i)
  send : ∀ i, F.obj (X.X i) →ₗ[R] Y
  d : ∀ i x, Y.d (send i x) = send (i+1) (F.map (X.d i) x)
  homog : ∀ i x, Y.p (i:ℕ) (send i x) = send i x

namespace Fold
variable {F : Amp R} {X S : Cx} {Y : DC R} (A : Fold F X S Y) {i : ℕ}

def ink (i : ℕ) : X.cycles i →+ S.H i := (A.res.h i).comp (X.π i)

lemma ink_val (z : X.cycles i) : A.ink i z = S.cls (A.res.f i z) := by
  rw [← A.res.h_cls z.2, X.cls_val]
  rfl

lemma ink_surj (i : ℕ) : Surjective (A.ink i) :=
  (A.quasi i).2.comp (X.π_surjective i)

lemma ink_zero (z : X.cycles i) : A.ink i z = 0 ↔ z.1 ∈ X.boundaries i := by
  rw [← X.π_eq_zero]
  exact map_eq_zero_iff _ (A.quasi i).1

lemma map_ink_surj (i : ℕ) : Surjective (F.map (A.ink i)) :=
  F.surj ((A.bounded i).subgroup _) _ (A.ink_surj i)

include A in
lemma bound_H (i : ℕ) : Bound (S.H i) :=
  ((A.bounded i).subgroup _).of_surjective _ (A.ink_surj i)

include A in
lemma cycles (x : F.obj (X.X i)) :
    F.map (X.d i) x = 0 ↔ x ∈ Set.range (F.map (X.cycles i).subtype) := by
  apply F.exact_map ((A.bounded i).subgroup _)
  exact fun z ↦ ⟨fun h ↦ ⟨⟨z,h⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.2⟩

lemma map_ink_zero {i : ℕ} (z : F.obj (X.cycles (i+1))) :
    F.map (A.ink (i+1)) z = 0 ↔
      F.map (X.cycles (i+1)).subtype z ∈ Set.range (F.map (X.d i)) := by
  let f := (X.d i).codRestrict (X.cycles (i+1)) (X.d_d i)
  have ex : Exact f (A.ink (i+1)) := by
    intro z
    rw [A.ink_zero, X.mem_boundaries_succ]
    exact ⟨fun ⟨y,h⟩ ↦ ⟨y,Subtype.ext h⟩,by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩⟩
  rw [F.exact_map (A.bounded _) _ _ ex]
  change _ ↔ _ ∈ Set.range (F.map ((X.cycles (i+1)).subtype.comp f))
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,F.comp ..⟩
  · rintro ⟨y,h⟩
    rw [F.comp] at h
    exact ⟨y,F.inj _ Subtype.val_injective h⟩

lemma send_cycle (z : F.obj (X.cycles i)) :
    Y.d (A.send i (F.map (X.cycles i).subtype z)) = 0 := by
  rw [A.d, (A.cycles _).mpr ⟨z,rfl⟩, map_zero]

private lemma exists_alpha (i : ℕ) :
    ∃ f : F.obj (S.H i) →ₗ[R] Y.H i, ∀ z, f (F.map (A.ink i) z) =
      Y.cls i (A.send i (F.map (X.cycles i).subtype z)) := by
  let g : F.obj (X.cycles i) →ₗ[R] Y.H i := {
    toFun := fun z ↦ Y.cls i (A.send i (F.map (X.cycles i).subtype z))
    map_add' := fun x y ↦ by rw [map_add, map_add, Y.cls_add _ (A.send_cycle x) (A.send_cycle y)]
    map_smul' := fun r x ↦ by rw [map_smul, map_smul, Y.cls_smul _ _ (A.send_cycle x)]; rfl }
  apply descends _ g (A.map_ink_surj i)
  cases i with
  | zero =>
    have hi : Injective (A.ink 0) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      exact Subtype.ext ((X.mem_boundaries_zero _).mp ((A.ink_zero z).mp hz))
    intro z hz
    rw [(map_eq_zero_iff _ (F.inj _ hi)).mp hz, map_zero]
  | succ i =>
    intro z hz
    obtain ⟨y,hy⟩ := (A.map_ink_zero z).mp hz
    change Y.cls _ (A.send _ (F.map _ z)) = 0
    rw [← hy, ← A.d, Y.cls_d]

@[no_expose] def alpha (i : ℕ) : F.obj (S.H i) →ₗ[R] Y.H i := (A.exists_alpha i).choose

lemma alpha_ink (z : F.obj (X.cycles i)) :
    A.alpha i (F.map (A.ink i) z) =
      Y.cls i (A.send i (F.map (X.cycles i).subtype z)) := (A.exists_alpha i).choose_spec z

/-- Same rule, in parameterized form (family indexed additively by a group). -/
lemma alpha_family {T : Type} [AddCommGroup T]
    (f : T →+ X.X i) (g : T →+ S.H i) (cycle : ∀ t, X.d i (f t) = 0)
    (eq : ∀ t, S.cls (A.res.f i (f t)) = g t)
    (z : F.obj T) :
    A.alpha i (F.map g z) = Y.cls i (A.send i (F.map f z)) := by
  let f' := f.codRestrict (X.cycles i) cycle
  have eg : g = (A.ink i).comp f' := by ext t; exact ((A.ink_val (f' t)).trans (eq t)).symm
  rw [eg, F.comp, A.alpha_ink, ← F.comp]
  rfl

end Fold
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
