module

public import OAI.NumberTheory.Langlands.AG.ExactBasic
public import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rational Grothendieck group of a class of objects

For use in the Chow foundations. Universal property `K0.ext`, `K0.lift`, `K0.lift_cl`.
No closure conditions on the class or global abelian hypotheses needed.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG

universe u

variable {C : Type u} [Category* C] [HasZeroMorphisms C] (P : C → Prop)

namespace K0

private abbrev free := Subtype P →₀ ℚ

private abbrev gen {X : C} (h : P X) : free P :=
  Finsupp.single ⟨X, h⟩ 1

private inductive Rel : free P → Prop
  | iso {X Y : C} (hx : P X) (hy : P Y) (e : X ≅ Y) :
    Rel (gen P hx - gen P hy)
  | ses {S : ShortComplex C} (hs : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    Rel (gen P h₂ - (gen P h₁ + gen P h₃))

private def relations : Submodule ℚ (free P) :=
  Submodule.span ℚ {x | Rel P x}

end K0

open K0

/-- Rational Grothendieck group on generators in `P`, relations isomorphism
and short exact sequences in `C` between objects in `P`. -/
def K0 : Type u := free P ⧸ relations P

namespace K0

@[no_expose] instance : AddCommGroup (K0 P) := by unfold K0; infer_instance
@[no_expose] instance : Module ℚ (K0 P) := Submodule.Quotient.module _

private def mkQ : free P →ₗ[ℚ] K0 P := (relations P).mkQ

open Classical in
/-- Class of `X`; zero if not in `P`. -/
def cl (X : C) : K0 P :=
  if h : P X then mkQ P (gen P h) else 0

variable {P} {X Y : C} {S : ShortComplex C}

private lemma cl_eq (h : P X) : cl P X = mkQ P (gen P h) := dite_eq_left h

lemma cl_of_not (h : ¬ P X) : cl P X = 0 := dite_eq_right h

private lemma rel_eq_zero {x : free P} (h : Rel P x) : mkQ P x = 0 :=
  (Submodule.Quotient.mk_eq_zero (relations P)).mpr (Submodule.subset_span h)

lemma iso (hx : P X) (hy : P Y) (e : X ≅ Y) : cl P X = cl P Y := by
  rw [cl_eq hx, cl_eq hy, ← sub_eq_zero, ← map_sub]
  exact rel_eq_zero (.iso _ _ e)

lemma rel (hs : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    cl P S.X₂ = cl P S.X₁ + cl P S.X₃ := by
  rw [cl_eq h₂, cl_eq h₁, cl_eq h₃, ← sub_eq_zero, ← map_add, ← map_sub]
  exact rel_eq_zero (.ses hs _ _ _)

@[elab_as_elim]
lemma induction {motive : K0 P → Prop} (x : K0 P)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (q : ℚ) a, motive a → motive (q • a))
    (cl : ∀ X, P X → motive (cl P X)) : motive x := by
  have surj : Function.Surjective (mkQ P) := Submodule.mkQ_surjective _
  obtain ⟨x, rfl⟩ := surj x
  induction x using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single X q =>
    rw [show Finsupp.single X q = q • gen P X.property by
        rw [gen, Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, ← cl_eq]
    exact smul _ _ (cl _ X.property)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma ext {f g : K0 P →ₗ[ℚ] V} (h : ∀ X, P X → f (cl P X) = g (cl P X)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul q a ha => rw [map_smul, map_smul, ha]
  | cl X hx => exact h X hx

variable (P)

/-- Condition for descending a weight on objects to K₀. -/
structure IsAdditive (w : C → V) : Prop where
  iso {X Y : C} : P X → P Y → (X ≅ Y) → w X = w Y
  rel {S : ShortComplex C} :
    S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ → w S.X₂ = w S.X₁ + w S.X₃

variable {P} {w : C → V}

lemma exists_lift (hw : IsAdditive P w) :
    ∃ f : K0 P →ₗ[ℚ] V, ∀ X, P X → f (cl P X) = w X := by
  let l : free P →ₗ[ℚ] V := Finsupp.linearCombination ℚ (fun X : Subtype P ↦ w X)
  have hl {X} (hx : P X) : l (gen P hx) = w X := by
    simp [l, gen]
  have h : relations P ≤ LinearMap.ker l := by
    rw [relations, Submodule.span_le]
    intro x (hx : Rel P x)
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hx with
    | iso hx hy e => rw [map_sub, hl, hl, hw.iso hx hy e, sub_self]
    | ses hs h₁ h₂ h₃ => rw [map_sub, map_add, hl, hl, hl, hw.rel hs h₁ h₂ h₃, sub_self]
  refine ⟨(relations P).liftQ l h, fun X hx ↦ ?_⟩
  rw [cl_eq hx]
  exact hl hx

variable (P) in
open Classical in
/-- Descend a weight (if additive) to K₀. -/
def lift (w : C → V) : K0 P →ₗ[ℚ] V :=
  if h : IsAdditive P w then (exists_lift h).choose else 0

lemma lift_cl (hw : IsAdditive P w) (hx : P X) : lift P w (cl P X) = w X := by
  rw [lift, dite_eq_left hw]
  exact (exists_lift hw).choose_spec X hx

variable {Q R : C → Prop}

omit [Module ℚ V] in
lemma IsAdditive.mono (hw : IsAdditive P w) (h : Q ≤ P) : IsAdditive Q w where
  iso hx hy := hw.iso (h _ hx) (h _ hy)
  rel hs h₁ h₂ h₃ := hw.rel hs (h _ h₁) (h _ h₂) (h _ h₃)

variable (P)

lemma isAdditive_cl : IsAdditive P (cl P) where
  iso := iso
  rel := rel

/-- Natural map when `P ≤ Q`. -/
def incl (Q : C → Prop) : K0 P →ₗ[ℚ] K0 Q := lift P (cl Q)

variable {P} in
lemma incl_cl (h : P ≤ Q) (hx : P X) : incl P Q (cl P X) = cl Q X :=
  lift_cl ((isAdditive_cl Q).mono h) hx

lemma incl_id : incl P P = LinearMap.id := ext fun _ hx ↦ incl_cl le_rfl hx

variable {P}

lemma incl_comp (h : P ≤ Q) (h' : Q ≤ R) :
    (incl Q R).comp (incl P Q) = incl P R := by
  apply ext
  intro X hx
  rw [LinearMap.comp_apply, incl_cl h hx, incl_cl h' (h _ hx), incl_cl (h.trans h') hx]

omit [Module ℚ V] in
lemma IsAdditive.zero (hw : IsAdditive P w) (hx : P X) (h : IsZero X) : w X = 0 := by
  let S : ShortComplex C := .mk (𝟙 X) (𝟙 X) (h.eq_of_src _ _)
  have hs : S.ShortExact :=
    .mk' (S.exact_of_isZero_X₂ h)
      (inferInstanceAs (Mono (𝟙 X))) (inferInstanceAs (Epi (𝟙 X)))
  exact (left_eq_add.mp (hw.rel hs hx hx hx))

section

variable {Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma rel' (hs : SEPair f g) (hx : P X) (hy : P Y) (hz : P Z) :
    cl P Y = cl P X + cl P Z :=
  rel hs.shortExact hx hy hz

omit [Module ℚ V] in
lemma IsAdditive.rel' (hw : IsAdditive P w) (hs : SEPair f g)
    (hx : P X) (hy : P Y) (hz : P Z) : w Y = w X + w Z :=
  hw.rel hs.shortExact hx hy hz

end

variable (P)

lemma cl_of_isZero (h : IsZero X) : cl P X = 0 := by
  by_cases hx : P X
  · exact (isAdditive_cl P).zero hx h
  · exact cl_of_not hx

open ZeroObject in
lemma cl_zero [HasZeroObject C] : cl P 0 = 0 := cl_of_isZero P (isZero_zero C)

end K0
end OAI.NumberTheory.Langlands.AG
