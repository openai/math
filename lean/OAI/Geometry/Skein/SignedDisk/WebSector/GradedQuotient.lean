import OAI.CategoryTheory.TwistedComplex.TensorOperations

/-!
The direct sum of degreewise quotients has a universal property for linear and bilinear maps.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.TwistedComplex

def qDegree (q : ℤ) : Degree := (0, q)

lemma qDegree_add (p q) : qDegree (p+q) = qDegree p + qDegree q := rfl

structure GradedQuotient
    (L : ℤ → Type) [∀ q, AddCommGroup (L q)] [∀ q, Module ℂ (L q)]
    (K : ∀ q, Submodule ℂ (L q)) where
  complex : Cochain
  d_eq_zero : ∀ a : complex, ∂₀ a = 0
  includeDegree : ∀ q, L q →ₗ[ℂ] complex
  homogeneous : ∀ q a, Homogeneous (qDegree q) (includeDegree q a)
  kernel : ∀ q a, includeDegree q a = 0 ↔ a ∈ K q
  spans : ∀ {d a}, Homogeneous d a → a = 0 ∨ ∃ q b, d = qDegree q ∧ includeDegree q b = a
  descend : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ∀ q, L q →ₗ[ℂ] V), (∀ q, ∀ a ∈ K q, f q a = 0) →
    ∃ F : complex →ₗ[ℂ] V, ∀ q a, F (includeDegree q a) = f q a

namespace GradedQuotient
variable (L : ℤ → Type) [∀ q, AddCommGroup (L q)] [∀ q, Module ℂ (L q)]
open DirectSum

private def slice (d : Degree) : DirectSum ℤ L →ₗ[ℂ] DirectSum ℤ L :=
  if d.1 = 0 then (lof ℂ ℤ L d.2).comp (component ℂ ℤ L d.2) else 0

private lemma self (q : ℤ) (a : L q) :
    slice L (qDegree q) (lof ℂ ℤ L q a) = lof ℂ ℤ L q a := by
  simp [slice, qDegree]
  exact congrArg (lof ℂ ℤ L q) (component.lof_self ℂ q a)

private def grading : Grading ℂ (DirectSum ℤ L) where
  proj := slice L
  proj_idempotent := by
    rintro ⟨h, q⟩ x
    by_cases k : h = 0
    · subst h
      conv_lhs => arg 1; rw [slice, ite_eq_left rfl]
      exact self L q _
    · simp [slice, k]
  proj_orthogonal := by
    rintro ⟨i, p⟩ ⟨j, q⟩ x h
    unfold slice
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst i j
        have pq : p ≠ q := fun e => h (by rw [e])
        have e (v : L q) : component ℂ ℤ L p (lof ℂ ℤ L q v) = 0 :=
          DFinsupp.single_eq_of_ne pq
        simp
        rw [e, map_zero]
      · simp [hj]
    · simp [hi]
  spans P add hom x := DirectSum.induction_on x
    (hom 0 0 (map_zero _))
    (fun q a => hom (qDegree q) _ (self L q a))
    (fun _ _ a b => add a b)

private lemma spans' {d a} (h : a ∈ (grading L).component d) :
    a = 0 ∨ ∃ q b, d = qDegree q ∧ lof ℂ ℤ L q b = a := by
  have e : slice L d a = a := (grading L).mem_component.mp h
  rw [slice] at e
  split_ifs at e with hd
  · exact .inr ⟨d.2, _, Prod.ext hd rfl, e⟩
  · exact .inl e.symm

opaque quotientSum (K : ∀ q, Submodule ℂ (L q)) : GradedQuotient L K :=
  let V (q) := L q ⧸ K q
  {
    complex := Cochain.zeroDifferential (grading V)
    d_eq_zero := fun _ => rfl
    includeDegree := fun q => (lof ℂ ℤ V q).comp (K q).mkQ
    homogeneous := fun q _ => (grading V).mem_component.mpr (self V q _)
    kernel := fun q a => by
      have i : Function.Injective (lof ℂ ℤ V q) :=
        Function.LeftInverse.injective (component.lof_self ℂ q)
      change lof ℂ ℤ V q ((K q).mkQ a) = 0 ↔ _
      rw [← map_zero (lof ℂ ℤ V q), i.eq_iff]
      exact Submodule.Quotient.mk_eq_zero ..
    spans := fun h => by
      rcases spans' V h with h | ⟨q,b,rfl,rfl⟩
      · exact .inl h
      · obtain ⟨a, rfl⟩ := (K q).mkQ_surjective b
        exact .inr ⟨q, a, rfl, rfl⟩
    descend := fun f h =>
      ⟨toModule ℂ ℤ _ (fun q => (K q).liftQ (f q) (fun a => h q a)),
        fun q a => (toModule_lof ..).trans rfl⟩
  }

variable {L} {K : ∀ q, Submodule ℂ (L q)} (D : GradedQuotient L K)

lemma induction {P : D.complex → Prop} (basic : ∀ q a, P (D.includeDegree q a))
    (add : ∀ x y, P x → P y → P (x+y)) (x : D.complex) : P x := by
  induction x using D.complex.cx.toGrading.induction with
  | H d x h =>
    rcases D.spans h with rfl | ⟨q,a,rfl,rfl⟩
    · rw [← map_zero (D.includeDegree 0)]
      apply basic
    · apply basic
  | A => apply add <;> assumption

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def lift (f : ∀ q, L q →ₗ[ℂ] V) (h : ∀ q, ∀ a ∈ K q, f q a = 0) :
    D.complex →ₗ[ℂ] V := (D.descend f h).choose

lemma lift_ofDegree (f : ∀ q, L q →ₗ[ℂ] V) (h : ∀ q, ∀ a ∈ K q, f q a = 0)
    (q a) : D.lift f h (D.includeDegree q a) = f q a :=
  (D.descend f h).choose_spec q a

variable {M : ℤ → Type} [∀ q, AddCommGroup (M q)] [∀ q, Module ℂ (M q)]
    {N : ∀ q, Submodule ℂ (M q)} (E : GradedQuotient M N)

lemma descend₂ (f : ∀ p q, L p →ₗ[ℂ] M q →ₗ[ℂ] V)
    (left : ∀ p q, ∀ a ∈ K p, ∀ b, f p q a b = 0)
    (right : ∀ p q a, ∀ b ∈ N q, f p q a b = 0) :
    ∃ F : D.complex →ₗ[ℂ] E.complex →ₗ[ℂ] V, ∀ p q a b,
      F (D.includeDegree p a) (E.includeDegree q b) = f p q a b := by
  choose g hg using fun p => E.descend (fun q => (f p q).flip)
    (fun q b hb => LinearMap.ext (fun a => right p q a b hb))
  have z : ∀ p, ∀ a ∈ K p, (g p).flip a = 0 := by
    intro p a ha
    apply LinearMap.ext
    intro y
    change (g p).flip a y = 0
    induction y using E.induction with
    | basic q b =>
      rw [LinearMap.flip_apply, hg]
      exact left p q a ha b
    | add _ _ i j => rw [map_add,i,j,zero_add]
  obtain ⟨F, hF⟩ := D.descend (fun p => (g p).flip) z
  exact ⟨F, fun p q a b => by rw [hF, LinearMap.flip_apply, hg, LinearMap.flip_apply]⟩

end GradedQuotient

end

end OAI.Geometry.Skein.SignedDisk.WebSector
