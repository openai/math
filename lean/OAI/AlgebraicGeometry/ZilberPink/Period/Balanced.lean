module

public import Mathlib.RingTheory.Derivation.Lie
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Integrability over external fields
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems Matrix

open FormalFlags

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {n : Type} [Fintype n]

structure Balanced (A : Coeff K n) : Prop where
  add (D E) : A (D+E) = A D + A E
  smul (x : K) (D) : A (x • D) = x • A D
  curl (D E : Derivation ℚ K K) :
    (A E).map D - (A D).map E + (A D * A E - A E * A D) = A ⁅D,E⁆

lemma extend_der (f : K →+* L) (D : Derivation ℚ K K) :
    ∃ D' : Derivation ℚ L L, ∀ x, D' (f x) = f (D x) := by
  let := f.toAlgebra
  obtain ⟨D',h,-⟩ := FieldDerivation.extend_derivation (E := L)
    algebraicIndependent_empty D 0
  exact ⟨D',h⟩

/-- Connection compatibility for extending derivations. -/
@[expose] def Concordant (f : K →+* L) (A : Coeff K n) (B : Coeff L n) : Prop :=
  ∀ (D : Derivation ℚ K K) (D' : Derivation ℚ L L), (∀ x, D' (f x) = f (D x)) → (A D).map f = B D'

lemma Balanced.descend {f : K →+* L} {A : Coeff K n} {B : Coeff L n}
    (h : Balanced B) (g : Concordant f A B) : Balanced A := by
  classical
  let r : Matrix n n K →+* Matrix n n L := f.mapMatrix
  have inj : Function.Injective r := Matrix.map_injective f.injective
  change ∀ D D' (_ : _), r (A D) = B D' at g
  constructor
  · intro D E
    obtain ⟨D',d⟩ := extend_der f D
    obtain ⟨E',e⟩ := extend_der f E
    apply inj
    rw [_root_.map_add, g D _ d, g E _ e, ← h.add]
    apply g; intro x; simp [d,e]
  · intro x D
    obtain ⟨D',d⟩ := extend_der f D
    apply inj
    have rs : r (x • A D) = f x • r (A D) := by ext; exact _root_.map_mul f _ _
    rw [rs, g D _ d, ← h.smul]
    apply g; intro z; simp [d]
  intro D E
  obtain ⟨D',d⟩ := extend_der f D
  obtain ⟨E',e⟩ := extend_der f E
  apply inj
  have a : r ((A E).map D) = (r (A E)).map D' := by ext; exact (d _).symm
  have b : r ((A D).map E) = (r (A D)).map E' := by ext; exact (e _).symm
  rw [_root_.map_add, _root_.map_sub, _root_.map_sub, _root_.map_mul, _root_.map_mul,
    a, b, g D _ d, g E _ e, h.curl]
  symm
  apply g
  intro x
  change D' (E' (f x)) - E' (D' (f x)) = f (D (E x) - E (D x))
  rw [e, d, d, e, _root_.map_sub]

variable {i : Type} [Fintype i]

@[expose] def withForm (x : i → K) (ω : i → Matrix n n K) : Coeff K n :=
  fun D => ∑ a, D (x a) • ω a

lemma balanced_withForm (x : i → K) (ω : i → Matrix n n K)
    (curl : ∀ (D E : Derivation ℚ K K) (r c : n),
      (∑ a, (D (ω a r c) * E (x a) - E (ω a r c) * D (x a))) +
        (withForm x ω D * withForm x ω E - withForm x ω E * withForm x ω D) r c = 0) :
    Balanced (withForm x ω) := by
  constructor
  · simp [withForm, add_smul, Finset.sum_add_distrib]
  · simp [withForm, Finset.smul_sum, mul_smul]
  intro D E
  ext r c
  rw [Matrix.add_apply, eq_neg_of_add_eq_zero_right (curl D E r c),
    Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply]
  simp only [withForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  rw [← Finset.sum_sub_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [show ⁅D,E⁆ (x a) = D (E (x a)) - E (D (x a)) from rfl, D.leibniz, E.leibniz]
  simp only [smul_eq_mul]
  ring

omit [Fintype n] in
lemma concordant_withForm (f : K →+* L) (x : i → K) (ω : i → Matrix n n K) :
    Concordant f (withForm x ω) (withForm (f ∘ x) (fun a => (ω a).map f)) := by
  intro D E h
  ext r c
  simp [withForm, Matrix.sum_apply, h]

omit [Fintype n] in
lemma exists_concordant_withForm {f : K →+* L} {x : i → L} {ω : i → Matrix n n L}
    (hx : ∀ a, x a ∈ Set.range f) (hω : ∀ a r c, ω a r c ∈ Set.range f) :
    ∃ A, Concordant f A (withForm x ω) := by
  choose y hy using hx
  choose v hv using hω
  rw [← show f ∘ y = x from funext hy,
    ← show (fun a => (Matrix.of (v a)).map f) = ω from funext fun a => Matrix.ext (hv a)]
  exact ⟨_, concordant_withForm f y (fun a => Matrix.of (v a))⟩

omit [Fintype n] in
lemma Concordant.unique {f : K →+* L} {A A' : Coeff K n} {B : Coeff L n}
    (h : Concordant f A B) (h' : Concordant f A' B) : A = A' := by
  funext D
  obtain ⟨E,e⟩ := extend_der f D
  exact Matrix.map_injective f.injective ((h D E e).trans (h' D E e).symm)

end OAI.AlgebraicGeometry.ZilberPink.Period
