module

import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Magnitude
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Polynomial
public import Mathlib.RingTheory.FiniteType

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open MvPolynomial

universe u v

/-- Receiving algebra: rationals cheap. -/
class BoundedScalars (A : Type u) [CommRing A] [Algebra ℚ A] [HeightBound A] : Prop where
  rat : Cheap (algebraMap ℚ A)

/-- Sending algebra: each element is cheaply representable by
a compact polynomial in fixed generators. -/
class BoundedGenerators (A : Type u) [CommRing A] [Algebra ℚ A] [HeightBound A] : Prop where
  rep : ∃ (n : ℕ) (x : Fin n → A) (f : A → MvPolynomial (Fin n) ℚ),
    Cheap f ∧ ∀ a, aeval x (f a) = a

instance : BoundedScalars ℚ where
  rat := by
    apply Cheap.intro; start_ticket; intro r q h; exact h

instance : BoundedScalars ℝ := ⟨cheap_rat_cast_real⟩
instance : BoundedScalars ℂ := ⟨cheap_rat_cast_complex⟩

variable {A : Type u} {B : Type v} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
variable {r : ThermalInput} {s t : GrowthTerm}

section
variable [HeightBound B] [BoundedScalars B] {σ : Type*} [Finite σ]

instance : BoundedScalars (MvPolynomial σ B) where
  rat := by
    rw [IsScalarTower.algebraMap_eq ℚ B (MvPolynomial σ B)]
    apply Cheap.intro; start_ticket; intro r q h
    change WithinBound _ (C (algebraMap ℚ B q) : MvPolynomial σ B) _
    exact (BoundedScalars.rat.run h).mvC

variable [BoundedArithmetic B]

theorem WithinBound.aevalPaid :
    BoundExists fun t' => ∀ {r} {p : MvPolynomial σ ℚ} {x : σ → B},
      WithinBound r p t → WithinBound r x s → WithinBound r (aeval x p) t' := by
  start_ticket; intro r p x hp hx
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
  exact hp.mvEval _ hx (fun _ h => BoundedScalars.rat.run h)

variable [HeightBound A] [BoundedGenerators A]

theorem farm_sale (φ : A →+* B) : Cheap φ := by
  obtain ⟨n,x,f,hf,h⟩ := BoundedGenerators.rep (A := A)
  apply Cheap.intro
  start_ticket; intro r a ha
  rw [← h a]
  change WithinBound _ ((φ.toRatAlgHom).comp (aeval x) (f a)) _
  rw [comp_aeval]
  exact WithinBound.aevalPaid.pay (hf.run ha) .fixed

theorem farm_lift (φ : B →+* A) (hs : Function.Surjective φ) :
    ∃ f : A → B, Cheap f ∧ ∀ a, φ (f a) = a := by
  obtain ⟨n,x,f,hf,h⟩ := BoundedGenerators.rep (A := A)
  choose y hy using fun i => hs (x i)
  refine ⟨fun a => aeval y (f a), ?_, ?_⟩
  · apply Cheap.intro; start_ticket; intro r a ha
    exact WithinBound.aevalPaid.pay (hf.run ha) .fixed
  · intro a
    change (φ.toRatAlgHom).comp (aeval y) (f a) = a
    rw [comp_aeval, show (fun i => φ.toRatAlgHom (y i)) = x from funext hy]
    exact h a

end

private theorem packed {n : ℕ} (φ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A)
    (hφ : Function.Surjective φ) :
    ∃ _ : HeightBound A, BoundedArithmetic A ∧ BoundedScalars A ∧ BoundedGenerators A := by
  classical
  let R := MvPolynomial (Fin n) ℚ
  let ok (a : A) (k : ℕ) := ∃ x : R, HeightBound.withinBound .two k x ∧ φ x = a
  have ex (a : A) : ∃ k, ok a k := by
    obtain ⟨p,rfl⟩ := hφ a
    obtain ⟨k,hk⟩ := HeightBound.exists_height p
    exact ⟨k,p,hk,rfl⟩
  let : HeightBound A := .count (fun a => Nat.find (ex a))
  choose f hf hf' using show ∀ a, ok a (Nat.find (ex a)) from fun a => Nat.find_spec (ex a)
  have out {r t} {a} (h : WithinBound r a t) : WithinBound r (f a) t :=
    HeightBound.extend (hf a) r.scale.two_le h
  have back {r t} {p : R} (h : WithinBound r p t) : WithinBound r (φ p) t :=
    Nat.find_min' (ex _) ⟨p,h,rfl⟩
  refine ⟨inferInstance, ⟨?_,?_⟩,⟨?_⟩,⟨n,fun i => φ (X i),f,?_,?_⟩⟩
  · apply Cheap.intro; start_ticket; intro r z h
    rw [← hf' z.1, ← hf' z.2, ← map_add]
    exact back ((out h.fst).add (out h.snd))
  · apply Cheap.intro; start_ticket; intro r z h
    rw [← hf' z.1, ← hf' z.2, ← map_mul]
    exact back ((out h.fst).mul (out h.snd))
  · apply Cheap.intro; start_ticket; intro r q h
    rw [← φ.commutes]
    exact back (BoundedScalars.rat.run h)
  · apply Cheap.intro; start_ticket; intro _ _ h; exact out h
  · intro a
    simpa only [show aeval (fun i => φ (X i)) = φ by ext; simp] using hf' a

section
variable (A) [Algebra.FiniteType ℚ A]

theorem packed_of_finiteType :
    ∃ _ : HeightBound A, BoundedArithmetic A ∧ BoundedScalars A ∧ BoundedGenerators A := by
  obtain ⟨_,φ,hφ⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (S := A) (R := ℚ)).mp inferInstance
  exact packed φ hφ

/-- Standard choice of HeightBound on finite-type rings. -/
@[implicit_reducible]
def affinePrice : HeightBound A := (packed_of_finiteType A).choose

theorem affineSpec :
    letI := affinePrice A
    BoundedArithmetic A ∧ BoundedScalars A ∧ BoundedGenerators A := (packed_of_finiteType A).choose_spec

end
