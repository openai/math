module

public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Gauss.Monomial

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

def coeff (P : X → MvPolynomial ν A) (d : ν →₀ ℕ) : X → A :=
  fun x => (P x).coeff d

theorem coeff_zero (d : ν →₀ ℕ) : coeff (0 : X → MvPolynomial ν A) d = 0 := by
  funext x; simp [coeff]

/-- A price on the arena is good if variables have the desired valuations
and coefficient extraction from a polynomial tensor is cheap. -/
structure Good (a : Arena A B) (p : PriceAt B) : Prop where
  inj {ν : Type} [Finite ν] (w : ν → ℝ) : Function.Injective (a.eval w)
  generic : a.Generic p
  lower {ν X : Type} [Finite ν] [Finite X]
    (w : ν → ℝ) {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) :
    p.price.real L (a.emb ∘ coeff P d) - wt d w ≤
      p.price.real L (a.eval w ∘ P) + Flat.width s * Real.log D.card

theorem coeff_mem {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) : d ∈ D := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
  exact hD x (MvPolynomial.mem_support_iff.mpr hx)

theorem eval_ne {a : Arena A B} [Finite ν] {w : ν → ℝ}
    (h : Function.Injective (a.eval w))
    {P : X → MvPolynomial ν A} (hP : P ≠ 0) : a.eval w ∘ P ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero_iff _ h).mpr hx⟩

/-- Ability to extend prices while preserving boundedness of sets of absolute values. -/
def Extending (a : Arena A B) : Prop :=
  ∀ f : A → ℝ, ∃ g : B → ℝ,
    ∀ (v : AbsoluteValue A ℝ) (P : PlanePrice v),
      (∀ x, v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log (v x)) →
      ∃ p : PriceAt B, Good a p ∧
        (∀ y, p.av y ≤ g y) ∧
        (∀ x, p.av (a.emb x) = v x) ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
          p.price.real L (a.emb ∘ T) = P.real L T

end OAI.NumberTheory.Beal.Gauss
