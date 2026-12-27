module
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Fontaine's rings

A criterion pinning down B_dR (with its Galois action, filtration, constants, and t
for supplied compatible roots of unity), A_inf and A_cris as subrings,
and B_cris with Frobenius.
Packages for the same roots of unity admit a unique isomorphism
by `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine.uniqueness`.
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.fontaine` exhibits the period rings
satisfying the criterion.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

local instance Fontaine.prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

namespace Fontaine

/-- Element of the tilt. -/
def Compatible (p : Nat.Primes) {C : Type} [NormedField C] (x : ℕ → C) : Prop :=
  ‖x 0‖ ≤ 1 ∧ ∀ n, x (n+1) ^ (p : ℕ) = x n

/-- Pins A_inf via ghost coordinates θφ^(-n).
Indeed reduction mod p identifies A/p with the tilt via these coordinates:
kernel by `integral` and `detect`, image by `digit` and `lift`.
So A is the Witt ring by strictness (p-torsionfreeness by inclusion in D).
Legs characterized by evaluating on Teichmüller representatives. -/
structure Source (p : Nat.Primes) where
  C : Type
  [fieldC : NormedField C]
  complete : CompleteSpace C
  emb : PadicAlgCl p →+* C
  isometry : Isometry emb
  dense : DenseRange emb

  A : Type
  [ringA : CommRing A]
  adic : IsAdicComplete (Ideal.span {(p : A)}) A
  leg (n : ℕ) : A →+* C
  integral (a : A) (n : ℕ) : ‖leg n a‖ ≤ 1
  detect (a : A) : (∀ n, ‖leg n a‖ ≤ ‖(p : C)‖) → (p : A) ∣ a
  leg_surj (x : C) : ‖x‖ ≤ 1 → ∃ a, leg 0 a = x
  lift (x : ℕ → C) : Compatible p x → ∃ a : A, ∀ n, leg n a = x n
  digit (a : A) : ∃ b : A, Compatible p (fun n => leg n b) ∧ (p : A) ∣ a - b

attribute [instance] Source.fieldC Source.ringA

/-- A_cris, inside D = B_dR. p-adic completion (strict density of divided
powers); inclusion in D is also pinned. For concreteness we specify
the image by an explicit set formula: take the closure of the divided power ring
for the filtration; then within that closure, take its p-adic closure instead. -/
structure IsEnvelope (p : Nat.Primes) {A D : Type} [CommRing A] [Field D]
    (plus : Subring D) (f : A →+* D) (ξ : D) (dp acris : Subring D) : Prop where
  divided : dp = f.range ⊔ Subring.closure (Set.range fun n : ℕ => ξ^n / n.factorial)
  completion : IsAdicComplete (Ideal.span {(p : acris)}) acris
  incl : dp ≤ acris
  density : ∀ x ∈ acris, ∀ n : ℕ, ∃ y ∈ dp, (x - y) / p^n ∈ acris
  strict : ∀ x ∈ acris, (p : D) * x ∈ dp → x ∈ dp
  formula (x : D) : x ∈ acris ↔
    ∀ m : ℕ, ∃ y ∈ dp, ∀ n : ℕ, ∃ z ∈ dp, ((x - y) / p^m - z) / ξ^n ∈ plus

end Fontaine

open Fontaine in
/-- Fontaine rings, in a cyclotomic coordinate (ζ(n) primitive p^n-th roots of unity in a
compatible system). This is a *criterion*: the data and laws suffice to identify the rings. -/
structure Fontaine (p : Nat.Primes) (ζ : ℕ → PadicAlgCl p) extends Source p where
  /-- B_dR. -/
  D : Type
  [fieldD : Field D]
  plus : Subring D
  ι : PadicAlgCl p →+* D
  ι_plus (x) : ι x ∈ plus

  f : A →+* D
  injective : Function.Injective f
  ι_int (x : ℚ_[p]) : ‖x‖ ≤ 1 → ι (algebraMap _ _ x) ∈ f.range
  f_plus (a) : f a ∈ plus

  /-- [ε^(1/p)]. -/
  u : A
  leg_u (n : ℕ) : leg n u = emb (ζ (n+1))
  ξ : A
  ξ_eq : ξ = ∑ i ∈ Finset.range p, u^i
  ξ_ne : f ξ ≠ 0
  ker_leg (a : A) : leg 0 a = 0 ↔ ξ ∣ a

  /- Thus D^+ is the ξ-adic completion of A[1/p]. -/
  θ : plus →+* C
  θ_ι (x) : θ ⟨_, ι_plus x⟩ = emb x
  θ_f (a) : θ ⟨_, f_plus a⟩ = leg 0 a
  ker_θ (x : plus) : θ x = 0 ↔ (⟨_, f_plus ξ⟩ : plus) ∣ x
  plus_adic : IsAdicComplete (Ideal.span {(⟨_, f_plus ξ⟩ : plus)}) plus
  approx : ∀ x ∈ plus, ∀ n : ℕ, ∃ (m : ℕ) (a : A), (x - f a / p^m) / f ξ ^ n ∈ plus
  invert (x : D) : ∃ n : ℕ, f ξ ^ n * x ∈ plus

  t : D
  t_ne : t ≠ 0
  log (n : ℕ) : (t + ∑ i ∈ Finset.range n, (1 - f u ^ (p : ℕ))^(i+1) / (i+1 : D))
      / f ξ ^ (n+1) ∈ plus

  /- Galois action (compatibility tested by distances, by density). -/
  gal (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : D →+* D
  gal_plus (g) : ∀ x ∈ plus, gal g x ∈ plus
  gal_ι (g x) : gal g (ι x) = ι (g x)
  gal_f (g a) : ∃ b, gal g (f a) = f b ∧
    ∀ n x, dist (leg n b) (emb (g x)) = dist (leg n a) (emb x)

  dp : Subring D
  acris : Subring D
  envelope : IsEnvelope p plus f (f ξ) dp acris

  cris : Subring D
  mem_cris (x : D) : x ∈ cris ↔ ∃ n : ℕ, t^n * x ∈ acris

  /-- Frobenius (only meaningful on B_cris). -/
  φ : D → D
  φ_cris : ∃ F : cris →+* cris, ∀ x : cris, φ x = F x
  φ_acris : ∀ x ∈ acris, φ x ∈ acris
  φ_f (a) : Compatible p (fun n => leg n a) → φ (f a) = f a ^ (p : ℕ)
  φ_t : t ∈ acris ∧ φ t = p * t

attribute [instance] Fontaine.fieldD

namespace Fontaine

variable {p : Nat.Primes} {ζ : ℕ → PadicAlgCl p}

def scalar (M : Fontaine p ζ) : ℚ_[p] →+* M.D :=
  M.ι.comp (algebraMap _ _)

structure Iso (M N : Fontaine p ζ) where
  c : M.C ≃+* N.C
  isometry : Isometry c
  emb (x) : c (M.emb x) = N.emb x

  a : M.A ≃+* N.A
  leg (n x) : c (M.leg n x) = N.leg n (a x)
  u : a M.u = N.u
  ξ : a M.ξ = N.ξ

  e : M.D ≃+* N.D
  plus (x) : e x ∈ N.plus ↔ x ∈ M.plus
  ι (x) : e (M.ι x) = N.ι x
  f (x) : e (M.f x) = N.f (a x)
  θ (x : M.plus) : c (M.θ x) = N.θ ⟨e x, (plus x).mpr x.property⟩
  t : e M.t = N.t
  gal (g x) : e (M.gal g x) = N.gal g (e x)
  dp (x) : e x ∈ N.dp ↔ x ∈ M.dp
  acris (x) : e x ∈ N.acris ↔ x ∈ M.acris
  cris (x) : e x ∈ N.cris ↔ x ∈ M.cris
  φ : ∀ x ∈ M.cris, e (M.φ x) = N.φ (e x)

end Fontaine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
