module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

open Choir Center Abelian Trace Filter
open scoped ComplexConjugate Topology

abbrev G := Galois ℚ
abbrev Prime := FinitePrime ℚ

section
variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

/-- V is the covariant realization of a projected object (image of the
projector acting on the dual of H¹). -/
def Player (x : Voice) (V : Rho G) : Prop :=
  ∃ (H : H1 x.A ℓ) (m : x.A.Coeff →ₗ[ℂ] Module.End ℂ H.V),
    H.Pullback m ∧
    ∃ r : Representation ℂ G (LinearMap.range (m x.e).dualMap),
      Restricted H.ρ.dual r ∧ V.Iso (Rho.of r)

def adjoint (V : Rho G) : Rho G :=
  V.dual.twist (cyclo ℚ ℓ)

/-- Even-word tensor with Tate twist `(-h)`. -/
def tensor {I : Type} (V : I → Rho G) (l : List (I × Bool)) (h : ℕ) : Rho G :=
  let t := l.foldr (fun i => (if i.2 then adjoint ℓ (V i.1) else V i.1).tprod)
    (Rho.triv G)
  t.twist (invMonoidHom.comp (cyclo ℚ ℓ ^ h))

end

section
open CategoryTheory
variable (F : IntermediateField ℚ (AlgebraicClosure ℚ))

/-- Permutation weight: fixed cosets. -/
def perm (g : G) : ℂ :=
  let H : Subgroup G := F.fixingSubgroup
  Nat.card {s : G ⧸ H // g • s = s}

def projector (x : Voice) : (x.A.over F).Coeff :=
  let bc : End x.A →+ End (x.A.over F) :=
    ⟨⟨fun f => (f : x.A ⟶ x.A).bc _, rfl⟩, fun _ _ => rfl⟩
  bc.toIntLinearMap.baseChange ℂ x.e

def hom (x y : Voice) : ℕ :=
  (x.A.over F).corner (y.A.over F) (projector F x) (projector F y)

end

/-- Weight by a class function on a continuous finite quotient. -/
def Weight (b : G → ℂ) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : Finite D) (π : G →* D),
    Function.Surjective π ∧ IsOpen (π.ker : Set G) ∧
      ∃ c : D → ℂ, (∀ g h, c (g * h * g⁻¹) = c h) ∧ c ∘ π = b

/-- Ideal table for one object (`truth` on unit vector). -/
def ideal (x : Voice) (p : Prime) : ℂ :=
  tones x.D p 1 / Real.sqrt (q p)

def clip (d : ℕ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ d then z else ((d : ℝ) / ‖z‖) • z

variable {I : Type}

/-- One normalized-trace monomial; `false` for covariant, `true` for adjoint. -/
def chord (l : List (I × Bool)) (a : I → ℂ) : ℂ :=
  (l.map (fun i => if i.2 then a i.1 else conj (a i.1))).prod

def sample (φ : Prime → G) (l : List (I × Bool)) (b : G → ℂ) (t : I → Table) (p : Prime) : ℂ :=
  chord l (fun i => t i p) * b (φ p)

def average (S : Set Prime) (f : Prime → ℂ) (x : ℝ) : ℂ :=
  let s := {p ∈ S | (q p : ℝ) ≤ x}
  (∑ᶠ p ∈ s, f p) / s.ncard

def read (φ : Prime → G) (l : List (I × Bool)) (b : G → ℂ) (R : ℝ) (t : I → Table) : ℂ :=
  ∑ p ∈ primes R, weight R p * sample φ l b t p

/-- `μ l b` is the limiting moment and can be read with prescribed
accuracy from the recovered prime tables. -/
structure Hears (φ : Prime → G) (X : I → Voice)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : I → Rho G)
    (μ : List (I × Bool) → (G → ℂ) → ℂ) : Prop where
  at_primes : ∀ᶠ p in cofinite, ∀ i,
    (V i).char (φ p) / Real.sqrt (q p) = conj (ideal (X i) p) ∧
    (adjoint ℓ (V i)).char (φ p) / Real.sqrt (q p) = ideal (X i) p ∧
    ‖ideal (X i) p‖ ≤ (V i).dim
  limit (l b) (hb : Weight b) (S) (hS : S ∈ cofinite) :
    Tendsto (average S (sample φ l b (ideal ∘ X))) atTop (𝓝 (μ l b))
  reading (l b) (hb : Weight b) (d : I → ℕ) (hd : ∀ i, (V i).dim ≤ d i)
      (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R in atTop, ∀ t : I → Table,
      (∀ i, errSq R (t i) (ideal (X i)) < η^2) →
        ‖read φ l b R (fun i p => clip (d i) (t i p)) - μ l b‖ < ε ∧
        (l.length ≤ 2 → ‖read φ l b R t - μ l b‖ < ε)
  even_word (l : List (I × Bool)) (h : ℕ) (len : l.length = 2*h)
      (τ : Rho G) (ht : τ.Artin) :
    let b := fun g => conj (τ.char g)
    Weight b ∧ μ l b = τ.homDim (tensor ℓ V l h)
  base_change (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] (i j : I) :
    Weight (perm F) ∧ μ [(i,true),(j,false)] (perm F) = hom F (X i) (X j)

def Theorem : Prop :=
  (∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (x : Voice), ∃ V, Player ℓ x V) ∧
  ∃ φ : Prime → G,
    (∀ p, ∃ w : Prolong p, w.Arithmetic (φ p)) ∧
    ∀ (I : Type) [Fintype I] (X : I → Voice)
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : I → Rho G),
      (∀ i, Player ℓ (X i) (V i)) → ∃ μ, Hears φ X ℓ V μ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys
