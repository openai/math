module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Back
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Exp

/-!
# Local conditions and explicit arithmetic index

For global and local cocycles over ℚₚ we impose local conditions:
at p, in the image of the exponential, and away from p, coboundary.
(For our applications these characterize the Bloch–Kato conditions.)
We measure indices of bases against integral cocycles (`Fee`).

Global: we consider strict cocycles (zero at conjugation).
Also count mod p^k — more precisely, with local condition by
reduction — and count dual invariants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

set_option autoImplicit false

open Ports Laurent SAC Filter
open scoped Matrix

abbrev Cochain (V : Profile) (p : Nat.Primes) (H : Type) := H → V.ι → ℚ_[p]

variable (a : Atlas) (V : Profile) (p : Nat.Primes)

/-- Continuous cocycle for the action via s. -/
def Cocycle {H : Type} [Group H] [TopologicalSpace H]
    (s : H → G) (z : Cochain V p H) : Prop :=
  Continuous z ∧ ∀ g h, z (g * h) = z g + V.actQ p (s g) *ᵥ z h

def LocalCondition (q : Nat.Primes) : Cochain V p (localGal q) → Prop :=
  if h : q = p then
    h.symm ▸ InExp a V p
  else fun z => ∃ w, z = V.cob p w ∘ a.loc q

def Locally (z : Cochain V p G) : Prop :=
  ∀ q, LocalCondition a V p q (z ∘ a.loc q)

/-- Geometrically backed and satisfying the local conditions at every p. -/
def Admitted (a : Atlas) {V : Profile} (s : Mark V) : Prop :=
  Backed a s ∧ ∀ p, Locally a V p (s.z p)

/-- Strict global condition. -/
def Strict (z : Cochain V p G) : Prop :=
  (Cocycle V p id z ∧ z a.c = 0) ∧ Locally a V p z

/-- Strict mod p^k with local conditions by reduction. -/
def StrictMod (k : ℕ) (z : G → (V.A p k).obj) : Prop :=
  ((IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + V.spin p k g (z h)) ∧ z a.c = 0) ∧
  ∀ q, ∃ y : localGal q → V.ι → ℤ_[p],
    LocalCondition a V p q (fun g i => y g i) ∧
    z ∘ a.loc q = V.vector p k ∘ y

/-- Invariants of the Tate dual mod p^k. -/
def DualMod (k : ℕ) (f : (V.A p k).obj →+ Additive (rootsOfUnity (p.val ^ k) Qbar)) : Prop :=
  ∀ g x, (f (V.spin p k g x)).toMul.val.val = g (f x).toMul.val.val

/-- Eventual counts for strict cocycles and dual invariants.
b is an **excess** count. -/
def Counts (r b c : ℕ) : Prop :=
  ∀ᶠ k in atTop,
    Nat.card {z // StrictMod a V p k z} = p.val ^ (k * r + b) ∧
    Nat.card {f // DualMod V p k f} = p.val ^ c

/-- The columns form a basis for the condition P.
They span a lattice of generalized index p^m in integral columns. -/
structure Fee {H ι : Type} (P : Cochain V p H → Prop)
    (b : ι → Cochain V p H) (m : ℤ) : Prop where
  indep : LinearIndependent ℚ_[p] b
  span (z) : z ∈ Submodule.span ℚ_[p] (Set.range b) ↔ P z
  holds :
    ∃ L : Submodule ℤ_[p] (H → V.ι → ℤ_[p]),
      (∀ y : H → V.ι → ℤ_[p], y ∈ L ↔ P (fun g j => y g j)) ∧
      ∃ (r : ℚ_[p]) (x : ι → L) (I : ℕ),
        r ≠ 0 ∧ (∀ i : ι, (fun g j => ((x i).val g j : ℚ_[p])) = r • b i) ∧
        Nat.card (L ⧸ Submodule.span ℤ_[p] (Set.range x)) = p.val ^ I ∧
        m = I - Nat.card ι * r.valuation

/-- Coboundary columns locally at q. -/
def cobAt (q : Nat.Primes) (i : V.ι) : Cochain V p (localGal q) :=
  V.cob p (Pi.single i 1) ∘ a.loc q

/-- The global Selmer exponent at p, before including contributions
from local bases. -/
def Beta {ι : Type} (z : ι → Cochain V p G) (m : ℤ) : Prop :=
  ∃ (b c : ℕ) (mG : ℤ),
    Counts a V p (Nat.card ι) b c ∧
    Fee V p (Strict a V p) z mG ∧
    m = -mG + b - c

/-- The Selmer index at p, using global columns z
and additional local columns u at p.

If p is not already in S we work at S∪{p} and then correct by
subtracting v_p(δ) for the inverse Euler factor δ. -/
def Tally {ι κ : Type} (S : Finset Nat.Primes) (δ : ℚ) (z : ι → Cochain V p G)
    (u : κ → Cochain V p (localGal p)) (m : ℤ) : Prop :=
  ∃ (beta mP : ℤ) (mA : Nat.Primes → ℤ),
    Beta a V p z beta ∧
    Fee V p (LocalCondition a V p p) (Sum.elim (cobAt a V p p) u) mP ∧
    (∀ q ∈ S.erase p, Fee V p (LocalCondition a V p q) (cobAt a V p q) (mA q)) ∧
    m = beta + mP + (∑ q ∈ S.erase p, mA q) -
      (if p ∈ S then 0 else padicValRat p δ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples
