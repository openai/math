module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs

/-!
# Tensor period hypotheses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Nat (Primes)
open Patch Common _root_.Matrix Matrix
open Module hiding Finite

variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : EC ℚ) (p : Primes) (S : Finset Primes)
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "H" => I × E.cofShape

/-- Coordinates on `I` give an integral representation of Galois.
The parity, invariant form and eigenbasis hypotheses on that representation,
and the other base data for the tensor period calculation.
-/
structure Loom (ρ : RepMat Γ I ℤ) (y : E.cofShape → ℤ) (e : ℤ)
    (v : Basis I ℂ (I → ℂ)) (ν : I → Γ →* ℂ) : Prop where
  eligible : E.Eligible p S
  vane : E.Vane e y
  ready : Ready S ρ
  conj : ρ qbarConj = (e : Matrix I I ℤ)
  form : ∃ D : Matrix I I ℤ, IsUnit D.det ∧ Dᵀ = D ∧ ∀ g, (ρ g)ᵀ * D * ρ g = D
  eigen i g : (ρ g).castInt ℂ *ᵥ v i = ν i g • v i

/-- Tensor action on `I × E.cofShape`. -/
def tensor (ρ : RepMat Γ I ℤ) : RepMat Γ (I × E.cofShape) ℤ_[p] where
  toFun g := kronecker ((ρ g).castInt R) (E.cof.act p g)
  map_one' := by rw [map_one,castInt_one,map_one]; exact one_kronecker_one
  map_mul' g h := by rw [map_mul,castInt_mul,map_mul]; exact mul_kronecker_mul ..

variable {E p}

def eyelet (ρ : RepMat Γ I ℤ) (y : E.cofShape → ℤ) (i : I) :
    Γ → H → R :=
  post (tensor E p ρ) (fun jk => if jk.1 = i then (y jk.2 : R) else 0)

/-- Magnitude, allowing based coefficient coordinates for computing it.
Those coordinates will come from an AV realizing the twist. -/
def Yield (ρ : RepMat Γ I ℤ) (y : E.cofShape → ℤ)
    (z : I → Γ → H → R) (n : ℤ) : Prop :=
  ∃ (V : P4.Coeff) (d : (V.ι → R) ≃ₗ[R] (H → R))
      (w : I ⊕ I → Γ → V.ι → K), V.Small S p ∧
    (∀ g x, d (act (V.act p g) x) = act (tensor E p ρ g) (d x)) ∧
    (∀ i g, w (.inl i) g = fun k => (d.symm (eyelet ρ y i g) k : K)) ∧
    (∀ i g, w (.inr i) g = fun k => (d.symm (z i g) k : K)) ∧
    LinearIndependent K w ∧ V.Mag S p w = n

/-- For the untwisted case. -/
def pairCols (y : E.cofShape → ℤ) (z : Γ → E.cofShape → R) :
    Fin 2 → Γ → E.cofShape → K :=
  ![rinse (algebraMap R K) (post (E.cof.act p) (fun i => (y i : R))),
    rinse (algebraMap R K) z]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
