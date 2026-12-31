module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Door
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Igniter

/-! # Task with small erosion, displacement, and drift -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission Cache Mountain
open Reservoir _root_.CategoryTheory

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι} {M : Type}

open Sweep Detect.Signal
open UpperHalfPlane (I)

namespace Bronze

variable (b : Bronze K S A U M)

abbrev priceX (w) := (b.X.dial w).price I

variable [GeneralizedBooleanAlgebra M] [MintLaw]

abbrev parcel (w) : Parcel M (b.X.dial w) (b.Y.dial w) :=
  fun τ => b.o.gift (b.h w) (b.g w τ) τ

structure Fueled (w : Width) (t : ℚ) (δ c : ℝ) (k : ℕ)
    (τ : Mountain.Task M) (y : ℚ) (ξ : ℝ) : Prop where
  tick : τ.label = t
  attend : b.attend τ
  high : b.o.High τ y
  aperture : (τ.a : ℝ) ≤ δ
  offset : (y : ℝ) - t ≤ δ
  erosion : ξ ≤ δ
  door : (b.parcel w τ).Door b.r.bulletin (b.X.home w) τ y ξ
  drift : ∀ op ∈ (b.parcel w τ).S t, ∀ v,
    |(b.parcel w τ).rate * b.feeY w (op.tgt.h.obj v) - b.feeX w v| ≤
      δ * (b.priceX w).mass v
  toast : (∀ v, |b.feeX w v| ≤ (b.priceX w).mass v) →
    ∀ op ∈ (b.parcel w τ).T y,
      ∀ D (d : Scalary (heights (b.X.dial w)) D (b.parcel w τ).rate),
        Toast (b.priceX w) (dress (cashBow τ.mask op) D d.exact) (b.feeX w) δ c k

def Fuel : Prop :=
  ∀ w t, ∃ c, 16 ≤ c ∧ ∀ δ, 0 < δ → ∀ k, 0 < k →
    ∃ τ y ξ, b.Fueled w t δ c k τ y ξ

end Bronze
