module

public import Mathlib.Data.Finsupp.Order
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Operations on number fields for transfer

Packaging costs as `Finsupp`s lets us calculate with them (`+`, `⊔`, etc.) after
transfer without manually threading finite support (or internality) arguments.

Uses the places and normalizations of `Transcendence.Arith`, including for weighted sums.
Also uses the step and tame ramification charge of `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld

open OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical

abbrev Cost (K : Type) [Field K] [NumberField K] := Place K →₀ ℝ

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def mean (f : Cost K) : ℝ := ∑ᶠ v : Place K, v.weight * f v

def prime (v : Place K) : ℕ := v.base.elim 0 Subtype.val

def logAbs (x : K) : Cost K :=
  Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log x)

def mask (p : Place K → Prop) (f : Cost K) : Cost K := Finsupp.filter p f

def onSupport (d : Cost K) (f : Place K → ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if d v = 0 then 0 else f v) <|
    Set.Finite.subset d.hasFiniteSupport fun _ h h' => h (ite_eq_left h')

def hit (x : K) : Cost K :=
  onSupport (logAbs x) OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step

def ram (K : Type) [Field K] [NumberField K] : Cost K :=
  Finsupp.ofSupportFinite _ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finiteSupport_ram

def arch (K : Type) [Field K] [NumberField K] (r : ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if v.IsInf then r else 0) <|
    eventually_cofinite.mp <| Place.eventually_iff_fin.mpr <|
      .of_forall fun v => ite_eq_right (Place.not_isInf_fin v)

def pull (i : K →+* L) (d : Cost K) : Cost L :=
  Finsupp.ofSupportFinite (fun v => d (v.comap i)) (by
    exact Place.hasFiniteSupport_comap i d.hasFiniteSupport)

end OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld
