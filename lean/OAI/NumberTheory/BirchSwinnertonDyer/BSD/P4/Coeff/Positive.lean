module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights

/-!
# The positive sample exponent

We define the local terms (`feeP`, `feeAway`) and global
ordinary sample exponent (`drop`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function
open Hodge

variable (V : Coeff)

/-- High positive local hypotheses. -/
structure Clean : Prop where
  positive (p) : ∃ hi, (V.localRep p).DRWeights 1 hi
  fixed (p) : NoCrisFixed (base p) (V.localRep p).V
  h0 (p q) : Subsingleton (V.atPrime q p).V.invariants
  dual (p q) : Subsingleton ((V.atPrime q p).V.tateDual p).invariants

section
variable (p : Nat.Primes)
local notation "Wp" => MatRep.V (V.localRep p)
local notation "K" => ℚ_[p]

/-- Exponential on the whole de Rham space. -/
def dropExp : DR (base p) Wp →ₗ[K] (Wp).H1 :=
  (bkExp (base p) Wp).comp (Tangent.mk (base p) Wp)

variable {ι κ : Type}

def feeP (v : κ → DR (base p) Wp) : ℤ :=
  ZWeight.weight p (V.localRep p).zInc.H1 (fun i => V.dropExp p (v i)) -
    alog p ((V.localRep p).toCRep.H 2)

def feeAway (q : Nat.Primes) : ℤ :=
  (alog p (V.atPrime q p).toCRep.H1 : ℤ) - alog p ((V.atPrime q p).toCRep.H 2)


end


variable (d : Nat.Primes → ℚ) (S : Finset Nat.Primes) (p : Nat.Primes) {ι κ : Type}
variable (z : ι → GalAbs ℚ → V.ι → ℚ_[p])
  (v : κ → DR (base p) (V.localRep p).V)

/-- Sample exponent, including correction if p omitted from the punctures. -/
def drop : ℤ :=
  V.feeP p v + ∑ q ∈ S.erase p, V.feeAway p q -
    V.Mag (insert p S) p z -
    (if p ∈ S then 0 else padicValRat p (d p))

lemma drop_eq_of_mem (hp : p ∈ S) :
    V.drop d S p z v =
      V.feeP p v + ∑ q ∈ S.erase p, V.feeAway p q - V.Mag S p z := by
  rw [drop, Finset.insert_eq_of_mem hp, _root_.ite_eq_left hp, sub_zero]

lemma drop_insert_self_of_notMem (hp : p ∉ S) :
    V.drop d (insert p S) p z v = V.drop d S p z v + padicValRat p (d p) := by
  rw [drop_eq_of_mem _ _ _ _ _ _ (Finset.mem_insert_self ..), drop,
    _root_.ite_eq_right hp, Finset.erase_insert hp, Finset.erase_eq_of_notMem hp, sub_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
