module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenLoc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom

/-! # Digit models at places and evaluations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
open Meters Arith
variable {B : Base} {E : Set Nat.Primes} {w : ℝ}

private lemma laws [Digit.API] {o : OrdFrame} {p : Nat.Primes}
    (D : o.replica) [∀ i, Digit.PPower p (D.seq i)] :
    (o.digit p D).Laws := by
  let : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
  infer_instance

section
variable {o : OrdFrame} {Y : Shots o.kit} {d : Ordinary.Extra o Y}
    {N : Sky o.kit B.R} (M : Screen B N (Ordinary.script o Y d))

def ordModel (p : Nat.Primes) (v : B.R.Place) : OrdinaryModel o p (N.loc v) :=
  Ordinary.model (M.loc p v)

def ordModelAt (p : Nat.Primes) {v : B.R.Place} (ω : v.Eval) :
    OrdinaryModel o p (N.fiber ω) :=
  Ordinary.model (M.evalLoc p ω)

lemma eval_ordModel (p : Nat.Primes) {v : B.R.Place} (ω : v.Eval) (D U) :
    N.eval ω ((M.ordModel p v).read D U) = (M.ordModelAt p ω).read D U := rfl

variable {M} [N.Grouped] (h : M.Valid E o.labScale.rate w)
    {p : Nat.Primes} (hp : p ∈ E) {v : B.R.Place} (hv : v.SectorOf (B.prime p))
include h hp hv

lemma Valid.reg_ordModel (D U) : N.reg ((M.ordModel p v).read D U) :=
  (N.restricts hv).reg (h.reg hp ⟨D,U⟩)

variable [N.Good] [Digit.API]

lemma Valid.ordModel : (M.ordModel p v).Valid w :=
  Ordinary.valid_of_laws laws (h.good_loc hp hv) h.pos (h.rate_loc v)

lemma Valid.ordModelAt (ω : v.Eval) : (M.ordModelAt p ω).Valid w :=
  Ordinary.valid_of_laws laws (h.good_evalLoc hp hv ω) h.pos (h.rate_fiber ω)
end

section
variable {T : PlaceTower}
    {N : Sky finiteKit B.R} (M : Screen B N (Physical.script T))

def physModel (p : Nat.Primes) (v : B.R.Place) : PhysicalModel p (N.loc v) :=
  Physical.model (M.loc p v)

def physModelAt (p : Nat.Primes) {v : B.R.Place} (ω : v.Eval) :
    PhysicalModel p (N.fiber ω) :=
  Physical.model (M.evalLoc p ω)

lemma eval_physModel (p : Nat.Primes) {v : B.R.Place} (ω : v.Eval) (D U) :
    N.eval ω ((M.physModel p v).read D U) = (M.physModelAt p ω).read D U := rfl

variable {M} [N.Grouped] (h : M.Valid E Physical.rate w)
    {p : Nat.Primes} (hp : p ∈ E) {v : B.R.Place} (hv : v.SectorOf (B.prime p))
include h hp hv

lemma Valid.reg_physModel (D U) : N.reg ((M.physModel p v).read D U) :=
  (N.restricts hv).reg (h.reg hp ⟨D,U⟩)

variable [N.Good] [Digit.API]

lemma Valid.physModel : (M.physModel p v).Valid w :=
  Physical.valid (h.good_loc hp hv) h.pos (h.rate_loc v)

lemma Valid.physModelAt (ω : v.Eval) : (M.physModelAt p ω).Valid w :=
  Physical.valid (h.good_evalLoc hp hv ω) h.pos (h.rate_fiber ω)
end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
