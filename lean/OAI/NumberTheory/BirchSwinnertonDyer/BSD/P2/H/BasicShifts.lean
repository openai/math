module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs

/-!
# Arithmetic systems: shifts
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

/-- Compatible down-shifts at all the places, by effective pins. -/
class Shifts (A : Arith.{u}) where
  depthFn : Pole → Depth A
  shiftAtFn : (F : Level) → Place F → Shift A
  shiftBaseFn : Place ℚ → Shift A
  depth_zero' :
    depthFn 0 = 0
  depth_cost' {P : Pole} (p : 0 ≤ P) (hp : P.IsPin) :
    (depthFn P).cost = P.width
  depth_add' {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    depthFn (P + Q) = depthFn P + depthFn Q
  depth_inf' {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    (depthFn (P ⊓ Q)).sub = (depthFn P).sub ⊔ (depthFn Q).sub
  depth_sup' {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    (depthFn (P ⊔ Q)).sub = (depthFn P).sub ⊓ (depthFn Q).sub
  weight_shiftAt' (F : Level) (v : Place F) :
    (shiftAtFn F v).weight = F.mass v
  weight_shiftBase' (v : Place ℚ) :
    (shiftBaseFn v).weight = 1
  depth_place' (F : Level) (v : Place F) {s : ℝ} (hs : 0 ≤ s) :
    depthFn (s • (Cell.place F v).pole) = shiftAtFn F v s
  depth_base' (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
    depthFn (s • Pole.atBase v) = shiftBaseFn v s

namespace Arith

variable (A : Arith.{u}) [Shifts A]

def depth : Pole → Depth A := Shifts.depthFn
def shiftAt : (F : Level) → Place F → Shift A := Shifts.shiftAtFn
def shiftBase : Place ℚ → Shift A := Shifts.shiftBaseFn
abbrev shiftP (p : Nat.Primes) := A.shiftBase (.finite (ratPlace p))
abbrev shiftArch := A.shiftBase (.infinite ratInf)

@[simp] theorem depth_zero :
    A.depth 0 = 0 :=
  Shifts.depth_zero' (A := A)

theorem depth_cost {P : Pole} (p : 0 ≤ P) (hp : P.IsPin) :
    (A.depth P).cost = P.width :=
  Shifts.depth_cost' (A := A) p hp

theorem depth_add {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    A.depth (P + Q) = A.depth P + A.depth Q :=
  Shifts.depth_add' (A := A) p hp q hq

theorem depth_inf {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    (A.depth (P ⊓ Q)).sub = (A.depth P).sub ⊔ (A.depth Q).sub :=
  Shifts.depth_inf' (A := A) p hp q hq

theorem depth_sup {P Q : Pole} (p : 0 ≤ P) (hp : P.IsPin) (q : 0 ≤ Q) (hq : Q.IsPin) :
    (A.depth (P ⊔ Q)).sub = (A.depth P).sub ⊓ (A.depth Q).sub :=
  Shifts.depth_sup' (A := A) p hp q hq

@[simp] theorem weight_shiftAt (F : Level) (v : Place F) :
    (A.shiftAt F v).weight = F.mass v :=
  Shifts.weight_shiftAt' (A := A) F v

@[simp] theorem weight_shiftBase (v : Place ℚ) :
    (A.shiftBase v).weight = 1 :=
  Shifts.weight_shiftBase' (A := A) v

theorem depth_place (F : Level) (v : Place F) {s : ℝ} (hs : 0 ≤ s) :
    A.depth (s • (Cell.place F v).pole) = A.shiftAt F v s :=
  Shifts.depth_place' (A := A) F v hs

theorem depth_base (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
    A.depth (s • Pole.atBase v) = A.shiftBase v s :=
  Shifts.depth_base' (A := A) v hs

end Arith


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
