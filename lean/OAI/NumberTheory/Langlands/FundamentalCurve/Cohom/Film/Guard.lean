module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film

/-!
# Implicit zero stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

/-- Explicit handle to compute even in dependent expressions. -/
inductive Guard (w : ℝ)
| yes (h : 0 < w)
| no (h : ¬ 0 < w)

instance (w : ℝ) : Subsingleton (Guard w) where
  allEq x y := by cases x <;> cases y <;> first | contradiction | rfl

def guardAt (w) : Guard w :=
  if h : 0 < w then .yes h else .no h

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

variable {u v w z : ℝ}

@[instance_reducible]
def obj (_k : Film i t) : Guard w → H
  | .yes h => t.T h
  | .no .. => 0

def mask {X : H} : (x : Guard w) → Sb (i X) → Sb (k.obj x ⊗ₒ X)
  | .yes h => k.still h
  | .no .. => fun _ => ⊥

def step (p : Nat.Primes) : (x : Guard u) → (y : Guard v) → Mor (k.obj x) (k.obj y)
  | .yes hu, .yes hv => t.rad p hu hv
  | _, _ => 0

theorem step_id (p) (x : Guard u) : k.step p x x = aid _ := by
  cases x with
  | yes hu => exact k.id p hu
  | no => exact ((IsZeroA.zero H).eq_from _).trans ((IsZeroA.zero H).eq_from _).symm

theorem step_monic (p) (x : Guard u) (y : Guard v) (h : u ≤ v) :
    (k.step p x y).Monic := by
  cases x with
  | yes hu => rw [Subsingleton.elim y (.yes (hu.trans_le h))]; exact k.monic p hu h
  | no => exact fun _ _ _ => Subsingleton.elim (α := El (0 : H)) _ _

theorem step_trans (p) (x : Guard u) (y : Guard v) (z : Guard w)
    (h : u ≤ v) (h' : v ≤ w) :
    k.step p x y ≫ₐ k.step p y z = k.step p x z := by
  cases x with
  | yes hu =>
    rw [Subsingleton.elim y (.yes (hu.trans_le h)),
      Subsingleton.elim z (.yes (hu.trans_le (h.trans h')))]
    exact k.trans p hu h h'
  | no => exact ((IsZeroA.zero H).eq_from _).trans ((IsZeroA.zero H).eq_from _).symm

theorem step_comm (p q) (x : Guard u) (a : Guard v) (b : Guard w) (y : Guard z)
    (h : u ≤ v) (h' : u ≤ w) (he : u + z = v + w) :
    k.step p x a ≫ₐ k.step q a y = k.step q x b ≫ₐ k.step p b y := by
  cases x with
  | yes hu =>
    have hz : 0 < z := by linarith
    rw [Subsingleton.elim a (.yes (hu.trans_le h)),
      Subsingleton.elim b (.yes (hu.trans_le h')), Subsingleton.elim y (.yes hz)]
    exact k.comm p q hu h h' hz he
  | no => exact ((IsZeroA.zero H).eq_from _).trans ((IsZeroA.zero H).eq_from _).symm

theorem step_push (p) (x : Guard u) (y : Guard v) (h : u ≤ v) {X} (S : Sb (i X)) :
    (k.step p x y ▷ₐ X).push (k.mask x S) ≤ k.mask y S := by
  cases x with
  | yes hu => rw [Subsingleton.elim y (.yes (hu.trans_le h))]; exact k.carry p hu h S
  | no => simp [mask]

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
