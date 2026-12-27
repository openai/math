module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# Tate ballast

When compensating a negative cutoff change of a letter, we
adjoin an opposite Tate power. Scalar Tate letter if height one
(up to a trailing unit).

Also contains `Before`, `complement`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

section
variable (a : Letter) (c d : ℝ)

/-- Direction of covariance of cutoff. -/
def Letter.Before (a : Letter) (c d : ℝ) : Prop := if a.neg then d ≤ c else c ≤ d

namespace Letter

variable (A : Primary)

@[simp] lemma before_plus : (plus A).Before c d ↔ c ≤ d := Iff.rfl
@[simp] lemma before_minus : (minus A).Before c d ↔ d ≤ c := Iff.rfl
@[simp] lemma before_dual : a.dual.Before c d ↔ a.Before d c := by
  rcases a with ⟨A,_|_⟩ <;> rfl

/-- Opposite-sign Tate. -/
@[instance_reducible]
def complement (a : Letter) : Letter := ⟨Primary.tate, !a.neg⟩

@[simp] lemma complement_plus : (plus A).complement = minus Primary.tate := rfl
@[simp] lemma complement_minus : (minus A).complement = plus Primary.tate := rfl

@[simp] lemma before_complement : a.complement.Before c d ↔ a.Before d c := before_dual ..

end Letter

end

namespace WW

variable {L : Type} (x : WW L) (n : ℕ)

def repeated : ℕ → WW L
| 0 => 1
| n+1 => x * repeated n

@[simp] lemma repeated_zero : x.repeated 0 = 1 := rfl
lemma repeated_succ : x.repeated (n+1) = x * x.repeated n := rfl

@[simp] lemma length_repeated : (x.repeated n).length = n * x.length := by
  induction n with
  | zero => simp
  | succ n ih => simpa [repeated_succ, ih, Nat.succ_mul] using Nat.add_comm ..

lemma all_repeated (hn : 0 < n) (f : Letter → L → Prop) :
    (x.repeated n).All f ↔ x.All f := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => simp [repeated_succ]
    | succ n => rw [repeated_succ, all_mul, ih (Nat.zero_lt_succ _), and_self]

@[instance_reducible] def repeatedUnique [Unique x.ι] : Unique (x.repeated n).ι := by
  induction n with
  | zero => exact inferInstanceAs (Unique Unit)
  | succ n ih =>
    letI := ih
    exact Unique.mk' (x.ι × (x.repeated n).ι)

lemma repeated_weights {a b : ℤ} (h : x.coeff.DRWeights a b) :
    (x.repeated n).coeff.DRWeights (n*a) (n*b) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul]
    exact .trivial _
  | succ n ih =>
    rw [Nat.cast_succ, add_comm _ (1:ℤ), add_mul, add_mul, one_mul, one_mul]
    exact h.tensor ih

end WW

namespace Letter

/-- Copies of the opposite-sign Tate, for reverse changes. -/
def ballast (a : Letter) : WW Unit :=
  (WW.atom a.complement ()).repeated a.height

variable (a : Letter)


@[simp] lemma length_ballast : a.ballast.length = a.height := by
  simp [ballast]

@[simp] lemma all_ballast (f : Letter → Unit → Prop) :
    a.ballast.All f ↔ f a.complement () := by
  simp [ballast, WW.all_repeated _ _ a.height_pos]

instance : Unique a.ballast.ι :=
  @WW.repeatedUnique _ _ _ (inferInstanceAs (Unique Unit))


variable (A : Primary)

lemma ballast_plus : (plus A).ballast.coeff.DRWeights (-(A.height : ℤ)) (-(A.height : ℤ)) := by
  have := (WW.atom (minus Primary.tate) ()).repeated_weights A.height Coeff.DRWeights.tate.dual
  simpa only [mul_neg_one] using! this

lemma ballast_minus : (minus A).ballast.coeff.DRWeights A.height A.height := by
  have := (WW.atom (plus Primary.tate) ()).repeated_weights A.height Coeff.DRWeights.tate
  simpa only [mul_one] using! this

lemma ballastComp_plus :
    (WW.atom (plus A) () * (plus A).ballast).coeff.DRWeights (-(A.height : ℤ)) 0 := by
  simpa only [zero_add, add_neg_cancel] using! A.height_spec.tensor (ballast_plus A)

lemma ballastComp_minus :
    (WW.atom (minus A) () * (minus A).ballast).coeff.DRWeights 0 A.height := by
  simpa only [neg_zero, zero_add, neg_add_cancel] using! A.height_spec.dual.tensor (ballast_minus A)

end Letter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
