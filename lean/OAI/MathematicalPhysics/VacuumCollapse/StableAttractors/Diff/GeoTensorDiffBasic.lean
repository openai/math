module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffAux
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Module.Rat

/-! # Basic operations for geometry on differential rings -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

variable {ι R : Type} [CommRing R] (D : Diff ι R)

@[simp] theorem zero (i : ι) : D i 0 = 0 := by
  simpa using (D.add i 0 0).symm

@[simp] theorem one (i : ι) : D i 1 = 0 := by
  simpa using (D.mul i 1 1).symm

def toAddMonoidHom (i : ι) : R →+ R where
  toFun := D i
  map_zero' := D.zero i
  map_add' := D.add i

theorem neg (i : ι) (a : R) : D i (-a) = -D i a :=
  map_neg (D.toAddMonoidHom i) a

theorem sub (i : ι) (a b : R) : D i (a - b) = D i a - D i b :=
  map_sub (D.toAddMonoidHom i) a b

theorem sum (i : ι) {κ : Type*} (s : Finset κ) (f : κ → R) :
    D i (∑ j ∈ s, f j) = ∑ j ∈ s, D i (f j) :=
  map_sum (D.toAddMonoidHom i) f s

@[simp] theorem natCast (i : ι) (n : ℕ) : D i (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, D.add, ih, D.one, add_zero]

@[simp] theorem ofNat (i : ι) (n : ℕ) [n.AtLeastTwo] :
    D i (ofNat(n) : R) = 0 :=
  D.natCast i n

theorem delta [DecidableEq ι] (i j k : ι) :
    D i (if j = k then 1 else 0) = 0 := by
  split <;> simp

section

variable [Algebra ℚ R]

theorem rat_smul (i : ι) (q : ℚ) (a : R) :
    D i (q • a) = q • D i a :=
  map_rat_smul (D.toAddMonoidHom i) q a

@[simp] theorem rat (i : ι) (q : ℚ) :
    D i (algebraMap ℚ R q) = 0 := by
  simpa [Algebra.smul_def] using D.rat_smul i q 1

def derivation (i : ι) : Derivation ℚ R R where
  toFun := D i
  map_add' := D.add i
  map_smul' := D.rat_smul i
  map_one_eq_zero' := D.one i
  leibniz' a b := by
    change D i (a * b) = a * D i b + b * D i a
    rw [D.mul, add_comm, mul_comm _ b]

theorem derivation_apply (i : ι) (a : R) : D.derivation i a = D i a := rfl

end

variable [Fintype ι]

namespace Pair

variable [DecidableEq ι] {g gi gj : ι → ι → R}

theorem inv (hg : Pair g gi) : Pair gi g where
  symm := hg.symm_inv
  symm_inv := hg.symm
  mul i j := by
    calc
      _ = ∑ k, g j k * gi k i :=
        Finset.sum_congr rfl fun k _ => by
          rw [hg.symm k j, hg.symm_inv i k, mul_comm]
      _ = _ := by simp only [hg.mul, eq_comm]

theorem unique (hi : Pair g gi) (hj : Pair g gj) : gi = gj := by
  funext i j
  calc
    gi i j = ∑ a, gi i a * ∑ b, g a b * gj b j := by simp [hj.mul]
    _ = ∑ b, (∑ a, gi i a * g a b) * gj b j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = gj i j := by simp [hi.inv.mul]

end Pair

/-! ## More operators -/

def mv (g : ι → ι → R) (V : ι → R) (i : ι) : R :=
  ∑ j, g i j * V j

def bil (g : ι → ι → R) (V W : ι → R) : R :=
  ∑ i, ∑ j, g i j * V i * W j

def pair (gi h k : ι → ι → R) : R :=
  ∑ i, ∑ j, ∑ a, ∑ b, gi i a * gi j b * h i j * k a b

def gradVec (gi : ι → ι → R) (f : R) : ι → R :=
  mv gi (fun i => D i f)

variable [Algebra ℚ R]

def divV (g gi : ι → ι → R) (V : ι → R) : R :=
  ∑ i, D.nablaV g gi V i i

def nabla4 (g gi : ι → ι → R) (T : ι → ι → ι → ι → R) (i j k l m : ι) : R :=
  D i (T j k l m) -
    ∑ a, (D.christ g gi a i j * T a k l m + D.christ g gi a i k * T j a l m +
      D.christ g gi a i l * T j k a m + D.christ g gi a i m * T j k l a)

/-- Vary just the metric in a divergence. -/
def dDiv2 (g gi h T : ι → ι → R) (k : ι) : R :=
  ∑ i, ∑ j, (dInv gi h i j * D.nabla2 g gi T i j k -
    gi i j * ∑ a, (D.dChrist g gi h a i j * T a k + D.dChrist g gi h a i k * T j a))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
