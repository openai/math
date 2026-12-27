module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Masks
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod

/-!
# Split algebra

In additive-mask coordinates, in characteristic p, any slot element has a unique expression
in mask powers with coefficients on a narrow leaf band, because the branch-readout matrix
is just Vandermonde. The coefficients are linear combinations (over the prime field) of
the projections to the band in the branches.

This file gives the algebra of these coordinates and some more basic properties of split
masks. The algebra (up to crude loss estimates) ignores filtrations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A} {P : G.Pair} {r : ℝ}
  {U : Slot P r}

namespace Split

variable {J : Type} [Fintype J] {s : J → ℝ} {V : ∀ j, Slot P (s j)}
  (D : Split U V)

lemma put_rep (j : J) : D.put j * U.rep = D.put j :=
  absorb (D.input j) (D.projects j)

lemma put_mul_put (i j : J) : D.put i * D.put j = if i = j then D.put i else 0 := by
  conv_lhs => lhs; rw [← D.input i]
  rw [mul_assoc, D.read]
  split
  · rw [D.input]
  · rw [mul_zero]

include D in
lemma eq_of_branch_map {B : Type*} [Ring B] (φ : LM Bool A →+* B) {x y : B}
    (h : ∀ j, φ (V j).rep * x = φ (V j).rep * y) : φ U.rep * x = φ U.rep * y := by
  rw [← D.surjective, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← D.input j, map_mul, mul_assoc, mul_assoc, h]

include D in
lemma eq_of_branch {x y : LM Bool A} (h : ∀ j, (V j).rep * x = (V j).rep * y) :
    U.rep * x = U.rep * y :=
  D.eq_of_branch_map (.id _) h

include D in
lemma eq_zero_of_branch_map {B : Type*} [Ring B] (φ : LM Bool A →+* B) {x : B}
    (h : ∀ j, φ (V j).rep * x = 0) : φ U.rep * x = 0 :=
  (D.eq_of_branch_map φ fun j => (h j).trans (mul_zero _).symm).trans (mul_zero _)

include D in
lemma eq_zero_of_branch {x : LM Bool A} (h : ∀ j, (V j).rep * x = 0) : U.rep * x = 0 :=
  D.eq_zero_of_branch_map (.id _) h

instance : Subsingleton (Split U V) where
  allEq D E := by
    have h : D.put = E.put := by
      funext j
      rw [← D.output j, ← E.output j]
      apply D.eq_of_branch
      intro i; rw [D.read, E.read]
    cases D; cases E; cases h; rfl

end Split

variable {p : Nat.Primes}

namespace Paint

variable (D : Paint p U)

lemma rep_mask : U.rep * D.mask = D.mask := by
  simp only [mask, Finset.mul_sum, mul_smul_comm, D.split.output]

lemma mask_rep : D.mask * U.rep = D.mask := by
  simp only [mask, Finset.sum_mul, smul_mul_assoc, D.split.put_rep]

lemma read_mask (j : ZMod p) : (D.slot j).rep * D.mask = j.val • (D.slot j).rep := by
  simp only [mask, Finset.mul_sum, mul_smul_comm, D.split.read]
  simp [smul_ite]

lemma write_mask_pow (j : ZMod p) (leaf : Bool) (a : ℝ) (n : ℕ) :
    (D.slot j).write leaf a * D.mask ^ n = j.val ^ n • (D.slot j).write leaf a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_smul]
    rw [← Slot.write_rep, mul_assoc, D.read_mask, mul_smul_comm]

lemma restrict_mask {P' : G.Pair} {s : ℝ} {V : Slot P' s} (E : Paint p V)
    (h : ∀ j, (D.slot j).Restricts (E.slot j)) :
    U.rep * E.mask = D.mask := by
  refine (D.split.eq_of_branch fun j => ?_).trans D.rep_mask
  rw [D.read_mask, ← h j, mul_assoc, E.read_mask, mul_smul_comm]

private def enumColors (p : Nat.Primes) : Fin (p : ℕ) ≃ ZMod p :=
  (ZMod.finEquiv p).toEquiv

private lemma vandermonde_unit (p : Nat.Primes) :
    IsUnit (Matrix.vandermonde (enumColors p)).det :=
  isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (enumColors p).injective)

/-- Entry of the inverse Vandermonde. -/
def weight (p : Nat.Primes) (i : Fin (p : ℕ)) (j : ZMod p) : ZMod p :=
  (Matrix.vandermonde (enumColors p))⁻¹ i ((enumColors p).symm j)

lemma weight_eval (i k : Fin (p : ℕ)) :
    ∑ j, weight p i j * j ^ k.val = if i = k then 1 else 0 := by
  rw [← (enumColors p).sum_comp]
  simp only [weight, Equiv.symm_apply_apply]
  change ((Matrix.vandermonde (enumColors p))⁻¹ * Matrix.vandermonde (enumColors p)) i k = _
  rw [Matrix.nonsing_inv_mul _ (vandermonde_unit p), Matrix.one_apply]

lemma eval_weight (j k : ZMod p) :
    ∑ i : Fin (p : ℕ), j ^ i.val * weight p i k = if j = k then 1 else 0 := by
  obtain ⟨j, rfl⟩ := (enumColors p).surjective j
  obtain ⟨k, rfl⟩ := (enumColors p).surjective k
  simp only [weight, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  change (Matrix.vandermonde (enumColors p) * (Matrix.vandermonde (enumColors p))⁻¹) j k = _
  rw [Matrix.mul_nonsing_inv _ (vandermonde_unit p), Matrix.one_apply]

/-- The `i`-th coefficient in the expansion in mask powers.
Input a slot (restricts from whole slot, then passes through branches).
Output in the narrow strip. -/
@[expose] def coeff (leaf : Bool) (a : ℝ) (i : Fin (p : ℕ)) : LM Bool A :=
  ∑ j, (weight p i j).val • (D.slot j).write leaf a

/-- `i`-th power of the mask applied to the narrow strip. -/
@[expose] def term (leaf : Bool) (a : ℝ) (i : Fin (p : ℕ)) : LM Bool A :=
  D.mask ^ i.val * U.rep * P.strip leaf a (a + r / (p : ℝ))

variable (leaf : Bool) (a : ℝ)

private lemma write_rep (j : ZMod p) :
    (D.slot j).write leaf a * U.rep = (D.slot j).write leaf a :=
  (D.split.projects j).write_rep ..

lemma rep_term (i : Fin (p : ℕ)) : U.rep * D.term leaf a i = D.term leaf a i := by
  unfold term
  rw [← mul_assoc]
  cases i.val with
  | zero => rw [pow_zero, one_mul, U.rep_mul]
  | succ n =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc, D.rep_mask]

lemma write_term (j : ZMod p) (i : Fin (p : ℕ)) :
    (D.slot j).write leaf a * D.term leaf a i =
      j.val ^ i.val • P.strip leaf a (a + r / (p : ℝ)) := by
  unfold term
  rw [← mul_assoc, ← mul_assoc, D.write_mask_pow, smul_mul_assoc, write_rep, smul_mul_assoc,
    (D.slot j).fix]

lemma coeff_rep (i : Fin (p : ℕ)) : D.coeff leaf a i * U.rep = D.coeff leaf a i := by
  simp only [coeff, Finset.sum_mul, smul_mul_assoc, write_rep]

lemma strip_coeff (i : Fin (p : ℕ)) :
    P.strip leaf a (a + r / (p : ℝ)) * D.coeff leaf a i = D.coeff leaf a i := by
  simp only [coeff, Finset.mul_sum, mul_smul_comm, Slot.range]

private lemma natCast_eq_zero (hp : ((p : ℕ) : A) = 0) : ((p : ℕ) : LM Bool A) = 0 := by
  rw [← map_natCast (diagonal : _ →+* LM Bool A), show ((p : ℕ) : (Bool → ℤ) → A) = 0 from by
    ext
    exact hp, map_zero]

variable (hp : ((p : ℕ) : A) = 0)
include hp

lemma coeff_term (i k : Fin (p : ℕ)) :
    D.coeff leaf a i * D.term leaf a k =
      if i = k then P.strip leaf a (a + r / (p : ℝ)) else 0 := by
  let f : ZMod p →+* LM Bool A := ZMod.castHom (ringChar.dvd (natCast_eq_zero hp)) _
  have e (x) : f x = x.val := ZMod.cast_eq_val x
  have h := congrArg f (weight_eval i k)
  simp only [map_sum, map_mul, map_pow, apply_ite f, map_one, map_zero] at h
  simp only [e] at h
  simp only [coeff, Finset.sum_mul, smul_mul_assoc, write_term]
  simp only [nsmul_eq_mul, Nat.cast_pow,
    ← mul_assoc, ← Finset.sum_mul, h]
  split <;> simp

lemma eval_coeff (j : ZMod p) :
    ∑ i : Fin (p : ℕ), j.val ^ i.val • D.coeff leaf a i =
      (D.slot j).write leaf a := by
  let f : ZMod p →+* LM Bool A := ZMod.castHom (ringChar.dvd (natCast_eq_zero hp)) _
  have e (x) : f x = x.val := ZMod.cast_eq_val x
  have h := fun (k : ZMod p) => congrArg f (eval_weight j k)
  simp only [map_sum, map_mul, map_pow, apply_ite f, map_one, map_zero] at h
  simp only [e] at h
  simp only [coeff, Finset.smul_sum]
  simp only [nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Nat.cast_pow, ← mul_assoc, ← Finset.sum_mul, h, ite_mul, one_mul, zero_mul]
  simp

lemma sum_term_coeff : ∑ i, D.term leaf a i * D.coeff leaf a i = U.rep := by
  let z := ∑ i, D.term leaf a i * D.coeff leaf a i
  have ez : U.rep * z = z := by
    simp only [z, Finset.mul_sum, ← mul_assoc, rep_term]
  change z = _
  refine ez.symm.trans ((D.split.eq_of_branch (y := 1) fun j => ?_).trans (mul_one _))
  have h : (D.slot j).write leaf a * z = (D.slot j).write leaf a := by
    simp only [z, Finset.mul_sum, ← mul_assoc, write_term, smul_mul_assoc, strip_coeff]
    exact D.eval_coeff leaf a hp j
  rw [mul_one, ← (D.slot j).rep_write leaf a, mul_assoc, h]

end Paint

variable {W : Weft G} {I : Type} {F : G.Frame I} {B : ℝ}

lemma Colors.restrict_mask (D : Colors p W F B) (e : Bool ↪ I) {s : ℝ}
    (h : r ≤ s) :
    (W.slot (F.along e) r).rep * (D.paint e s).mask = (D.paint e r).mask :=
  Paint.restrict_mask _ _ (D.shrink e h)

/-!
## Crude loss estimates

Before improving the loss of a color mask and before extracting any positive gain in
coefficients, there are these direct estimates, not requiring uniqueness of total cuts.
-/

section
variable {J : Type} [Fintype J] (c : J → ℕ) (x : J → LM Bool A)

private lemma supported_sum (h : ∀ j, P.Supported (x j)) :
    P.Supported (∑ j, c j • x j) := by
  intro m n
  let e : LM Bool A →+ A :=
    { toFun := fun z => z.entry m n
      map_zero' := Calculus.zero _ _ _
      map_add' := fun _ _ => Calculus.add _ _ _ _ }
  change e (∑ j, _) ∈ _
  rw [map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_nsmul]
  exact nsmul_mem (h j _ _) _

private lemma loss_sum {b : ℝ} (h : ∀ j, Loss P (x j) b) :
    Loss P (∑ j, c j • x j) b := by
  intro t
  simp only [Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, mul_smul_comm,
    show ∀ j, _ from fun j => h j t]

end

namespace Paint
variable (D : Paint p U)

lemma mask_supported : P.Supported D.mask :=
  supported_sum _ _ D.split.supported

lemma mask_range : P.strip false 0 r * D.mask = D.mask := by
  rw [← D.rep_mask, ← mul_assoc, U.rep_range]

lemma mask_loss {b : ℝ} (hb : D.split.Cost b) : Loss P D.mask b :=
  loss_sum _ _ hb

variable (leaf : Bool) (a : ℝ) (i : Fin (p : ℕ))

lemma coeff_supported : P.Supported (D.coeff leaf a i) :=
  supported_sum _ _ fun j => (D.slot j).supported leaf a

lemma coeff_filtered : Loss P (D.coeff leaf a i) 0 :=
  loss_sum _ _ fun j => (D.slot j).filtered leaf a

end Paint

lemma Colors.mask_loss (K : Colors p W F B) (e : Bool ↪ I) (r : ℝ) :
    Loss (F.along e) (K.paint e r).mask (B * r) :=
  (K.paint e r).mask_loss (K.cost e r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
