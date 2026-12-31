module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weighted polynomials for meridian stream functions

`Bin` and `PolyB` encode homogeneous and general polynomials in
`(a,z)`, graded with weight two on `a`. We have:

* A predicate `IsPoly`: polynomial algebra by degree bounds,
  without explicit operations on polynomials.
* `extractPoly`: recover coefficients from values, by a formula with
  rational coefficients on a fixed grid. Useful in particular for
  families depending on parameters.
* Leading-term calculus and axis evaluation.

When encoding a stream we take off a factor of `a`. Thus for
`P : PolyB b R`, the stream `P.stream` has degree through `b+2`.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian

open scoped ContDiff

variable {k b d : ℕ} {R : Type*}

/-- Weight-`k` homogeneous polynomials in `(a, z)`, weight of `a` two and of `z` one. -/
abbrev Bin (k : ℕ) (R : Type*) := Fin (k / 2 + 1) → R

/-- Polynomials in `(a, z)` through weight `b`. -/
abbrev PolyB (b : ℕ) (R : Type*) := (k : Fin (b + 1)) → Bin k.val R

section
variable [CommSemiring R]

def Bin.eval (P : Bin k R) (x : R × R) : R :=
  ∑ i, P i * x.1 ^ i.val * x.2 ^ (k - 2 * i.val)

def PolyB.eval (P : PolyB b R) (x : R × R) : R :=
  ∑ k, (P k).eval x

def PolyB.stream (P : PolyB b R) (x : R × R) : R :=
  x.1 * P.eval x

end

/-! ## Algebra -/

section Ring
variable [CommRing R]

def IsPoly (b : ℕ) (f : R × R → R) : Prop := ∃ P : PolyB b R, P.eval = f

namespace Bin
variable (P Q : Bin k R)

@[simp] theorem eval_zero (x : R × R) : (0 : Bin k R).eval x = 0 := by simp [eval]

@[simp] theorem eval_add (x) : (P + Q : Bin k R).eval x = P.eval x + Q.eval x := by
  simp [eval, add_mul, Finset.sum_add_distrib]

@[simp] theorem eval_neg (x) : (-P : Bin k R).eval x = -P.eval x := by simp [eval]

@[simp] theorem eval_smul (c : R) (x) : (c • P : Bin k R).eval x = c * P.eval x := by
  simp [eval, mul_assoc, Finset.mul_sum]

theorem eval_scale (c a z : R) : P.eval (c ^ 2 * a, c * z) = c ^ k * P.eval (a, z) := by
  simp only [eval, mul_pow, ← pow_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => enter [1, 2]; rw [show k = 2 * i.val + (k - 2 * i.val) by omega]
  ring

end Bin

namespace PolyB
variable (P Q : PolyB b R)

theorem isPoly : IsPoly b P.eval := ⟨_, rfl⟩

@[simp] theorem eval_zero (x : R × R) : (0 : PolyB b R).eval x = 0 := by simp [eval]

@[simp] theorem eval_add (x) : (P + Q : PolyB b R).eval x = P.eval x + Q.eval x := by
  simp [eval, Finset.sum_add_distrib]

@[simp] theorem eval_neg (x) : (-P : PolyB b R).eval x = -P.eval x := by simp [eval]

@[simp] theorem eval_smul (c : R) (x) : (c • P : PolyB b R).eval x = c * P.eval x := by
  simp [eval, Finset.mul_sum]

theorem eval_single (k : Fin (b + 1)) (T : Bin k.val R) (x) :
    PolyB.eval (Pi.single k T) x = T.eval x := by
  unfold eval
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, Bin.eval_zero]
  · simp

end PolyB

theorem Bin.isPoly (P : Bin k R) (hk : k ≤ b) : IsPoly b P.eval :=
  ⟨_, funext (PolyB.eval_single (b := b) ⟨k, by omega⟩ P)⟩

namespace IsPoly

variable {f g : R × R → R}

theorem congr (hf : IsPoly b f) (e : ∀ x, f x = g x) : IsPoly b g := funext e ▸ hf

theorem zero : IsPoly b (fun _ : R × R => (0 : R)) := ⟨0, funext PolyB.eval_zero⟩

theorem add (hf : IsPoly b f) (hg : IsPoly b g) : IsPoly b fun x => f x + g x := by
  obtain ⟨P, rfl⟩ := hf; obtain ⟨Q, rfl⟩ := hg
  exact ⟨_, funext (P.eval_add Q)⟩

theorem neg (hf : IsPoly b f) : IsPoly b fun x => -f x := by
  obtain ⟨P, rfl⟩ := hf; exact ⟨_, funext P.eval_neg⟩

theorem sub (hf : IsPoly b f) (hg : IsPoly b g) : IsPoly b fun x => f x - g x := by
  simp_rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem const_mul (c : R) (hf : IsPoly b f) : IsPoly b fun x => c * f x := by
  obtain ⟨P, rfl⟩ := hf; exact ⟨_, funext (P.eval_smul c)⟩

theorem sum {ι : Type*} {s : Finset ι} {g : ι → R × R → R}
    (h : ∀ i ∈ s, IsPoly b (g i)) : IsPoly b fun x => ∑ i ∈ s, g i x := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction g _ (fun _ _ => add) zero h

theorem mono (hf : IsPoly b f) (h : b ≤ d) : IsPoly d f := by
  obtain ⟨P, rfl⟩ := hf
  unfold PolyB.eval
  exact sum fun i _ => (P i).isPoly (by omega)

theorem monomial (c : R) (i j : ℕ) (h : 2 * i + j ≤ b) :
    IsPoly b fun x => c * x.1 ^ i * x.2 ^ j := by
  refine (Bin.isPoly (Pi.single (⟨i, by omega⟩ : Fin ((2 * i + j) / 2 + 1)) c) h).congr fun x => ?_
  simp [Bin.eval, Pi.single_apply]

theorem const (c : R) : IsPoly b fun _ => c := by simpa using monomial c 0 0 (Nat.zero_le b)

theorem fst : IsPoly 2 fun x : R × R => x.1 := by simpa using monomial (1 : R) 1 0 le_rfl

theorem snd : IsPoly 1 fun x : R × R => x.2 := by simpa using monomial (1 : R) 0 1 le_rfl

theorem mul (hf : IsPoly b f) (hg : IsPoly d g) : IsPoly (b + d) fun x => f x * g x := by
  obtain ⟨P, rfl⟩ := hf; obtain ⟨Q, rfl⟩ := hg
  simp only [PolyB.eval, Bin.eval, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum fun k _ => sum fun i _ => sum fun l _ => sum fun j _ => ?_
  exact (monomial (P k i * Q l j) (i.val + j.val)
    ((k.val - 2 * i.val) + (l.val - 2 * j.val)) (by omega)).congr fun x => by ring

theorem pow (hf : IsPoly b f) (n : ℕ) : IsPoly (b * n) fun x => f x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul hf

theorem comp {g h : R × R → R} (hf : IsPoly b f) (hg : IsPoly (2 * d) g)
    (hh : IsPoly d h) : IsPoly (b * d) fun x => f (g x, h x) := by
  obtain ⟨P, rfl⟩ := hf
  refine sum fun k _ => sum fun i _ => ?_
  apply ((const_mul _ (hg.pow _)).mul (hh.pow _)).mono
  convert Nat.mul_le_mul_right d (show 2 * i.val + (k.val - 2 * i.val) ≤ b by omega) using 1
  ring

end IsPoly
end Ring

/-! ## Recovering coefficients -/

section
variable [Field R] [CharZero R]
open Matrix

def vInv (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (Matrix.vandermonde fun i : Fin n => (i.val : ℚ))⁻¹

def extractUni (n : ℕ) (f : R → R) (i : Fin n) : R :=
  ∑ j, vInv n i j * f (j.val : R)

theorem extractUni_eval {n : ℕ} (p : Fin n → R) (i : Fin n) :
    extractUni n (fun t => ∑ j, t ^ j.val * p j) i = p i := by
  let V := Matrix.vandermonde fun j : Fin n => (j.val : ℚ)
  let ψ := Rat.castHom R
  have e : Matrix.vandermonde (fun j : Fin n => (j.val : R)) = V.map ψ := by
    ext; simp [V, ψ]
  have h : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
      (Nat.cast_injective.comp Fin.val_injective))
  change (V⁻¹.map ψ *ᵥ Matrix.vandermonde (fun j : Fin n => (j.val : R)) *ᵥ p) i = _
  rw [e, mulVec_mulVec, ← Matrix.map_mul, V.nonsing_inv_mul h,
    Matrix.map_one _ (map_zero ψ) (map_one ψ), one_mulVec]

theorem Bin.extract_eval (P : Bin k R) (i) :
    extractUni _ (fun a => P.eval (a, 1)) i = P i := by
  simp_rw [eval, one_pow, mul_one, mul_comm (P _)]
  exact extractUni_eval _ _

theorem Bin.eval_injective : Function.Injective (eval (R := R) (k := k)) := by
  intro P Q e
  funext i
  rw [← P.extract_eval i, ← Q.extract_eval i, e]

/-- Extract coefficients by univariate interpolation twice. -/
def extractPoly (b : ℕ) (f : R × R → R) : PolyB b R := fun k i =>
  extractUni _ (fun a => extractUni _ (fun t => f (t ^ 2 * a, t)) k) i

@[simp] theorem extractPoly_eval (P : PolyB b R) : extractPoly b P.eval = P := by
  funext k i
  have e (a t : R) : P.eval (t ^ 2 * a, t) = ∑ j, t ^ j.val * (P j).eval (a, 1) := by
    simp [PolyB.eval, ← Bin.eval_scale]
  simp_rw [extractPoly, e, extractUni_eval]
  exact Bin.extract_eval _ _

theorem IsPoly.eval_extract {f : R × R → R} (hf : IsPoly b f) (x) :
    (extractPoly b f).eval x = f x := by
  obtain ⟨P, rfl⟩ := hf; rw [extractPoly_eval]

theorem PolyB.eval_injective : Function.Injective (eval (R := R) (b := b)) :=
  Function.LeftInverse.injective extractPoly_eval

end

/-! ## Weights -/

section
variable [Field R] [CharZero R]

namespace PolyB

variable (P : PolyB b R)

/-- Extend through weight `d` (or truncate if `d < b`). -/
def extend (d : ℕ) : PolyB d R :=
  fun k => if h : k.val ≤ b then P ⟨k.val, by omega⟩ else 0

omit [CharZero R] in
theorem eval_extend (h : b ≤ d) (x) : (P.extend d).eval x = P.eval x := by
  symm
  refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ h))
    (Fin.castLE_injective _).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro k _ hk
    have hk' : ¬k.val ≤ b := fun le => hk ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩
    simp [extend, hk']
  · intro k _
    simp [extend, show k.val ≤ b by omega]

theorem top_two (T : Bin b R) (S : Bin (b - 1) R) (hb : 2 ≤ b) :
    IsPoly (b - 2) (fun x => P.eval x - T.eval x - S.eval x) →
      P (Fin.last b) = T ∧ P ⟨b - 1, by omega⟩ = S := by
  rintro ⟨Q, hQ⟩
  let k : Fin (b + 1) := ⟨b, by omega⟩
  let l : Fin (b + 1) := ⟨b - 1, by omega⟩
  have eq : P = Q.extend b + Pi.single l S + Pi.single k T := by
    apply eval_injective
    ext x
    rw [eval_add, eval_add, eval_extend _ (by omega), eval_single, eval_single, hQ]
    dsimp only; rw [sub_add_cancel, sub_add_cancel]
  have hk : ¬k.val ≤ b - 2 := by unfold k; simp; omega
  have hl : ¬l.val ≤ b - 2 := by change ¬b - 1 ≤ b - 2; omega
  have h : k ≠ l := Fin.ne_of_val_ne (by change b ≠ b - 1; omega)
  change P k = _ ∧ P l = _
  rw [eq]
  simp only [Pi.add_apply, extend, hk, hl, ↓reduceDIte, Pi.single_eq_same,
    Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm, zero_add, add_zero]
  trivial

end PolyB

end

/-! ## Axis values -/

variable [NontriviallyNormedField R] {n : ℕ∞ω}

theorem Bin.eval_axis (P : Bin k R) (z : R) : P.eval (0, z) = P 0 * z ^ k := by
  unfold eval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow (show i.val ≠ 0 by simpa using hi)]
  · simp

theorem Bin.contDiff (P : Bin k R) : ContDiff R n P.eval := by unfold eval; fun_prop

theorem Bin.diff (P : Bin k R) : Differentiable R P.eval :=
  (P.contDiff (n := 1)).differentiable one_ne_zero

namespace PolyB

variable (P : PolyB b R)

theorem contDiff : ContDiff R n P.eval := by unfold eval Bin.eval; fun_prop

theorem diff : Differentiable R P.eval :=
  (P.contDiff (n := 1)).differentiable one_ne_zero

theorem eval_axis (z : R) : P.eval (0, z) = ∑ k, P k 0 * z ^ k.val := by
  simp [eval, Bin.eval_axis]

theorem eval_origin : P.eval 0 = P 0 0 := by
  change P.eval (0, 0) = _
  rw [eval_axis, Fin.sum_univ_succ]
  simp

theorem diff_stream : Differentiable R P.stream :=
  differentiable_fst.mul P.diff

theorem axial_axis : HasDerivAt (fun z => P.eval (0, z)) (fderiv R P.eval 0 (0, 1)) 0 :=
  (P.diff (0, 0)).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))

theorem axial_origin (hb : 0 < b) :
    fderiv R P.eval 0 (0, 1) = P ⟨1, by omega⟩ 0 := by
  have h := P.axial_axis
  simp_rw [eval_axis] at h
  have h' (k : Fin (b + 1)) : HasDerivAt (fun z => P k 0 * z ^ k.val)
      (P k 0 * (k.val * (0 : R) ^ (k.val - 1))) 0 :=
    (hasDerivAt_pow k.val (0 : R)).const_mul _
  rw [h.unique (HasDerivAt.fun_sum fun k _ => h' k)]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (b + 1))]
  · simp
  · intro k _ hk
    have : k.val ≠ 1 := fun h => hk (Fin.ext h)
    by_cases hz : k.val = 0
    · simp [hz]
    · simp [zero_pow (show k.val - 1 ≠ 0 by omega)]
  · simp

end PolyB

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
