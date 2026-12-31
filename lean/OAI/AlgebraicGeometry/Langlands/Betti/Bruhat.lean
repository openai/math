module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
Abstract Lefschetz argument by Bruhat factorization. Grading compares
extreme-degree terms of polynomial identities.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Bruhat

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {n : ℕ}

def c (t : ℂ) (i : ℕ) : ℂ := t ^ i / i.factorial

@[simp] lemma c_zero (t) : c t 0 = 1 := by simp [c]
@[simp] lemma c_one (t) : c t 1 = t := by simp [c]

/-- Truncated exponential (through n+1 including linear term,
harmless zero if n=0). -/
def run (n : ℕ) (M : Module.End ℂ E) (t : ℂ) : Module.End ℂ E :=
  ∑ i ∈ Finset.range (n+2), c t i • M^i

lemma run_apply (n : ℕ) (M : Module.End ℂ E) (t : ℂ) (x) :
    run n M t x = ∑ i ∈ Finset.range (n+2), c t i • (M^i) x := by
  rw [run, LinearMap.sum_apply]; rfl

structure Action (n : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] where
  gr : ℤ → Submodule ℂ E
  proj : ℤ → Module.End ℂ E
  spot (k) {i x} (hx : x ∈ gr i) : proj k x = if i = k then x else 0
  ext_gr {A B : Module.End ℂ E} : (∀ i x, x ∈ gr i → A x = B x) → A = B
  L : Module.End ℂ E
  W : Module.End ℂ E
  I : Module.End ℂ E
  raise {i x} : x ∈ gr i → L x ∈ gr (i+2)
  turn {i x} : x ∈ gr i → W x ∈ gr (2*n-i)
  back {i x} : x ∈ gr i → I x ∈ gr (2*n-i)
  WI (x) : W (I x) = x
  IW (x) : I (W x) = x
  cancel (t x) : run n L t (run n L (-t) x) = x
  braid (x) :
    run n L 1 (W (run n L 1 x)) = W (run n L (-1) (W x))

namespace Action
variable (a : Action n E)

def Shift (M : Module.End ℂ E) (d : ℤ) : Prop :=
  ∀ ⦃i x⦄, x ∈ a.gr i → M x ∈ a.gr (i+d)

lemma shift_L : a.Shift a.L 2 := fun _ _ => a.raise

def D := a.I * a.L * a.W
def turnOp (T : Module.End ℂ E) := a.W * T * a.I

lemma shift_D : a.Shift a.D (-2) := by
  intro i x hx
  rw [show i + -2 = 2*n-(2*n-i+2) by omega]
  exact a.back (a.raise (a.turn hx))

lemma shift_turnOp {T : Module.End ℂ E} {d} (h : a.Shift T d) :
    a.Shift (a.turnOp T) (-d) := by
  intro i x hx
  rw [show i + -d = 2*n-(2*n-i+d) by omega]
  exact a.turn (h (a.back hx))

lemma down (t x) : run n a.D t x = a.I (run n a.L t (a.W x)) := by
  have he i : (a.D^i) x = a.I ((a.L^i) (a.W x)) := by
    induction i with
    | zero => rw [pow_zero, pow_zero]; exact (a.IW x).symm
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, D,
        Module.End.mul_apply, a.WI]
      rfl
  simp only [run_apply, he, map_sum, map_smul]

lemma factor (x) :
    run n a.D 1 (run n a.L 1 x) = run n a.L (-1) (a.W x) := by
  rw [a.down, a.braid, a.IW]

lemma unfactor (x) :
    run n a.D (-1) x = run n a.L 1 (a.I (run n a.L 1 x)) := by
  have h := a.factor (a.I (run n a.L 1 x))
  have hc : run n a.L (-1) (run n a.L 1 x) = x := by
    simpa using a.cancel (-1) x
  rw [a.WI, hc] at h
  conv_lhs => rw [← h]
  rw [a.down, a.down, a.WI]
  have hc' y : run n a.L (-1) (run n a.L 1 y) = y := by
    simpa using a.cancel (-1) y
  rw [hc', a.IW]

lemma compare {T : Module.End ℂ E} (h : Commute T a.L) (x) :
    run n a.D 1 (T (run n a.D (-1) x)) =
      run n a.L (-1) (a.turnOp T (run n a.L 1 x)) := by
  have h' y : T (run n a.L 1 y) = run n a.L 1 (T y) := by
    simp only [run_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (c 1 i • ·) (DFunLike.congr_fun (h.pow_right i).eq y)
  rw [a.unfactor, h', a.factor]
  rfl

lemma shift_pow {M : Module.End ℂ E} {b} (h : a.Shift M b) (j : ℕ) : a.Shift (M^j) (j*b) := by
  induction j with
  | zero =>
    intro i y hy
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    exact hy
  | succ j ih =>
    intro i y hy
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h (ih hy)

lemma proj_run {M T : Module.End ℂ E} {b d} (h : a.Shift M b) (ht : a.Shift T d)
    (s t) {i x} (hx : x ∈ a.gr i) {k} (hb : b = 2 ∨ b = -2)
    (hk : k = i+d ∨ k = i+d+b) :
    a.proj k (run n M s (T (run n M t x))) =
      if k = i+d then T x else (t • T (M x) + s • M (T x)) := by
  have hp := a.shift_pow h
  let r := Finset.range (n+2)
  let F (j l : ℕ) := c s j • c t l • a.proj k ((M^j) (T ((M^l) x)))
  have hz (j l : ℕ) (hne : i+l*b+d+j*b ≠ k) : F j l = 0 := by
    dsimp only [F]
    rw [a.spot k (hp _ (ht (hp _ hx))), ite_eq_right hne, smul_zero, smul_zero]
  have he : a.proj k (run n M s (T (run n M t x))) =
      ∑ j ∈ r, ∑ l ∈ r, F j l := by
    rw [run_apply]
    simp only [run_apply, map_sum, map_smul, Finset.smul_sum]
    rfl
  let u := Finset.range 2
  have hu : u ⊆ r := Finset.range_mono (by omega)
  have he' : (∑ j ∈ r, ∑ l ∈ r, F j l) =
      ∑ j ∈ u, ∑ l ∈ u, F j l := by
    refine (Finset.sum_subset hu ?_).symm.trans (Finset.sum_congr rfl fun j _ =>
      (Finset.sum_subset hu ?_).symm)
    · intro j _ hj
      simp [u] at hj
      exact Finset.sum_eq_zero fun l _ => hz j l (by rcases hb with rfl|rfl <;> omega)
    · intro l _ hl
      simp [u] at hl
      exact hz j l (by rcases hb with rfl|rfl <;> omega)
  rw [he, he']
  simp only [u, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hz 1 1 (by rcases hb with rfl|rfl <;> omega), add_zero]
  simp only [F, c_zero, one_smul, c_one, pow_zero, pow_one, Module.End.one_apply]
  rw [a.spot _ (ht hx), a.spot _ (ht (h hx)), a.spot _ (h (ht hx))]
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, smul_zero,
      smul_zero, add_zero, add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega), zero_add]

lemma turn_commute {T : Module.End ℂ E} (h : Commute T a.L) (hs : a.Shift T 0)
    (x) : a.W (T x) = T (a.W x) := by
  have he : T = a.turnOp T := by
    refine a.ext_gr fun i y hy => ?_
    have h' := congrArg (a.proj (i+0)) (a.compare h y)
    rw [a.proj_run a.shift_D hs _ _ hy (by omega) (by omega),
      a.proj_run a.shift_L (a.shift_turnOp hs) _ _ hy (by omega) (by omega),
      ite_eq_left rfl, ite_eq_left (by omega)] at h'
    exact h'
  conv_rhs => rw [he]
  change _ = a.W (T (a.I (a.W x)))
  rw [a.IW]

lemma turn_diff {T : Module.End ℂ E} (h : Commute T a.L) (hs : a.Shift T 1)
    (x) : a.W (T (a.I x)) = a.D (T x) - T (a.D x) := by
  have he : a.turnOp T = a.D * T - T * a.D := by
    refine a.ext_gr fun i y hy => ?_
    have h' := congrArg (a.proj (i + -1)) (a.compare h y)
    rw [a.proj_run a.shift_D hs _ _ hy (by omega) (by omega),
      a.proj_run a.shift_L (a.shift_turnOp hs) _ _ hy (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, neg_smul, one_smul, one_smul, add_comm,
      ← sub_eq_add_neg] at h'
    exact h'.symm
  exact DFunLike.congr_fun he x

lemma proj_stay {M : Module.End ℂ E} {b} (h : a.Shift M b) (hb : b = 2 ∨ b = -2)
    (t) {i x} (hx : x ∈ a.gr i) :
    a.proj i (run n M t x) = x := by
  rw [run_apply, map_sum, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simpa using a.spot i hx
  intro j _ hj
  rw [map_smul, a.spot _ (a.shift_pow h _ hx), ite_eq_right, smul_zero]
  rcases hb with rfl|rfl <;> omega

/-- Primitive identity modulo a subrepresentation (only L and the
down operator need to preserve this submodule; no gradedness). -/
lemma primitive (S : Submodule ℂ E)
    (hl : ∀ x ∈ S, a.L x ∈ S) (hd : ∀ x ∈ S, a.D x ∈ S)
    {k r : ℕ} (hk : k + r = n) {x} (hx : x ∈ a.gr k)
    (hp : (a.L^(r+1)) x ∈ S) :
    (a.L^r) x - (r.factorial : ℂ) • a.W x ∈ S := by
  let i : ℤ := k + r * 2
  have hx' : a.W x ∈ a.gr i := by
    rw [show i = 2*n-k by dsimp [i]; omega]
    exact a.turn hx
  have he := congrArg (a.proj i) (a.factor x)
  rw [a.proj_stay a.shift_L (by omega) _ hx', run_apply _ a.L,
    map_sum, map_sum] at he
  simp only [map_smul] at he
  have hr : r ∈ Finset.range (n+2) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hr,
    a.proj_stay a.shift_D (by omega) _ (a.shift_pow a.shift_L r hx)] at he
  have hc : (r.factorial : ℂ) * c 1 r = 1 := by
    have hn : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    simp [c, hn]
  rw [← he, smul_add, smul_smul, hc, one_smul, ← sub_sub, sub_self, zero_sub]
  refine S.neg_mem (S.smul_mem _ (S.sum_mem fun j hj => S.smul_mem _ ?_))
  rw [run_apply, map_sum]
  refine S.sum_mem fun l _ => ?_
  rw [map_smul, a.spot _ (a.shift_pow a.shift_D l (a.shift_pow a.shift_L j hx))]
  refine S.smul_mem _ ?_
  split
  next he' =>
    have hj' := (Finset.mem_erase.mp hj).1
    have hg : r + 1 ≤ j := by dsimp [i] at he'; omega
    have hp' (j : ℕ) (hj : r + 1 ≤ j) : (a.L ^ j) x ∈ S := by
      induction j, hj using Nat.le_induction with
      | base => exact hp
      | succ j _ ih => rw [pow_succ']; exact hl _ ih
    have hD (l : ℕ) : (a.D ^ l) ((a.L ^ j) x) ∈ S := by
      induction l with
      | zero => rw [pow_zero]; exact hp' j hg
      | succ l ih => rw [pow_succ']; exact hd _ ih
    exact hD l
  next => exact S.zero_mem

end Action
end Bruhat
end OAI.AlgebraicGeometry.Langlands.Betti
