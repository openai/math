module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Mixing
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Large sign displacement by a Walsh test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.Sep Sheet

variable {D m : ℕ}

structure Words (D : ℕ) where
  m : ℕ
  equiv : Fin D ≃ (Fin m → ZMod 2)

namespace Words

theorem exists_of_pow (h : D = 2^m) : Nonempty (Words D) :=
  ⟨⟨m, Fintype.equivOfCardEq (by simp [h, ZMod.card])⟩⟩

variable (w : Words D)

def plus (i j : Fin D) : Fin D := w.equiv.symm (w.equiv i + w.equiv j)

theorem plus_comm (i j) : w.plus i j = w.plus j i := by rw [plus, plus, add_comm]

theorem plus_cancel (i j) : w.plus i (w.plus i j) = j := by
  apply w.equiv.injective
  simp only [plus, Equiv.apply_symm_apply]
  ext t
  exact (show ∀ a b : ZMod 2, a + (a + b) = b by decide) (w.equiv i t) (w.equiv j t)

def bit (i j : Fin D) : ZMod 2 := ∑ t, w.equiv i t * w.equiv j t

def H (i j : Fin D) : ℚ := phase (w.bit i j)

theorem H_comm (i j) : w.H i j = w.H j i := by
  simp only [H, bit, mul_comm]

theorem H_self (i j) : w.H i j * w.H i j = 1 := by
  rw [H, phase]; split <;> simp

theorem H_plus (i j k) : w.H (w.plus i j) k = w.H i k * w.H j k := by
  have p (a b : ZMod 2) : phase (a+b) = phase a * phase b := by
    rcases eq_zero_or_one a with rfl|rfl <;> rcases eq_zero_or_one b with rfl|rfl <;>
      simp [phase, show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [H, bit, plus, Equiv.apply_symm_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, p]

theorem orth (i j) :
    ∑ k, w.H k i * w.H k j = if i = j then (D : ℚ) else 0 := by
  by_cases e : i = j
  · subst j; simp [w.H_self]
  have ne : w.equiv i ≠ w.equiv j := w.equiv.injective.ne e
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ne
  let v := w.equiv.symm (Pi.single t 1)
  have s (x) : w.H v x = phase (w.equiv x t) := by simp [H,bit,v,Pi.single_apply]
  have st : w.H v i * w.H v j = -1 := by
    rw [s,s]
    rcases eq_zero_or_one (w.equiv i t) with a|a <;>
      rcases eq_zero_or_one (w.equiv j t) with b|b <;> simp [a,b,phase] at ht ⊢
  rw [ite_eq_right e, ← neg_eq_self, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Function.Involutive.toPerm (w.plus v) (w.plus_cancel v)) _ _ fun k => ?_
  change _ = w.H (w.plus v k) i * w.H (w.plus v k) j
  rw [H_plus, H_plus, mul_mul_mul_comm, st, neg_one_mul]

def walshMap : (Fin D → ℚ) →ₗ[ℚ] (Fin D → ℚ) where
  toFun f i := ∑ j, w.H i j * f j
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem walshMap_inj : Function.Injective w.walshMap := by
  have e (f : Fin D → ℚ) (i) :
      ∑ k, w.H k i * w.walshMap f k = D * f i := by
    change (∑ k, w.H k i * ∑ j, w.H k j * f j) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, w.orth]
  intro f g h
  funext i
  have : 0 < D := i.pos
  apply mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity)
  rw [← e, ← e, h]

def walsh : Gate D :=
  LinearEquiv.ofBijective w.walshMap
    ⟨w.walshMap_inj, LinearMap.injective_iff_surjective.mp w.walshMap_inj⟩

def diagonal : Mixer D D := signsMixer w.bit

def rowH : Mixer D D := localGates fun _ => w.walsh
def copyH : Mixer D D := copyGate w.walsh

def rowAdd : Mixer D D where
  toFun v := fun (i,j) => v (i, w.plus i j)
  invFun v := fun (i,j) => v (i, w.plus i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun (i,j) => congrArg (fun k => v (i,k)) (w.plus_cancel i j)
  right_inv v := funext fun (i,j) => congrArg (fun k => v (i,k)) (w.plus_cancel i j)

def copyAdd : Mixer D D := (transpose D).trans (w.rowAdd.trans (transpose D))

theorem swap :
    w.copyAdd.trans (w.rowAdd.trans w.copyAdd) = transpose D := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change f (w.plus (w.plus (w.plus j i) j) (w.plus j i),
    w.plus (w.plus j i) j) = f (j,i)
  rw [plus_comm _ _ j, plus_cancel, plus_comm _ j i, plus_cancel]

theorem row_conj : w.diagonal.trans w.rowH = w.rowH.trans w.rowAdd := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change (∑ t, w.H j t * (w.H i t * f (i,t))) =
    ∑ t, w.H (w.plus i j) t * f (i,t)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus]
  ring

theorem copy_conj : w.diagonal.trans w.copyH = w.copyH.trans w.copyAdd := by
  refine LinearEquiv.ext fun f => funext fun (i,j) => ?_
  change (∑ t, w.H i t * (w.H t j * f (t,j))) =
    ∑ t, w.H (w.plus j i) t * f (t,j)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus, H_comm _ t j]
  ring

variable [NeZero D]

def test : Test D where
  k := 1
  le := NeZero.pos D
  g := localGates fun _ => w.walsh

variable {C : Sheet} [C.Linear ℚ] [C.Length] [C.Complete] (A : C.Ob)
variable (x : (row A D).total.Flag)

theorem cost_swap :
    cost A x (transpose D) ≤ 3 * cost A x w.diagonal + 2 * cost A x w.test.g := by
  rw [← w.swap]
  apply (cost_trans_le ..).trans
  apply (add_le_add le_rfl (cost_trans_le ..)).trans
  have e : cost A x w.rowH = cost A x w.test.g := cost_repeat ..
  have z : cost A x w.copyH = 0 := cost_copy ..
  linarith [cost_conj_le A x _ _ _ w.copy_conj, cost_conj_le A x _ _ _ w.row_conj]

theorem large_sign {n : ℕ} (hn : 1000 ≤ n)
    (lo : 0.00025 ≤ cost A x (transpose D))
    (hi : cost A x w.test.g ≤ (2 * eps n + fee D w.test.k) / 40) :
    ∃ a, 0.00005 ^ 2 * D ≤ (row A D).dispSign x a ^ 2 := by
  have fee0 : fee D w.test.k = 0 := by simp [fee, test]
  have en : eps n ≤ 0.001 := by
    rw [eps, div_le_iff₀ (by positivity)]
    linarith [show (1000 : ℝ) ≤ n by exact_mod_cast hn]
  have dl : 0.00005 ≤ cost A x w.diagonal := by linarith [w.cost_swap A x]
  have dl' := pow_le_pow_left₀ (by norm_num) dl 2
  have pd : 0 < (D : ℝ) := by exact_mod_cast NeZero.pos D
  rw [diagonal, cost_signs, le_div_iff₀ pd] at dl'
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (row A D).dispSign x (w.bit j) ^ 2) Finset.univ_nonempty
  refine ⟨w.bit i, dl'.trans ?_⟩
  exact (Finset.expect_le_expect hi).trans (Finset.expect_const Finset.univ_nonempty _).le

end Words

variable {I : Type} [Fintype I] [Nonempty I]

def tests (a : I → Fin D → ZMod 2) (h : Fintype.card I ≤ D) : Test D where
  k := Fintype.card I
  le := h
  g := signsMixer (a ∘ (Fintype.equivFin I).symm)

def rateSq (D n k : ℕ) := eps n + log k / log D

theorem fee_sq {D k : ℕ} (d : 1 ≤ D) (p : 1 ≤ k) (n : ℕ) :
    ((2 * eps n + fee D k) / 40)^2 ≤ rateSq D n k := by
  have r : 0 ≤ log k / log D := div_nonneg
    (log_nonneg (by exact_mod_cast p)) (log_nonneg (by exact_mod_cast d))
  unfold fee rateSq
  nlinarith [sq_sqrt r, eps_pos n, eps_le_one n,
    sq_nonneg (eps n - √(log k / log D))]

variable {C : Sheet} [C.Linear ℚ] [C.Length] [C.Complete]

def Controls (n : ℕ) (A : C.Ob) (x : (row A D).total.Flag) (a : I → Fin D → ZMod 2) : Prop :=
  (𝔼 i, (row A D).dispSign x (a i) ^ 2) ≤ rateSq D n (Fintype.card I) * D

theorem controls {n} (A : C.Ob) (x : (row A D).total.Flag) (a : I → Fin D → ZMod 2)
    (h : Fintype.card I ≤ D)
    (u : cost A x (tests a h).g ≤ (2 * eps n + fee D (tests a h).k) / 40) :
    Controls n A x a := by
  have i : 1 ≤ Fintype.card I := Fintype.card_pos
  have d : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from i.trans h)
  have q := (pow_le_pow_left₀ (cost_nonneg ..) u 2).trans (fee_sq (i.trans h) i n)

  simp only [tests] at q
  rw [cost_signs, div_le_iff₀ d] at q
  refine le_trans ?_ q
  exact (Fintype.expect_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)).ge

/-- Three requests: Walsh and two prescribed families of signs. -/
theorem three {D₀} (sep : CatSep D₀ C)
    {n} (hn : 1000 ≤ n) (big : D₀ n ≤ D) (d : 2 ≤ D) (pow : D = 2^m)
    {J : Type} [Fintype J] [Nonempty J]
    (p : I → Fin D → ZMod 2) (q : J → Fin D → ZMod 2)
    (i : Fintype.card I ≤ D) (j : Fintype.card J ≤ D) :
    ∃ (A : C.Ob) (x : (row A D).total.Flag),
      A.rk = 1 ∧ Simple x ∧ InCap (-0.5) 0.5 x ∧
      Controls n A x p ∧ Controls n A x q ∧
      ∃ a, 0.00005 ^ 2 * D ≤ (row A D).dispSign x a ^ 2 := by
  obtain ⟨w⟩ := Words.exists_of_pow pow
  let : NeZero D := ⟨by omega⟩
  let r : Request := ⟨n, D, d, ![w.test, tests p i, tests q j]⟩
  obtain ⟨A, x, one, simple, cap, lo, hi⟩ := response sep r big
  exact ⟨A, x, one, simple, cap, controls A x p i (hi 1), controls A x q j (hi 2),
    w.large_sign A x hn lo (hi 0)⟩

end OAI.NumberTheory.BSD.RADCOM.Permutations
