module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series

/-!
Divisor moments occurring in Tile weights. Finite support for each coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Kron

open Filter Topology
open scoped Real
open Function.Periodic (qParam)

variable {L D : ℕ}
def pairs (r : ZMod L) (s : ZMod D) (n : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
  (I ×ˢ I).filter fun (a,d) =>
    0 < a*d ∧ (a : ZMod L) = r ∧ (d : ZMod D) = s ∧ a*d = (n : ℤ)

def imoment (r : ZMod L) (s : ZMod D) (i j n : ℕ) : ℤ :=
  ∑ p ∈ pairs r s n, p.1.sign * p.1^i * p.2^j

def moment (r : ZMod L) (s : ZMod D) (i j n : ℕ) : ℂ :=
  ∑ p ∈ pairs r s n, (p.1.sign : ℂ) * (p.1 : ℂ)^i * (p.2 : ℂ)^j

variable (r : ZMod L) (s : ZMod D) (i j n : ℕ)

@[simp] theorem cast_imoment : (imoment r s i j n : ℂ) = moment r s i j n := by
  simp [moment, imoment]

variable {r s n}

theorem factor_bound {a d : ℤ} (h : 0 < a*d) : |a| ≤ a*d ∧ |d| ≤ a*d := by
  have h' : a ≠ 0 ∧ d ≠ 0 := mul_ne_zero_iff.mp h.ne'
  have ha := abs_pos.mpr h'.1
  have hd := abs_pos.mpr h'.2
  rw [← abs_of_pos h, abs_mul]
  exact ⟨le_mul_of_one_le_right (abs_nonneg _) (by omega),
         le_mul_of_one_le_left (abs_nonneg _) (by omega)⟩

theorem mem_pairs {p : ℤ × ℤ} :
    p ∈ pairs r s n ↔
      0 < p.1*p.2 ∧ (p.1 : ZMod L) = r ∧ (p.2 : ZMod D) = s ∧ p.1*p.2 = (n : ℤ) := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine and_iff_right_of_imp fun h => ?_
  rw [← h.2.2.2, ← abs_le, ← abs_le]
  exact factor_bound h.1

theorem sign_agree {a d : ℤ} (h : 0 < a*d) : a.sign = d.sign := by
  rcases mul_pos_iff.mp h with h|h
  · rw [Int.sign_eq_one_of_pos h.1, Int.sign_eq_one_of_pos h.2]
  · rw [Int.sign_eq_neg_one_of_neg h.1, Int.sign_eq_neg_one_of_neg h.2]

theorem norm_sign {a d : ℤ} (h : 0 < a*d) : ‖(a.sign : ℂ)‖ = 1 := by
  rcases mul_pos_iff.mp h with h|h
  · simp [Int.sign_eq_one_of_pos h.1]
  · simp [Int.sign_eq_neg_one_of_neg h.1]

variable (r s n)

@[simp] theorem pairs_zero : pairs r s 0 = ∅ := by
  ext
  rw [mem_pairs, iff_false_intro (Finset.notMem_empty _), iff_false]
  omega

theorem moment_succ :
    moment r s (i+1) (j+1) n = moment r s i j n * n := by
  rw [moment, moment, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [pow_succ, pow_succ, ← Int.cast_natCast, ← (mem_pairs.mp hp).2.2.2, Int.cast_mul]
  ring

theorem moment_swap : moment r s i j = moment s r j i := by
  funext t
  unfold moment
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · simp [mem_pairs, mul_comm]; tauto
  · simp [mem_pairs, mul_comm]; tauto
  · simp
  · simp
  intro p hp
  rw [sign_agree (mem_pairs.mp hp).1]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

theorem card_pairs : (pairs r s n).card ≤ (n+n+1)^2 := by
  unfold pairs
  apply (Finset.card_filter_le ..).trans
  rw [Finset.card_product, Int.card_Icc, pow_two]
  exact le_of_eq (congrArg (fun x => x*x) (by omega))

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly)
theorem growth : PolyGrowth (moment r s i j) := by
  have t := Poly.refl (fun n : ℕ => (n : ℝ))
  refine ((((t.add t).add (Poly.const _ 1)).pow 2).mul ((t.pow i).mul (t.pow j))).of_le' ?_
  intro n
  rw [abs_norm, moment]
  refine (norm_sum_le_of_le _ (n := fun _ => (n:ℝ)^i * (n:ℝ)^j) ?_).trans ?_
  · intro p hp
    have h := mem_pairs.mp hp
    have h' := factor_bound h.1
    rw [h.2.2.2] at h'
    rw [norm_mul, norm_mul, norm_sign h.1, one_mul, norm_pow, norm_pow,
        Complex.norm_intCast, Complex.norm_intCast]
    gcongr
    · exact_mod_cast h'.1
    · exact_mod_cast h'.2
  · rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_pairs r s n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron
