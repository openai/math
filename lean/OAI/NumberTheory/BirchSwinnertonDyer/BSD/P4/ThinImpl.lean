module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Fair


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack
open Log

variable {R : Type*} [Ring R]

namespace Lottery

variable (w : Lottery R)

abbrev tail := w.pat (fun _ => false)

lemma tail_succ (n) : w.tail (n+1) = w.tail n * (1-w.b n) :=
  w.pat_succ _ n

lemma tail_comm_b (m n) : Commute (w.tail m) (w.b n) := w.pat_comm_b _ _ _

lemma tail_idem (n) : w.tail n * w.tail n = w.tail n := w.pat_idem _ _

lemma tail_kill {m n} (h : m < n) : w.tail n * w.b m = 0 := w.reads_pat _ n m h

def cut : Cut R where
  e n := w.tail n * w.b n
  idem n := by
    rw [(w.tail_comm_b ..).symm.mul_mul_mul_comm,w.tail_idem,w.idem]
  orth {m n} h := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [mul_assoc,← mul_assoc (w.b m),(w.tail_comm_b n m).symm.eq,
        w.tail_kill h,zero_mul,mul_zero]
    · rw [(w.tail_comm_b m m).eq,(w.tail_comm_b n n).eq,mul_assoc,
        ← mul_assoc (w.tail m),w.tail_kill h,zero_mul,mul_zero]

lemma cut_tail (n) : w.cut.tail n = w.tail n := by
  induction n with
  | zero => simp [Cut.tail, tail]
  | succ n ih =>
    rw [Cut.tail, Finset.sum_range_succ,← sub_sub,tail_succ,mul_sub,mul_one]
    exact congrArg (· - w.cut.e n) ih

variable {I : Type} {L : Plot R} {rk : Rank R}

open Filter
lemma tight {wins : I → Lottery R}
    (ht : L.Tame (.basic 0) (fun j : I × ℕ => (wins j.1).b j.2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hd : ∀ i n, rk.scalar ((wins i).tail n) ≤ c^n) :
    Tight L rk (fun i => (wins i).cut) where
  tame {J} r n := by
    have le : (Budget.basic (I := J) 0).Le (.basic (fun j => n j)) :=
      .of_same_scale (.const ..) rfl
    refine (L.prod (n := n) _ (Bound.Poly.refl _) ?_).mul
      (ht.reindex (fun j => (r j,n j)) le)
    exact Plot.Tame.one.sub (ht.reindex (fun j : Σ i, Fin (n i) => (r j.1,j.2.val)) (le.comp Sigma.fst))
  decay := by
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).eventually
        (ge_mem_nhds (Real.exp_pos (-1))))).exists
    refine ⟨k,hk,fun i n => ?_⟩
    rw [cut_tail]
    refine (hd _ _).trans ?_
    rw [pow_mul, show -(n:ℝ) = n*(-1:ℝ) by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (pow_nonneg hc0 _) hk' _

end Lottery
end BSD.P4.Pack

namespace BSD.P4.Pack.Fair
variable {C : Context} {s : Bead.Spec}

def first (w : Fair C s) : Sieve w where
  q P := (w.toss P).tail
  cut P _ := (w.toss P).cut
  success _ _ := rfl
  out P _ := w.q_out P _ le_rfl
  e P _ n :=
    (pal C _).mul_mem (w.past P _ n fun i _ => P.sub_supp i)
      ((pal C).mono (P.sub_supp n) (w.area_b.mem (P,n)))
  tight := (Lottery.tight (wins := w.toss) w.area_b.tame w.fail_nonneg w.fail_lt_one
    (fun P n => by
      change C.R.rankA.scalar (w.pat P (fun _ => false) n) ≤ _
      simp [w.scalar])).comp Prod.fst

end BSD.P4.Pack.Fair

namespace BSD.P4.Pool.Thin
open Pack

/-- First-success packing for separation and interpolation. -/
public def firstKit (C : Context) (s : Bead.Spec) : Kit C s :=
  let w := Fair.chosen C s
  w.first.kit

end BSD.P4.Pool.Thin

end OAI.NumberTheory.BirchSwinnertonDyer
