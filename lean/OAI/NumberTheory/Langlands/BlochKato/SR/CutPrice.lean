module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Brine
public import OAI.NumberTheory.Langlands.BlochKato.SR.Stock

/-!
# Paying low stakes from high leakage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

/-- Tail gain at nil. -/
def kickback (s : Stakes) (l : ℕ) (g : Bool → ℝ → ℝ) (t : ℝ) :=
  ∑ o, ∑ k ∈ Finset.Ico l (s.K+1), stakeW s.C k *
    (t + (g o (radii k + t) - g o (radii k)))

namespace Venue

variable (A : Venue T) (i : T.I)

def cover (x : T.W i T.bed) (l : ℕ) (L : ℝ) :=
  ∑ o, ∑ k ∈ Finset.range l, stakeW A.s.C k *
    (A.brine o i x (radii k - L) - A.call o i x (radii k) - L)

private def licenseVial (l : ℕ) (o : Bool) (k : ℕ) :=
  if k < l then A.salt o i else A.honey i T.bed o

end Venue

namespace Root

open Finset

variable {A : Venue T} (r : Root A) {l : ℕ} (hl : l ≤ A.s.K+1)

def back (i : T.I) (l : ℕ) :=
  kickback A.s l (fun o => A.call o i (r.seat i T.nil))

include hl

lemma back_eq (t) :
    r.dropBack i l t = r.back i l t := by
  unfold dropBack Venue.bank back kickback
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl (fun o _ => ?_)
  unfold Venue.shifted
  rw [← sum_sub_distrib, ← sum_range_add_sum_Ico _ hl, sum_eq_zero,zero_add]
  · refine sum_congr rfl (fun k hk => ?_)
    dsimp only
    rw [high, ite_eq_right (mem_Ico.mp hk).1.not_gt, seat_call, seat_call, Pi.zero_apply,add_zero]
    unfold Venue.budJ; ring_nf
  · intro k hk
    rw [high, ite_eq_left (mem_range.mp hk), Pi.zero_apply, sub_self]

theorem cut_price (p : T.Primed i) {x} (hx : x ∈ (T.frame i T.bed).dom)
    {L t} (hL : 0 ≤ L) (ht : 0 < t) :
    t * (r.note false i x + r.note true i x + r.stash i x +
        (mass n m-T.ζ)*L + A.cover i x l L) +
      L * r.back i l (-t) ≤ (L+t)*T.dust i := by
  have z := r.shifts p (r.heart_mem hx) l hL ht
  rw [back_eq r hl] at z
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ht.le) le_rfl) z
  rw [add_right_comm]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (r.switch p hx (A.licenseVial i l) ?_ (low l L))
  · refine add_le_add le_rfl (le_of_eq <| sum_congr rfl fun o _ => ?_)
    conv_rhs => rw [← sum_range_add_sum_Ico _ hl]
    refine (add_zero _).symm.trans (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_eq_zero ?_).symm)
    · intro k hk
      simp only [Venue.licenseVial,low, ite_eq_left (mem_range.mp hk),Venue.brine]
      ring_nf
    · intro k hk
      simp [low, Venue.licenseVial,(mem_Ico.mp hk).1.not_gt,Venue.call]
  · intro o k
    unfold Venue.licenseVial
    split
    · exact A.residue_salt _
    · exact (A.shell_silent o i _).residue

end Root

namespace Arena

variable {A : Arena T}

def arrearsFn (A : Arena T) (l) := kickback A.s l (fun o => A.J o (A.g.o T.nil))

theorem Smooth.arrears (h : A.Smooth) (l) :
    HasDerivAt (A.arrearsFn l) (A.arrears l) 0 := by
  unfold arrearsFn kickback Arena.arrears
  refine .fun_sum (fun o _ => .fun_sum (fun k hk => .const_mul _ ?_))
  have d := ((hasDerivAt_id' _).fun_add
    (h o k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)).hasDerivAt).deriv
  unfold leak
  rw [d]
  refine (hasDerivAt_id' _).fun_add (.sub_const _ (.comp_const_add _ _ ?_))
  rw [add_zero]
  exact (h o k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)).hasDerivAt

theorem Smooth.kick (h : A.Smooth) {l C L}
    (z : ∀ t : ℝ, 0 < t → t*C + L*A.arrearsFn l (-t) ≤ 0) :
    C ≤ A.arrears l * L := by
  refine ge_of_tendsto ((h.arrears l).tendsto_slope_zero_left.mul_const L) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [show A.arrearsFn l 0 = 0 by simp [arrearsFn,kickback], zero_add,sub_zero,
    smul_eq_mul, mul_assoc, inv_mul_eq_div,le_div_iff_of_neg ht]
  have k := z (-t) (neg_pos.mpr ht)
  rw [neg_neg] at k
  linear_combination k

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
