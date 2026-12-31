module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Calibrated

/-!
# Probes for the rank proof

We test the missing rank against distant bins, using crossings at many
places. There are two charges:
* the crossed depth times missing dimension;
* a compulsory payment for non-missing dimension, testing the
  bin by a radix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

namespace Machine

lemma Journal.smaller {x x' : M.Slab F m U} {y : M.Slab F m W} {i}
    (j : M.Journal x i y) (hle : x' ≤ x) :
    M.Journal x' i ((M.gen.map (rad F m U W i)).push x') where
  hop := j.hop
  push := rfl
  rk_eq := by
    have h := (len M.G).sb_push_add (M.gen.map (rad F m U W i)) x'
    have e : x' ⊓ M.index F m U i = ⊥ :=
      bot_unique ((inf_le_inf_right _ hle).trans_eq j.indep)
    rw [M.rad_ker j.hop,e,Length.sb_bot,add_zero] at h
    exact h.symm

namespace Calibrated

variable (cal : M.Calibrated R)
include cal

/-- Lower bound for all subcuts of a sufficiently narrow slot. -/
lemma floor (B : Cover p f) (hf : f.Step) (u : M.Slab F m W) (hu : u ≤ M.slot F m W f) :
    ↑((W.w - 2 * B.charge) * Real.exp B.x * rk u) ≤ M.h u := by
  let t := W.w - B.charge
  let d := (t - B.charge) * Real.exp B.x
  rw [show (W.w - 2 * B.charge) * Real.exp B.x = d by unfold d t; ring]
  rcases le_total d 0 with h|h
  · exact (EReal.coe_nonpos.mpr
      (mul_nonpos_of_nonpos_of_nonneg h (rk_nonneg _))).trans (M.h_nonneg u)
  obtain ⟨n,hn⟩ := T.cofinal F
  have ht : B.charge ≤ t :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left h (Real.exp_pos _))
  have tw : t ≤ W.w := sub_le_self _ B.charge_nonneg
  have bw := ht.trans tw
  let V := o.width B.charge
  let i := Finsupp.single p t
  have he : V.w = B.charge := width_w B.charge_nonneg
  have hop : Hop W.w V.w i :=
    ⟨Finsupp.single_nonneg.mpr (B.charge_nonneg.trans ht),V.nonneg,by
      simp [he,i,t]⟩
  have j : M.Journal (M.slot F m W f) i (M.slot F m V f) :=
    ⟨hop,cal.rad_slot hop hf,
      (cal.rank hf ⟨B,bw⟩).trans (cal.rank hf ⟨B,he.ge⟩).symm⟩
  refine (le_add_of_nonneg_left (M.h_nonneg _)).trans
    ((j.smaller hu).claim (n := n) p ?_)
  intro v
  have le : M.sp n v.1 u 0 d ≤ M.sp n v.1 (M.index F m W i) 0 d :=
    (M.sp_mono _ hu _ _).trans (cal.increment hn v B hf ht tw h (by rw [sub_zero]))
  exact ⟨d, by rw [debit,inf_eq_left.mpr le,M.rk_sp _ _ h,sub_zero]⟩

end Calibrated

lemma charge (u v : M.Slab F m W) {x y z : ℝ}
    (hx : M.h u ≤ ↑x) (hy : M.h v ≤ ↑y) (hz : ↑z ≤ M.h (u ⊓ v))
    (s : Finset (FinPlace (T.K n))) (D : FinPlace (T.K n) → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ D i ∧ M.sp n i u 0 (D i) ≤ M.sp n i v 0 (D i)) :
    (∑ i ∈ s, i.toPlace.weight * D i) * gap u v + z ≤ x + y := by
  let A := (∑ i ∈ s, i.toPlace.weight * D i) * gap u v
  have h := (M.ar n).angle_defect u v s (fun _ => 0) D
  have e : (∑ i ∈ s, i.toPlace.weight * (M.ar n).defect i u v 0 (D i)) = A := by
    unfold A
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by
      erw [AR.defect_eq_gap,gap_eq_zero.mpr (hc i hi).2,sub_zero, sub_zero,
        max_eq_left (hc i hi).1]
      exact (mul_assoc ..).symm)
  rw [e] at h
  have k : -x + -y + A ≤ -z := by
    rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,
      EReal.coe_neg,EReal.coe_neg,EReal.coe_neg]
    refine (add_le_add (add_le_add (EReal.neg_le.mp hx) (EReal.neg_le.mp hy))
      le_rfl).trans (h.trans ?_)
    exact (add_le_add ((M.flat n).d_nonpos _ _) (EReal.le_neg.mp hz)).trans_eq (zero_add _)
  change A + z ≤ x + y
  linarith only [k]

end Machine

namespace Machine

variable (M)

/-- There are enough crossings for this tester bin `b` of profile `f`. -/
def Probe (m : o.Axes) (W : o.Width) (f : Profile F.G) (b : Bin F) (a : ℝ) : Prop :=
  ∃ (n : ℕ) (s : Finset (FinPlace (T.K n))) (D : FinPlace (T.K n) → ℝ),
    a * Real.exp b.x ≤ (∑ i ∈ s, i.toPlace.weight * D i) ∧
    ∀ i ∈ s, 0 ≤ D i ∧
      M.sp n i (M.slot F m W b.profile) 0 (D i) ≤
      M.sp n i (M.slot F m W f) 0 (D i)

variable {M}

namespace Calibrated

/-- Fundamental probe inequality. -/
lemma probe_gap (cal : M.Calibrated R) {y : ℝ} (hc : M.h (M.slot F m W f) ≤ ↑y)
    (b : Bin F) (ha : b.active two ≤ W.w) {a : ℝ}
    (probe : M.Probe m W f b a) :
    (a-W.w) * gap (M.slot F m W b.profile) (M.slot F m W f) ≤
      b.bill M.C m W.w / Real.exp b.x + y / Real.exp b.x -
        (W.w - 2 * b.active two) * (m.ρ * b.μ) := by
  let u := M.slot F m W b.profile
  let v := M.slot F m W f
  have hr : rk u = m.r F * b.profile.mass := cal.rank b.step (b.active_of ha)
  have hx := cal.cost b hr
  have hz := cal.floor (b.cover two) b.step (u ⊓ v) inf_le_left
  rw [b.cover_charge,show (b.cover two).x = b.x from rfl] at hz
  obtain ⟨n,s,D,hs,h⟩ := probe
  have k : a * gap u v + (W.w-2*b.active two)*rk (u ⊓ v) ≤
      (b.bill M.C m W.w + y) / Real.exp b.x := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (charge u v hx hc hz s D h)
    linarith only [mul_le_mul_of_nonneg_right hs (gap_nonneg u v)]
  have hr' : rk u = m.ρ * b.μ := by rw [hr, ← b.mass, ← mul_assoc]; rfl
  rw [← hr',← add_div]
  change (a-W.w) * gap u v ≤ _
  have hk := mul_nonneg (b.active_pos two).le (gap_nonneg u v)
  unfold gap at k hk ⊢
  linarith only [k,hk]

end Calibrated
end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
