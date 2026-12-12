module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Int

/-!
# Degrees of cumulative integer profiles

The degree is the first moment of the discrete differences. The degree
inequalities track equality, including reflection and two-index comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.DiscreteMoment

open Filter Function

structure SharpBound (a b : ℤ) (P : Prop) : Prop where
  le : a ≤ b
  eq_iff : a = b ↔ P

lemma SharpBound.trans {a b c : ℤ} {P Q : Prop}
    (h : SharpBound a b P) (g : SharpBound b c Q) : SharpBound a c (P ∧ Q) where
  le := h.le.trans g.le
  eq_iff := by rw [← h.eq_iff, ← g.eq_iff]; have := h.le; have := g.le; omega

lemma SharpBound.congr {a b : ℤ} {P Q : Prop}
    (h : SharpBound a b P) (eq : P ↔ Q) : SharpBound a b Q :=
  ⟨h.le, h.eq_iff.trans eq⟩

lemma sharp_sum_zero {g : ℤ → ℤ} (hg : HasFiniteSupport g)
    (h : ∀ i, 0 ≤ g i) :
    SharpBound 0 (∑ᶠ i, g i) (∀ i, g i = 0) := by
  refine ⟨finsum_nonneg h, ?_, ?_⟩
  · intro hn i
    by_contra ne
    exact (finsum_pos h ⟨i, lt_of_le_of_ne (h i) (Ne.symm ne)⟩ hg).ne hn
  · intro hz
    simp [hz]

lemma sharp_sum {f g : ℤ → ℤ} {P : ℤ → Prop}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g)
    (h : ∀ i, SharpBound (f i) (g i) (P i)) :
    SharpBound (∑ᶠ i, f i) (∑ᶠ i, g i) (∀ i, P i) := by
  have hs := sharp_sum_zero (g := fun i => g i - f i)
    (hg.sub hf) (fun i => sub_nonneg.mpr (h i).le)
  rw [finsum_sub_distrib hg hf] at hs
  refine ⟨sub_nonneg.mp hs.le, Iff.trans ?_ (hs.eq_iff.trans ?_)⟩
  · omega
  · exact forall_congr' fun i => by rw [sub_eq_zero, eq_comm, (h i).eq_iff]

/-- Discrete derivative. -/
def difference (f : ℤ → ℤ) (i : ℤ) := f i - f (i-1)

/-- First moment. -/
def moment (m : ℤ → ℤ) := ∑ᶠ i, i * m i

/-- Degree of a cumulative profile. -/
def degree (f : ℤ → ℤ) := moment (difference f)

/-- Profile `f` starts at zero and ends at `d`. -/
structure Profile (f : ℤ → ℤ) (d : ℤ) : Prop where
  low : ∀ᶠ i in atBot, f i = 0
  high : ∀ᶠ i in atTop, f i = d

variable {f g : ℤ → ℤ} {d e : ℤ}

lemma Profile.sub (hf : Profile f d) (hg : Profile g e) :
    Profile (fun i => f i - g i) (d-e) where
  low := by filter_upwards [hf.low, hg.low] with i hi hi'; rw [hi, hi', sub_self]
  high := by filter_upwards [hf.high, hg.high] with i hi hi'; rw [hi, hi']

lemma Profile.hasFiniteSupport (hf : Profile f 0) : HasFiniteSupport f := by
  obtain ⟨i,hi⟩ := eventually_atBot.mp hf.low
  obtain ⟨j,hj⟩ := eventually_atTop.mp hf.high
  apply (Set.finite_Icc i j).subset
  intro k hk
  exact ⟨le_of_not_gt fun h => hk (hi k h.le), le_of_not_gt fun h => hk (hj k h.le)⟩

lemma Profile.hasFiniteSupport_difference (hf : Profile f d) : HasFiniteSupport (difference f) := by
  have hp : Profile (fun i => f (i-1)) d :=
    ⟨(tendsto_atBot_add_const_right _ (-1) tendsto_id).eventually hf.low,
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually hf.high⟩
  exact Profile.hasFiniteSupport (show Profile _ 0 from (sub_self d) ▸ hf.sub hp)

lemma hasFiniteSupport_mul_index (hf : HasFiniteSupport f) : HasFiniteSupport (fun i => i * f i) :=
  hf.mul_right id

lemma dif_sub (f g : ℤ → ℤ) (i : ℤ) :
    difference (fun j => f j - g j) i = difference f i - difference g i := by
  simp only [difference]
  omega

lemma moment_sub (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    moment (fun i => f i - g i) = moment f - moment g := by
  unfold moment
  simp_rw [mul_sub]
  exact finsum_sub_distrib (hasFiniteSupport_mul_index hf) (hasFiniteSupport_mul_index hg)

lemma degree_sub (hf : Profile f d) (hg : Profile g e) :
    degree (fun i => f i - g i) = degree f - degree g := by
  rw [degree, funext (dif_sub f g)]
  exact moment_sub hf.hasFiniteSupport_difference hg.hasFiniteSupport_difference

@[simp] lemma moment_zero : moment (fun _ => 0) = 0 := by simp [moment]

@[simp] lemma degree_zero : degree (fun _ => 0) = 0 := by simp [degree,moment,difference]

lemma hasFiniteSupport_shift (hf : HasFiniteSupport f) : HasFiniteSupport (fun i => f (i-1)) :=
  hf.fun_comp_of_injective (Equiv.subRight 1).injective

lemma sum_difference_eq_zero (hf : HasFiniteSupport f) :
    ∑ᶠ i, difference f i = 0 := by
  unfold difference
  rw [finsum_sub_distrib hf (hasFiniteSupport_shift hf),
    finsum_comp (g := f) (fun i => i-1) (Equiv.subRight 1).bijective, sub_self]

lemma Profile.sum_difference (hf : Profile f d) : ∑ᶠ i, difference f i = d := by
  let g (i : ℤ) := if i < 0 then 0 else d
  have hg : Profile g d :=
    ⟨(eventually_lt_atBot 0).mono fun i hi => ite_eq_left hi,
      (eventually_ge_atTop 0).mono fun i hi => ite_eq_right (not_lt.mpr hi)⟩
  have h := sum_difference_eq_zero <| Profile.hasFiniteSupport <| show Profile _ 0 from (sub_self d) ▸ hf.sub hg
  simp_rw [dif_sub] at h
  rw [finsum_sub_distrib hf.hasFiniteSupport_difference hg.hasFiniteSupport_difference, sub_eq_zero] at h
  rw [h, finsum_eq_single _ 0]
  · simp [difference, g]
  · intro x hx
    simp only [difference, g]
    split_ifs <;> omega

lemma degree_of_fin (hf : HasFiniteSupport f) :
    degree f = -∑ᶠ i, f i := by
  have h : ∑ᶠ i, i * f (i-1) = ∑ᶠ i, (i+1) * f i :=
    finsum_eq_of_bijective (fun i => i-1) (Equiv.subRight 1).bijective
      (fun i => by rw [sub_add_cancel])
  simp_rw [add_mul, one_mul] at h
  simp only [degree, moment, difference, mul_sub]
  rw [finsum_sub_distrib (hasFiniteSupport_mul_index hf) (hasFiniteSupport_mul_index (hasFiniteSupport_shift hf)), h,
    finsum_add_distrib (hasFiniteSupport_mul_index hf) hf]
  omega

lemma degree_compare (hf : Profile f d) (hg : Profile g d) (le : ∀ i, f i ≤ g i) :
    SharpBound (degree g) (degree f) (∀ i, f i = g i) := by
  have fin : HasFiniteSupport (fun i => g i - f i) :=
    Profile.hasFiniteSupport (show Profile _ 0 from (sub_self d) ▸ hg.sub hf)
  have h := sharp_sum_zero fin (fun i => sub_nonneg.mpr (le i))
  have e := degree_sub hg hf
  rw [degree_of_fin fin] at e
  refine ⟨by have := h.le; omega, Iff.trans ?_ (h.eq_iff.trans ?_)⟩
  · omega
  · exact forall_congr' fun i => sub_eq_zero.trans eq_comm

/-- Reasoning one jump at a time. -/
lemma degree_of_local (hf : Profile f d) (hg : Profile g e) {P : ℤ → Prop}
    (h : ∀ i, SharpBound (difference f i) (i * difference g i) (P i)) :
    SharpBound d (degree g) (∀ i, P i) :=
  hf.sum_difference ▸ sharp_sum hf.hasFiniteSupport_difference (hasFiniteSupport_mul_index hg.hasFiniteSupport_difference) h

lemma moment_reflect (hf : HasFiniteSupport f) (a : ℤ) :
    moment (fun i => f (a-i)) = a * (∑ᶠ i, f i) - moment f := by
  -- reindex
  have e : moment (fun i => f (a-i)) = ∑ᶠ i, (a-i)*f i :=
    finsum_eq_of_bijective (fun i => a-i) (Equiv.subLeft a).bijective
      (fun i => by rw [sub_sub_cancel])
  rw [e]
  simp_rw [sub_mul]
  rw [finsum_sub_distrib _ (hasFiniteSupport_mul_index hf), ← mul_finsum]
  · rfl
  · exact hf.mul_right (fun _ => a)

lemma degree_reflect (hf : Profile f d) (hg : Profile g d) (j : ℤ)
    (h : ∀ i, f i + g (-j-1-i) ≤ d) :
    SharpBound (-(degree f + degree g)) (j*d)
      (∀ i, f i + g (-j-1-i) = d) := by
  let t i := d - g (-j-1-i)
  have ht : Profile t d := by
    have hi := (tendsto_atTop_add_const_left _ (-j-1) tendsto_neg_atBot_atTop).eventually hg.high
    have lo := (tendsto_atBot_add_const_left _ (-j-1) tendsto_neg_atTop_atBot).eventually hg.low
    simp only [← sub_eq_add_neg] at hi lo
    exact ⟨hi.mono fun i e => sub_eq_zero.mpr e.symm,
      lo.mono fun i e => by simp [t,e]⟩
  have td : difference t = fun i => difference g (-j - i) := by
    funext i
    simp only [difference,t]
    rw [show -j-1-(i-1) = -j-i by omega, show -j-1-i = -j-i-1 by omega]
    omega
  have tg : degree t = -(j*d) - degree g := by
    rw [degree, td, moment_reflect hg.hasFiniteSupport_difference, hg.sum_difference, neg_mul]
    rfl
  have c := degree_compare hf ht (fun i => le_sub_iff_add_le.mpr (h i))
  rw [tg] at c
  refine ⟨by have := c.le; omega, Iff.trans ?_ (c.eq_iff.trans ?_)⟩
  · omega
  · exact forall_congr' fun _ => eq_sub_iff_add_eq

lemma moment_compare (hf : HasFiniteSupport f) (j : ℤ)
    (h : ∀ i ≥ j, f i ≤ f (2*j-i)) :
    SharpBound (moment f) (j * ∑ᶠ i, f i) (∀ i, f i = f (2*j-i)) := by
  let g i := f (2*j-i)
  have hg : HasFiniteSupport g := hf.fun_comp_of_injective (Equiv.subLeft _).injective
  have cp (i : ℤ) : SharpBound ((i-j)*f i) ((i-j)*g i) (f i = g i) := by
    rcases lt_trichotomy i j with hl | rfl | hr
    · have e : g i ≤ f i := by simpa [g] using h (2*j-i) (by omega)
      exact ⟨mul_le_mul_of_nonpos_left e (by omega), mul_right_inj' (by omega)⟩
    · simp only [g, two_mul, add_sub_cancel_right]
      exact ⟨le_rfl, iff_of_true rfl trivial⟩
    · exact ⟨mul_le_mul_of_nonneg_left (h i hr.le) (by omega), mul_right_inj' (by omega)⟩
  have expand {q : ℤ → ℤ} (hq : HasFiniteSupport q) :
      ∑ᶠ i, (i-j)*q i = moment q - j * ∑ᶠ i, q i := by
    simp_rw [sub_mul]
    rw [finsum_sub_distrib (hasFiniteSupport_mul_index hq) _, ← mul_finsum]
    · rfl
    · exact hq.mul_right (fun _ => j)
  have s := sharp_sum (by exact hf.mul_right (fun i => i-j))
    (by exact hg.mul_right (fun i => i-j)) cp
  have gsum : ∑ᶠ i, g i = ∑ᶠ i, f i :=
    finsum_comp _ (Equiv.subLeft (2*j)).bijective
  rw [expand hf, expand hg, gsum, moment_reflect hf, mul_assoc] at s
  exact ⟨by have := s.le; omega, Iff.trans (by omega) s.eq_iff⟩

/-- Two-stage degree comparison. One should imagine a set of dots in a
`(j,i)` grid. Each dot has horizontal coordinate j (weight), vertical
coordinate i (monodromy weight).

`X j i` is the number of dots with horizontal coordinate ≤ j and vertical
coordinate exactly i. `m` is the cumulative vertical distribution.
`w` is a lower bound on the cumulative horizontal distribution (of the
same total mass). If in each column the distribution is skewed toward
the bottom (around the diagonal), `degree m ≤ degree w`, with equality
precisely when the lower bound is exact and the columns are balanced.

This works for signed masses. -/
lemma degree_grid {w m : ℤ → ℤ} (hw : Profile w d) (hm : Profile m d)
    (X : ℤ → ℤ → ℤ) (fin : ∀ j, HasFiniteSupport (X j))
    (low : ∀ᶠ j in atBot, X j = fun _ => 0)
    (hi : ∀ᶠ j in atTop, X j = difference m)
    (le : ∀ j, w j ≤ ∑ᶠ i, X j i)
    (h : ∀ j i, j ≤ i → X j i - X (j-1) i ≤ X j (2*j-i) - X (j-1) (2*j-i)) :
    SharpBound (degree m) (degree w)
      ((∀ j i, X j i - X (j-1) i = X j (2*j-i) - X (j-1) (2*j-i)) ∧
       (∀ j, w j = ∑ᶠ i, X j i)) := by
  let b j := ∑ᶠ i, X j i
  have hb : Profile b d :=
    ⟨low.mono fun j hj => by simp [b,hj], hi.mono fun j hj => by simp [b,hj,hm.sum_difference]⟩
  have ha : Profile (fun j => moment (X j)) (degree m) :=
    ⟨low.mono fun j hj => by simp [hj], hi.mono fun j hj => by rw [hj]; rfl⟩
  refine SharpBound.trans (degree_of_local ha hb ?_) (degree_compare hw hb le)
  intro j
  simp only [difference,b]
  rw [← moment_sub (fin j) (fin _), ← finsum_sub_distrib (fin j) (fin _)]
  exact moment_compare ((fin j).sub (fin _)) j (h j)

end OAI.Algebra.DiscreteMoment
