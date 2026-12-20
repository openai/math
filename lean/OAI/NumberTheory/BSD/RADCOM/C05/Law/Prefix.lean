module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Coupling

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Deck
open Filter Topology

/-- An allocation gives each subset of atoms of D a share in each E-atom,
preserving total weight, but just monotonically rather than additively. -/
structure Allocation (D E : Deck) where
  w : Finset D.α → E.α → ℝ
  mono : Monotone w
  empty : ∀ b, w ∅ b = 0
  univ : ∀ b, w Finset.univ b = E.w b
  sum : ∀ s, ∑ b, w s b = ∑ a ∈ s, D.w a

variable {D E : Deck} (r : Allocation D E)

namespace Allocation

structure Bound (f : D.α → ℝ) (g : E.α → ℝ) (ε : ℝ) : Prop where
  mean : D.avg f = E.avg g
  le : ∀ s, (∑ a ∈ s, D.w a * f a) - ∑ b, r.w s b * g b ≤ ε

variable {r} {f : D.α → ℝ} {g : E.α → ℝ} {ε : ℝ}

theorem Bound.nonneg (h : r.Bound f g ε) : 0 ≤ ε := by
  simpa [r.empty] using h.le ∅

theorem bound_zero (r : Allocation D E) : r.Bound (fun _ => 0) (fun _ => 0) 0 := by
  constructor <;> simp

theorem Bound.add {f' : D.α → ℝ} {g' : E.α → ℝ} {ε' : ℝ}
    (h : r.Bound f g ε) (h' : r.Bound f' g' ε') :
    r.Bound (fun a => f a + f' a) (fun b => g b + g' b) (ε + ε') where
  mean := by rw [avg_add, avg_add, h.mean, h'.mean]
  le := by
    intro s
    simp only [mul_add, Finset.sum_add_distrib]
    linarith only [h.le s, h'.le s]

theorem bound_sum {ι : Type*} {s : Finset ι} {f : ι → D.α → ℝ}
    {g : ι → E.α → ℝ} {ε : ι → ℝ}
    (h : ∀ i ∈ s, r.Bound (f i) (g i) (ε i)) :
    r.Bound (fun a => ∑ i ∈ s, f i a) (fun b => ∑ i ∈ s, g i b) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using bound_zero r
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

-- Peel from S a minimal f element x (last in decreasing order
-- refining f). Allocate the increment across this last element using
-- monotonicity. To control coupling error times clip(f)-c for a baseline
-- c ≤ min clip(f), raise baseline to clip(f x), charging the baseline
-- increase times ε for S. Element x drops out; continue recursively.
private theorem peel (h : r.Bound f g ε) (s : Finset D.α) :
    ∃ w : D.α → E.α → ℝ, (∀ a b, 0 ≤ w a b) ∧
      (∀ a ∈ s, ∑ b, w a b = D.w a) ∧
      (∀ b, ∑ a ∈ s, w a b = r.w s b) ∧
      (∀ T c, c ≤ T → (∀ a ∈ s, c ≤ clip T (f a)) →
        ∑ a ∈ s, (clip T (f a) - c) * (D.w a * f a - ∑ b, w a b * g b)
          ≤ (T - c) * ε) := by
  classical
  refine Finset.strongInductionOn s ?_
  clear s
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp, by simp [r.empty], ?_⟩
    intro T c hc _
    rw [Finset.sum_empty]
    exact mul_nonneg (sub_nonneg.mpr hc) h.nonneg
  obtain ⟨x, hx, xmin⟩ := s.exists_min_image f hs
  obtain ⟨w, wn, wl, wr, wb⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
  let v (a : D.α) (b : E.α) :=
    if a = x then r.w s b - r.w (s.erase x) b else w a b
  have vx (b) : v x b = r.w s b - r.w (s.erase x) b := ite_eq_left rfl
  have ve (a) (ha : a ∈ s.erase x) (b) : v a b = w a b :=
    ite_eq_right (Finset.mem_erase.mp ha).1
  have vr (b) : ∑ a ∈ s, v a b = r.w s b := by
    rw [← Finset.add_sum_erase _ _ hx, vx, Finset.sum_congr rfl (fun a ha => ve a ha b), wr,
      sub_add_cancel]
  refine ⟨v, ?_, ?_, vr, ?_⟩
  · intro a b
    unfold v
    split
    · exact sub_nonneg.mpr (r.mono (Finset.erase_subset ..) b)
    exact wn a b
  · intro a ha
    by_cases hax : a = x
    · subst a
      simp only [vx, Finset.sum_sub_distrib, r.sum]
      rw [← Finset.add_sum_erase _ _ hx, add_sub_cancel_right]
    simpa only [v, ite_eq_right hax] using wl a (Finset.mem_erase.mpr ⟨hax, ha⟩)
  intro T c hc hc'
  let d := clip T (f x)
  let p (a : D.α) := D.w a * f a - ∑ b, v a b * g b
  have sm : ∑ a ∈ s, p a ≤ ε := by
    unfold p
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.sum_mul, vr]
    exact h.le s
  have prev : ∑ a ∈ s, (clip T (f a) - d) * p a ≤ (T - d) * ε := by
    rw [← Finset.add_sum_erase _ _ hx, show clip T (f x) = d from rfl, sub_self, zero_mul, zero_add]
    refine le_trans (le_of_eq ?_) (wb T d (min_le_left ..) ?_)
    · exact Finset.sum_congr rfl fun a ha => by simp only [p, ve a ha]
    intro a ha
    exact min_le_min_left _ (max_le_max_left _ (xmin a (Finset.mem_erase.mp ha).2))
  calc
    _ = (∑ a ∈ s, (clip T (f a) - d) * p a) + (d - c) * ∑ a ∈ s, p a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [p]; ring
    _ ≤ (T - d) * ε + (d - c) * ε :=
      add_le_add prev (mul_le_mul_of_nonneg_left sm (sub_nonneg.mpr (hc' x hx)))
    _ = _ := by ring

theorem Bound.clip (h : r.Bound f g ε) :
    ∃ c : Coupling D E, ∀ T, 0 < T →
      (c.joint.avg fun p => clip T (f p.1) * (f p.1 - g p.2)) ≤ 2*T * ε := by
  obtain ⟨w, wn, wl, wr, wb⟩ := peel h Finset.univ
  let c : Coupling D E :=
    ⟨w, wn, fun a => wl a (Finset.mem_univ _), fun b => (wr b).trans (r.univ b)⟩
  refine ⟨c, fun T hT => ?_⟩
  have low : -T ≤ T := by linarith only [hT]
  have bnd := wb T (-T) low (fun _ _ => le_min low (le_max_left ..))
  rw [show T - -T = 2*T by ring] at bnd
  calc
    _ = c.joint.avg (fun p => (Deck.clip T (f p.1) - -T) * (f p.1 - g p.2)) := by
      simp only [sub_mul (_ : ℝ) (-T), avg_sub, avg_const_mul, c.avg_left, c.avg_right,
        h.mean, sub_self, mul_zero, sub_zero]
    _ ≤ _ := by
      rw [c.avg_joint]
      refine le_trans (le_of_eq ?_) bnd
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← wl a ha, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [c]; ring

end Allocation

theorem match_of_allocation {ι : Type*}
    {l : Filter ι} {D E : ι → Deck} {f : ∀ i, (D i).α → ℝ}
    {g : ∀ i, (E i).α → ℝ}
    (mom : Moments l D f)
    (diag : Tendsto (fun i => (E i).avg (fun b => g i b ^ 2) -
      (D i).avg (fun a => f i a ^ 2)) l (𝓝 0))
    {r : ∀ i, Allocation (D i) (E i)} {err : ι → ℝ}
    (herr : Tendsto err l (𝓝 0))
    (bound : ∀ i, (r i).Bound (f i) (g i) (err i)) :
    Match l D E f g := by
  choose c hc using fun i => (bound i).clip
  exact match_of_clip mom diag c herr hc

end OAI.NumberTheory.BSD.RADCOM.C05.Deck
