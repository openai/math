module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Tagging one turn

Helper for drawing windows along cyclic pencils. Simple two-sheet
template in an angular coordinate measured in turns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Turn

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

def raw (b : Bool) (x : ℝ) : ℝ :=
  let y := 4*x + (if b then 1 else -1)
  Real.smoothTransition (2-y) * Real.smoothTransition (2+y)

variable [Zoom]

def val (b : Bool) (x : K) : K :=
  let y := 4*x + (if b then 1 else -1)
  K.smoothTransition (2-y) * K.smoothTransition (2+y)

lemma models {b} : Models (val b) (raw b) := by
  intro x _ x₀ hx
  have h : Reads (4*x + (if b then 1 else -1)) (4*x₀ + (if b then 1 else -1)) := by
    refine ((Reads.ofNat _).mul hx).add ?_
    cases b
    · exact Reads.one.neg
    · exact Reads.one
  exact ((Reads.ofNat _).sub h).smoothTransition.mul ((Reads.ofNat _).add h).smoothTransition

lemma lifts (b) : Lifts (val b) :=
  models.lifts

lemma range (b x) : val b x ∈ Set.Icc (0 : K) 1 :=
  ⟨mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans
      (K.smoothTransition.le_one _)⟩

lemma inner {b x} (h : |4*x + (if b then 1 else -1)| ≤ (1 : K)) : val b x = 1 := by
  cases abs_le.mp h
  simp only [val]
  rw [K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma cover (x : K) : ∃ b k, IntK k ∧ val b (x+k) = 1 := by
  obtain ⟨k,hk,h⟩ := IntK.exists_nearest x
  obtain ⟨_,_⟩ := abs_le.mp h
  rcases le_total x k with e|e
  · refine ⟨true,-k,hk.neg,inner ?_⟩
    simp only [↓reduceIte, abs_le]; constructor <;> linarith
  · refine ⟨false,-k,hk.neg,inner ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, abs_le]; constructor <;> linarith

lemma outer {b x} (h : (0 : K) < val b x) : |4*x + (if b then 1 else -1)| < (2 : K) := by
  simp only [val] at h
  rw [abs_lt]
  constructor
  · by_contra! e
    rw [K.smoothTransition.zero_of_nonpos (show 2+_ ≤ 0 from by linarith), mul_zero] at h
    exact lt_irrefl _ h
  · by_contra! e
    rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e), zero_mul] at h
    exact lt_irrefl _ h

lemma size {b x} (h : (0 : K) < val b x) : |x| ≤ (1 : K) := by
  have hm := abs_lt.mp (outer h)
  rw [abs_le]
  split at hm <;> constructor <;> linarith

lemma unique {b x y} (hx : (0 : K) < val b x) (hy : 0 < val b y) (h : IntK (y-x)) :
    x = y := by
  have ha := abs_lt.mp (outer hx)
  have hb := abs_lt.mp (outer hy)
  rcases lt_trichotomy (y-x) 0 with e | e | e
  · linarith [h.add_one_le IntK.zero e]
  · exact (sub_eq_zero.mp e).symm
  · linarith [IntK.zero.add_one_le h e]

lemma hol [ElemTheory] (b x) : Hol (val b) (disc 0 (x:K)) := by
  intro g hg hs
  let y := fun t => 4*g t + (if b then 1 else -1)
  have hy : Arc y := ((Arc.const _).mul hg).add (Arc.const _)
  have py : ∀ t ∈ delta, Price 0 (y t - y 0) := by
    intro t ht
    have hh : ∀ u ∈ delta, High 0 (g u - x) := fun _ h => hs h
    simp only [y, add_sub_add_right_eq_sub, ← mul_sub]
    have he := ((hh t ht).sub (hh 0 zero_mem_delta)).price
    rw [sub_sub_sub_cancel_right] at he
    simpa using (Price.ofNat 4).mul he
  refine (((Arc.const _).sub hy).smoothTransition ?_).mul
    (((Arc.const _).add hy).smoothTransition ?_)
  · intro t ht
    simpa using (py t ht).neg
  · intro t ht
    simpa using py t ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Turn
