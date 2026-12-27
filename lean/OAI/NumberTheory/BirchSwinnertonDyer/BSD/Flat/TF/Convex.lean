module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingImpl.CrossingImpl

/-! Joint convexity and the crossing inequality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open _root_.Filter Filter Topology Set CAT
variable [Field K]

namespace TF

/-- Real prices are jointly convex as functions of placements.
Valid for any triples satisfying metric interpolation equalities;
there need not be a geodesic structure on P. -/
theorem convex (F : TF P K) (t : Ten Q K) (x y z : Q → P)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : ∀ q, F.dist (x q) (z q) ≤ r * F.dist (x q) (y q))
    (hy : ∀ q, F.dist (z q) (y q) ≤ (1-r) * F.dist (x q) (y q)) :
    F.real (t.push z) ≤ (1-r)*F.real (t.push x) + r*F.real (t.push y) := by
  exact CrossingImpl.convex F t x y z hr hx hy

/-- Interpolation in the induced distance. -/
def Between (F : TF P K) (r : ℝ) (x y z : P) : Prop :=
  F.dist x z ≤ r * F.dist x y ∧ F.dist z y ≤ (1-r)*F.dist x y

theorem convex_of_between (F : TF P K) (t : Ten Q K) {x y z : Q → P}
    {r} (hr : r ∈ Icc (0:ℝ) 1) (h : ∀ q, F.Between r (x q) (y q) (z q)) :
    F.real (t.push z) ≤ (1-r)*F.real (t.push x) + r*F.real (t.push y) :=
  F.convex t x y z hr (fun q => (h q).1) (fun q => (h q).2)

theorem dist_convex (F : TF P K) {x y z x' y' z' : P}
    {r} (hr : r ∈ Icc (0:ℝ) 1) (h : F.Between r x y z) (h' : F.Between r x' y' z') :
    F.dist z z' ≤ (1-r)*F.dist x x' + r*F.dist y y' := by
  let f (p q : P) (i : Bool) : P := cond i p q
  have e := F.convex_of_between (Ten.wire K true false Bool)
    (x := f x x') (y := f y y') (z := f z z') hr
    (by rintro (_|_); exact h'; exact h)
  unfold dist
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by simpa [f] using e) log_two_pos.le

theorem width_convex [DecidableEq P] (F : TF P K) (s : Finset Q)
    {x y z : Q → P} {r} (hr : r ∈ Icc (0:ℝ) 1)
    (h : ∀ q, F.Between r (x q) (y q) (z q)) :
    F.width (s.image z) ≤ (1-r)*F.width (s.image x) + r*F.width (s.image y) := by
  rw [← pull_width,← pull_width,← pull_width]
  unfold width
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (F.convex_of_between _ hr h) log_two_pos.le

theorem between_half (F : TF P K) (x y z : P) :
    F.Between (1/2) x y z ↔
    F.dist x z ≤ F.dist x y / 2 ∧ F.dist z y ≤ F.dist x y / 2 := by
  unfold Between
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,one_div_mul_eq_div]

@[simp] theorem between_self (F : TF P K) (r) (p) : F.Between r p p p := by simp [Between]

theorem pull_between (F : TF P K) (f : Q → P) (r x y z) :
    (F.pull f).Between r x y z ↔ F.Between r (f x) (f y) (f z) := by simp [Between]

theorem scale_between (F : TF P K) (s) (hs : 0 < s) (r x y z) :
    (F.scale s hs).Between r x y z ↔ F.Between r x y z := by
  simp only [Between,scale_dist,mul_left_comm r s,mul_left_comm (1-r) s]
  simp [hs]

theorem isClosed_between (r : ℝ) (x y z : P) :
    IsClosed {F : TF P K | F.Between r x y z} :=
  (isClosed_le (continuous_dist ..) ((continuous_dist ..).const_mul _)).inter
    (isClosed_le (continuous_dist ..) ((continuous_dist ..).const_mul _))

namespace Realizes

section
variable [PseudoMetricSpace P] {F : TF P K} (h : F.Realizes)
include h

theorem crossing : CrossingIneq P := by
  exact CrossingImpl.crossing F h

/-- Continuity in placements. -/
theorem continuous_pull :
    Continuous (fun f : Q → P => F.pull f) := by
  refine continuous_iff_continuousAt.mpr fun f => TF.tendsto_pull tendsto_const_nhds fun q => ?_
  unfold Realizes at h
  simp_rw [h]
  simpa using (((_root_.continuous_apply q).dist (continuous_const (y := f q))).tendsto f)

theorem continuous_push (t : Ten Q K) :
    Continuous (fun f : Q → P => F.real (t.push f)) :=
  (continuous_real t).comp h.continuous_pull

end

section
variable [MetricSpace P] {F : TF P K} (h : F.Realizes)
include h

theorem between_iff (r x y z) : F.Between r x y z ↔ IsMix r x y z := by
  unfold Realizes at h
  simp only [Between,IsMix,h]

theorem convex (t : Ten Q K) {x y z : Q → P}
    {r} (hr : r ∈ Icc (0:ℝ) 1) (hm : ∀ q, IsMix r (x q) (y q) (z q)) :
    F.real (t.push z) ≤ (1-r)*F.real (t.push x) + r*F.real (t.push y) :=
  F.convex_of_between t hr (fun q => (h.between_iff ..).mpr (hm q))

theorem busemann
    (hm : ∀ {r : ℝ}, r ∈ Icc (0:ℝ) 1 → ∀ x y : P, ∃ z, IsMix r x y z) :
    Busemann P where
  exists_mix := hm
  dist_mix_mix_le hr _ _ _ _ _ _ h₁ h₂ := by
    have := F.dist_convex hr ((h.between_iff ..).mpr h₁) ((h.between_iff ..).mpr h₂)
    unfold Realizes at h
    simpa only [h] using this

variable [Busemann P]

theorem mix_le (t : Ten Q K) (x y : Q → P) {r} (hr : r ∈ Icc (0:ℝ) 1) :
    F.real (t.push fun q => mix r (x q) (y q)) ≤
      (1-r)*F.real (t.push x) + r*F.real (t.push y) :=
  h.convex t hr (fun _ => isMix_mix hr ..)

theorem mid_le (t : Ten Q K) (x y : Q → P) :
    F.real (t.push fun q => mid (x q) (y q)) ≤
      (F.real (t.push x) + F.real (t.push y))/2 :=
  (h.mix_le t x y in_half).trans (le_of_eq (by ring))

end
end Realizes
end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
