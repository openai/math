module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw

/-!
# Capacity

Unpenalized pressure with an arbitrary upper constraint. Basic properties,
including recovery of degree from large-width asymptotics.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology NNReal

namespace Deg
variable {L : Type*} [ValLat L] {D : Deg L ℝ}
variable {x y : L} {s t c : ℝ}

lemma cap_eq_H (D : Deg L ℝ) (x : L) (t : ℝ) :
    D.cap x t = (D.restrict (· ≤ x)).H (-t) := rfl

lemma cap_eq_P (D : Deg L ℝ) (x : L) (t : ℝ) :
    D.cap x t = (D.restrict (· ≤ x)).P .empty t := by
  rw [P_empty, cap_eq_H]

lemma cap_of_le (D : Deg L ℝ) (hx : ∀ y, D.Reg y → y ≤ x) (t : ℝ) :
    D.cap x t = D.H (-t) := by
  have e : D.restrict (· ≤ x) = D :=
    ext (fun y => and_iff_left_of_imp (hx y)) (fun _ => rfl)
  rw [cap_eq_H, e]

lemma cap_restrict (D : Deg L ℝ) (x y : L) :
    (D.restrict (· ≤ y)).cap x = D.cap (x ⊓ y) := by
  have e : (D.restrict (· ≤ y)).restrict (· ≤ x) = D.restrict (· ≤ x ⊓ y) :=
    ext (fun _ => by simp [and_assoc, and_comm]) (fun _ => rfl)
  funext t
  rw [cap_eq_H, e, cap_eq_H]

lemma cap_inf (D : Deg L ℝ) (hy : ∀ z, D.Reg z → z ≤ y) (x : L) :
    D.cap (x ⊓ y) = D.cap x := by
  have e : D.restrict (· ≤ y) = D :=
    ext (fun z => and_iff_left_of_imp (hy z)) (fun _ => rfl)
  rw [← cap_restrict, e]

lemma Same.cap {E : Deg L ℝ} (h : D.Same E) (x : L) (t : ℝ) :
    D.cap x t = E.cap x t := by
  rw [cap_eq_H, cap_eq_H, (h.restrict _).H]

lemma cap_shift (D : Deg L ℝ) (u : ℝ) (x : L) (t : ℝ) :
    (D.shift u).cap x t = D.cap x (t+u) := by
  rw [cap_eq_P, cap_eq_P]
  exact P_shift (D.restrict (· ≤ x)) .empty u t

variable [OrderBot L] [LenZero L]

section Basic
variable [TopologicalSpace L]

namespace Good
variable (h : D.Good)
include h

omit [LenZero L] in
lemma cap_feasible (x : L) : (D.restrict (· ≤ x)).Feasible :=
  h.feasible.restrict ⟨_, h.bot, bot_le⟩

lemma cap_le_iff :
    D.cap x t ≤ c ↔ ∀ y, D.Reg y → y ≤ x → D.deg y + t * len y ≤ c := by
  rw [cap_eq_H, (h.cap_feasible x).H_le_iff]
  simp [score]

lemma lt_cap_iff :
    c < D.cap x t ↔ ∃ y, D.Reg y ∧ y ≤ x ∧ c < D.deg y + t * len y := by
  rw [← not_le, h.cap_le_iff]
  push Not
  rfl

lemma le_cap (hy : D.Reg y) (l : y ≤ x) (t : ℝ) :
    D.deg y + t * len y ≤ D.cap x t :=
  h.cap_le_iff.mp le_rfl y hy l

lemma deg_le_cap (hx : D.Reg x) (t : ℝ) :
    D.deg x ≤ D.cap x t - t * len x :=
  le_sub_iff_add_le.mpr (h.le_cap hx le_rfl t)

lemma cap_nonneg (x : L) (t : ℝ) : 0 ≤ D.cap x t := by
  simpa [h.deg_bot, LenZero.len_bot] using h.le_cap h.bot (bot_le (a := x)) t

lemma cap_bot (t : ℝ) : D.cap ⊥ t = 0 := by
  apply le_antisymm _ (h.cap_nonneg _ _)
  rw [h.cap_le_iff]
  intro y _ hy
  simp [le_bot_iff.mp hy,h.deg_bot,LenZero.len_bot]

lemma cap_le_H (x : L) (t : ℝ) : D.cap x t ≤ D.H (-t) := by
  rw [h.cap_le_iff]
  intro y hy _
  simpa [score] using h.score_le_H (-t) hy

lemma cap_mono (l : x ≤ y) (t : ℝ) :
    D.cap x t ≤ D.cap y t :=
  h.cap_le_iff.mpr fun _ hz hl => h.le_cap hz (hl.trans l) t

lemma monotone_cap (x : L) : Monotone (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).monotone_P .empty

lemma convexOn_cap (x : L) : ConvexOn ℝ univ (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).convexOn_P .empty

lemma lipschitz_cap (x : L) : LipschitzWith (len x).toNNReal (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).lipschitz_P .empty fun _ hy => hy.2

lemma continuous_cap (x : L) : Continuous (D.cap x) :=
  (h.lipschitz_cap x).continuous

lemma abs_sub_cap (x : L) (s t : ℝ) :
    |D.cap x s - D.cap x t| ≤ |s-t| * len x := by
  rw [mul_comm]
  have hx : 0 ≤ len x := LenZero.len_bot (L := L) ▸ len_mono bot_le
  simpa only [Real.dist_eq,Real.coe_toNNReal _ hx]
    using (h.lipschitz_cap x).dist_le_mul s t

lemma antitone_sub_cap (x : L) : Antitone (fun t => D.cap x t - t * len x) := by
  intro s t l
  have := (le_abs_self _).trans (h.abs_sub_cap x t s)
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at this
  linarith

lemma add_cap_le_iff :
    D.cap x s + D.cap y t ≤ c ↔
      ∀ a, D.Reg a → a ≤ x → ∀ b, D.Reg b → b ≤ y →
      (D.deg a + s * len a) + (D.deg b + t * len b) ≤ c := by
  rw [← le_sub_iff_add_le, h.cap_le_iff]
  simp_rw [le_sub_comm (c := D.cap y t), h.cap_le_iff, le_sub_iff_add_le']

lemma cap_sort (x y : L) (l : s ≤ t) :
    D.cap x s + D.cap y t ≤ D.cap (x ⊓ y) s + D.cap (x ⊔ y) t := by
  rw [h.add_cap_le_iff]
  intro a ha la b hb lb
  apply le_trans _ (add_le_add (h.le_cap (h.inf ha hb) (inf_le_inf la lb) _)
    (h.le_cap (h.sup ha hb) (sup_le_sup la lb) _))
  have h' := h.sortable.sort hb ha (-t) (-s)
  rw [inf_comm b, sup_comm b] at h'
  unfold score at h'
  have : 0 ≤ (-s - -t) * gap a b :=
    mul_nonneg (by linarith) (gap_nonneg _ _)
  linarith

lemma monotone_cap_sub (l : x ≤ y) : Monotone (fun t => D.cap y t - D.cap x t) := by
  intro s t lst
  have h' := h.cap_sort y x lst
  rw [inf_eq_right.mpr l,sup_eq_left.mpr l] at h'
  linarith

lemma cap_sub_le_pin (x : L) (t s : ℝ) :
    D.cap x t - t * len x ≤ -D.pinCost x t s := by
  rw [sub_le_iff_le_add,h.cap_le_iff]
  intro y hy l
  have := h.feasible.pinCost_le x t s hy
  rw [gap_of_ge l,gap_of_le l] at this
  linarith

end Good

omit [LenZero L] in
lemma FullOn.cap (h : D.FullOn x) (t : ℝ) :
    D.cap x t = D.H (-t) := D.cap_of_le (fun _ => h.le) t

end Basic

namespace Good

section Recovery
variable [PseudoMetricSpace L] [DistRank L] (h : D.Good)
include h

lemma tendsto_cap_sub (hx : D.Reg x) :
    Tendsto (fun t => D.cap x t - t * len x) atTop (𝓝 (D.deg x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (h.deg_le_cap hx) (fun t => h.cap_sub_le_pin x t t)
  simpa using (h.tendsto_pinCost_diag hx).neg

lemma tendsto_cap_sub_atBot (hx : ¬ D.Reg x) :
    Tendsto (fun t => D.cap x t - t * len x) atTop atBot :=
  tendsto_atBot_mono (fun t => h.cap_sub_le_pin x t t)
    (tendsto_neg_atTop_atBot.comp (h.closedLaw.tendsto_pinCost_atTop hx tendsto_id tendsto_id))

lemma tendsto_cap_sub_iff :
    Tendsto (fun t => D.cap x t - t * len x) atTop (𝓝 c) ↔ D.Reg x ∧ D.deg x = c := by
  constructor
  · intro k
    by_cases hx : D.Reg x
    · exact ⟨hx,tendsto_nhds_unique (h.tendsto_cap_sub hx) k⟩
    · exact (not_tendsto_atBot_of_tendsto_nhds k (h.tendsto_cap_sub_atBot hx)).elim
  · rintro ⟨hx,rfl⟩
    exact h.tendsto_cap_sub hx

lemma le_cap_sub_iff :
    (∀ t, 0 ≤ t → c ≤ D.cap x t - t * len x) ↔ D.Reg x ∧ c ≤ D.deg x := by
  constructor
  · intro k
    have k' := (eventually_ge_atTop (0 : ℝ)).mono k
    by_cases hx : D.Reg x
    · exact ⟨hx,ge_of_tendsto (h.tendsto_cap_sub hx) k'⟩
    · obtain ⟨_,hg,hl⟩ := (k'.and
        ((h.tendsto_cap_sub_atBot hx).eventually (eventually_lt_atBot c))).exists
      exact (hl.not_ge hg).elim
  · exact fun ⟨hx,le⟩ t _ => le.trans (h.deg_le_cap hx t)

end Recovery

open scoped DistRank
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable (h : D.Good)
include h

lemma exists_cap (x : L) (t : ℝ) :
    ∃ y, D.Reg y ∧ y ≤ x ∧ D.deg y + t * len y = D.cap x t := by
  obtain ⟨⟨hy,l⟩,e⟩ := (h.restrict_le x).hi_opt (-t)
  exact ⟨_,hy,l,by simpa [cap_eq_H,score] using e⟩

end Good
end Deg

namespace Coh
variable {W : Coh} {A : W.C.Ob} {x y : W.G.Cut} {s t c : ℝ}

namespace Bundle
variable [W.Metric] (h : W.Bundle A)
include h

lemma cap_le_iff :
    W.cap A x t ≤ c ↔ ∀ y, W.Reg A y → y ≤ x → W.deg A y + t * len y ≤ c :=
  h.good.cap_le_iff

lemma lt_cap_iff :
    c < W.cap A x t ↔ ∃ y, W.Reg A y ∧ y ≤ x ∧ c < W.deg A y + t * len y :=
  h.good.lt_cap_iff

lemma le_cap (hy : W.Reg A y) (l : y ≤ x) (t : ℝ) :
    W.deg A y + t * len y ≤ W.cap A x t :=
  h.good.le_cap hy l t

lemma deg_le_cap (hx : W.Reg A x) (t : ℝ) :
    W.deg A x ≤ W.cap A x t - t * len x :=
  h.good.deg_le_cap hx t

lemma cap_nonneg (x : W.G.Cut) (t : ℝ) : 0 ≤ W.cap A x t :=
  h.good.cap_nonneg x t

lemma cap_bot (t : ℝ) : W.cap A ⊥ t = 0 :=
  h.good.cap_bot t

lemma cap_le_H (x : W.G.Cut) (t : ℝ) : W.cap A x t ≤ (W.D A).H (-t) :=
  h.good.cap_le_H x t

lemma cap_mono (l : x ≤ y) (t : ℝ) :
    W.cap A x t ≤ W.cap A y t :=
  h.good.cap_mono l t

lemma monotone_cap (x : W.G.Cut) : Monotone (W.cap A x) :=
  h.good.monotone_cap x

lemma convexOn_cap (x : W.G.Cut) : ConvexOn ℝ univ (W.cap A x) :=
  h.good.convexOn_cap x

lemma lipschitz_cap (x : W.G.Cut) : LipschitzWith (len x).toNNReal (W.cap A x) :=
  h.good.lipschitz_cap x

lemma continuous_cap (x : W.G.Cut) : Continuous (W.cap A x) :=
  h.good.continuous_cap x

lemma abs_sub_cap (x : W.G.Cut) (s t : ℝ) :
    |W.cap A x s - W.cap A x t| ≤ |s-t| * len x :=
  h.good.abs_sub_cap x s t

lemma antitone_sub_cap (x : W.G.Cut) : Antitone (fun t => W.cap A x t - t * len x) :=
  h.good.antitone_sub_cap x

lemma add_cap_le_iff :
    W.cap A x s + W.cap A y t ≤ c ↔
      ∀ a, W.Reg A a → a ≤ x → ∀ b, W.Reg A b → b ≤ y →
      (W.deg A a + s * len a) + (W.deg A b + t * len b) ≤ c :=
  h.good.add_cap_le_iff

lemma cap_sort (x y : W.G.Cut) (l : s ≤ t) :
    W.cap A x s + W.cap A y t ≤ W.cap A (x ⊓ y) s + W.cap A (x ⊔ y) t :=
  h.good.cap_sort x y l

lemma monotone_cap_sub (l : x ≤ y) : Monotone (fun t => W.cap A y t - W.cap A x t) :=
  h.good.monotone_cap_sub l

lemma tendsto_cap_sub (hx : W.Reg A x) :
    Tendsto (fun t => W.cap A x t - t * len x) atTop (𝓝 (W.deg A x)) :=
  h.good.tendsto_cap_sub hx

lemma tendsto_cap_sub_atBot (hx : ¬ W.Reg A x) :
    Tendsto (fun t => W.cap A x t - t * len x) atTop atBot :=
  h.good.tendsto_cap_sub_atBot hx

lemma tendsto_cap_sub_iff :
    Tendsto (fun t => W.cap A x t - t * len x) atTop (𝓝 c) ↔ W.Reg A x ∧ W.deg A x = c :=
  h.good.tendsto_cap_sub_iff

lemma le_cap_sub_iff :
    (∀ t, 0 ≤ t → c ≤ W.cap A x t - t * len x) ↔ W.Reg A x ∧ c ≤ W.deg A x :=
  h.good.le_cap_sub_iff

lemma exists_cap (x : W.G.Cut) (t : ℝ) :
    ∃ y, W.Reg A y ∧ y ≤ x ∧ W.deg A y + t * len y = W.cap A x t :=
  h.good.exists_cap x t

lemma cap_full (t : ℝ) :
    W.cap A (W.η.ob A).full t = (W.D A).H (-t) :=
  h.fullOn.cap t

end Bundle

lemma cap_inf_full (W : Coh) (A : W.C.Ob) (x : W.G.Cut) :
    W.cap A (x ⊓ (W.η.ob A).full) = W.cap A x :=
  (W.D A).cap_inf (fun _ hx => (show W.Reg _ _ from hx).le) x

variable [W.Metric]

lemma Reg.le_cap (hx : W.Reg A x) (l : x ≤ y) (t : ℝ) :
    W.deg A x + t * len x ≤ W.cap A y t :=
  hx.bundle.le_cap hx l t

namespace Neutral
variable (h : W.Neutral A)
include h

lemma cap_nonpos (x : W.G.Cut) (ht : t ≤ 0) : W.cap A x t = 0 :=
  le_antisymm (h.bundle.cap_le_iff.mpr fun y hy _ =>
    add_nonpos (h.le hy) (mul_nonpos_of_nonpos_of_nonneg ht y.len_nonneg))
    (h.bundle.cap_nonneg x t)

lemma cap_zero (x : W.G.Cut) : W.cap A x 0 = 0 := h.cap_nonpos x le_rfl

lemma cap_le_mul (x : W.G.Cut) (ht : 0 ≤ t) :
    W.cap A x t ≤ t * len x :=
  h.bundle.cap_le_iff.mpr fun _ hy l =>
    (add_le_of_nonpos_left (h.le hy)).trans (mul_le_mul_of_nonneg_left (len_mono l) ht)

lemma cap_le (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ max t 0 * len x :=
  (h.bundle.monotone_cap x (le_max_left t 0)).trans (h.cap_le_mul x (le_max_right _ _))

end Neutral
end Coh
end OAI.NumberTheory.BSD.RADCOM
