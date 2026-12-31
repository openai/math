module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Penalty
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Softened height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

open _root_.Filter
open scoped ENNReal Topology

variable {S : Space} (h : S.Gauge)
variable {a b d : ℝ} {X Y W B : Cut S}

theorem soft_nonneg : 0 ≤ h.soft a b X := ENNReal.toReal_nonneg

theorem ofReal_soft :
    ENNReal.ofReal (h.soft a b X) = ⨅ W, h.penalty a b X W := by
  apply ENNReal.ofReal_toReal
  refine ((iInf_le _ ⊥).trans_lt ?_).ne
  simp [penalty]

theorem soft_le_penalty (a b : ℝ) (X W : Cut S) :
    ENNReal.ofReal (h.soft a b X) ≤ h.penalty a b X W := by
  rw [ofReal_soft]
  exact iInf_le _ W

theorem soft_le (a b : ℝ) (X : Cut S) : ENNReal.ofReal (h.soft a b X) ≤ h.cut X := by
  simpa using h.soft_le_penalty a b X X

theorem soft_flat (k : h.Flat X) : h.soft a b X = 0 :=
  le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp ((h.soft_le ..).trans k.eq.le)))
    h.soft_nonneg

theorem soft_mono {a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (X : Cut S) :
    h.soft a b X ≤ h.soft a' b' X := by
  rw [← ENNReal.ofReal_le_ofReal_iff h.soft_nonneg, ofReal_soft, ofReal_soft]
  exact iInf_mono fun W => add_le_add le_rfl (ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_right ha (W.gap_nonneg X))
    (mul_le_mul_of_nonneg_right hb (X.gap_nonneg W))))

theorem supports_least {s : Set Wire} {P : Cut S → Prop}
    (k : ∀ g : Sym, (∀ w ∈ s, g • w = w) → ∀ W, P W → P (g • W)) (l : IsLeast {W | P W} X) :
    Supports s X := by
  intro g hg
  have f := l.2 (k g hg _ l.1)
  exact (Cut.eq_of_le_of_rk_ge f (by simp)).symm

@[simp] theorem soft_smul (g : Sym) (a b) (X : Cut S) :
    h.soft a b (g • X) = h.soft a b X := by
  unfold soft
  rw [← (MulAction.toPerm g (β := Cut S)).iInf_comp]
  simp

variable (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem soft_least (X : Cut S) :
    ∃ W, IsLeast {W | h.penalty a b X W = ENNReal.ofReal (h.soft a b X)} W := by
  rw [ofReal_soft]
  exact (h.penalty_objective ha hb X).least_trunc _
    (h.penalty_inf ha hb (h.flat_axis X.keys) (Cut.le_axis.mpr X.in_keys))

/-- Optimizer inheriting all supports, within every flat upper bound. -/
theorem soft_exists (X : Cut S) :
    ∃ W, h.penalty a b X W = ENNReal.ofReal (h.soft a b X) ∧
      (∀ s, Supports s X → Supports s W) ∧ (∀ B, h.Flat B → X ≤ B → W ≤ B) := by
  obtain ⟨W, k⟩ := h.soft_least ha hb X
  refine ⟨W, k.1, ?_, ?_⟩
  · intro s hs
    apply supports_least _ k
    intro g hg U eq
    rwa [← hs g hg, penalty_smul, soft_smul]
  · intro B f e
    exact (k.2 (le_antisymm ((h.penalty_inf ha hb f e W).trans k.1.le) (h.soft_le_penalty ..))).trans inf_le_right


theorem soft_submod (X Y : Cut S) :
    h.soft a b (X ⊔ Y) + h.soft a b (X ⊓ Y) ≤ h.soft a b X + h.soft a b Y := by
  obtain ⟨U, u, _⟩ := h.soft_exists ha hb X
  obtain ⟨V, v, _⟩ := h.soft_exists ha hb Y
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg h.soft_nonneg h.soft_nonneg),
    ENNReal.ofReal_add h.soft_nonneg h.soft_nonneg,
    ENNReal.ofReal_add h.soft_nonneg h.soft_nonneg, ← u, ← v]
  exact (add_le_add (h.soft_le_penalty ..) (h.soft_le_penalty ..)).trans
    (h.penalty_submod ha hb X Y U V)

theorem soft_image_le {R : Cut S} (k : h.Flat R) (X : Cut S) :
    h.soft a b (R.image X) ≤ h.soft a b X := by
  obtain ⟨W, w, _⟩ := h.soft_exists ha hb X
  rw [← ENNReal.ofReal_le_ofReal_iff h.soft_nonneg, ← w]
  exact (h.soft_le_penalty ..).trans (h.penalty_image ha hb k ..)

theorem soft_drift (X Y : Cut S) :
    h.soft a b X ≤ h.soft a b Y + drift a b X Y := by
  obtain ⟨W, w, _⟩ := h.soft_exists ha hb Y
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg h.soft_nonneg (drift_nonneg ha hb ..)),
    ENNReal.ofReal_add h.soft_nonneg (drift_nonneg ha hb ..), ← w, penalty_def, add_assoc]
  apply (h.soft_le_penalty a b X W).trans
  rw [penalty_def, add_comm _ (ENNReal.ofReal (drift a b X Y))]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal (drift_triangle ha hb ..)).trans ENNReal.ofReal_add_le)

theorem soft_sup_le (X Y : Cut S) :
    h.soft a b (X ⊔ Y) ≤ h.soft a b X + h.soft a b Y :=
  (le_add_of_nonneg_right h.soft_nonneg).trans (h.soft_submod ha hb X Y)

theorem soft_inf_le (X Y : Cut S) :
    h.soft a b (X ⊓ Y) ≤ h.soft a b X + h.soft a b Y :=
  (le_add_of_nonneg_left h.soft_nonneg).trans (h.soft_submod ha hb X Y)

/-- Softening adds across a split. -/
theorem soft_sup {B C : Cut S} (b' : h.Flat B) (c : h.Flat C) (d : Disjoint B C)
    (x : X ≤ B) (y : Y ≤ C) :
    h.soft a b (X ⊔ Y) = h.soft a b X + h.soft a b Y := by
  refine le_antisymm (h.soft_sup_le ha hb _ _) ?_
  have e : (X ⊔ Y) ⊓ B = X := by
    rw [sup_inf_assoc_of_le Y x, (d.symm.mono_left y).eq_bot, sup_bot_eq]
  have f : ((X ⊔ Y) ⊔ B) ⊓ C = Y := by
    rw [sup_comm X Y, sup_assoc, sup_eq_right.mpr x,
      sup_inf_assoc_of_le B y, d.eq_bot, sup_bot_eq]
  have g := h.soft_inf_le ha hb ((X ⊔ Y) ⊔ B) C
  rw [f, h.soft_flat c, add_zero] at g
  have k := h.soft_submod ha hb (X ⊔ Y) B
  rw [e, h.soft_flat b', add_zero] at k
  rw [add_comm]
  exact (add_le_add g le_rfl).trans k

omit ha hb in
theorem drift_le {c : ℝ} (ac : a ≤ c) (bc : b ≤ c) (X Y : Cut S) :
    drift a b X Y ≤ c * dist X Y := by
  rw [Cut.dist_eq_gap, add_comm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ac (Y.gap_nonneg X))
    (mul_le_mul_of_nonneg_right bc (X.gap_nonneg Y))

theorem soft_abs_sub {c : ℝ} (ac : a ≤ c) (bc : b ≤ c) (X Y : Cut S) :
    |h.soft a b X - h.soft a b Y| ≤ c * dist X Y :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_iff_le_add'.mpr (h.soft_drift ha hb X Y)).trans (drift_le ac bc X Y),
      by rw [dist_comm]
         exact (sub_le_iff_le_add'.mpr (h.soft_drift ha hb Y X)).trans (drift_le ac bc Y X)⟩

theorem soft_lipschitz : LipschitzWith (Real.toNNReal (max a b)) (h.soft a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq, Real.coe_toNNReal _ (ha.trans (le_max_left ..))]
  exact h.soft_abs_sub ha hb (le_max_left ..) (le_max_right ..) X Y

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
