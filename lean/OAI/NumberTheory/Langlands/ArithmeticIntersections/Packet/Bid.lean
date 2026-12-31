module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import Mathlib.Analysis.Convex.Function

/-!
# Optimizing the bill
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace MinObjective

open scoped ENNReal

variable {L : Type*} [Lattice L] [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L]

theorem least_above {f : L → ℝ≥0∞} (h : MinObjective f) {a b : L} (e : a ≤ b)
    (k : ∀ x, f (x ⊓ b) ≤ f x) :
    ∃ x, IsLeast {x | a ≤ x ∧ f x = ⨅ y, ⨅ (_ : a ≤ y), f y} x := by
  have E : (⨅ y, ⨅ (_ : a ≤ y), f y) = ⨅ y : RankIcc e, f y.val := by
    refine le_antisymm (le_iInf fun y => iInf₂_le y.val y.lower)
      (le_iInf₂ fun x ex => iInf_le_of_le ⟨x ⊓ b, le_inf ex e, inf_le_right⟩ (k x))
  rw [E]
  obtain ⟨u, hu⟩ := (h.icc e).exists_least
  refine ⟨u.val, ⟨u.lower, hu.1⟩, ?_⟩
  rintro x ⟨ex, hx⟩
  let v : RankIcc e := ⟨x ⊓ b, le_inf ex e, inf_le_right⟩
  have ev : u ≤ v := hu.2 (le_antisymm ((k x).trans hx.le) (iInf_le _ v))
  exact (show u.val ≤ x ⊓ b from ev).trans inf_le_left

end MinObjective

namespace Space.Gauge

open _root_.Filter
open scoped ENNReal Topology

variable {S : Space} (h : S.Gauge)
variable {a b d : ℝ} {X Y W B : Cut S}

theorem bid_nonneg : 0 ≤ h.bid d X := ENNReal.toReal_nonneg

theorem ofReal_bid :
    ENNReal.ofReal (h.bid d X) = ⨅ W, ⨅ (_ : X ≤ W), h.bill d W := by
  apply ENNReal.ofReal_toReal
  refine ((iInf₂_le _ (Cut.le_axis.mpr X.in_keys)).trans_lt ?_).ne
  simp [bill]

theorem bid_le_bill (d) (e : X ≤ W) : ENNReal.ofReal (h.bid d X) ≤ h.bill d W := by
  rw [ofReal_bid]
  exact iInf₂_le W e

theorem le_bid {z : ℝ} (k : ∀ W, X ≤ W → ENNReal.ofReal z ≤ h.bill d W) :
    z ≤ h.bid d X := by
  rw [← ENNReal.ofReal_le_ofReal_iff h.bid_nonneg, ofReal_bid]
  exact le_iInf₂ k

theorem bid_mono (d : ℝ) : Monotone (h.bid d) :=
  fun _ _ e => h.le_bid fun _ k => h.bid_le_bill d (e.trans k)

@[simp] theorem bid_smul (g : Sym) (d) (X : Cut S) :
    h.bid d (g • X) = h.bid d X := by
  unfold bid
  rw [← (MulAction.toPerm g (β := Cut S)).iInf_comp]
  simp

@[simp] theorem bid_zero (X : Cut S) : h.bid 0 X = 0 := by
  refine le_antisymm (ENNReal.ofReal_eq_zero.mp ?_) h.bid_nonneg
  apply nonpos_iff_eq_zero.mp
  simpa [bill] using h.bid_le_bill 0 (Cut.le_axis.mpr X.in_keys)

variable (hd : 0 ≤ d)
include hd

theorem rank_le_bid (X : Cut S) : d * X.rk ≤ h.bid d X :=
  h.le_bid fun _ e =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Cut.rk_mono e) hd)).trans le_add_self

theorem bid_le (e : X ≤ W) (f : h.cut W ≠ ∞) :
    h.bid d X ≤ (h.cut W).toReal + d * W.rk := by
  have s := h.bid_le_bill d e
  rw [bill, ← ENNReal.ofReal_toReal f,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hd W.rk_nonneg)] at s
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hd W.rk_nonneg))).mp s

theorem bid_flat (x : h.Flat X) : h.bid d X = d * X.rk := by
  have e := h.bid_le hd (le_refl X) (by simp [x.eq])
  exact le_antisymm (by simpa [x.eq] using e) (h.rank_le_bid hd X)

/-- A support- and flat-bound-preserving optimizer. -/
structure Best (d : ℝ) (X W : Cut S) : Prop where
  le : X ≤ W
  bill : h.bill d W = ENNReal.ofReal (h.bid d X)
  supports {s} : Supports s X → Supports s W
  bound {B : Cut S} : h.Flat B → X ≤ B → W ≤ B

theorem bid_least (X : Cut S) :
    ∃ W, IsLeast {W | X ≤ W ∧ h.bill d W = ENNReal.ofReal (h.bid d X)} W := by
  rw [ofReal_bid]
  exact (h.bill_objective hd).least_above (Cut.le_axis.mpr X.in_keys)
    (h.bill_inf hd (h.flat_axis _))

theorem best_exists (X : Cut S) : ∃ W, h.Best d X W := by
  obtain ⟨W, k⟩ := h.bid_least hd X
  refine ⟨W, k.1.1, k.1.2, ?_, ?_⟩
  · intro s hs
    apply supports_least _ k
    intro g hg U e
    rwa [← hs g hg, Cut.smul_le_smul, bill_smul, bid_smul]
  · intro B f x
    have le := le_inf k.1.1 x
    exact (k.2 ⟨le, le_antisymm ((h.bill_inf hd f W).trans k.1.2.le)
      (h.bid_le_bill d le)⟩).trans inf_le_right

namespace Best

variable {h}
omit hd in
theorem finite (k : h.Best d X W) : h.cut W ≠ ∞ :=
  ((h.cut_le_bill.trans k.bill.le).trans_lt ENNReal.ofReal_lt_top).ne

theorem bid (k : h.Best d X W) : h.bid d X = (h.cut W).toReal + d * W.rk := by
  rw [← ENNReal.toReal_ofReal h.bid_nonneg, ← k.bill, Space.Gauge.bill,
    ENNReal.toReal_add k.finite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hd W.rk_nonneg)]

theorem tangent (k : h.Best d X W) (ha : 0 ≤ a) :
    h.bid a X ≤ h.bid d X + (a - d) * W.rk := by
  rw [k.bid hd]
  exact (h.bid_le ha k.le k.finite).trans (by apply le_of_eq; ring)

end Best

theorem bid_submod (X Y : Cut S) :
    h.bid d (X ⊔ Y) + h.bid d (X ⊓ Y) ≤ h.bid d X + h.bid d Y := by
  obtain ⟨U, u⟩ := h.best_exists hd X
  obtain ⟨V, v⟩ := h.best_exists hd Y
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg h.bid_nonneg h.bid_nonneg),
    ENNReal.ofReal_add h.bid_nonneg h.bid_nonneg,
    ENNReal.ofReal_add h.bid_nonneg h.bid_nonneg, ← u.bill, ← v.bill]
  exact (add_le_add (h.bid_le_bill d (sup_le_sup u.le v.le))
    (h.bid_le_bill d (inf_le_inf u.le v.le))).trans ((h.bill_objective hd).submod U V)

theorem bid_gain (e : d ≤ a) (X : Cut S) :
    (a - d) * X.rk ≤ h.bid a X - h.bid d X := by
  obtain ⟨W, k⟩ := h.best_exists (hd.trans e) X
  refine (mul_le_mul_of_nonneg_left (Cut.rk_mono k.le) (sub_nonneg.mpr e)).trans ?_
  linarith [k.tangent (hd.trans e) hd]

theorem bid_gain_le (e : d ≤ a) (f : h.Flat B) (x : X ≤ B) :
    h.bid a X - h.bid d X ≤ (a - d) * B.rk := by
  obtain ⟨W, k⟩ := h.best_exists hd X
  exact (sub_le_iff_le_add'.mpr (k.tangent hd (hd.trans e))).trans
    (mul_le_mul_of_nonneg_left (Cut.rk_mono (k.bound f x)) (sub_nonneg.mpr e))

omit hd

theorem concaveOn_bid (X : Cut S) : ConcaveOn ℝ (Set.Ici 0) (fun d => h.bid d X) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro a ha b hb c f hc hf e
  simp only [smul_eq_mul]
  obtain ⟨W, k⟩ := h.best_exists (add_nonneg (mul_nonneg hc ha) (mul_nonneg hf hb)) X
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.bid_le ha k.le k.finite) hc)
    (mul_le_mul_of_nonneg_left (h.bid_le hb k.le k.finite) hf)).trans ?_
  rw [k.bid (add_nonneg (mul_nonneg hc ha) (mul_nonneg hf hb))]
  rw [mul_add, mul_add f, add_add_add_comm, ← add_mul, e, one_mul, add_mul]
  simp only [mul_assoc, le_refl]

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
