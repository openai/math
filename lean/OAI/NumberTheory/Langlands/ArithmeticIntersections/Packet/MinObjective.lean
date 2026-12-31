module

public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.Supermodular.Penalty
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Minimizing extended-nonnegative costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology ENNReal

variable {L : Type*} [Lattice L]

/-- Lower semicontinuous submodular objective. -/
structure MinObjective [TopologicalSpace L] (f : L → ℝ≥0∞) : Prop where
  lsc : LowerSemicontinuous f
  submod (x y) : f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

namespace MinObjective

private def d (x : ℝ≥0∞) : EReal := -(x : EReal)

private theorem d_add (x y : ℝ≥0∞) : d (x + y) = d x + d y := by
  rw [d, EReal.coe_ennreal_add, EReal.neg_add (.inl (by simp)) (.inr (by simp))]
  rfl

private theorem d_mul {a : ℝ} (ha : 0 ≤ a) (x : ℝ≥0∞) :
    d (ENNReal.ofReal a * x) = (a : EReal) * d x := by
  simp [d, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, ha]

private theorem d_le {x y : ℝ≥0∞} : d x ≤ d y ↔ y ≤ x := by simp [d]

private theorem d_inj {x y : ℝ≥0∞} : d x = d y ↔ x = y := by simp [d]

private theorem d_nonpos (x) : d x ≤ 0 := by simp [d]; positivity

private theorem d_surj {y : EReal} (h : y ≤ 0) : ∃ x, d x = y :=
  ⟨(-y).toENNReal, by rw [d, EReal.coe_toENNReal (by simpa), neg_neg]⟩

private theorem d_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    d (⨅ i, f i) = ⨆ i, d (f i) := by
  apply le_antisymm _ (iSup_le fun i => d_le.mpr (iInf_le f i))
  obtain ⟨x, hx⟩ := d_surj (iSup_le (f := fun i => d (f i)) fun i => d_nonpos _)
  rw [← hx, d_le]
  exact le_iInf fun i => d_le.mp (by rw [hx]; exact le_iSup (fun i => d (f i)) _)

variable {f g : L → ℝ≥0∞}

section Topological

variable [TopologicalSpace L]

theorem add (h : MinObjective f) (k : MinObjective g) :
    MinObjective (fun x => f x + g x) where
  lsc := h.lsc.add k.lsc
  submod x y := by
    rw [add_add_add_comm]
    refine (add_le_add (h.submod x y) (k.submod x y)).trans ?_
    exact (add_add_add_comm ..).le

private theorem usc (h : MinObjective f) : UpperSemicontinuous (fun x => d (f x)) := by
  intro x y he
  rcases le_or_gt y 0 with hy|hy
  · obtain ⟨z, rfl⟩ := d_surj hy
    change d (f x) < d z at he
    rw [← not_le, d_le, not_le] at he
    filter_upwards [h.lsc x z he] with w hw
    rwa [← not_le, d_le, not_le]
  · exact .of_forall fun _ => (d_nonpos _).trans_lt hy

private theorem super (h : MinObjective f) : Supermodular (fun x => d (f x)) := by
  intro x y
  rw [← d_add, ← d_add, d_le]
  exact h.submod x y

end Topological

omit [Lattice L] in
private theorem bdd (f : L → ℝ≥0∞) : ∃ C : ℝ, ∀ x, d (f x) ≤ C :=
  ⟨0, fun _ => (d_nonpos _).trans (by simp)⟩

variable [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L]

section Bounded

variable [BoundedOrder L]

theorem exists_least (h : MinObjective f) :
    ∃ x, IsLeast {x | f x = ⨅ y, f y} x := by
  simpa only [← d_iInf, d_inj] using (h.super.opt h.usc (bdd f)).2

theorem tendsto_penalty (h : MinObjective f) (k : MinObjective g) :
    Tendsto (fun t : ℝ => ⨅ x, f x + ENNReal.ofReal t * g x) atTop
      (𝓝 (⨅ x, ⨅ (_ : g x = 0), f x)) := by
  have e : Tendsto (fun t : ℝ => d (⨅ x, f x + ENNReal.ofReal t * g x)) atTop
      (𝓝 (d (⨅ x, ⨅ (_ : g x = 0), f x))) := by
    simp only [d_iInf, d_add]
    have eq (x) : d (g x) = 0 ↔ g x = 0 := by simp [d]
    have e := h.super.tendsto_penalty h.usc (bdd f) k.super k.usc (fun _ => d_nonpos _)
    simp only [eq] at e
    refine e.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [d_mul ht]
  simpa only [Function.comp_def, d, neg_neg, EReal.toENNReal_coe] using
    EReal.continuous_toENNReal.continuousAt.tendsto.comp e.neg

end Bounded

omit [RankCC L] in
theorem icc (h : MinObjective f) {a b : L} (hab : a ≤ b) :
    MinObjective (fun x : RankIcc hab => f x.val) where
  lsc := h.lsc.comp (RankIcc.isometry_val hab).continuous
  submod _ _ := h.submod _ _

variable [OrderBot L] (b : L)

omit [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L] in
private theorem bound (hb : ∀ x, f (x ⊓ b) ≤ f x) :
    (⨅ x, f x) = ⨅ x : RankIcc (show ⊥ ≤ b from bot_le), f x.val := by
  refine le_antisymm (le_iInf fun _ => iInf_le _ _) (le_iInf fun x => ?_)
  exact iInf_le_of_le ⟨x ⊓ b, bot_le, inf_le_right⟩ (hb x)

/-- Application to unbounded lattices with a truncation bound. -/
theorem least_trunc (h : MinObjective f) (hb : ∀ x, f (x ⊓ b) ≤ f x) :
    ∃ x, IsLeast {x | f x = ⨅ y, f y} x := by
  obtain ⟨u, hu⟩ := (h.icc (show ⊥ ≤ b from bot_le)).exists_least
  refine ⟨u.val, hu.1.trans (bound b hb).symm, ?_⟩
  intro x hx
  let v : RankIcc (show ⊥ ≤ b from bot_le) := ⟨x ⊓ b, bot_le, inf_le_right⟩
  suffices u ≤ v from (show u.val ≤ x ⊓ b from this).trans inf_le_left
  exact hu.2 (le_antisymm ((hb x).trans (hx.trans (bound b hb)).le) (iInf_le _ v))

theorem tendsto_penalty_trunc (h : MinObjective f) (k : MinObjective g)
    (hb : ∀ x, f (x ⊓ b) ≤ f x) (kb : ∀ x, g (x ⊓ b) ≤ g x) :
    Tendsto (fun t : ℝ => ⨅ x, f x + ENNReal.ofReal t * g x) atTop
      (𝓝 (⨅ x, ⨅ (_ : g x = 0), f x)) := by
  have le : ⊥ ≤ b := bot_le
  have e : (⨅ x, ⨅ (_ : g x = 0), f x) = ⨅ x : RankIcc le, ⨅ (_ : g x.val = 0), f x.val := by
    refine le_antisymm (le_iInf fun _ => iInf_le _ _) (le_iInf₂ fun x hx => ?_)
    refine iInf₂_le_of_le (i := (⟨x ⊓ b, bot_le, inf_le_right⟩ : RankIcc le)) ?_ (hb x)
    exact nonpos_iff_eq_zero.mp ((kb x).trans hx.le)
  rw [e]
  refine ((h.icc le).tendsto_penalty (k.icc le)).congr fun t => ?_
  exact (bound (f := fun x => f x + ENNReal.ofReal t * g x) b
    fun x => add_le_add (hb x) (by gcongr; exact kb x)).symm

end MinObjective
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
