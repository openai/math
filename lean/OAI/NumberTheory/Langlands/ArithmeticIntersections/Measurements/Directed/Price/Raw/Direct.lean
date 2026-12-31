module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Envelope.Pool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Word
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Split
import OAI.NumberTheory.Langlands.Tensor.Product

/-!
# Direct sum formula via types
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


open Tensor (soft)

namespace Price.Raw

variable (hp : p.Raw good)
include hp

variable (d : Pool H good A B)

private lemma soft_types (r : Shape) :
    soft (p.width d.w) (fun t : d.Types r => ((d.total.pow r).mask (d.atType t)).val p.score) =
      Nat.card r.pos • soft (p.width d.w) (fun i => (d.x i).val p.score) := by
  let g := fun j : d.Word r => ∑ᶠ i, (d.x (j i)).val p.score
  have hg : soft (p.width d.w) g = _ :=
    Tensor.soft_group (p.width d.w) g d.sort
  have eq t : ((d.total.pow r).mask (d.atType t)).val p.score =
      soft (p.width d.w) (fun j : d.Words t => g j.val) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty (d.Words t))
    have e : (fun k : d.Words t => g k.val) = (fun _ => g j.val) := by
      funext k
      obtain ⟨e, he⟩ := d.sort_eq.mp (k.property.trans j.property.symm)
      exact finsum_eq_of_bijective e e.bijective (fun i => by rw [he])
    rw [e, Tensor.soft_const (hp.width_nonneg _)]
    exact hp.price_type d t j
  simp_rw [eq]
  refine hg.symm.trans ?_
  simpa [g, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using!
    Tensor.soft_pi (hp.width_nonneg d.w) (fun _ : r.pos => fun i => (d.x i).val p.score)

private lemma upper_type {r : Shape} (j : (d.total.pow r).L) :
    ((d.total.pow r).mask (d.total.F.sector j)).val p.stripped + ↑((d.total.pow r).s j) ≤
      ((d.total.pow r).mask (d.atType (d.sort (d.tag r j)))).val p.score := by
  let z := d.total.pow r
  let P := d.total.F.sector j
  let Q := d.atType (d.sort (d.tag r j))
  refine hp.lower_base (Job.mask_ok (hp.base.pow_ok d.ok_total _) Q)
    ⟨P, z.s j, d.total.F.sector_isBox _, fun _ h _ => (d.ok_total.scores.sum_eq h).ge, ?_⟩
  have : (z.mask Q).mask P = z.mask P := by
    simp [Job.mask, Set.indicator_indicator,
      Set.inter_eq_self_of_subset_left (show P ⊆ Q from d.sector_subset j)]
  exact le_of_eq (congrArg (fun x => Job.val x p.stripped + (z.s j : WithBot ℝ)) this.symm)

omit hp in
private lemma soft_binary {L : Type} [Finite L] (f : L → WithBot ℝ)
    {w : ℝ} (hw : 0 ≤ w) {z : WithBot ℝ} (h : ∀ i, f i ≤ z)
    {k : ℕ} (hk : Nat.card L ≤ 2^k) :
    soft w f ≤ z + ↑(k * (w * Real.log 2)) := by
  cases isEmpty_or_nonempty L
  · rw [Tensor.soft_empty]
    exact bot_le
  refine (Tensor.soft_le hw h).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  rw [mul_left_comm, ← Real.log_pow]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast hk)) hw

lemma direct :
    d.total.val p.score = soft (p.width d.w) (fun i => (d.x i).val p.score) := by
  apply le_antisymm
  · refine (hp.sector d.ok_total _).mpr ?_
    intro r _ j
    rw [← hp.soft_types d]
    exact (hp.upper_type d j).trans (Tensor.le_soft _
      (fun t => ((d.total.pow r).mask (d.atType t)).val p.score) (d.sort (d.tag r j)))
  · refine ignore_poly 1 (Nat.card d.I) Nat.one_pos (p.width d.w * Real.log 2) ?_
    intro m k _ _ hk
    have : ∃ r : Shape, Nat.card r.pos = m :=
      ⟨.chain m, by simp [Nat.card_eq_fintype_card]⟩
    obtain ⟨r, rfl⟩ := this
    rw [← hp.soft_types d, ← hp.scored_base.pow_val d.ok_total r]
    refine soft_binary _ (hp.width_nonneg _) (fun t => ?_) ((d.card_types _).trans hk)
    exact hp.scored_base.indicator (hp.base.pow_ok d.ok_total _) (d.box _)

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
