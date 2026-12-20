module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls

/-!
# Braced inequalities

Key estimates at each stage of modification, for a lace relation
U in P⊞X. Scalar degree on X has total zero. The call of a cut is
bounded by the corresponding raw call, *even after* adding a bonus
proportional to the cut's intersection with the vertical kernel of U.
Dually for puts and cokernel.

Here we extract plain call/put domination (on the tails) and finiteness
of energy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L]
variable {C : Sheet} [C.Length]

structure Brace (K δ : ℝ) (P X : C.Ob) (U : C.Cut) (d : Deg C.Cut ℝ)
    (raw : Deg L ℝ) : Prop where
  sub (t : ℝ) (ht : K ≤ t) {y} (hy : d.Reg y) :
    d.deg y - t * len y + (t + K - δ) * len (y ⊓ Lace.ker P X U) ≤ raw.H t
  quot (t : ℝ) (ht : K ≤ t) {y} (hy : d.Reg y) :
    d.deg y - t * (X.rk - len y) +
      (t + K - δ) * (X.rk - len (y ⊔ Lace.ran P X U)) ≤ raw.put (-t)

namespace Brace
open Set MeasureTheory
variable [C.Complete] {K δ : ℝ} {P X : C.Ob} {U : C.Cut}
  {d : Deg C.Cut ℝ} {raw : Deg L ℝ} (h : Brace K δ P X U d raw)
  (hδ : δ ≤ K) (hK : 0 ≤ K)

include h hδ hK

local notation "g" => d.comap (Subtype.val : Iic X.full → _)

omit [C.Complete] in
private theorem score (t : ℝ) (ht : K ≤ t) {y} (hy : d.Reg y) : d.score t y ≤ raw.H t :=
  (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ t + K - δ)
    (Cut.len_nonneg _))).trans (h.sub t ht hy)

omit [C.Complete] in
private theorem feas (htop : d.Reg X.full) : (g).Feasible where
  nonempty := ⟨⊤, htop⟩
  bdd := by
    refine ⟨raw.H K + K * len X.full, fun y hy => ?_⟩
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (len_mono y.prop) hK))
    exact sub_le_iff_le_add.mp (h.score hδ hK K le_rfl hy)

theorem tail (htop : d.Reg X.full) (h0 : d.deg X.full = 0)
    (t : ℝ) (ht : K ≤ t) : (g).H t ≤ raw.H t ∧ (g).put (-t) ≤ raw.put (-t) := by
  have hf := h.feas hδ hK htop
  refine ⟨hf.H_le_iff.mpr fun _ hy => h.score hδ hK t ht hy, ?_⟩
  rw [Deg.put, sub_le_iff_le_add, hf.H_le_iff]
  intro y hy
  have hgap : 0 ≤ X.rk - len (y.val ⊔ Lace.ran P X U) :=
    sub_nonneg.mpr (len_mono (sup_le y.prop (Arr.map_le_full _ _)))
  have hbase := le_trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ t + K - δ) hgap))
    (h.quot t ht hy)
  change d.deg y - -t * len y.val ≤ raw.put (-t) + (d.deg X.full - -t * X.rk)
  rw [h0]
  linarith only [hbase]

theorem small (he : (g).EBase) (h0 : d.deg X.full = 0) (hraw : raw.EFin) :
    (g).Small := by
  have hf := h.feas hδ hK he.top
  have ht := h.tail hδ hK he.top h0
  have aux {f r : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
      (hi : IntegrableOn r (Ioi K)) (hle : ∀ t, K ≤ t → f t ≤ r t) :
      IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hK]
    refine hc.integrableOn_Ioc.union (hi.mono' hc.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    rw [Real.norm_of_nonneg (hn t)]
    exact hle _ (le_of_lt ht')
  rw [he.small_iff_int hf]
  exact ⟨aux hf.continuous_H (he.H_nonneg hf) (hraw.int_H K) (fun t hk => (ht t hk).1),
    aux (hf.continuous_put.comp continuous_neg) (fun _ => Deg.put_nonneg hf he.top _)
      (hraw.int_put K) (fun t hk => (ht t hk).2)⟩

end Brace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
