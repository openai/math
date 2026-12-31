module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Padding
public import Mathlib.Order.CompleteSublattice
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Order.Zorn

/-!
# Optimization at two rows

A criterion for membership of x in a complete sublattice J:
if some of x is still missing at width p, we can improve in a
certain rank score. This is the abstract part of the optimization;
the ability to improve will come from swatch correction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Section

variable {B : Bouquet}

/-- As in `defect` but in the bouquet's section convention. -/
def harm (p d : Width) (x : B.Crown) (c : ℝ) (y : B.Crown) :=
  gap (x p) (y p) + c * gap (y d) (x d)

variable (J : CompleteSublattice B.Crown) (x : B.Crown)

open RankMetric Filter Topology

/-- Optimal for one-sided changes. -/
private theorem optimal (p d : Width) (c : ℝ) :
    ∃ y ∈ J, harm p d x c y ≤ gap (x p) ⊥ ∧
      ∀ z ∈ J, harm p d x c y ≤ harm p d x c (y ⊔ z) := by
  let s := {y | y ∈ J ∧ harm p d x c y ≤ gap (x p) ⊥}
  have start : (⊥ : B.Crown) ∈ s := ⟨J.bot_mem, by simp [harm, gap]⟩
  suffices ∃ y, (⊥ : B.Crown) ≤ y ∧ Maximal (· ∈ s) y by
    obtain ⟨y,-,⟨hy,t⟩,m⟩ := this
    refine ⟨_,hy,t,fun z hz => ?_⟩
    by_contra! h
    have l := m ⟨J.supClosed hy hz, h.le.trans t⟩ le_sup_left
    exact h.ne (congrArg _ (l.antisymm le_sup_left))
  refine zorn_le_nonempty₀ s ?_ ⊥ start
  intro t sub chain a ha
  refine ⟨sSup t, ⟨J.sSupClosed (fun _ h => (sub h).1), ?_⟩, fun _ => le_sSup⟩
  have := chain.directedOn.isDirectedOrder
  have : Nonempty t := ⟨⟨a,ha⟩⟩
  let inst (w) := Ranked.metricSpace (B.Leaf w)
  have lim (w) : Tendsto (fun i : t => i.val w) atTop (𝓝 (sSup t w)) := by
    rw [sSup_apply]
    exact tendsto_atTop_iSup (fun _ _ h => h w)
  unfold harm
  apply le_of_tendsto'
    (((continuous_gap.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (lim p))).add
      (((continuous_gap.tendsto _).comp ((lim d).prodMk_nhds tendsto_const_nhds)).const_mul c))
  exact fun i => (sub i.property).2

private theorem narrow {p} (n : ¬ Wide p) (z : B.Leaf p) : z = ⊥ :=
  let ⟨i,h⟩ := not_forall.mp n
  leaf_eq_bot p z i (not_lt.mp h)

theorem from_improvement (better : ∀ p d, Wide p → Wide d →
    ∀ y ∈ J, 0 < gap (x p) (y p) → ∀ c, 0 ≤ c →
      ∃ z ∈ J, harm p d x c (y ⊔ z) < harm p d x c y) :
    x ∈ J := by
  -- Take least cover at each width.
  let s p := {y | y ∈ J ∧ x p ≤ y p}
  suffices e : x = ⨆ p, sInf (s p) by
    rw [e]
    exact J.sSupClosed (Set.range_subset_iff.mpr (fun _ =>
      J.sInfClosed (fun _ h => h.1)))
  apply le_antisymm
  · intro p
    apply le_trans _ ((le_iSup (fun q => sInf (s q)) p) p)
    rw [sInf_apply]
    exact le_iInf fun i => i.property.2
  refine iSup_le fun p => ?_
  by_cases hp : Wide p
  swap
  · exact (sInf_le (s := s p) ⟨J.bot_mem, (narrow hp _).le⟩).trans bot_le

  intro d
  by_cases hd : Wide d
  swap
  · exact (narrow hd _).trans_le bot_le
  -- No excess on row d: else set a prohibitive penalty.
  rw [← gap_nonpos]
  by_contra! miss
  obtain ⟨c,k⟩ := exists_gt (gap (x p) ⊥ / gap (sInf (s p) d) (x d))
  have hc := (div_nonneg (gap_nonneg ..) miss.le).trans k.le
  obtain ⟨y,hy,t,m⟩ := optimal J x p d c
  have cov : x p ≤ y p := by
    rw [← gap_nonpos]
    by_contra! miss'
    obtain ⟨z,hz,u⟩ := better p d hp hd y hy miss' c hc
    exact u.not_ge (m z hz)
  have le : sInf (s p) ≤ y := sInf_le ⟨hy, cov⟩
  exact ((div_lt_iff₀ miss).mp k).not_ge
    ((mul_le_mul_of_nonneg_left (gap_mono_left (le d) _) hc).trans
      ((le_add_of_nonneg_left (gap_nonneg ..)).trans t))

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
