module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Hom.CompleteLattice
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Section gaps via ranked evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

universe u
variable {A : Type u} [CompleteLattice A] {L : Type*} [CompleteLattice L] [Ranked L]
    (f : CompleteLatticeHom A L)

/-- The directed length gap after a complete lattice hom to a ranked lattice. -/
def rankEval : Gap A where
  run x y := ENNReal.ofReal (gap (f x) (f y))
  zero h := ENNReal.ofReal_eq_zero.mpr (gap_nonpos.mpr (OrderHomClass.mono f h))
  add {x y z} h k := by
    have h' := OrderHomClass.mono f h
    have k' := OrderHomClass.mono f k
    rw [← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]
    unfold gap
    rw [inf_of_le_right h', inf_of_le_right k', inf_of_le_right (k'.trans h'), sub_add_sub_cancel]
  sup x y := by rw [map_sup, gap_eq, gap_eq (f x), sup_assoc, sup_idem]
  inf x y := by rw [map_inf, gap, gap, ← inf_assoc, inf_idem]

variable [RankCC L]
open RankMetric

theorem rankEval_lower : (rankEval f).Lower := by
  intro ι x hd y
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, iSup_of_empty]; simp
  let := Ranked.metricSpace L
  let := Preorder.lift x
  let : IsDirectedOrder ι := ⟨hd⟩
  have mon : Monotone fun i => f (x i) := fun _ _ h => OrderHomClass.mono f h
  symm
  refine tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => (rankEval f).mono_left h)) ?_
  change Filter.Tendsto _ _ (nhds (ENNReal.ofReal (gap (f (⨆ i, x i)) _)))
  rw [map_iSup]
  exact ENNReal.tendsto_ofReal ((continuous_gap.tendsto (_,f y)).comp
    ((tendsto_atTop_iSup mon).prodMk_nhds tendsto_const_nhds))

theorem rankEval_upper : (rankEval f).Upper := by
  intro ι y hd x
  cases isEmpty_or_nonempty ι
  · rw [iInf_of_empty, iSup_of_empty]; simp
  let := Ranked.metricSpace L
  let := Preorder.lift (OrderDual.toDual ∘ y)
  let : IsDirectedOrder ι := ⟨hd⟩
  have mon : Antitone fun i => f (y i) := fun _ _ h => OrderHomClass.mono f h
  symm
  refine tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => (rankEval f).anti_right h)) ?_
  change Filter.Tendsto _ _ (nhds (ENNReal.ofReal (gap _ (f (⨅ i, y i)))))
  rw [map_iInf]
  exact ENNReal.tendsto_ofReal ((continuous_gap.tendsto (f x,_)).comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_atTop_iInf mon)))

theorem inf_iSup_eval {ι : Type u} {y : ι → A} (hd : Directed (· ≤ ·) y) (x) :
    f (x ⊓ ⨆ i, y i) = f (⨆ i, x ⊓ y i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, iSup_of_empty, inf_bot_eq]
  let := Ranked.metricSpace L
  let := Preorder.lift y
  let : IsDirectedOrder ι := ⟨hd⟩
  have mon : Monotone fun i => f (y i) := fun _ _ h => OrderHomClass.mono f h
  simp only [map_inf, map_iSup]
  exact tendsto_nhds_unique (tendsto_const_nhds.inf_nhds (tendsto_atTop_iSup mon))
    (tendsto_atTop_iSup (fun _ _ h => inf_le_inf le_rfl (mon h)))

end OAI.NumberTheory.Langlands.BlochKato.Square
