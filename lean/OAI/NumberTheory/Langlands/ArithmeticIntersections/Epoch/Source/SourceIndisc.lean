module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Translation

/-! # Placed stages are indiscernible -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source

open Packet Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {S V : Space} (A : Source G S) (U : Space.UL orderFrame (fun _ => S) V)

private theorem cls_eval {X : Mat → Type}
    (e : Place → ∀ {a}, X a → S.pred a) (f : ∀ {a}, X a → V.pred a)
    (hef : ∀ {a} (x : X a), U.cls (fun u => e u x) = f x)
    {a} (t : PPTerm X a) :
    U.cls (fun u => t.eval (e u)) = t.eval f := by
  induction t <;>
    simp only [PPTerm.eval, U.cls_top, U.cls_bot, U.cls_sup, U.cls_inf, U.cls_map, U.cls_pre, *]

private def vars {κ : Type} (e : κ → ℝ) (u : Place) :
    ∀ {a}, SlotVar G κ a → S.pred a
  | _, .slot p f => A.slot p (merge (clock u ∘ e) f)

private theorem reads (T : Stage G ℝ V)
    (h : T.slot = A.slots U) : Reads T := by
  intro κ e a t
  rw [← cls_eval U (A.vars e) (slotEval _ _ e)]
  · apply (U.tendsto_len _).congr
    intro u
    rw [← U.len_diag]
    congr 1
    change U.cls (fun _ => t.eval (A.vars e u)) = _
    refine cls_eval U (fun _ => A.vars e u) _ ?_ t
    rintro _ ⟨p,f⟩
    rw [assign, h, slots_zero]
    rfl
  · rintro _ ⟨p,f⟩
    simp only [slotEval, h, slots, merge_mapDomain]
    rfl

theorem indisc [T2Space G] [SecondCountableTopology G] (T : Stage G ℝ V)
    (h : T.slot = A.slots U) (hg : T.gauge = A.gauges U) :
    T.Indisc := by
  apply reads_indisc _ (A.reads U T h)
  intro p f
  rw [h, hg]
  exact A.slots_active U p f 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source
