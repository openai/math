module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Drench

/-!
# Thread helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K]
variable {P : Packets K} {s t : Thread K}

namespace Plain

theorem zero : Plain P 0 := fun _ => P.null.zero_mem

theorem add (h : Plain P s) (k : Plain P t) : Plain P (s+t) :=
  fun r => P.null.add_mem (h r) (k r)

theorem sub (h : Plain P s) (k : Plain P t) : Plain P (s-t) :=
  fun r => P.null.sub_mem (h r) (k r)

theorem single (r : Pair) {p : Seam K} (m : p ∈ P.null) : Plain P (Finsupp.single r p) := by
  intro q
  by_cases e : r = q
  · subst q; simpa
  simp [e]

/-- Induction adding a single effective seam at a time. -/
theorem build (h : Plain P s) (n : 0 ≤ s) {H : Thread K → Prop}
    (base : H 0)
    (step : ∀ r p t, p ∈ P.null → 0 ≤ p → Plain P t → 0 ≤ t → H t →
      H (Finsupp.single r p + t)) : H s := by
  have aux (u : Finset Pair) :
      let t := ∑ r ∈ u, Finsupp.single r (s r)
      Plain P t ∧ 0 ≤ t ∧ H t := by
    dsimp only
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨zero,le_rfl,base⟩
    | @insert r u nr ih =>
      rw [Finset.sum_insert nr]
      exact ⟨(single r (h r)).add ih.1,
        add_nonneg (Finsupp.single_nonneg.mpr (n r)) ih.2.1,
        step _ _ _ (h r) (n r) ih.1 ih.2.1 ih.2.2⟩
  have eq : (∑ r ∈ s.support, Finsupp.single r (s r)) = s := Finsupp.sum_single s
  exact eq ▸ (aux s.support).2.2

end Plain

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (P)

def pullout : Thread K →+ Box ℝ := (tint P).comp web

theorem pullout_single (r) (p) : pullout P (Finsupp.single r p) = loss r.i r.j p :=
  (P.bed 0).shift_stitch r p

theorem tint_pair (B) (s) : tint P (B,s) = pullout P s + drift B := by
  rw [← Twist.split (B,s), map_add, add_comm]
  exact congrArg _ ((P.bed 0).shift_rect _)

namespace Weight

def atThread (w : Weight) (P : Packets K) (s : Thread K) := w.lift (pullout P s)

theorem atThread_zero (w : Weight) : w.atThread P 0 = w := by
  rw [atThread,map_zero,lift_zero]

theorem drop_single (w : Weight) (s : Thread K) (r p) :
    (w.atThread P s).drench r.i r.j p = w.atThread P (s - Finsupp.single r p) := by
  rw [drench,atThread,lift_lift,atThread,map_sub,pullout_single,sub_eq_add_neg]

end Weight
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
