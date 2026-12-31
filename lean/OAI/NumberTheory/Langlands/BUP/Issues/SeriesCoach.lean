module

public import OAI.NumberTheory.Langlands.DG.Graph.Coach
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.BUPSlide

/-!
# Clipped carriage along series of riding reps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG _root_.CategoryTheory

variable {A : Ac.{0}} [Tensor A]
  {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} [Stable K.pre]
  {s : ∀ i, ActionA (C i).triCat.ac A} {t : ActionA K.cat.triCat.ac A}
  {G : Graph} {X : ∀ i, G.Rep (C i).Obj} {Y : G.Rep K.cat.Obj}

lemma Issues.wheel (h : K.Issues X Y) (m : K.SeriesMove s t) :
    K.Issues (fun i => (X i).wheel (s i)) (Y.wheel t) := by
  obtain ⟨z,g,u⟩ := h
  refine ⟨z.wheel m.pre, fun i => ?_, ?_⟩
  · exact ⟨(Graph.through_wheel (F:=(K.eval i).h) (m.eval i)).some ≪≫
      (Graph.wheel_iso _ (g i).some).some⟩
  · exact ⟨(Graph.through_wheel (F:=K.q.h) m.quot).some ≪≫
      (Graph.wheel_iso _ u.some).some⟩

variable {T : I → Graph} {d : ∀ i, G.Dap (T i)}
  {Z : ∀ i, (T i).Rep (C i).Obj}
  {r : G.Carriage A} {b : ∀ i, (T i).Carriage A}

lemma Issues.rides (h : K.Issues (fun i => (d i).fill (Z i)) Y)
    (m : K.SeriesMove s t) (v : K.Valid) (w : K.Thin)
    (tot : Graph.Dap.Total U.f d)
    (row : ∀ i, (b i).Rides (Z i).trace (s i))
    (fold : ∀ i, Nonempty (((d i).saloon A).Gloss
      (((d i).fill (Z i)).pre r.fold) ((Z i).pre (b i).fold))) :
    r.Rides Y.trace t := by
  rw [Graph.Carriage.rides_iff]
  exact (h.wheel m).glimmers (h.pre r.fold) v w (tot.saloon.gloss
    (fun i => ((row i).repaint ((d i).gloss (Z i))).some)
    (fun i => (fold i).some))

end OAI.NumberTheory.Langlands.BUP
