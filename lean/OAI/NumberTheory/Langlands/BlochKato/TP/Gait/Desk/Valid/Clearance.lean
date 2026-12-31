module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.AxleGear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Slot
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet

/-!
# Clearances are automatic at valid desks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Echo.High

open Mesh Wing Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d : Desk K} {J : Type}

lemma Valid.roomy (v : d.Valid) (r : Echo.Radar K J) (x y : ℕ) (l : Label K) (k : ℕ) :
    Roomy (d.signal r x y l k) := by
  let a := r.span (dy k) l.e
  have bank : d.v ≤ bank d x y k a := by
    have h : 0 ≤ (dy k : ℝ)^10 + a := add_nonneg (by positivity) (r.span_nonneg ..)
    exact (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (banner_nonneg _ h))).trans
      (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (banner_nonneg _ h)))
  have less z : d.zero z ≤ Wing.bank d x y k a :=
    (sub_le_self _ (Finsupp.single_nonneg.mpr (v.header_nonneg z))).trans bank
  have nn z t : 0 ≤ port d z t :=
    Finsupp.single_nonneg.mpr (d.outlay_nonneg (d.nice_run t).1)
  have h := nn x k
  have f := nn y (l.next k)
  have left : port d x k ≤ lag d x y l k :=
    (le_add_of_nonneg_right h).trans (le_add_of_nonneg_right (add_nonneg f f))
  have right : port d y (l.next k) ≤ lag d x y l k :=
    (le_add_of_nonneg_right f).trans (le_add_of_nonneg_left (add_nonneg h h))
  exact ⟨add_le_add (less _) left, add_le_add (less _) right,
    le_add_of_nonneg_right (h.trans left),
    add_le_add ((sub_le_self _ (Finsupp.single_nonneg.mpr (d.nice_run k).1)).trans (less x))
      le_rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
