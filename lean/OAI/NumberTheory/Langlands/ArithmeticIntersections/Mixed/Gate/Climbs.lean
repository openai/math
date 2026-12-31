module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowLink
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Reclipping climb windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open Arith First
open scoped Ac

variable {R : Arith}

theorem grow_pull (v : R.Place) {a t b : ℝ} (ht : a ≤ t) (hb : t ≤ b) (X : R.Bundle)
    (Y : Sb (v.reduce a b X.obj)) :
    v.grow a t X ((v.slide a t a b X.obj).pull Y) =
      v.grow a b X Y ⊓ v.scalarLat X t := by
  rw [← v.grow_prefix_slide ht hb, Mor.push_pull, v.grow_inf, ← Mor.push_top,
    v.grow_prefix_slide ht hb, v.grow_top]

variable [LMS.CompletionTheory.{0}]
  {I : Type} {U : UFrame I}
  {p : Passage U (fun _ => R) R}
  {A : I → Row R.B} {X : R.Bundle} {v : R.Place}

theorem reclip [GoodModelAPI]
    {br : PlaceBridge p (fun _ => v) v} {q : Bridge p (fun i => (A i).bdl) X}
    {z : ∀ i, v.system (A i)} {x : v.Lat X} {b} (h : Climbs br q b z x)
    {t} (ht : 0 ≤ t) (hb : t ≤ b) :
    Climbs br q t (fun i => z i ⊓ shift 0 t) (x ⊓ v.scalarLat X t) := by
  have clip (i) : z i ⊓ shift 0 t ⊔ 0 = (z i ⊔ 0) ⊓ shift 0 t := by
    have le : (0 : v.system (A i)) ≤ shift 0 t := by simpa using shift_mono le_rfl ht
    rw [inf_comm, inf_sup_assoc_of_le _ le, inf_comm]
  constructor
  · apply squeeze_zero (fun _ => dist_nonneg) _ h.dry
    intro i
    rw [clip]
    exact BTMetric.dist_inf_right_le ..
  · obtain ⟨Y,hY,hx⟩ := h.win
    refine ⟨fun i => (v.slide 0 t 0 b _).pull (Y i), fun i => ?_, ?_⟩
    · rw [grow_pull v ht hb, Place.Lat.pt_inf, Place.Lat.pt_scalarLat, hY, clip]
    · rw [br.win_pull_slide, grow_pull v ht hb, hx]

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
