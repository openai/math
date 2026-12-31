module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Route
public import OAI.NumberTheory.Langlands.SeamRecovery

/-!
# Route comparison in recovery
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork


open Filter
open scoped Ac

namespace Film.Results

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}
variable [Rows C] {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
variable {F : Film L} (h : F.Results) (k : F.price.Recovery)
include h

open Strip

lemma le {x y : F.charts A}
    (r : x.strip.Route (aid _) y.strip) :
    k.map x ≤ k.map y := by
  obtain ⟨_, good, step⟩ := h.left (x := x) (y := y) r.move
  refine k.order _ _ fun J hJ => (div_le_one A.dim_pos).mpr ?_
  have b := good.mono .rfl .rfl step (aid _) y hJ
  rw [h.good.partner y hJ] at b
  simpa using b

lemma act (l : F.Lawful) {x : F.charts A} {y : F.charts B} {e : A.Iso B}
    (r : x.strip.Both e y.strip) :
    k.S.act e (k.map x) = k.map y := by
  have t := both_act l r.1.src e
  rw [← k.map_act]
  apply le_antisymm
  · exact h.le k (by simpa using! t.2.seq l r.1)
  · exact h.le k (by simpa using! r.2.seq l t.1)

end Film.Results
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
