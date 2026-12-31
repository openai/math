module
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PriceCost
public import OAI.NumberTheory.Langlands.PerformanceFee
public import OAI.NumberTheory.Langlands.Price.Factor

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Performance
open scoped Ac

open _root_.CategoryTheory
variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (s : Performance D A) (P : Price D.triCat) {a b : A} (g : Mor a b)

abbrev splash (X : D.Obj) := ((s.action.rightAT g).app (D.triCat.pack X)).untri

theorem actor_display
    (h : P.Factor P (fun x => s.action x a) 1) :
    P.Display P (s.actor a).h where
  exact := (s.actor a).exact
  charge X := (h.charge X).trans (by simp)
  high _ _ := h.high
  low _ _ := h.low

set_option backward.isDefEq.respectTransparency.types false in
theorem cost_splash {C : Ac} {c : ActionA C A} {F : AF C D.triCat.ac}
    (e : c.ModData s.action F) (X) :
    P.cost (s.splash g (F X)) =
    P.cost ((F.map ((c.rightAT g).app X)).untri) := by
  have h := e.natural (aid X) g
  rw [F.map_aid] at h
  let u := F.map ((c.rightAT g).app X)
  change _ = P.cost u.untri
  rw [← P.cost_comp_iso (s.splash g (F X)) (e.move X b).untri.hom,
    ← P.cost_iso_comp (e.move X a).untri.hom u.untri]
  exact congrArg P.cost h

end OAI.NumberTheory.Langlands.DG.Performance
