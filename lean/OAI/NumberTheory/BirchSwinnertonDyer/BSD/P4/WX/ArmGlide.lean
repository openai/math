module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip

/-!
# Dividing a second edge on a guarded intersection

If r,s are parallel edge cuts with guard G at the target,
there is on the r-slot division by s with cost G.
The guard hypothesis suffices: by archimedean costs
it also implies disjointness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot LegTwist
open scoped Cut

variable {C : Context} {W : WX C} {v : W.Tray}

lemma Tray.Twin.slides {q g} (h : v.Twin q g) :
    Sat.Slides v.slot (g.val - q.val) q := by
  obtain ⟨hok, p, hp, hr, hg⟩ := h
  have sh := (W.isPMatG (.clear _) hok).toIsSheaf
  have c := Sat.Credit.of_pair hr (sh.killed_qslot hr hg)
  exact (c.slides (g.2.trans_eq (sub_add_cancel _ q.val).symm)).descend
    (killed_of_subset _ (by simpa))

lemma Tray.slides_parallel (hok : W.Valid v.w) {i j : W.I} (ne : i ≠ j)
    (r s : Cut W.S) (g : Cut W.P)
    (er : edge r.val) (es : edge s.val)
    (h : ∀ k, Guards (Rx.ofSeam (r.val k)) (Rx.ofSeam (s.val k)) (g.val k))
    (hp : edgeCut i j r ∈ v.ps) :
    Sat.Slides v.slot ((pinCut j g).val - (edgeCut i j s).val) (edgeCut i j s) :=
  (Tray.twin_parallel hok ne r s g er es h hp).slides

lemma glide_isIso {A T : Type*} [Category* A] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {F : T ⥤ A} {p : Cut T} (g : Cut T)
    (h : Sat.Slides F ((g : T) - p) p) (ok : ∀ x, IsIso (inc F g x)) :
    IsIso (increase F p) := by
  have e : h.inverted.cost = g := Subtype.ext (add_sub_cancel ..)
  have reg : Reg F g := fun x => inferInstanceAs (Mono (inc F g x))
  have app (x) : IsIso ((increase F p).app x) :=
    h.inverted.iso_app (sub_add_cancel x _).le (sub_add_cancel x _).ge
      (e.symm ▸ reg) (e.symm ▸ ok x)
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ app

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
