module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon

/-!
# Across a ribbon: dyed cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)

lemma redirect_inf (w X p r) :
    q.redirect w X (p ⊓ r) = q.redirect w X p ⊓ q.redirect w X r := by
  apply (q.d'.spread w (q.img X)).injective
  erw [OrderIso.map_inf, q.spread_redirect,q.spread_redirect,q.spread_redirect,
    OrderIso.map_inf,q.emb.sub_inf]
  rfl

lemma redirect_sup (w X p r) :
    q.redirect w X (p ⊔ r) = q.redirect w X p ⊔ q.redirect w X r := by
  apply (q.d'.spread w (q.img X)).injective
  erw [OrderIso.map_sup, q.spread_redirect,q.spread_redirect,q.spread_redirect,
    OrderIso.map_sup,q.emb.sub_sup]
  rfl
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

variable (w : Height)

abbrev color := (q.eye' w).eval.iso a.iso

def dye (p : Sb ((q.eye w).eval X)) : Sb ((q.eye' w).eval X') :=
  (a.color w).hom.push (q.redirect w X p)

lemma dye_bot : a.dye w ⊥ = ⊥ := by rw [dye,RankMono.map_bot,Mor.push_bot]

lemma dye_top : a.dye w ⊤ = ⊤ := by
  rw [dye,RankMono.map_top,Mor.push_top,(a.color w).hom_epic.range]

lemma dye_sup (p r) : a.dye w (p ⊔ r) = a.dye w p ⊔ a.dye w r := by
  rw [dye, q.redirect_sup, Mor.push_sup]; rfl

lemma dye_inf (p r) : a.dye w (p ⊓ r) = a.dye w p ⊓ a.dye w r := by
  rw [dye,q.redirect_inf,(a.color w).hom_monic.push_inf]; rfl


lemma straight_dye (X : q.N) (p) :
    (q.straight X).dye w p = q.redirect w X p := by simp [dye, color, straight]

namespace Sews

variable {a b}
variable {f : q.D.B.Arr X Y} {f' : q.D'.B.Arr X' Y'}
variable (h : a.Sews b f f')
include h

lemma shade :
    (q.eye' w).map (q.send f) ≫ₐ (b.color w).hom =
      (a.color w).hom ≫ₐ (q.eye' w).map f' := by
  change _ ≫ₐ (q.eye' w).map b.live.hom = (q.eye' w).map a.live.hom ≫ₐ _
  rw [← (q.eye' w).map_seq,h,(q.eye' w).map_seq]

lemma push (p) :
    b.dye w (((q.eye w).map f).push p) = ((q.eye' w).map f').push (a.dye w p) := by
  rw [dye,q.redirect_push,← Mor.seq_push,h.shade w,Mor.seq_push]; rfl

lemma pull (p) :
    a.dye w (((q.eye w).map f).pull p) = ((q.eye' w).map f').pull (b.dye w p) := by
  apply (a.color w).hom_epic.pull_injective
  rw [dye,(a.color w).hom_monic.pull_push,q.redirect_pull,← Mor.seq_pull,
    ← h.shade w,Mor.seq_pull,dye,(b.color w).hom_monic.pull_push]

lemma range : b.dye w ((q.eye w).map f).range = ((q.eye' w).map f').range := by
  rw [← Mor.push_top,h.push,dye_top,Mor.push_top]


lemma wash_zero (z : (q.eye w).map f = 0) : (q.eye' w).map f' = 0 := by
  have r : ((q.eye' w).map f').range ≤ ⊥ := by rw [← h.range,z,Mor.range_zero,dye_bot]
  rw [← Mor.seq_aid ((q.eye' w).map f'),← Mor.range_le_ker_iff]
  exact r.trans bot_le

lemma wash_eq {g : q.D.B.Arr X Y} {g' : q.D'.B.Arr X' Y'}
    (k : a.Sews b g g') (e : (q.eye w).map f = (q.eye w).map g) :
    (q.eye' w).map f' = (q.eye' w).map g' := by
  unfold Bench.Eye.map at *
  rw [← sub_eq_zero, ← AF.map_sub]
  exact (h.sub k).wash_zero w (by rw [Bench.Eye.map,AF.map_sub,e,sub_self])

end Sews
end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
