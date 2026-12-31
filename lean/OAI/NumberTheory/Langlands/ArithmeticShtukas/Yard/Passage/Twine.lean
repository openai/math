module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon

/-!
# More yarn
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

abbrev one : q.Ribbon (tUnit _) (tUnit _) := q.straight (tUnit _)
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

lemma lines_assoc :
    ((a.weave b).weave c).Lines (a.weave (b.weave c)) (tAssoc ..).hom (tAssoc ..).hom := by
  rw [Lines,q.F_assoc]
  exact (tAssoc_nat a.iso.hom b.iso.hom c.iso.hom).symm

lemma lines_runit :
    (a.weave q.one).Lines a (tRUnit _).hom (tRUnit _).hom := by
  rw [Lines,q.F_runit]
  exact (tRUnit_nat a.iso.hom).symm

lemma lines_runit_inv :
    a.Lines (a.weave q.one) (tRUnit _).inv (tRUnit _).inv := by
  rw [Lines,q.F_runit_inv]
  exact (tRUnit_inv_nat a.iso.hom).symm

lemma live_weave :
    (a.weave b).live.hom =
      q.D'.B.A.wl _ b.live.hom ≫ₐ q.through'.map (a.iso.hom ▷ₐ _) := by
  change q.through'.map (_ ⊗ₐ _) = q.D'.B.A.wl _ (q.through'.map _) ≫ₐ _
  rw [Active.wl_passive, ← AF.map_seq, wl_seq_wr]

lemma Sews.wl {b c} {f : q.D.B.Arr Y Z} {g : q.D'.B.Arr Y' Z'} (h : Sews b c f g) :
    (a.weave b).Sews (a.weave c) (q.D.B.A.wl _ f) (q.D'.B.A.wl _ g) := by
  erw [Sews,q.send_wl,live_weave,live_weave, ← Mor.seq_assoc, ← Active.wl_seq,h,
    Active.wl_seq,Mor.seq_assoc,Active.wl_natural]
  exact (Mor.seq_assoc (q.D'.B.A.wl (q.img X) b.live.hom) _ _).symm


lemma Sews.iso {a b} {f : q.D.B.Arr X Y} {g : q.D'.B.Arr X' Y'} (h : Sews a b f g)
    (p : f.IsIso) : g.IsIso := by
  obtain ⟨i,l,r⟩ := p
  rw [h.eq]
  refine a.live.inv_isIso.seq (Mor.IsIso.seq ?_ b.live.hom_isIso)
  exact ⟨q.send i, by rw [← q.send_seq,l,q.send_aid], by rw [← q.send_seq,r,q.send_aid]⟩

def move (f : Mor X Y) := a.iso.inv ≫ₐ q.F.map f ≫ₐ b.iso.hom

lemma lines_move (f : Mor X Y) : a.Lines b f (a.move b f) := by
  rw [move,Lines, ← Mor.seq_assoc,a.iso.hom_inv,Mor.aid_seq]

lemma Lines.split {a b} {i : Mor X Y} {i' : Mor X' Y'} {p p'}
    (m : Lines a b i i') (n : Lines b a p p') (e : i ≫ₐ p = aid _) :
    i' ≫ₐ p' = aid _ := by
  have r := m.seq n
  rw [e] at r
  apply a.iso.hom_isIso.cancel_left.mp
  rw [← r,a.lines_id]

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
