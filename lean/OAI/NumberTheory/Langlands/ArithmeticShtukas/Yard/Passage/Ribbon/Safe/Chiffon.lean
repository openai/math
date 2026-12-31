module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Yarn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Batik
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

/-!
# A safe ribbon through a subsequent wash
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
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

variable {a b} {w : Height} {D : Heart}

namespace Safe

variable (s : a.Safe w) (t : b.Safe w)
variable (d : Film (q.eye' w) (q.medium' w) D)
include s

def glint : IsoA (d.v (q.img X)) (d.v X') where
  hom := d.sp a.live.hom
  inv := d.sp a.live.inv
  hom_inv := by rw [← d.seq s.hom s.inv,a.live.hom_inv,d.id]
  inv_hom := by rw [← d.seq s.inv s.hom,a.live.inv_hom,d.id]

lemma glint_square {f f'} (h : a.Sews b f f') (p : (q.medium w).ok f) :
    d.sp (q.send f) ≫ₐ (t.glint d).hom = (s.glint d).hom ≫ₐ d.sp f' := by
  have z : (q.medium' w).ok f' := h.eq.symm ▸ s.forward t p
  exact ((d.seq (q.send_ok p) t.hom).symm.trans (congrArg d.sp h)).trans (d.seq s.hom z)

lemma glint_dye (p) :
    (s.glint d).hom.push (d.wash _ (q.redirect w X p)) = d.wash X' (a.dye w p) := by
  apply le_antisymm
  · exact d.follows s.hom _
  have h := d.follows s.inv (a.dye w p)
  change (s.glint d).inv.push _ ≤ d.wash _ ((a.color w).inv.push _) at h
  rw [dye, ← Mor.seq_push,(a.color w).hom_inv,Mor.aid_push] at h
  simpa [← Mor.seq_push,dye] using ((s.glint d).hom.push_mono h)

end Safe
end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
