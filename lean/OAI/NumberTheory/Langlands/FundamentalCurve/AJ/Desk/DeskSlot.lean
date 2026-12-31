module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Desk.DeskPF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! # Slots with projection formula -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal



namespace Desk
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w u : NNReal} {a : Date A L w} {b : Date A L u}
    (d : Desk S a) (e : Desk S b)


variable {d e}
namespace PF

variable (i : PF d)

@[implicit_reducible]
def slot : Slot S a :=
  ⟨d.V,d.π,d.J,i.app⟩

theorem nat {h k} (f : Mor h k) {E F} (g : Mor E F) :
    d.J.c.map ((I S).map f ⊗ₐ g) ≫ₐ (i.app k F).hom =
      (i.app h E).hom ≫ₐ (I S).map f ⊗ₐ d.J.c.map g := by
  have c := i.col E f
  have r := i.row k g
  change d.J.c.map (_ ▷ₐ E) ≫ₐ _ = _ ≫ₐ _ ▷ₐ _ at c
  change d.J.c.map (_ ◁ₐ g) ≫ₐ _ = _ ≫ₐ _ ◁ₐ _ at r
  rw [← wr_seq_wl,d.J.c.map_seq,Mor.seq_assoc,r, ← Mor.seq_assoc,c,Mor.seq_assoc,wr_seq_wl]

theorem canonical (X Y) :
    (i.app (H S X) (W S Y)).hom ≫ₐ (S.seat.ciso X).hom ⊗ₐ (d.J.ciso Y).hom =
      d.J.c.map ((S.seat.ciso X).hom ▷ₐ _ ≫ₐ (S.pairIso X Y).hom) ≫ₐ
      (d.J.ciso _).hom ≫ₐ (d.split X Y).hom := by
  rw [i.edge]
  simp only [tip,beta,IsoA.trans_hom,Mor.seq_assoc,IsoA.tensor,IsoA.symm_hom,
    IsoA.refl_hom,AF.iso_hom,d.J.c.map_seq,tMap_seq_tMap,IsoA.inv_hom,
    Mor.aid_seq,tMap_aid,Mor.seq_aid]
  rfl

theorem good [B.Valid] [T.Valid] [ActiveAPI] (G : SeriesInput A S) : i.slot.Good where
  epic := d.epic
  kernel := by
    exact ⟨_, d.ker,(S.bundle _).rational_ker _ _,(Bundle.sat_ker ..).symm⟩
  rank := d.rank
  degree := d.degree
  read := d.read
  sections hx := d.sections hx G
  natural := i.nat
  canonical := i.canonical

end PF
namespace Post

variable {f} (p : Post d e f)

def joint : Mat.Move d.joint e.joint where
  app _ _ := p.map.app _
  row _ _ _ _ := p.map.natural _
  col _ _ _ _ := p.map.natural _

def side : Mat.Move d.side e.side where
  app h E := I S h ◁ₐ p.map.app E
  row _ _ _ g := by
    change (_ ◁ₐ _) ≫ₐ _ = _ ≫ₐ _ ◁ₐ _
    rw [← wl_seq,p.map.natural,wl_seq]
  col _ _ _ g := by
    change (_ ▷ₐ _) ≫ₐ _ = _ ≫ₐ _ ▷ₐ _
    rw [wr_seq_wl,wl_seq_wr]

private theorem edge (X Y) :
    Rail (p.map.app _) (I S _ ◁ₐ p.map.app _) (d.tip X Y) (e.tip X Y) :=
  (Rail.atIso p.map _).step <|
    (p.bnat X Y).step (.tensor (.triv _) (.id _))

variable (hs : S.Good) (l : Lamp S) (i : PF d) (k : PF e)

include hs l in
theorem compare (h E) :
    Rail (p.map.app _) (I S h ◁ₐ p.map.app E) (i.app h E) (k.app h E) := by
  refine Mat.detect l.horizon l.vertical (d.ex_joint hs) (e.ex_side hs)
    (p.joint.seq k.toComparison.hom) (i.toComparison.hom.seq p.side) ?_ h E
  intro X Y
  change Rail (p.map.app _) (I S _ ◁ₐ p.map.app _) (i.app (H S X) (W S Y))
    (k.app (H S X) (W S Y))
  rw [i.edge,k.edge]
  exact p.edge X Y

def between : Between i.slot k.slot f where
  map := p.map
  base := p.base
  lift := p.lift
  fits := p.fits
  pf := p.compare hs l i k

end Post
end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
