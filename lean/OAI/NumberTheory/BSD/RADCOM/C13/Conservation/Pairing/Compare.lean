module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Flag
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen

/-!
# Comparing cut products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace Flag

open Sheet
variable {T : Tower} {W : Coh}

structure Match (A B : Flag T W) : Prop where
  dom : A.dom = B.dom
  deg : Set.EqOn A.deg B.deg A.dom

theorem Match.symm {A B : Flag T W} (m : Match A B) : Match B A :=
  ⟨m.dom.symm,m.dom ▸ m.deg.symm⟩

variable [T.Laws] [Pen.Laws] [W.Linear KB]
variable {A B : Flag T W}

theorem Good.compare (a : A.Good) (b : B.Good)
    {I} (i : A.F.Iso B.F I) (hd : A.dom = B.dom)
    {x} (hx : x ∈ A.dom) (hmap : (W.η.arr (I x)).map (A.X x) = B.X x) :
    Match A B := by
  have i' : A.F.IsoOn B.F I B.dom :=
    i.mono (Set.subset_inter hd.ge Set.Subset.rfl)
  have e := (a.flat.flat.map_iso hd.ge i'.gen).eq_all b.flat.flat b.sound.toDomain
    (hd.subset hx) hmap
  refine ⟨hd, fun y hy => ?_⟩
  have hy' := hd.subset hy
  have deg := (a.flat.reg hy).deg_map_of_iso (i'.on hy') (i'.isIso hy')
  rw [show (W.η.arr (I y)).map _ = B.X y from e hy'] at deg
  exact deg.symm


namespace Product
variable [W.Strict]

variable {F FG FI : Flag T W} {G I J GI IJ GJ : Pen T W.C}

theorem assoc_match (l : A.Product FG I) (fg : FG.Product F G)
    (r : B.Product F GI) (gi : GI.Product G I) :
    Match A B := by
  have f := fg.left.sound
  have g := fg.right
  have i := l.right
  obtain ⟨_,iso,eqOn⟩ := l.assoc fg.toJoint r.toJoint gi.toJoint
    l.both.sound.lex r.both.sound.lex f.board g.board i.board
  obtain ⟨x,hx⟩ := f.nonempty
  obtain ⟨y,hy⟩ := g.nonempty
  obtain ⟨z,hz⟩ := i.nonempty
  have hw := l.mem (fg.mem hx hy) hz
  refine l.both.compare r.both iso
    (l.assoc_dom fg.toProduct r.toProduct gi f.toWidths g.toWidths i.toWidths) hw ?_
  rw [eqOn (Pen.mem_boxDom (Pen.mem_boxDom hx hy) hz), Pen.id,
    W.η.arr_idT, Ob.map_id, inf_eq_left.mpr ?_, l.split (fg.mem hx hy) hz,
    fg.split hx hy, add_assoc, r.split hx (gi.mem hy hz)]
  simp only [Pen.full, Pen.gen_obj, gi.obj hy hz, W.η.ob_mulT, Ob.full_mul, mul_assoc]
  exact l.both.flat.flat.le hw



theorem middle_match (l : A.Product FG IJ) (fg : FG.Product F G) (ij : IJ.Product I J)
    (r : B.Product FI GJ) (fi : FI.Product F I) (gj : GJ.Product G J)
    (j : J.Sound W.Bundle) :
    Match A B := by
  have f := fg.left.sound
  have g := fg.right
  have i := fi.right
  obtain ⟨_,iso,eqOn⟩ := l.middle fg.toJoint ij.toJoint r.toJoint fi.toJoint gj.toJoint
    l.both.sound.lex r.both.sound.lex f.board g.board i.board j.board
  obtain ⟨x,hx⟩ := f.nonempty
  obtain ⟨y,hy⟩ := g.nonempty
  obtain ⟨z,hz⟩ := i.nonempty
  obtain ⟨w,hw⟩ := j.nonempty
  refine l.both.compare r.both iso
    (l.middle_dom fg.toProduct ij r.toProduct fi.toProduct gj
      f.toWidths g.toWidths i.toWidths j.toWidths) (l.mem (fg.mem hx hy) (ij.mem hz hw)) ?_
  rw [eqOn hx hy hz hw, W.η.arr_interchange,
    l.split (fg.mem hx hy) (ij.mem hz hw), fg.split hx hy, add_add_add_comm x y z w,
    r.split (fi.mem hx hz) (gj.mem hy hw), fi.split hx hz]
  · simp only [Pen.full, Pen.gen_obj, ij.obj hz hw, gj.obj hy hw, W.η.ob_mulT, Ob.full_mul]
    exact Ob.map_interchange (fg.left.flat.flat.le hx) le_rfl le_rfl le_rfl
  all_goals exact W.η.dom_all _

end Product
end Flag
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
