module
public import OAI.NumberTheory.BSD.C10.Mold.Direct
public import OAI.NumberTheory.BSD.Central.Deck.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Direct.Link
public import OAI.NumberTheory.BSD.C10.Scan.Tens
import OAI.NumberTheory.BSD.C03.Strong.HN
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.Strong.Sat

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Mold
open HeckeWeil.AR ShaFiniteness Stage Obj

variable {G : PhaseGroup} {D E : Deck G}
  {X X' : D.A.N.Obj} {Y Y' : E.A.N.Obj}
  (M : Mold D X)
  (e : Deck.Ext D E) (l : e.F.N.Link X Y)

/-- Mold carried along a deck extension. -/
def map : Mold E Y := ⟨(e.F.nbLink l).fiber.cut M.cut, M.shift⟩

@[simp] theorem map_cut : (M.map e l).cut = (e.F.nbLink l).fiber.cut M.cut := rfl
@[simp] theorem map_shift : (M.map e l).shift = M.shift := rfl

@[simp] theorem map_blank : (blank D X).map e l = blank E Y :=
  Mold.ext (e.F.nbLink l).fiber.cut_top rfl

theorem Good.map {M : Mold D X} (h : M.Good) : (M.map e l).Good :=
  e.code (e.F.nbLink l) h.code

theorem Good.map_tr {M : Mold D X} (h : M.Good) (z) :
    (M.tr z).map e l = (M.map e l).tr z :=
  Mold.ext (e.tr (e.F.nbLink l) h.code z).symm rfl

theorem len_map : len (M.map e l).cut = len M.cut :=
  (e.F.nbLink l).fiber.len_cut _

theorem d_map {U} (h : (D.A.nb X).Good U) :
    (M.map e l).d ((e.F.nbLink l).fiber.cut U) = M.d U := by
  rw [d, d, map_shift, AddFun.Link.len_cut, (e.F.nbLink l).price_of_good h]

theorem map_via (k : e.F.N.Link X' Y') {f g} (h : l.relHom k f g) :
    (M.via f).map e k = (M.map e l).via g :=
  Mold.ext ((e.F.nbLink_relHom l k h).fiber.map ((e.F.nbLink l).fiber.rel_cut M.cut)) rfl

theorem IsSum.map {ι : Type} [Finite ι] {Z : ι → D.A.N.Obj} {W : ι → E.A.N.Obj}
    {s : Direct X Z} {t : Direct Y W}
    {M : Mold D X} {m : ∀ i, Mold D (Z i)} (h : M.IsSum s m)
    (k : ∀ i, e.F.N.Link (Z i) (W i)) (r : l.relDirect k s t) :
    (M.map e l).IsSum t (fun i => (m i).map e (k i)) where
  cut := by
    rw [map_cut, h.cut]
    have r' : (e.F.nbLink l).fiber.relDirect (fun i => (e.F.nbLink (k i)).fiber)
        (s.map D.A.nG) (t.map E.A.nG) :=
      .of_inj fun i => (e.F.nbLink_relHom _ _ (r.inj i)).fiber
    exact r'.cut (fun i => (e.F.nbLink (k i)).fiber.rel_cut _)
  shift := h.shift

theorem map_copies (ι : Type) [Finite ι] :
    (M.copies ι).map e (AddFun.Link.pi fun _ => l) = (M.map e l).copies ι :=
  ((M.isSum_copies ι).map e _ _ (AddFun.Link.rel_direct_pi (fun _ => l))).eq
    ((M.map e l).isSum_copies ι) rfl

theorem map_tens (M : Mold D X) (N : Mold D X') (e : Deck.Ext D E)
    (l : e.F.N.Link X Y) (k : e.F.N.Link X' Y') :
    (M.tens N).map e (l.tens k) = (M.map e l).tens (N.map e k) := by
  refine Mold.ext ?_ rfl
  rw [map_cut, tens_cut, tens_cut, map_cut, map_cut, e.F.nbLink_tens_fiber, AddFun.Link.cut_tens]

theorem d_map' (U) :
    (M.map e l).d ((e.F.nbLink l).fiber.cut U) = M.d U := by
  rw [d, d, map_shift, AddFun.Link.len_cut, (e.F.nbLink l).price_eq]

theorem W_map (t) (p : Penalty X.Cut) :
    (M.map e l).W t (p.push l.cut) = M.W t p := by
  have c : (p.push l.cut).push E.A.nG.cut =
      (p.push D.A.nG.cut).push (e.F.nbLink l).fiber.cut := by
    rw [Penalty.push_push, Penalty.push_push]
    refine p.push_congr (fun U _ => ?_)
    rw [D.A.nG_cut, E.A.nG_cut, e.F.clearCut_link_cut]
  rw [W, W, c, map_cut, map_shift]
  have h := (e.F.nbLink l).pressureBetween (D.A.nb X).good_bot (bot_le (a := M.cut))
    (M.shift + t) (p.push D.A.nG.cut)
  rw [AddFun.Link.cut_bot] at h
  exact h

theorem mom_map : (M.map e l).mom = M.mom := by
  have h := M.W_map e l 0 0
  rw [Penalty.zero_push] at h
  rw [mom, mom, h, map_cut, d_map']

end OAI.NumberTheory.BSD.C10.Mold
