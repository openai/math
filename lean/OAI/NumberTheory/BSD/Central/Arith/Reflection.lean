module

public import OAI.NumberTheory.BSD.Central.Arith.ExtOps
public import OAI.NumberTheory.BSD.C03.Strong.Form
import OAI.NumberTheory.BSD.Central.Arith.Constructor
import OAI.NumberTheory.BSD.Central.Arith.Maps
import OAI.NumberTheory.BSD.C03.Place.LinkMore
import OAI.NumberTheory.BSD.C03.Strong.HN
import OAI.NumberTheory.BSD.Cat.AddEquivalence

/-!
# Some reflection tools

In particular, in factoring through a strong map, we get links
of places for free. Across a strong map that's full on coherents,
factorization of strong maps lifts to arithmetic systems.
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C D E : Stage} {F : AddFun C D} {G : AddFun D E} [G.Faithful]
    {X X' : C.Obj} {Y Y' : D.Obj} {Z Z' : E.Obj}
    {l : F.Link X Y} {l' : F.Link X' Y'} {m : G.Link Y Z} {m' : G.Link Y' Z'}

theorem surjective_comp [G.Full] (m : G.Link Y Z) :
    Function.Surjective fun l : F.Link X Y => m.comp l := by
  intro b
  refine ⟨⟨(G.root _).preimageIso m b.iso⟩, ?_⟩
  exact AddFun.Link.ext (Iso.ext_hom (Hom.ext ((G.root _).rel_preimageIso m b.iso).hom.apply))

theorem relHom.reflect_trans {f g k} (h : m.relHom m' g k)
    (hc : (m.comp l).relHom (m'.comp l') f k) :
    l.relHom l' f g :=
  m.injective_map m' (by rw [← comp_map, hc.eq, h.eq])

theorem relCut.reflect_trans [CompCut G F] {U V W}
    (h : m.relCut V W) (hc : (m.comp l).relCut U W) :
    l.relCut U V :=
  m.injective_cut (by rw [← comp_cut, hc.eq, h.eq])

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B C : AC} {F : A.Map B} {H : B.Map C}

theorem Link.surjective_comp [H.C.Faithful] [H.C.Full]
    {X : A.Bundle} {Y : B.Bundle} {Z : C.Bundle} (m : H.Link Y Z) :
    Function.Surjective fun l : F.Link X Y => m.comp l := by
  intro b
  obtain ⟨k,hk⟩ := m.obj.surjective_comp (F := F.C) b.obj
  exact ⟨⟨k, F.sq.bottom X.link Y.link k, F.sq.compat_bottom _ _ _⟩, ext hk⟩

variable [H.G.Vol] [H.PresTilt]

theorem relForm.reflect_trans {X Y Z} {l : F.G.Link X Y} {m : H.G.Link Y Z} {L M N}
    (h : H.relForm m M N) (hc : (H.comp F).relForm (m.comp l) L N) :
    F.relForm l L M :=
  H.injective_mapForm m (by rw [← comp_mapForm, hc.eq, h.eq])

theorem BarePlaceLink.reflect_comp {v : A.BarePlace} {w : B.BarePlace} {x : C.BarePlace}
    (h : H.BarePlaceLink w x) (hc : (H.comp F).BarePlaceLink v x) :
    F.BarePlaceLink v w :=
  F.barePlaceLink_of_shift v w (h.n_eq.symm.trans hc.n_eq) fun t _ _ _ _ _ r =>
    (h.shift t (H.rel_mapForm (H.G.root _) _)).reflect_trans
      (hc.shift t (r.trans (H.rel_mapForm (H.G.root _) _)))

theorem PlaceLink.reflect_comp [A.Tensor] [B.Tensor] [C.Tensor] [H.C.Faithful]
    {v : A.Place} {w : B.Place} {x : C.Place}
    (h : H.PlaceLink w x) (hc : (H.comp F).PlaceLink v x) :
    F.PlaceLink v w := by
  have hv := h.bare.reflect_comp hc.bare
  refine ⟨hv, ?_⟩
  intro t X Y l U V r
  let m := H.root Y
  apply (h.spec t m (m.fiber.rel_cut V)).reflect_trans
  change ((h.bare.red t m.obj).comp (hv.red t l.obj)).relCut _ _
  rw [← h.bare.red_comp hv]
  exact hc.spec t (m.comp l) (r.trans (m.fiber.rel_cut V))

end OAI.NumberTheory.BSD.AC.Map

namespace OAI.NumberTheory.BSD.ArithSys

theorem ExtData.ext {S T : ArithSys} {F : S.A.Strong T.A} {d d' : ExtData S T F}
    (e : d.coord = d'.coord) : d = d' := by
  cases d
  cases d'
  cases e
  rfl

theorem Ext.reflect_factor {S T U : ArithSys} (e : T.Ext U) [e.F.C.Full]
    (F : S.A.Strong T.A) (d : ExtData S U (e.F.comp F)) :
    ∃ d' : ExtData S T F, (e.comp ⟨F, d'⟩).data = d := by
  choose c hc using fun X => (e.coord X).surjective_comp (F := F.toMap) (d.coord X)
  have hf (X) : (e.coord X).fiber.comp (c X).fiber = (d.coord X).fiber :=
    congrArg AC.Map.Link.fiber (hc X)
  obtain ⟨d',hd⟩ := ExtData.exists_of_coordinates (e.u_eq.symm.trans d.u_eq) c
    (fun h => (e.rel_map h).reflect_trans (by rw [hf, hf]; exact d.rel_map h))
    (e.rel_unit.hom.reflect_trans (by rw [hf]; exact d.rel_unit))
    (fun X Y => (e.rel_tens X Y).hom.reflect_trans
      (by rw [hf, AddFun.Link.tens_comp, hf, hf]; exact d.rel_tens X Y))
    (fun b => (e.rel_line b).reflect_trans (Ext.rel_line ⟨_, d⟩ _))
    (fun p _ => (e.rat p).reflect_comp (d.rat p))
  refine ⟨d', ExtData.ext (funext fun X => ?_)⟩
  change (e.coord X).comp (d'.coord X) = _
  rw [hd]
  exact hc X

end OAI.NumberTheory.BSD.ArithSys
