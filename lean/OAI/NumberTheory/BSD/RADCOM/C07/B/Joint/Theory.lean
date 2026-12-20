module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Linear
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

/-!
# Exterior pencil products via a right action

Completes `JointTheory`. As for ordinary exterior products
(`OAI.NumberTheory.BSD.RADCOM.Pencil.Product`), knit the two families of slice pens on the grid,
then extend exactly to its upper hull. For restriction pens acted on by
neutrals, the action is exact separately; no extra compatibility is
needed. Apply with the literal horizontal marker pencil, narrowed to
neutrals, to obtain the joint vertical-horizontal pencil, exact on
the full positive definite domain. Vertex evaluation turns the action
product back into a literal exterior tensor product on split widths.
-/

namespace OAI.NumberTheory.BSD.RADCOM.VMark

open Pen Sheet Arr

section

variable {T : Tower} {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]
variable (a : R.Action N) {F : Pen T R} {G : Pen T N}

private theorem actR_map (Y u u' s) :
    (F.actR a Y).map u u' s = F.map u u' s ⋆[a] Y.id := rfl

private theorem actL_map (X v v' t) :
    (G.actL a X).map v v' t = X.id ⋆[a] G.map v v' t := rfl

private theorem matching (hd : Disjoint F.supp G.supp) :
    Match F.supp G.supp F.dom G.dom
      (fun v => F.actR a (G.obj v)) (fun u => G.actL a (F.obj u)) where
  disjoint := hd
  supp_left _ := rfl
  supp_right _ := rfl
  dom_left _ := rfl
  dom_right _ := rfl
  obj _ _ := rfl
  square _ _ _ _ _ _ := by
    simp only [actL_map, actR_map]
    rwₒ [← a.comp_star_comp, ← a.comp_star_comp, id_comp, id_comp, comp_id, comp_id]

private theorem action [T.Laws] [Pen.Laws]
    [N.Rectangle] [N.PureRects]
    [R.Linear KB] [N.Linear KB] [N.Compatible KB] [a.forget.Linear KB]
    (hf : F.Fine) (hg : G.Fine) (hd : Disjoint F.supp G.supp) :
    (F.prodAct G a).Fine ∧ (F.prodAct G a).ProductAct F G a := by
  have hf' (v) : (F.actR a (G.obj v)).Fine := hf.pushT (a.right _)
  have hg' (u) : (G.actL a (F.obj u)).Fine := hg.pushT (a.left _)
  have k := (matching a hd).knits (fun v _ => (hf' v).act) (fun u _ => (hg' u).act)
    (fun v _ => (hf' v).linear) (fun u _ => (hg' u).linear)
  let H := F.boxAct G a
  have ex : H.RawEx := k.rawEx (fun v _ => (hf' v).ex.rawEx) (fun u _ => (hg' u).ex.rawEx)
  have lin : H.Linear := k.linear (fun v _ => (hf' v).linear)
  have sub := ex.toWidths.subset_up
  refine ⟨⟨ex.up_ex, ex.rawLex.up_linear lin, ?_⟩, ⟨⟨rfl, hd, ?_, ?_, ?_⟩, rfl⟩⟩
  · exact (boxDom_nonempty hf.nonempty hg.nonempty).mono sub
  · exact fun hu hv => sub (k.slices.mem hu hv)
  · exact fun hu hv => (ex.rawLex.up_eqOn.obj (k.slices.mem hu hv)).trans (k.slices.obj_left hu hv)
  · intro u u' v v' s t hu hu' hv hv' hs ht
    refine (ex.rawLex.up_eqOn.map (k.slices.mem hu hv) (k.slices.mem hu' hv')
      (split_mul_mem hs ht)).trans ?_
    refine (k.slices.map_mul k.act hu hu' hv hv' hs ht).trans ?_
    rwₒ [actL_map, actR_map, ← a.comp_star_comp, id_comp, comp_id]

end

private lemma fine {T : Tower} {C : Sheet} [C.Linear KB] {F : Pen T C} {s} (h : F.PD s) :
    F.Fine := ⟨h.ex, h.linear, h.nonempty⟩

public theorem jointTheory [Pen.Laws] [Coh.MarkerAPI] : JointTheory where
  action hf hg hd := action _ hf hg hd
  joint {T} _ _ _ {W} _ {P} _ {h v y z} hv hd := by
    have hm := W.marker_pd T z
    have hn : (W.marker T z).All W.Neutral :=
      fun _ hu => W.neutral_horiz _ ((hm.mem_iff).mp hu)
    have hn' : (W.nmarker T z).PD z := hm.narrow hn
    have hv' := hv.pd
    obtain ⟨f, p⟩ := action (W.ract P) (fine hv') (fine hn')
      (by rwa [hv'.supp, hn'.supp])
    have j : (v.joint z).PD (y ∪ z) := by
      unfold joint
      refine ⟨f.ex, f.linear, ?_, ?_⟩
      · rw [p.supp, hv'.supp, hn'.supp]
      · rw [p.dom, hv'.supp, hn'.supp, hv'.dom, hn'.dom, hull_boxDom_pdDom hd]
    refine ⟨j, p, fun i => j.pushT (W.vertex P i), fun B w => ?_⟩
    have p' := p.push (W.vertex P (.slot B w)) (W.C.narrowIncl W.Neutral)
      (W.ob_vertex_star P _) (W.arr_vertex_star P _)
    exact ⟨p'.restrict rfl rfl Set.Subset.rfl Set.Subset.rfl (EqOn.refl ..)
      hn.push_narrow.symm, p'.dom⟩

end OAI.NumberTheory.BSD.RADCOM.VMark
