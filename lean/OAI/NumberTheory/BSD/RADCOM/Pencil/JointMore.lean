module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap

/-!
# More operations on pencil product grids
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} [T.BasicLaws] {C : Sheet} [C.Tensor]
  {F G H F' G' H' I FG GI : Pen T C}

/-- If H is triple joint associated to the right,
then it is also triple joint associated to the left,
using any left joint restricted to its split domain. -/
theorem Joint.assoc_left_grid
    (j : H.Joint F GI) (fg : FG.Joint F G) (gi : GI.Joint G I)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (hfg : FG.Act) (hh : H.Act) :
    H.Joint (FG.over (boxDom F.dom G.dom)) I where
  supp := by rw [j.supp, gi.supp, ← Finset.union_assoc, ← fg.supp]; rfl
  disjoint := by
    have hd := j.disjoint
    rw [gi.supp, Finset.disjoint_union_right] at hd
    simp [fg.supp, Finset.disjoint_union_left, hd.2, gi.disjoint]
  mem := by
    rintro _ _ ⟨u,hu,v,hv,rfl⟩ hw
    rw [add_assoc]
    exact j.mem hu (gi.mem hv hw)
  obj := by
    rintro _ _ ⟨u,hu,v,hv,rfl⟩ hw
    rw [add_assoc, j.obj hu (gi.mem hv hw), gi.obj hv hw, ← mul_assoc,
      ← fg.obj hu hv]
    rfl
  map := by
    rintro _ _ w w' x z ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ hw hw' hx hz
    rw [over_map]
    refine (sections_split ((hf.width hu').sub (hf.width hu))
      ((hg.width hv').sub (hg.width hv)) fg.disjoint).ind
      (fun x => H.map (u+v+w) (u'+v'+w') (x*z) =
        FG.map (u+v) (u'+v') x * I.map w w' z) ?_ ?_ hx
    · rintro _ ⟨s,hs,t,ht,rfl⟩
      rw [fg.map hu hu' hv hv' hs ht, add_assoc, add_assoc, mul_assoc s,
        j.map hu hu' (gi.mem hv hw) (gi.mem hv' hw') hs (split_mul_mem ht hz),
        gi.map hv hv' hw hw' ht hz, mul_assoc]
    · intro s t hs ht h1 h2
      rw [add_mul, hh.map_add
        (by rw [add_assoc]; exact j.mem hu (gi.mem hv hw))
        (by rw [add_assoc]; exact j.mem hu' (gi.mem hv' hw'))
        (split_mul_mem hs hz) (split_mul_mem ht hz),
        hfg.map_add (fg.mem hu hv) (fg.mem hu' hv') hs ht, h1, h2]
      rwₒ [Arr.add_mul_arr]

/-- Assemble split isomorphisms into an isomorphism on the grid. -/
theorem Joint.isoOn_boxDom (j : H.Joint F G) (j' : H'.Joint F' G')
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (hh : H.Act) (hh' : H'.Act)
    (hdf : F.dom ⊆ F'.dom) (hdg : G.dom ⊆ G'.dom)
    {a b c : HMat ℕ → C.Arr}
    (ha : F.IsoOn F' a F.dom) (hb : G.IsoOn G' b G.dom)
    (hc : ∀ u ∈ F.dom, ∀ v ∈ G.dom, c (u+v) = a u * b v) :
    H.IsoOn H' c (boxDom F.dom G.dom) := by
  have hi := j.mulIsoBox j' (ha.mono Set.inter_subset_left) (hb.mono Set.inter_subset_left)
  rw [Set.inter_eq_self_of_subset_left hdf, Set.inter_eq_self_of_subset_left hdg] at hi
  apply (hi.uncurryBox hf hg j.disjoint hh hh'
    (Set.subset_inter j.subset ((boxDom_mono hdf hdg).trans j'.subset))).congr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  rw [uncurryBox_add hf hg j.disjoint _ hu hv, hc _ hu _ hv]

end OAI.NumberTheory.BSD.RADCOM.Pen
