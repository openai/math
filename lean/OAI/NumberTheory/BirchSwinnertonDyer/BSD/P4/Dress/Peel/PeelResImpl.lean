module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.PeelBox.PeelSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes

/-!
# Witnessing exteriority of restriction
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel
open WX Limb _root_.CategoryTheory CategoryTheory

variable {C : Context} {X Y Z X' Y' Z' : Dress C}
variable (h : Peel X Y Z) (k : Peel X' Y' Z')

include h k in
lemma scene_pair {P : Prop} (d : Disjoint (X.support ∪ X'.support) (Y.support ∪ Y'.support))
    (e : ∀ (W : WX C) (p : W.α) (L M : W.Limb)
      (x : L.wx.Box) (y : M.wx.Box) (z : W.Box)
      (x' : L.wx.Box) (y' : M.wx.Box) (z' : W.Box),
      Subsingleton W.α →
      x.Sees p X → y.Sees p Y → z.Sees p Z →
      x'.Sees p X' → y'.Sees p Y' → z'.Sees p Z' →
      PeelBox L M x y z → PeelBox L M x' y' z' → P) : P := by
  apply (h.x.block.union k.x.block).pair (h.y.block.union k.y.block) d (h.z.block.union k.z.block)
  intro W p L M a cx cy cz
  obtain ⟨x,hx⟩ := h.x.exists_sees (cx.mono Set.subset_union_left)
  obtain ⟨x',hx'⟩ := k.x.exists_sees (cx.mono Set.subset_union_right)
  obtain ⟨y,hy⟩ := h.y.exists_sees (cy.mono Set.subset_union_left)
  obtain ⟨y',hy'⟩ := k.y.exists_sees (cy.mono Set.subset_union_right)
  obtain ⟨z,hz⟩ := h.z.exists_sees (cz.mono Set.subset_union_left)
  obtain ⟨z',hz'⟩ := k.z.exists_sees (cz.mono Set.subset_union_right)
  exact e W p L M x y z x' y' z' cz.one hx hy hz hx' hy' hz'
    (.of_peel hx hy hz cz.one a h)
    (.of_peel hx' hy' hz' cz.one a k)

include h k in
lemma res_impl (i : X.cell.Refines X'.cell) (j : Y.cell.Refines Y'.cell)
    (m : Z.cell.Refines Z'.cell)
    (d : Disjoint (X.support ∪ X'.support) (Y.support ∪ Y'.support)) :
    Z.res Z' = (peel X Y Z).map (peel X' Y' Z') (X.res X') (Y.res Y') := by
  apply h.scene_pair k d
  intro W p L M x y z x' y' z' one hx hy hz hx' hy' hz' b b'
  have r := hx.of_refines hx' one i
  have s := hy.of_refines hy' one j
  have t := hz.of_refines hz' one m
  exact b.eq_map b' one hx hy hz hx' hy' hz'
    (hx.send_res hx' r) (hy.send_res hy' s) (hz.send_res hz' t)
    (b.square_sends b' _ _ _ _ _ _ r.sends s.sends t.sends)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel
