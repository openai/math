module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Covers.Covers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ties

/-!
# Elimination principles into paired windows

For identities of exterior products on cells, these lemmas reduce
the goal to a sighting in a singleton pair (or triple) of limbs.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open WX Limb

variable {C : Context} {P : Prop}

namespace Context.Block

variable {a b d ab bd abd : Set ℝ}

lemma pair (ha : C.Block a) (hb : C.Block b) (disj : Disjoint a b) (hx : C.Block ab)
    (h : ∀ (W : WX C) (i : W.α) (L M : W.Limb), L.Apart M →
      L.wx.Covers a i → M.wx.Covers b i → W.Covers ab i → P) : P := by
  obtain ⟨W,i,c⟩ := ((ha.union hb).union hx).exists_cover
  have ca : W.Covers a i := c.mono (fun _ v => .inl (.inl v))
  have cb : W.Covers b i := c.mono (fun _ v => .inl (.inr v))
  exact h W i _ _ (ca.apart cb disj) ca.covers cb.covers (c.mono Set.subset_union_right)

lemma triple
    (ha : C.Block a) (hb : C.Block b) (hd : C.Block d)
    (hx : C.Block ab) (hy : C.Block bd) (hz : C.Block abd)
    (d₁ : Disjoint a b) (d₂ : Disjoint b d)
    (d₃ : Disjoint ab d) (d₄ : Disjoint a bd) (d₅ : Disjoint a d)
    (h : ∀ (W : WX C) (i : W.α) (A B D L M : W.Limb),
      A.Under L → B.Under L → B.Under M → D.Under M →
      A.Apart B → B.Apart D → L.Apart D → A.Apart M →
      A.wx.Covers a i → B.wx.Covers b i → D.wx.Covers d i →
      L.wx.Covers ab i → M.wx.Covers bd i → W.Covers abd i → P) : P := by
  have l := (ha.union hb).union hx
  have m := (hb.union hd).union hy
  obtain ⟨W,i,c⟩ := ((l.union m).union hz).exists_cover
  have cl : W.Covers (a ∪ b ∪ ab) i := c.mono (fun _ v => .inl (.inl v))
  have cm : W.Covers (b ∪ d ∪ bd) i := c.mono (fun _ v => .inl (.inr v))
  have ca : W.Covers a i := cl.mono (fun _ v => .inl (.inl v))
  have cb : W.Covers b i := cl.mono (fun _ v => .inl (.inr v))
  have cd : W.Covers d i := cm.mono (fun _ v => .inl (.inr v))
  exact h W i _ _ _ _ _
    (ca.under cl (fun _ v => .inl (.inl v))) (cb.under cl (fun _ v => .inl (.inr v)))
    (cb.under cm (fun _ v => .inl (.inl v))) (cd.under cm (fun _ v => .inl (.inr v)))
    (ca.apart cb d₁) (cb.apart cd d₂)
    (cl.apart cd ((d₅.union_left d₂).union_left d₃))
    (ca.apart cm ((d₁.union_right d₅).union_right d₄))
    ca.covers cb.covers cd.covers
    (cl.covers.mono Set.subset_union_right) (cm.covers.mono Set.subset_union_right)
    (c.mono Set.subset_union_right)

end Context.Block

namespace Dress.Peel

lemma scene {X Y Z : Dress C} (e : Peel X Y Z)
    (h : ∀ (W : WX C) (i : W.α) (L M : W.Limb)
      (x : L.wx.Box) (y : M.wx.Box) (z : W.Box),
      Subsingleton W.α → x.Sees i X → y.Sees i Y → z.Sees i Z →
      PeelBox L M x y z → P) : P := by
  apply e.x.block.pair e.y.block e.disjoint e.z.block
  intro W i L M d cx cy cz
  obtain ⟨x,hx⟩ := e.x.exists_sees cx
  obtain ⟨y,hy⟩ := e.y.exists_sees cy
  obtain ⟨z,hz⟩ := e.z.exists_sees cz
  exact h W i L M x y z cz.one hx hy hz (.of_peel hx hy hz cz.one d e)

lemma scene_assoc {R S T X Y Z : Dress C}
    (l : Peel R S X) (m : Peel S T Y) (n : Peel X T Z) (p : Peel R Y Z)
    (d : Disjoint R.support T.support)
    (h : ∀ (W : WX C) (i : W.α) (A B D L M : W.Limb)
      (u : A.Under L) (v : B.Under L) (t : B.Under M) (s : D.Under M)
      (a : A.wx.Box) (b : B.wx.Box) (d : D.wx.Box)
      (x : L.wx.Box) (y : M.wx.Box) (z : W.Box),
      Subsingleton W.α → a.Sees i R → b.Sees i S → d.Sees i T →
      x.Sees i X → y.Sees i Y → z.Sees i Z →
      PeelBox u.limb v.limb a b x → PeelBox t.limb s.limb b d y →
      PeelBox L D x d z → PeelBox A M a y z → P) : P := by
  apply l.x.block.triple l.y.block m.y.block l.z.block m.z.block n.z.block
    l.disjoint m.disjoint n.disjoint p.disjoint d
  intro W i A B D L M u v t s dl dm dn dp ca cb cd cx cy cz
  obtain ⟨a,ha⟩ := l.x.exists_sees ca
  obtain ⟨b,hb⟩ := l.y.exists_sees cb
  obtain ⟨d',hd⟩ := m.y.exists_sees cd
  obtain ⟨x,hx⟩ := l.z.exists_sees cx
  obtain ⟨y,hy⟩ := m.z.exists_sees cy
  obtain ⟨z,hz⟩ := n.z.exists_sees cz
  exact h W i A B D L M u v t s a b d' x y z cz.one ha hb hd hx hy hz
    (.of_peel ha hb hx cx.one dl l) (.of_peel hb hd hy cy.one dm m)
    (.of_peel hx hd hz cz.one dn n) (.of_peel ha hy hz cz.one dp p)

end Dress.Peel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
