module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn

/-!
# Restriction play
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Filter Skip

variable {C : Context} {g : Glass C.R} {W V : WX C}
variable {x y : W.Box} {X Y Z : Dress C} {i : W.α}

namespace WX

/-- Compatibility of restriction with window steps. -/
lemma Step.skip_sends (s : W.Step V) {x' y' : V.Box}
    (hx : x.BlankG g) (hy : y.BlankG g) (hx' : x'.BlankG g) (hy' : y'.BlankG g)
    (a : s.MatchBox x x') (b : s.MatchBox y y')
    (f : x.SendsG g y) (f' : x'.SendsG g y') :
    here f.hom ≫ₛ s.skip hy hy' b = s.skip hx hx' a ≫ₛ here f'.hom := by
  exact s.skip_sends_proof hx hy hx' hy' a b f f'

/-- Compatibility of restriction with coefficient push. -/
lemma Box.skip_sends (k : g.Over) (f : x.SendsG g y) (f' : x.SendsG (g.trans k) y) :
    here f.hom ≫ₛ y.skip g k = x.skip g k ≫ₛ here f'.hom := by
  exact Box.skip_sends_proof k f


namespace Box.SeesG

lemma refines (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (h : x.Refines y) :
    X.cell.Refines Y.cell := by
  rw [← hx.addr, ← hy.addr]; exact h.addr i

lemma of_refines (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (one : Subsingleton W.α) (h : X.cell.Refines Y.cell) : x.Refines y :=
  .of_addr (i := i) one (by rw [hx.addr,hy.addr]; exact h)

end Box.SeesG
end WX


namespace PlayG

/-- Restriction by payment and quotient. -/
def res (C : Context) (g : Glass C.R) : PlayG C g where
  Runs {_} _ {x y} f := ∃ r : x.SendsG g y, f = r.hom
  step {_ _} s _ _ {_ _ _ _} hx hy hx' hy' a b := by
    rintro _ _ ⟨r,rfl⟩ ⟨r',rfl⟩
    exact s.skip_sends hx hy hx' hy' a b r r'

lemma runs_res (h : x.SendsG g y) (i) :
    (res C g).Runs i h.hom :=
  ⟨h,rfl⟩

lemma runs_refines (h : x.Refines y) (g : Glass C.R) (i) :
    (res C g).Runs i (h.sendsG g).hom :=
  runs_res _ _

lemma works_res (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell)
    (g : Glass C.R) :
    (res C g).Works X.cell Y.cell := by
  apply works
  filter_upwards [hx.block.covers,hy.block.covers] with v a b
  obtain ⟨x,r⟩ := hx.exists_sees a
  obtain ⟨y,s⟩ := hy.exists_sees b
  exact hit _ r.addr s.addr (r.blank.push g) (s.blank.push g)
    (runs_refines (r.of_refines s a.one h) g _)

end PlayG


lemma Dress.Valid.large_sees (h : X.Valid) :
    ∀ᶠ v in C.large, ∃ x : v.w.Box, x.Sees v.i X :=
  h.block.eventually fun _ _ c => h.exists_sees c

lemma Dress.Valid.some_sees (h : X.Valid) :
    ∃ (W : WX C) (i : W.α) (x : W.Box), x.Sees i X := by
  obtain ⟨_,x,e⟩ := h.large_sees.exists
  exact ⟨_,_,x,e⟩


namespace ResPlay

/-- Restriction formula at visible cells. -/
lemma send (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (h : x.Refines y) :
    hx.send hy (h.sendsG g).hom = (PlayG.res C g).arrow X Y :=
  (PlayG.works_res hx.valid hy.valid (hx.refines hy h) g).arrow hx hy
    (PlayG.runs_refines h g i)


variable (g)

lemma id (h : X.Valid) :
    (PlayG.res C g).arrow X X = 𝟙 _ := by
  obtain ⟨_,_,x,r⟩ := h.some_sees
  rw [← send (r.push g) (r.push g) (.refl _),WX.Box.SendsG.hom_id,
    WX.Box.SeesG.send_id]

lemma comp (hx : X.Valid) (hy : Y.Valid) (hz : Z.Valid)
    (h : X.cell.Refines Y.cell) (k : Y.cell.Refines Z.cell) :
    (PlayG.res C g).arrow X Y ≫ (PlayG.res C g).arrow Y Z = (PlayG.res C g).arrow X Z := by
  obtain ⟨_,c,⟨x,r⟩,⟨y,s⟩,⟨z,t⟩⟩ := (hx.block.covers.and
    (hx.large_sees.and (hy.large_sees.and hz.large_sees))).exists
  have u := r.of_refines s c.one h
  have v := s.of_refines t c.one k
  rw [← send (r.push g) (s.push g) u, ← send (s.push g) (t.push g) v,
    ← WX.Box.SeesG.send_comp, WX.Box.SendsG.hom_comp]
  exact send _ _ (u.trans v)


lemma over (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell) :
    ((PlayG.res C g).arrow X Y).over (g.live (C.model.spread (X.support ∪ Y.support))) := by
  obtain ⟨_,_,c,e⟩ := (hx.block.union hy.block).exists_exact
  obtain ⟨x,r⟩ := hx.exists_sees (c.mono Set.subset_union_left)
  obtain ⟨y,s⟩ := hy.exists_sees (c.mono Set.subset_union_right)
  rw [← send (r.push g) (s.push g) (r.of_refines s c.one h), ← e]
  exact WX.Box.SeesG.send_over _ _ _

lemma basis (h : X.Valid) :
    (PlayG.res C g).arrow (X.cell.dress C X.support) X = g.push.map X.basis.hom := by
  obtain ⟨_,_,x,r⟩ := h.some_sees
  rw [← send (r.push g).defaultBasis (r.push g) (.refl _),WX.Box.SendsG.hom_id,
    WX.Box.SeesG.send_eq_iff_ray,id_seq]
  exact (r.push g).ray_basis

variable {g}

lemma push (k : g.Over) (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell) :
    k.push.map ((PlayG.res C g).arrow X Y) = (PlayG.res C (g.trans k)).arrow X Y := by
  obtain ⟨_,c,⟨x,r⟩,⟨y,s⟩⟩ := (hx.block.covers.and (hx.large_sees.and hy.large_sees)).exists
  have u := r.of_refines s c.one h
  erw [← send (r.push g) (s.push g) u,
    ← send ((r.push g).more k) ((s.push g).more k) u]
  exact WX.Box.SeesG.send_more _ _ _ (WX.Box.skip_sends ..)

end ResPlay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
