module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Sails
public import OAI.NumberTheory.Langlands.Port.TensorEnd

/-!
# Passive transport in the ultralimit

`Voyage a b P u` says that port `u` is obtained via bridges `a` and `b`
as a limit of bundle ports satisfying the predicate `P` a.e..
The passive bundles in this representation must have a bridge too.
This notion lets us reason with the partial ports we will encounter,
which might not even exist for some indices.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) (d : Bridge p D W)

def Voyage (P : ∀ i, Port (A i).inB (B i).inB → Prop) (u : Port X.inB Y.inB) : Prop :=
  ∃ (C : ∀ i, (R i).Bundle) (Z : S.Bundle) (c : Bridge p C Z)
    (e : IsoA (X.inB ⊗ₒ Z.inB) Y.inB)
    (f : ∀ i, Mor ((A i).inB ⊗ₒ (C i).inB) (B i).inB),
    .mk Z.inB e = u ∧ (a.tensor c).Sails b f e.hom ∧
      ∀ᶠ i in U.f, ∃ g, P i (.mk (C i).inB g) ∧ g.hom = f i

variable {a b c d} {P P' : ∀ i, Port (A i).inB (B i).inB → Prop}
  {u u' : Port X.inB Y.inB}

theorem Voyage.mono (h : a.Voyage b P u) (m : ∀ᶠ i in U.f, ∀ r, P i r → P' i r) :
    a.Voyage b P' u := by
  obtain ⟨_, _, c, _, f, rfl, sf, hf⟩ := h
  refine ⟨_, _, c, _, f, rfl, sf, ?_⟩
  filter_upwards [hf, m] with i hi hm
  obtain ⟨g,p,r⟩ := hi
  exact ⟨g, hm _ p,r⟩

theorem Voyage.unique (h : a.Voyage b P u) (h' : a.Voyage b P' u')
    (he : ∀ᶠ i in U.f, ∀ x y, P i x → P' i y → x = y) :
    u = u' := by
  obtain ⟨_, _, c, _, f, rfl, sf, hf⟩ := h
  obtain ⟨_, _, d, _, g, rfl, sg, hg⟩ := h'
  obtain ⟨e,_,st,ht⟩ := sails_iso c d (fun i j => (A i).inB ◁ₐ j.hom ≫ₐ g i = f i) (by
    filter_upwards [he, hf, hg] with i eq qi ri
    obtain ⟨_,p,r⟩ := qi
    obtain ⟨_,q,s⟩ := ri
    rw [← r, ← s]
    exact Port.mk_eq_mk.mp (eq _ _ p q))
  refine Port.mk_eq_mk.mpr ⟨e, ((a.sails_aid.tensor st).seq sg).unique sf ?_⟩
  filter_upwards [ht] with i hi
  obtain ⟨_,p,r⟩ := hi
  rw [← r]
  exact p

theorem Voyage.trans {Q : ∀ i, Port (B i).inB (C i).inB → Prop}
    {v : Port Y.inB Z.inB}
    (h : a.Voyage b P u) (k : b.Voyage c Q v) :
    a.Voyage c (fun i z => ∃ x y, P i x ∧ Q i y ∧ x.trans y = z) (u.trans v) := by
  obtain ⟨_,_,d,_,f,rfl,sf,hf⟩ := h
  obtain ⟨_,_,t,_,g,rfl,sg,hg⟩ := k
  rw [Port.trans_mk]
  have sa := (a.sails_assoc d t).inverse (Eventually.of_forall fun _ => (tAssoc ..).hom_inv)
  refine ⟨_,_,d.tensor t,_,_,rfl,sa.seq ((sf.tensor t.sails_aid).seq sg),?_⟩
  filter_upwards [hf, hg] with i qi ri
  obtain ⟨e,p,r⟩ := qi
  obtain ⟨j,q,s⟩ := ri
  rw [← r, ← s]
  exact ⟨_, ⟨_,_,p,q,Port.trans_mk ..⟩, rfl⟩

theorem Sails.voyage_iso {r : ∀ i, IsoA (A i).inB (B i).inB}
    {e : IsoA X.inB Y.inB} (h : a.Sails b (fun i => (r i).hom) e.hom) :
    a.Voyage b (fun i z => z = .ofIso (r i)) (.ofIso e) :=
  ⟨_,_,p.unit,_,_,rfl,a.sails_right.seq h,Eventually.of_forall fun _ => ⟨_,rfl,rfl⟩⟩

theorem Sails.voyage_mk {r : ∀ i, IsoA ((A i).inB ⊗ₒ (C i).inB) (B i).inB}
    {e : IsoA (X.inB ⊗ₒ Z.inB) Y.inB}
    (h : (a.tensor c).Sails b (fun i => (r i).hom) e.hom) :
    a.Voyage b (fun i z => z = .mk _ (r i)) (.mk _ e) :=
  ⟨_,_,c,_,_,rfl,h,Eventually.of_forall fun _ => ⟨_,rfl,rfl⟩⟩

theorem voyage (c : Bridge p C Z) (a : Bridge p A X) (b : Bridge p B Y)
    (h : ∀ᶠ i in U.f, ∃ g, P i (.mk (C i).inB g)) :
    ∃ u, a.Voyage b P u := by
  obtain ⟨e,f,sf,hf⟩ := sails_iso (a.tensor c) b _ h
  exact ⟨_,_,_,c,e,f,rfl,sf,hf⟩

theorem Voyage.insert
    {f : ∀ i, Mor (A i).inB (A i).inB} {g : ∀ i, Mor (B i).inB (B i).inB}
    {x : Mor X.inB X.inB} {y : Mor Y.inB Y.inB}
    (h : a.Voyage b P u) (sf : a.Sails a f x) (sg : b.Sails b g y)
    (eq : ∀ᶠ i in U.f, ∀ r, P i r → r.insert (f i) = g i) :
    u.insert x = y := by
  obtain ⟨_,_,c,e,_,rfl,st,ht⟩ := h
  have w := ((sf.tensor c.sails_aid).seq st).unique (st.seq sg) (by
    filter_upwards [eq,ht] with i ei ri
    obtain ⟨_,p,r⟩ := ri
    rw [← r, ← ei _ p]
    exact (Port.hom_insert_mk ..).symm)
  rw [Port.insert_mk, w, ← Mor.seq_assoc, e.inv_hom, Mor.aid_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
