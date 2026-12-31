module

public import OAI.NumberTheory.Langlands.AG.Fluid.Cover
import OAI.NumberTheory.Langlands.AG.Fluid.Join

/-!
# Comparison of legs across overlaps
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid.Cover

variable {k : Type} [CommRing k] {X F : Fluid k} {H : Cover X}
  {i j n : H.I} {M : H.Data F} {P : Pool F}
  {A B C : CommAlgCat.{0} k}
  {y : X.obj A} {a : X.hom (H.x i) y} {b : X.hom (H.x j) y} {c : X.hom (H.x n) y}
  {m : F.obj A}
  {u u' : F.hom (M.x i) m} {v : F.hom (M.x j) m} {w : F.hom (M.x n) m}

def Span.Match (s : Span a b) (u : F.hom (M.x i) m) (v : F.hom (M.x j) m) : Prop :=
  ∃ e, ⌊e⌋ₐ = ⌊s.f⌋ₐ ∧ M.l s.e ≫ₐ e = u ∧ M.r s.e ≫ₐ e = v

namespace Span.Match
variable {s : Span a b}

lemma left (h : s.Match u v) : ⌊u⌋ₐ = ⌊a⌋ₐ := by
  obtain ⟨e,he,rfl,-⟩ := h
  rw [base_comp, he, M.left, ← base_comp, s.left]

lemma right (h : s.Match u v) : ⌊v⌋ₐ = ⌊b⌋ₐ := by
  obtain ⟨e,he,-,rfl⟩ := h
  rw [base_comp, he, M.right, ← base_comp, s.right]

lemma postTo (h : s.Match u v) {z : X.obj B} {t : F.obj B}
    (f : X.hom y z) (g : F.hom m t) (he : ⌊g⌋ₐ = ⌊f⌋ₐ)
    {a' : X.hom (H.x i) z} {b' : X.hom (H.x j) z}
    (e : a ≫ₐ f = a') (d : b ≫ₐ f = b') :
    (s.postTo f e d).Match (u ≫ₐ g) (v ≫ₐ g) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact ⟨p ≫ₐ g,by simp [postTo, hp, he],(assoc ..).symm,(assoc ..).symm⟩

lemma exists_left (d : M.Valid P) (s : Span a b) (hv : ⌊v⌋ₐ = ⌊b⌋ₐ) :
    ∃ u, s.Match u v := by
  obtain ⟨e,he,rfl⟩ := (d.right s.e).lift ⌊s.f⌋ₐ v
    (by rw [hv, M.right, ← base_comp, s.right])
  exact ⟨_,e,he,rfl,rfl⟩

lemma cart (d : M.Valid P) (h : s.Match u v) (cv : Cart v) : Cart u := by
  obtain ⟨e,_,rfl,rfl⟩ := h
  exact (d.left s.e).comp ((d.right s.e).of_comp cv)

variable [Moves F]

lemma triangle (d : M.Valid P) {t : Span b c} {r : Span a c}
    (hs : s.Match u v) (ht : t.Match v w) (hr : r.Match u' w) : u = u' := by
  have loc := d.fill s.e t.e r.e s.f t.f r.f
    (s.left.trans r.left.symm) (s.right.trans t.left.symm) (t.right.trans r.right.symm)
  refine P.detect (d.good i) (hs.left.trans hr.left.symm) (loc.mono ?_)
  obtain ⟨es,bs,ls,rs⟩ := hs
  obtain ⟨et,bt,lt,rt⟩ := ht
  obtain ⟨er,br,lr,rr⟩ := hr
  rintro B φ ⟨z,S,T,R,bS,bT,bR,cs,h₁,h₂,h₃⟩ -
  obtain ⟨_,g,bg,cg⟩ := move m φ
  refine ⟨_,g,bg,cg,?_⟩
  obtain ⟨k,bk,hk⟩ := cs.lift (𝟙 _) (es ≫ₐ g) (by simp [bS,bs,bg])
  have kt : T ≫ₐ k = et ≫ₐ g := by
    apply (d.left t.e).ext (by simp [bT,bk,bt,bg])
    rw [← assoc, ← h₂, assoc, hk, ← assoc, rs, ← assoc, lt]
  have kr : R ≫ₐ k = er ≫ₐ g := by
    apply (d.right r.e).ext (by simp [bR,bk,br,bg])
    rw [← assoc, ← h₃, assoc, kt, ← assoc, rt, ← assoc, rr]
  rw [← ls, assoc, ← hk, ← assoc, h₁, assoc, kr, ← assoc, lr]

lemma unique [Moves X] (hc : H.Valid) (d : M.Valid P) {t : Span a b}
    (hs : s.Match u v) (ht : t.Match u' v) : u = u' := by
  refine P.detect (d.good i) (hs.left.trans ht.left.symm) ((hc.cover a a).mono ?_)
  intro B φ h _
  obtain ⟨_,f,rfl,-⟩ := move y φ
  obtain ⟨r⟩ := h f rfl
  obtain ⟨_,g,bg,cg⟩ := move m ⌊f⌋ₐ
  have hs' := hs.postTo f g bg rfl rfl
  have ht' := ht.postTo f g bg rfl rfl
  obtain ⟨u₀,hr⟩ := exists_left d r hs'.left
  exact ⟨_,g,bg,cg,(triangle d hr hs' hs').symm.trans (triangle d hr hs' ht')⟩

end Span.Match

structure Twin (a : X.hom (H.x i) y) (b : X.hom (H.x j) y)
    (u : F.hom (M.x i) m) (v : F.hom (M.x j) m) : Prop where
  left : ⌊u⌋ₐ = ⌊a⌋ₐ
  right : ⌊v⌋ₐ = ⌊b⌋ₐ
  test {B : _} {z : X.obj B} {t : F.obj B} (f : X.hom y z) (g : F.hom m t)
    (he : ⌊g⌋ₐ = ⌊f⌋ₐ) (s : Span (a ≫ₐ f) (b ≫ₐ f)) : s.Match (u ≫ₐ g) (v ≫ₐ g)

def Span.castEq (s : Span a b) {a' b'} (e : a = a') (d : b = b') : Span a' b' where
  e := s.e
  f := s.f
  left := s.left.trans e
  right := s.right.trans d

namespace Twin

lemma now (h : Twin a b u v) (s : Span a b) : s.Match u v := by
  have := h.test (X.id _) (F.id _) (by simp) (s.castEq (by simp) (by simp))
  rw [F.comp_id,F.comp_id] at this
  exact this

lemma post (h : Twin a b u v) {z : X.obj B} {t : F.obj B}
    (f : X.hom y z) (g : F.hom m t) (he : ⌊g⌋ₐ = ⌊f⌋ₐ) :
    Twin (a ≫ₐ f) (b ≫ₐ f) (u ≫ₐ g) (v ≫ₐ g) where
  left := by simp [h.left, he]
  right := by simp [h.right, he]
  test f' g' he' s := by
    rw [F.assoc,F.assoc]
    exact h.test (f ≫ₐ f') (g ≫ₐ g') (by simp [he,he']) (s.castEq (assoc ..) (assoc ..))

variable [Free X] [Moves F]

lemma unique (hc : H.Valid) (d : M.Valid P) (h : Twin a b u v) (h' : Twin a b u' v) :
    u = u' := by
  refine P.detect (d.good i) (h.left.trans h'.left.symm) ((hc.cover a b).mono ?_)
  intro B φ k _
  obtain ⟨_,f,rfl,-⟩ := move y φ
  obtain ⟨s⟩ := k f rfl
  obtain ⟨_,g,e,c⟩ := move m ⌊f⌋ₐ
  exact ⟨_,g,e,c,(h.test f g e s).unique hc d (h'.test f g e s)⟩

lemma exists_left (hc : H.Valid) (d : M.Valid P)
    (a : X.hom (H.x i) y) (hv : ⌊v⌋ₐ = ⌊b⌋ₐ) : ∃ u, Twin a b u v := by
  let R {B} {o : F.obj B} (u : F.hom (M.x i) o) (g : F.hom m o) :=
    ∃ (z : X.obj B) (f : X.hom y z), ⌊g⌋ₐ = ⌊f⌋ₐ ∧
      ∃ s : Span (a ≫ₐ f) (b ≫ₐ f), s.Match u (v ≫ₐ g)
  have hj : Join ⌊a⌋ₐ R := by
    constructor
    · refine (hc.cover a b).mono fun φ h _ => ?_
      obtain ⟨_,f,rfl,-⟩ := move y φ
      obtain ⟨s⟩ := h f rfl
      obtain ⟨_,g,e,c⟩ := move m ⌊f⌋ₐ
      obtain ⟨u,hu⟩ := Span.Match.exists_left d s (v := v ≫ₐ g) (by simp [hv,e])
      exact ⟨_,g,u,e,c,_,f,e,s,hu⟩
    · rintro _ _ _ _ ⟨_,f,e,_,h⟩
      rw [h.left,e,base_comp]
    · rintro _ _ _ _ _ _ ⟨_,f,e,s,h⟩ g
      rename_i z
      obtain ⟨_,t,bt,-⟩ := move z ⌊g⌋ₐ
      exact ⟨_,f ≫ₐ t,by simp [e,bt],s.postTo t (assoc ..) (assoc ..),by
        rw [← F.assoc]; exact h.postTo t g bt.symm (assoc ..) (assoc ..)⟩
    · rintro _ _ _ _ _ ⟨_,f,e,s,h⟩ ⟨_,f',e',s',h'⟩
      obtain ⟨t,bt,rfl⟩ := (all_cart f).lift (𝟙 _) f' (by rw [Category.comp_id, ← e, e'])
      have hh := h.postTo t (F.id _) (by simp [bt]) (assoc ..) (assoc ..)
      rw [comp_id,comp_id] at hh
      exact hh.unique hc d h'
  obtain ⟨u,hu,tu⟩ := hj.solve P (d.good i)
  refine ⟨u,hu,hv,fun f g he s => ?_⟩
  obtain ⟨u',hs⟩ := Span.Match.exists_left d s (v := v ≫ₐ g) (by simp [hv,he])
  rw [tu (show R u' g from ⟨_,f,he,s,hs⟩)]
  exact hs

lemma triangle (hc : H.Valid) (d : M.Valid P)
    (h : Twin a b u v) (k : Twin b c v w) (e : Twin a c u' w) : u = u' := by
  refine P.detect (d.good i) (h.left.trans e.left.symm)
    (((hc.cover a b).and ((hc.cover b c).and (hc.cover a c))).mono ?_)
  rintro B φ ⟨hs,ht,hr⟩ -
  obtain ⟨_,f,rfl,-⟩ := move y φ
  obtain ⟨s⟩ := hs f rfl
  obtain ⟨t⟩ := ht f rfl
  obtain ⟨r⟩ := hr f rfl
  obtain ⟨_,g,bg,c⟩ := move m ⌊f⌋ₐ
  exact ⟨_,g,bg,c,(h.test f g bg s).triangle d (k.test f g bg t) (e.test f g bg r)⟩

lemma link (hc : H.Valid) (d : M.Valid P)
    (h : Twin a c u w) (k : Twin b c v w) : Twin a b u v := by
  obtain ⟨u',e⟩ := exists_left hc d a k.left
  rwa [← triangle hc d e k h]

lemma cart (hc : H.Valid) (d : M.Valid P) (hm : P.ok m)
    (h : Twin a b u v) (cv : Cart v) : Cart u := by
  refine P.clear (d.good i) hm ((hc.cover a b).mono ?_)
  intro B φ hs _
  obtain ⟨_,f,rfl,-⟩ := move y φ
  obtain ⟨s⟩ := hs f rfl
  obtain ⟨_,g,bg,c⟩ := move m ⌊f⌋ₐ
  exact ⟨_,g,bg,c,(h.test f g bg s).cart d (cv.comp c)⟩

end Twin
end Fluid.Cover
end OAI.NumberTheory.Langlands.AG
