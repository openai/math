module

public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk

/-! # Walks in a bounded ultraproduct -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

variable {G H : Graph}
  {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C}

structure Drifts (w : Walk G H)
    (s : ∀ i, G.Rep (C i).Obj) (t : ∀ i, H.Rep (C i).Obj)
    (U : UFrame I) where
  ok : I → G.Obj → Prop
  iso {i v} : ok i v → ((s i).obj v ≅ (t i).obj (w.obj v))
  eventually (v) : ∀ᶠ i in U.f, ok i v
  costs {x y} (e : G.edge x y) :
    ∀ᶠ i in U.f, ∀ hx hy,
      (w.path e).Costs (t i) ((iso hx).inv ≫ (s i).map e ≫ (iso hy).hom)

variable {w : Walk G H} {s s' : ∀ i, G.Rep (C i).Obj} {t t' : ∀ i, H.Rep (C i).Obj}

def Drifts.like (d : Drifts w s t U)
    (l : ∀ i, s' i ≅ s i) (r : ∀ i, t i ≅ t' i) : Drifts w s' t' U where
  ok := d.ok
  iso h := Graph.Rep.isoAt (l _) _ ≪≫ d.iso h ≪≫ Graph.Rep.isoAt (r _) _
  eventually := d.eventually
  costs {x y} e := by
    filter_upwards [d.costs e] with i a hx hy
    have n : (s' i).map e ≫ (Graph.Rep.isoAt (l i) y).hom =
        (Graph.Rep.isoAt (l i) x).hom ≫ (s i).map e := (l i).hom.naturality e
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc ((s' i).map e), n, Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using (a hx hy).iso (r i)

variable {A : TriCat.{0}} {F : K.pre.Obj ⥤ A} (st : K.EventuallyExact F)
include st

lemma flipped {x y : K.pre.Obj} (f : x ⟶ y)
    (h : ∀ᶠ i in U.f, IsIso ((K.eval i).h.map f)) :
    ∃ (g : y ⟶ x), ∃ (_ : IsIso (F.map f)), F.map g = inv (F.map f) ∧
      ∀ i, ∀ (_ : IsIso ((K.eval i).h.map f)),
        (K.eval i).h.map g = inv ((K.eval i).h.map f) := by
  classical
  let g : y ⟶ x :=
    K.hom fun i => if hi : IsIso ((K.eval i).h.map f) then @inv _ _ _ _ ((K.eval i).h.map f) hi else 0
  have m (i) (hi : IsIso ((K.eval i).h.map f)) :
      (K.eval i).h.map g = inv ((K.eval i).h.map f) := by simp [g, hi]; rfl
  have u := st.map_isIso h
  refine ⟨g, u, ?_, m⟩
  rw [← cancel_epi (F.map f), IsIso.hom_inv_id, ← F.map_id, ← F.map_comp]
  apply st.map_eq
  filter_upwards [h] with i hi
  rw [Functor.map_comp, m i hi, IsIso.hom_inv_id, (K.eval i).h.map_id]

variable {S : G.Rep K.pre.Obj} {T : H.Rep K.pre.Obj}

lemma trail {x y} (c : Trail H x y) (f : T.obj x ⟶ T.obj y)
    (h : ∀ᶠ i in U.f, c.Costs (T.post (K.eval i).h) ((K.eval i).h.map f)) :
    c.Costs (T.post F) (F.map f) := by
  cases c with
  | edge e => exact st.map_eq (f := f) (g := T.map e) h
  | zag i a b j =>
    obtain ⟨p, hpa, hp, pp⟩ := flipped st (T.map a)
      (h.mono fun _ h => by obtain ⟨l, _⟩ := h; exact l)
    obtain ⟨q, hqa, hq, pq⟩ := flipped st (T.map j)
      (h.mono fun _ h => by obtain ⟨_, r, _⟩ := h; exact r)
    refine ⟨hpa,hqa, ?_⟩
    change F.map f = F.map (T.map i) ≫ inv (F.map (T.map a)) ≫
      F.map (T.map b) ≫ inv (F.map (T.map j))
    rw [← hp, ← hq, ← F.map_comp, ← F.map_comp, ← F.map_comp]
    apply st.map_eq
    filter_upwards [h] with k l
    obtain ⟨la,lj,e⟩ := l
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, pp k la, pq k lj]
    exact e

lemma floats (d : Drifts w (fun i => S.post (K.eval i).h) (fun i => T.post (K.eval i).h) U) :
    w.Follows (S.post F) (T.post F) := by
  classical
  let f (x) : S.obj x ⟶ T.obj (w.obj x) :=
    K.hom fun i => if h : d.ok i x then (d.iso h).hom else 0
  let g (x) : T.obj (w.obj x) ⟶ S.obj x :=
    K.hom fun i => if h : d.ok i x then (d.iso h).inv else 0
  have mf i x (h : d.ok i x) :
      (K.eval i).h.map (f x) = (d.iso h).hom := by simp [f,h]
  have mg i x (h : d.ok i x) :
      (K.eval i).h.map (g x) = (d.iso h).inv := by simp [g,h]
  have fg x : F.map (f x) ≫ F.map (g x) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    apply st.map_eq
    filter_upwards [d.eventually x] with i h
    rw [Functor.map_comp, mf i x h, mg i x h, (K.eval i).h.map_id]
    exact (d.iso h).hom_inv_id
  have gf x : F.map (g x) ≫ F.map (f x) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    apply st.map_eq
    filter_upwards [d.eventually x] with i h
    rw [Functor.map_comp, mf i x h, mg i x h, (K.eval i).h.map_id]
    exact (d.iso h).inv_hom_id
  refine ⟨⟨fun x => ⟨_,_,fg x,gf x⟩, ?_⟩⟩
  intro x y e
  change (w.path e).Costs (T.post F) (F.map (g x) ≫ F.map (S.map e) ≫ F.map (f y))
  rw [← F.map_comp, ← F.map_comp]
  apply trail st
  filter_upwards [d.costs e, d.eventually x, d.eventually y] with i h hx hy
  rw [Functor.map_comp, Functor.map_comp, mf i y hy, mg i x hx]
  exact h hx hy

omit st in
theorem Drifts.follows {X : G.Rep K.cat.Obj} {Y : H.Rep K.cat.Obj}
    (d : Drifts w s t U) (v : K.Valid) (thin : K.Thin)
    (left : K.Issues s X) (right : K.Issues t Y) :
    w.Follows X Y := by
  obtain ⟨_,l,⟨a⟩⟩ := left
  obtain ⟨_,r,⟨b⟩⟩ := right
  refine ((floats (v.evExact thin) ?_).right b).left a.symm
  exact d.like (fun i => (l i).some) (fun i => (r i).some.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
