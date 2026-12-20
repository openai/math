module

public import OAI.NumberTheory.BSD.C02.Slot
public import OAI.NumberTheory.HeckeWeil.T.Basic.Score
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Scored tensor formats

Bundled sparse scored formats as in the HW.T generator formalism.
A tensor on format `F` is a function from its slot (possible tuples of
letter assignments); tuple assignments not listed are taken as zeros.
Score is a total score, required to be expressible as a sum of site scores
(and a constant). `F.rel s` is the equivalence relation "agree at site s".
`F.IsBox` means assignments fill the Cartesian product.

`F.Emb G e` is format embedding. `F.Match G x y` is tensor congruence,
respecting sites, on support. `F.MatchLE G x y` allows scores on the second
tensor to be higher.

Includes expansion (each format embeds into some box of the same site
support) and direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open ExtendedRiemannHypothesis (View)
open Transcendence.Tensor (Layout)
open scoped Classical

structure Format (S : Type) where
  slot : Slot
  view : View S slot
  score : slot → ℝ
  sep : view.Separates
  valid : view.Score score

namespace Format

variable {S T : Type}

instance : CoeSort (Format S) Type := ⟨fun F => F.slot⟩

abbrev rel (F : Format S) := F.view.rel
abbrev supp (F : Format S) := F.view.supp

def IsBox (F : Format S) : Prop :=
  ∀ (x : S → F), ∃ y, ∀ s, F.rel s y (x s)

variable {F G H : Format S}

@[implicit_reducible] def IsBox.layout (h : F.IsBox) : Layout S F where
  rel := F.rel
  equivalence := F.view.equivalence
  separate := fun h => F.sep h
  glue _ := h

@[simp] theorem IsBox.layout_view (h : F.IsBox) : h.layout.view = F.view := rfl

/-! ## Embeddings and congruence -/

structure Emb (F G : Format S) (e : F → G) : Prop where
  rel : ∀ s x y, G.rel s (e x) (e y) ↔ F.rel s x y
  score : ∀ x, G.score (e x) = F.score x

theorem Emb.injective {e : F → G} (h : F.Emb G e) : Function.Injective e := by
  intro x y he
  apply F.sep
  intro s
  apply (h.rel s x y).mp
  rw [he]

theorem Emb.supp {e : F → G} (h : F.Emb G e) : F.supp ⊆ G.supp := by
  rintro s ⟨x,y,hn⟩
  exact ⟨_, _, fun H => hn ((h.rel s x y).mp H)⟩

theorem Emb.refl (F : Format S) : F.Emb F id :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => rfl⟩

theorem Emb.trans {e : F → G} {f : G → H} (h : F.Emb G e) (h' : G.Emb H f) :
    F.Emb H (fun x => f (e x)) :=
  ⟨fun s x y => (h'.rel ..).trans (h.rel s x y),
    fun x => (h'.score _).trans (h.score x)⟩

theorem Emb.symm {e : F ≃ G} (h : F.Emb G e) : G.Emb F e.symm := by
  constructor
  · intro s x y; rw [← h.rel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro x; rw [← h.score, Equiv.apply_symm_apply]

section

variable {A : Type*} [Zero A] {t : F → A} {u : G → A} {v : H → A}

/-- Match on support, with a prescribed comparison of scores. -/
def Corresponds (r : ℝ → ℝ → Prop) (F G : Format S) (t : F → A) (u : G → A) : Prop :=
  ∃ (Z : Type) (x : Z → F) (y : Z → G),
    (∀ s i j, F.rel s (x i) (x j) ↔ G.rel s (y i) (y j)) ∧
    (∀ a, t a ≠ 0 → a ∈ Set.range x) ∧
    (∀ b, u b ≠ 0 → b ∈ Set.range y) ∧
    (∀ i, r (F.score (x i)) (G.score (y i))) ∧
    (∀ i, t (x i) = u (y i))

abbrev Match (F G : Format S) (t : F → A) (u : G → A) := Corresponds Eq F G t u

abbrev MatchLE (F G : Format S) (t : F → A) (u : G → A) := Corresponds (· ≤ ·) F G t u

variable {r : ℝ → ℝ → Prop}

theorem Corresponds.trans_of (h : Corresponds r F G t u) (k : Corresponds r G H u v)
    (tr : ∀ {a b c}, r a b → r b c → r a c) : Corresponds r F H t v := by
  obtain ⟨I,x,y,rel,xs,ys,hr,ht⟩ := h
  obtain ⟨J,w,z,rel',ws,zs,hr',ht'⟩ := k
  refine ⟨{p : I × J // y p.1 = w p.2}, fun p => x p.val.1, fun p => z p.val.2, ?_,?_,?_,?_,?_⟩
  · intro s p q
    rw [rel, p.property, q.property, rel']
  · intro a ha
    obtain ⟨i,rfl⟩ := xs a ha
    rw [ht] at ha
    obtain ⟨j,hj⟩ := ws _ ha
    exact ⟨⟨(i,j),hj.symm⟩, rfl⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := zs a ha
    rw [← ht'] at ha
    obtain ⟨i,hi⟩ := ys _ ha
    exact ⟨⟨(i,j),hi⟩, rfl⟩
  · intro p; apply tr (hr _); rw [p.property]; exact hr' _
  · intro p; rw [ht, p.property, ht']

theorem Corresponds.post {B : Type*} [Zero B] (h : Corresponds r F G t u)
    (f : A → B) (hf : f 0 = 0) :
    Corresponds r F G (fun x => f (t x)) (fun y => f (u y)) := by
  obtain ⟨I,x,y,rel,xs,ys,hr,ht⟩ := h
  refine ⟨I,x,y,rel,?_,?_,hr,fun i => congrArg _ (ht i)⟩
  · intro a ha; apply xs a; intro h; apply ha; exact (congrArg f h).trans hf
  · intro a ha; apply ys a; intro h; apply ha; exact (congrArg f h).trans hf

theorem Corresponds.trans [Trans r r r] (h : Corresponds r F G t u)
    (k : Corresponds r G H u v) : Corresponds r F H t v :=
  h.trans_of k (fun a b => Trans.trans a b)

theorem Corresponds.symm (h : F.Match G t u) : G.Match F u t := by
  obtain ⟨I,x,y,rel,xs,ys,hr,ht⟩ := h
  exact ⟨I,y,x,fun s i j => (rel s i j).symm,ys,xs,fun i => (hr i).symm,fun i => (ht i).symm⟩

theorem Corresponds.le (h : F.Match G t u) : F.MatchLE G t u := by
  obtain ⟨I,x,y,rel,xs,ys,hr,ht⟩ := h
  exact ⟨I,x,y,rel,xs,ys,fun i => le_of_eq (hr i),ht⟩

theorem Emb.match_of {e : F → G} (h : F.Emb G e) (ht : ∀ x, u (e x) = t x)
    (cov : ∀ y, u y ≠ 0 → y ∈ Set.range e) : F.Match G t u :=
  ⟨F,id,e,fun s i j => (h.rel s i j).symm,fun a _ => ⟨a,rfl⟩,cov,
    fun i => (h.score i).symm,fun i => (ht i).symm⟩

theorem Emb.match_extend {e : F → G} (h : F.Emb G e) (t : F → A) :
    F.Match G t (Function.extend e t 0) := by
  apply h.match_of (fun x => h.injective.extend_apply _ _ _)
  intro y hy
  by_contra hn
  exact hy (Function.extend_apply' _ _ _ hn)

theorem Emb.match_equiv {e : F ≃ G} (h : F.Emb G e) (ht : ∀ x, u (e x) = t x) :
    F.Match G t u :=
  h.match_of ht (fun y _ => e.surjective y)

theorem Match.of_equiv (e : F ≃ G) (rel : ∀ s x y, G.rel s (e x) (e y) ↔ F.rel s x y)
    (score : ∀ x, G.score (e x) = F.score x) (ht : ∀ x, u (e x) = t x) :
    F.Match G t u :=
  Emb.match_equiv ⟨rel,score⟩ ht

theorem Match.refl (F : Format S) (t : F → A) : F.Match F t t :=
  (Emb.refl F).match_of (fun _ => rfl) (fun x _ => ⟨x,rfl⟩)

theorem MatchLE.refl (F : Format S) (t : F → A) : F.MatchLE F t t :=
  (Match.refl F t).le

theorem Match.trans (h : F.Match G t u) (k : G.Match H u v) :
    F.Match H t v := Corresponds.trans h k

theorem MatchLE.trans (h : F.MatchLE G t u) (k : G.MatchLE H u v) :
    F.MatchLE H t v := Corresponds.trans h k

theorem Match.symm (h : F.Match G t u) : G.Match F u t :=
  Corresponds.symm h

end

/-! ## Operations -/

instance : One (Format S) := ⟨{
  slot := 1
  view := ⊥
  score := 0
  sep := fun _ _ _ => rfl
  valid := .zero
}⟩

@[simp] theorem rel_one (s : S) (x y) : (1 : Format S).rel s x y := trivial

@[simp] theorem score_one (x) : (1 : Format S).score x = 0 := rfl

@[simp] theorem supp_one : (1 : Format S).supp = ∅ := View.supp_bot

@[simp] theorem isBox_one : (1 : Format S).IsBox := fun _ => ⟨(), fun _ => trivial⟩

instance : Mul (Format S) := ⟨fun F G => {
  slot := F.slot * G.slot
  view := F.view.prod G.view
  score x := F.score x.1 + G.score x.2
  sep := F.sep.prod G.sep
  valid := F.valid.prod G.valid
}⟩

@[implicit_reducible] def rescore (F : Format S) (f : F → ℝ) (hf : F.view.Score f) :
    Format S := { F with score := f, valid := hf }

@[implicit_reducible] def dual (F : Format S) : Format S :=
  F.rescore (-F.score) F.valid.neg

@[implicit_reducible] def shift (F : Format S) (t : ℝ) : Format S :=
  F.rescore (fun x => F.score x + t) (F.valid.add (.const t))

@[implicit_reducible] def map (F : Format S) (f : S → T) : Format T where
  slot := F.slot
  view := F.view.map f
  sep := F.sep.map f
  score := F.score
  valid := F.valid.map f

@[implicit_reducible] def comap (F : Format S) (A : Slot) (e : A → F)
    (he : Function.Injective e) : Format S where
  slot := A
  view := F.view.comap e
  score x := F.score (e x)
  sep := F.sep.comap e he
  valid := F.valid.comap e le_rfl

@[implicit_reducible] def atom (s : S) (A : Slot) (f : A → ℝ := 0) : Format S where
  slot := A
  view := .atom s A
  score := f
  sep := View.separates_atom ..
  valid := .site s (fun _ _ h => congrArg _ (h rfl))

@[implicit_reducible] def shared (s : Finset S) (hs : s.Nonempty) (A : Slot)
    (f : A → ℝ := 0) : Format S where
  slot := A
  view := .copies s id
  score := f
  sep := fun _ _ h => h _ hs.choose_spec
  valid := .site hs.choose (fun _ _ h => congrArg _ (h hs.choose_spec))

variable {I : Type} [Fintype I]

@[implicit_reducible] def pi [DecidableEq I] (F : I → Format S) : Format S where
  slot := .of ((i : I) → F i)
  view := .pi fun i => (F i).view
  score x := ∑ i, (F i).score (x i)
  sep := View.separates_pi fun i => (F i).sep
  valid := .pi fun i => (F i).valid

@[simp] theorem rel_mul (F G : Format S) (s) (x y) :
    (F*G).rel s x y ↔ F.rel s x.1 y.1 ∧ G.rel s x.2 y.2 := Iff.rfl

@[simp] theorem score_mul (F G : Format S) (x) :
    (F*G).score x = F.score x.1 + G.score x.2 := rfl

@[simp] theorem rel_rescore (F : Format S) (f) (hf) (s) (x y) :
    (F.rescore f hf).rel s x y ↔ F.rel s x y := Iff.rfl

@[simp] theorem score_rescore (F : Format S) (f) (hf) (x) :
    (F.rescore f hf).score x = f x := rfl

@[simp] theorem supp_rescore (F : Format S) (f) (hf) :
    (F.rescore f hf).supp = F.supp := rfl

@[simp] theorem rel_dual (F : Format S) (s) (x y) :
    (F.dual).rel s x y ↔ F.rel s x y := Iff.rfl

@[simp] theorem score_dual (F : Format S) (x) :
    (F.dual).score x = -F.score x := rfl

@[simp] theorem supp_dual (F : Format S) :
    (F.dual).supp = F.supp := rfl

@[simp] theorem rel_shift (F : Format S) (t) (s) (x y) :
    (F.shift t).rel s x y ↔ F.rel s x y := Iff.rfl

@[simp] theorem score_shift (F : Format S) (t) (x) :
    (F.shift t).score x = F.score x + t := rfl

@[simp] theorem supp_shift (F : Format S) (t) :
    (F.shift t).supp = F.supp := rfl

@[simp] theorem rel_map (F : Format S) (f : S → T) (s) (x y) :
    (F.map f).rel s x y ↔ ∀ a, f a = s → F.rel a x y := Iff.rfl

@[simp] theorem score_map (F : Format S) (f : S → T) (x) :
    (F.map f).score x = F.score x := rfl

@[simp] theorem supp_map (F : Format S) (f : S → T) :
    (F.map f).supp = f '' F.supp := F.view.supp_map f

@[simp] theorem rel_comap (F : Format S) (A) (e) (he) (s) (x y) :
    (F.comap A e he).rel s x y ↔ F.rel s (e x) (e y) := Iff.rfl

@[simp] theorem score_comap (F : Format S) (A) (e) (he) (x) :
    (F.comap A e he).score x = F.score (e x) := rfl

theorem supp_comap (F : Format S) (A) (e) (he) :
    (F.comap A e he).supp ⊆ F.supp := F.view.supp_comap e

@[simp] theorem rel_atom (a : S) (A) (f) (s) (x y) :
    (atom a A f).rel s x y ↔ (s = a → @Eq A x y) := Iff.rfl

@[simp] theorem score_atom (a : S) (A) (f) (x) :
    (atom a A f).score x = f x := rfl

theorem supp_atom (a : S) (A) (f) :
    (atom a A f).supp ⊆ {a} := View.supp_atom ..

@[simp] theorem rel_shared (u : Finset S) (hu) (A) (f) (s) (x y) :
    (shared u hu A f).rel s x y ↔ (s ∈ u → @Eq A x y) := Iff.rfl

@[simp] theorem score_shared (u : Finset S) (hu) (A) (f) (x) :
    (shared u hu A f).score x = f x := rfl

theorem supp_shared (u : Finset S) (hu) (A) (f) :
    (shared u hu A f).supp ⊆ (u : Set S) := View.supp_copies ..

@[simp] theorem rel_pi [DecidableEq I] (F : I → Format S) (s) (x y) :
    (pi F).rel s x y ↔ ∀ i, (F i).rel s (x i) (y i) := Iff.rfl

@[simp] theorem score_pi [DecidableEq I] (F : I → Format S) (x) :
    (pi F).score x = ∑ i, (F i).score (x i) := rfl

@[simp] theorem supp_mul (F G : Format S) : (F*G).supp = F.supp ∪ G.supp := by
  refine Set.Subset.antisymm (F.view.supp_prod G.view) ?_
  rintro s (⟨x,y,h⟩|⟨x,y,h⟩)
  · exact ⟨(x,Classical.ofNonempty), (y,Classical.ofNonempty), fun H => h H.1⟩
  · exact ⟨(Classical.ofNonempty,x), (Classical.ofNonempty,y), fun H => h H.2⟩

@[simp] theorem supp_pi [DecidableEq I] (F : I → Format S) :
    (pi F).supp = ⋃ i, (F i).supp := by
  refine Set.Subset.antisymm (View.supp_pi fun i => (F i).view) (Set.iUnion_subset ?_)
  let x : (i : I) → F i := fun _ => Classical.ofNonempty
  rintro i s ⟨a,b,h⟩
  refine ⟨Function.update x i a, Function.update x i b, fun H => h ?_⟩
  simpa only [View.rel_comap, Function.update_self] using H i

theorem IsBox.mul (h : F.IsBox) (k : G.IsBox) : (F*G).IsBox :=
  (h.layout.prod k.layout).glue Classical.ofNonempty

@[simp] theorem isBox_atom (a : S) (A) (f) : (atom a A f).IsBox :=
  (Layout.atom a A).glue Classical.ofNonempty

theorem IsBox.pi [DecidableEq I] {F : I → Format S} (h : ∀ i, (F i).IsBox) :
    (pi F).IsBox :=
  (Layout.pi fun i => (h i).layout).glue Classical.ofNonempty

theorem IsBox.map (h : F.IsBox) (f : S → T) : (F.map f).IsBox :=
  (h.layout.map f).glue Classical.ofNonempty

@[simp] theorem isBox_dual : F.dual.IsBox ↔ F.IsBox := Iff.rfl

@[simp] theorem isBox_shift (t) : (F.shift t).IsBox ↔ F.IsBox := Iff.rfl

@[simp] theorem isBox_rescore (f hf) : (F.rescore f hf).IsBox ↔ F.IsBox := Iff.rfl

theorem emb_comap (F : Format S) (A e he) : (F.comap A e he).Emb F e :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => rfl⟩

/-! ## Expansion -/

def expand (F : Format S) : Format S where
  slot := @Slot.mk F.view.Space (Fintype.ofFinite _) ⟨F.view.encode Classical.ofNonempty⟩
  view := F.view.layout.view
  score := F.valid.extend_layout.choose
  sep := F.view.layout.separates_view
  valid := F.valid.extend_layout.choose_spec.1

@[simp] theorem isBox_expand (F : Format S) : F.expand.IsBox :=
  F.view.layout.glue (F.view.encode Classical.ofNonempty)

def embed (F : Format S) : F ↪ F.expand where
  toFun := F.view.encode
  inj' := fun _ _ h => F.sep fun s => Quotient.exact (congrFun h s)

@[simp] theorem rel_embed (F : Format S) (s x y) :
    F.expand.rel s (F.embed x) (F.embed y) ↔ F.rel s x y :=
  F.view.rel_layout_encode ..

@[simp] theorem score_embed (F : Format S) (x) :
    F.expand.score (F.embed x) = F.score x :=
  congrFun F.valid.extend_layout.choose_spec.2 x

theorem emb_embed (F : Format S) : F.Emb F.expand F.embed :=
  ⟨F.rel_embed, F.score_embed⟩

@[simp] theorem supp_expand (F : Format S) : F.expand.supp = F.supp := by
  refine Set.Subset.antisymm ?_ F.emb_embed.supp
  rintro s ⟨x,y,h⟩
  by_contra hn
  apply h
  change x s = y s
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (F.view.rel_of_notMem hn _ _)

/-! ## Direct sums

Like HW.T.Gen.sumView, but generic in sites, with configurable tag set.
-/

section Direct

variable (F : I → Format S) (u : Finset S)

def tagsSigma : Set S := (u : Set S) ∪ ⋃ i, (F i).supp

theorem finite_tagsSigma : (tagsSigma F u).Finite :=
  u.finite_toSet.union (Set.finite_iUnion fun i => (F i).view.fin)

omit [Fintype I] in
theorem subset_tagsSigma : (u : Set S) ⊆ tagsSigma F u := fun _ => Or.inl

omit [Fintype I] in
theorem supp_subset_tagsSigma (i : I) : (F i).supp ⊆ tagsSigma F u :=
  fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)

def viewSigma : View S (Σ i, F i) where
  rel s x y := s ∈ tagsSigma F u → ∃ e : y.1 = x.1, (F x.1).rel s x.2 (e ▸ y.2)
  equivalence s := {
    refl x _ := ⟨rfl, (F _).view.refl ..⟩
    symm := by
      rintro ⟨i,x⟩ ⟨j,y⟩ h hs
      obtain ⟨e,h⟩ := h hs
      change j = i at e
      subst j
      exact ⟨rfl, (F i).view.symm h⟩
    trans := by
      rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ h h' hs
      obtain ⟨e,h⟩ := h hs
      obtain ⟨e',h'⟩ := h' hs
      change j = i at e
      change k = j at e'
      subst k j
      exact ⟨rfl, (F i).view.trans h h'⟩
  }
  fin := (finite_tagsSigma F u).subset (by
    rintro s ⟨x,y,h⟩
    exact (Classical.not_imp.mp h).1)

theorem rel_viewSigma (s i x y) : (viewSigma F u).rel s ⟨i,x⟩ ⟨i,y⟩ ↔ (F i).rel s x y := by
  refine ⟨fun h => ?_, fun h _ => ⟨rfl,h⟩⟩
  by_contra hn
  exact hn (h (supp_subset_tagsSigma F u i ⟨x,y,hn⟩)).choose_spec

theorem validSigma (hu : u.Nonempty) :
    (viewSigma F u).Score (fun x => (F x.1).score x.2) := by
  let p := (finite_tagsSigma F u).toFinset
  have ep : (p : Set S) = tagsSigma F u := Set.Finite.coe_toFinset _
  have hp : p.Nonempty := hu.mono (by
    change (u : Set S) ⊆ ↑p
    rw [ep]
    exact subset_tagsSigma F u)
  choose g hg eg using fun i =>
    (F i).valid.split hp (by rw [ep]; exact supp_subset_tagsSigma F u i)
  simp only [← eg]
  apply View.Score.sum
  intro s hs
  apply View.Score.site s
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  obtain ⟨e,h⟩ := h (by rw [← ep]; exact hs)
  change j = i at e
  subst j
  exact hg i s h

variable [Nonempty I] (hu : u.Nonempty)

@[implicit_reducible] def directSigma : Format S where
  slot := @Slot.mk (Σ i, F i) inferInstance ⟨⟨Classical.ofNonempty,Classical.ofNonempty⟩⟩
  view := viewSigma F u
  score x := (F x.1).score x.2
  sep := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : j = i := (h _ (subset_tagsSigma F u hu.choose_spec)).choose
    subst j
    have he : x = y := (F i).sep fun s => (rel_viewSigma ..).mp (h s)
    rw [he]
  valid := validSigma F u hu

@[simp] theorem rel_directSigma (s i x y) :
    (directSigma F u hu).rel s ⟨i,x⟩ ⟨i,y⟩ ↔ (F i).rel s x y :=
  rel_viewSigma ..

@[simp] theorem score_directSigma (x) :
    (directSigma F u hu).score x = (F x.1).score x.2 := rfl

theorem emb_directSigma (i) : (F i).Emb (directSigma F u hu) (fun x => ⟨i,x⟩) :=
  ⟨fun _ _ _ => rel_directSigma .., fun _ => rfl⟩

theorem tag_directSigma {s} (hs : s ∈ tagsSigma F u) {x y}
    (h : (directSigma F u hu).rel s x y) : x.1 = y.1 :=
  (h hs).choose.symm

theorem supp_directSigma : (directSigma F u hu).supp ⊆ tagsSigma F u := by
  rintro s ⟨x,y,h⟩
  exact (Classical.not_imp.mp h).1

theorem supp_directSigma_eq [Nontrivial I] : (directSigma F u hu).supp = tagsSigma F u := by
  refine Set.Subset.antisymm (supp_directSigma ..) ?_
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  intro s hs
  exact ⟨⟨i,Classical.ofNonempty⟩, ⟨j,Classical.ofNonempty⟩,
    fun h => ne (tag_directSigma F u hu hs h)⟩

end Direct

section

variable (F G : Format S) (u : Finset S) (hu : u.Nonempty)

def tags : Set S := (u : Set S) ∪ (F.supp ∪ G.supp)

def pairSigma : (F ⊕ G) ≃ Σ b : Bool, (Bool.rec (motive := fun _ => Format S) F G b) where
  toFun := Sum.elim (fun x => ⟨false,x⟩) (fun x => ⟨true,x⟩)
  invFun := fun
    | ⟨false,x⟩ => Sum.inl x
    | ⟨true,x⟩ => Sum.inr x
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

@[implicit_reducible] def direct : Format S :=
  (directSigma (Bool.rec (motive := fun _ => Format S) F G) u hu).comap (F.slot + G.slot) (pairSigma F G) (pairSigma F G).injective

private theorem tags_eq : tags F G u = tagsSigma (Bool.rec F G) u := by
  ext s
  simp [tags, tagsSigma]

@[simp] theorem rel_direct_inl (s x y) :
    (F.direct G u hu).rel s (Sum.inl x) (Sum.inl y) ↔ F.rel s x y :=
  rel_directSigma (Bool.rec (motive := fun _ => Format S) F G) u hu s false x y

@[simp] theorem rel_direct_inr (s x y) :
    (F.direct G u hu).rel s (Sum.inr x) (Sum.inr y) ↔ G.rel s x y :=
  rel_directSigma (Bool.rec (motive := fun _ => Format S) F G) u hu s true x y

@[simp] theorem rel_direct_inl_inr (s x y) :
    (F.direct G u hu).rel s (Sum.inl x) (Sum.inr y) ↔ s ∉ F.tags G u := by
  rw [tags_eq]
  exact ⟨fun h hs => Bool.noConfusion (h hs).choose, fun hn hs => (hn hs).elim⟩

@[simp] theorem rel_direct_inr_inl (s x y) :
    (F.direct G u hu).rel s (Sum.inr x) (Sum.inl y) ↔ s ∉ F.tags G u := by
  rw [tags_eq]
  exact ⟨fun h hs => Bool.noConfusion (h hs).choose, fun hn hs => (hn hs).elim⟩

@[simp] theorem score_direct_inl (x) :
    (F.direct G u hu).score (Sum.inl x) = F.score x := rfl

@[simp] theorem score_direct_inr (x) :
    (F.direct G u hu).score (Sum.inr x) = G.score x := rfl

theorem emb_direct_inl : F.Emb (F.direct G u hu) Sum.inl :=
  ⟨rel_direct_inl F G u hu, score_direct_inl F G u hu⟩

theorem emb_direct_inr : G.Emb (F.direct G u hu) Sum.inr :=
  ⟨rel_direct_inr F G u hu, score_direct_inr F G u hu⟩

theorem emb_direct : (F.direct G u hu).Emb (directSigma (Bool.rec (motive := fun _ => Format S) F G) u hu) (pairSigma F G) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => rfl⟩

@[simp] theorem supp_direct : (F.direct G u hu).supp = F.tags G u := by
  rw [tags_eq, ← supp_directSigma_eq _ u hu]
  exact Set.Subset.antisymm (emb_direct F G u hu).supp
    (Emb.symm (e := pairSigma F G) (emb_direct F G u hu)).supp

end

/-! ## Matrix predicates (for Cartesian boxes) -/

abbrev IsLocal (F G : Format S) {K : Type} [CommMonoid K] (A : Matrix G F K) :=
  (G.view.prod F.view).Pure (fun i => A i.1 i.2)

def Bounds (F G : Format S) {K : Type} (c : K → WithBot ℝ) (A : Matrix G F K) (b : ℝ) : Prop :=
  ∀ y x, c (A y x) ≤ ↑(b + F.score x - G.score y)

end Format
end OAI.NumberTheory.BSD.C02
