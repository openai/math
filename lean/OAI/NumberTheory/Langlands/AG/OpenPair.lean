module

public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.QcqsMap
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Binary open covers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z W A B C T : Space k}

structure OpenPair (l : X ⟶ Z) (r : Y ⟶ Z) (u : W ⟶ X) (v : W ⟶ Y) : Prop where
  left : OpenImm l
  right : OpenImm r
  sq : IsPullback u v l r
  cover (z : Z.Pt) : z ∈ Set.range (ptMap l) ∨ z ∈ Set.range (ptMap r)

namespace OpenPair

open Langlands

variable {l : X ⟶ Z} {r : Y ⟶ Z} {u : W ⟶ X} {v : W ⟶ Y} (p : OpenPair l r u v)

private def two (l : X ⟶ Z) (r : Y ⟶ Z) : (i : Bool) → (bif i then X else Y) ⟶ Z
  | true => l
  | false => r

include p

private lemma joint : ZarJoint (two l r) :=
  .of_open (fun i => by cases i; exact p.right; exact p.left)
    (fun z => (p.cover z).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩))

lemma ext [ZariskiSep A] {f g : Z ⟶ A} (hl : l ≫ f = l ≫ g) (hr : r ≫ f = r ≫ g) :
    f = g :=
  p.joint.hom_ext (by rintro (_|_); exact hr; exact hl)

lemma desc [Zariski A] (a : X ⟶ A) (b : Y ⟶ A) (e : u ≫ a = v ≫ b) :
    ∃ t, l ≫ t = a ∧ r ≫ t = b := by
  have := p.left.mono
  have := p.right.mono
  obtain ⟨t, ht⟩ := p.joint.exists_desc (two a b) (by
    rintro (_|_) (_|_) _ x y h
    · exact congrArg b.app (app_injective r h)
    · obtain ⟨z, rfl, rfl⟩ := p.sq.exists_app _ _ h.symm
      exact congrArg (·.app z) e.symm
    · obtain ⟨z, rfl, rfl⟩ := p.sq.exists_app _ _ h
      exact congrArg (·.app z) e
    · exact congrArg a.app (app_injective l h))
  exact ⟨_, ht true, ht false⟩

lemma iso [Zariski Z] [Zariski A]
    {a : X ⟶ A} {b : Y ⟶ A} (q : OpenPair a b u v) :
    ∃ e : Z ≅ A, l ≫ e.hom = a ∧ r ≫ e.hom = b := by
  obtain ⟨t, tl, tr⟩ := p.desc a b q.sq.w
  obtain ⟨s, sl, sr⟩ := q.desc l r p.sq.w
  refine ⟨⟨t, s, p.ext ?_ ?_, q.ext ?_ ?_⟩, tl, tr⟩
  all_goals simp only [Category.comp_id, ← Category.assoc, tl, tr, sl, sr]

omit p in
private lemma piece [QcqsScheme X] [QcqsScheme Y] [QcqsScheme W]
    (sq : IsPullback u v l r) {R : CommAlgCat.{0} k} (x : X R) (y : Y R)
    {z : (pb (toPt Z) (toPt Z)).obj R}
    (hx : l.app x = z.val.1) (hy : r.app y = z.val.2) :
    QuasiCompact (pb.snd (diagonal (toPt Z)) (ofPoint z)) := by
  let a : W ⟶ pb (toPt X) (toPt Y) := pb.lift u v rfl
  let b : pb (toPt X) (toPt Y) ⟶ pb (toPt Z) (toPt Z) :=
    pb.lift (pb.fst _ _ ≫ l) (pb.snd _ _ ≫ r) rfl
  have t : IsPullback (u ≫ l) a (diagonal (toPt Z)) b := by
    refine isPullback_of_app (hom_ext fun _ w => Subtype.ext (Prod.ext rfl (sq.w_app w)))
      (fun _ _ _ _ e => sq.app_ext (congrArg (·.val.1) e) (congrArg (·.val.2) e)) ?_
    rintro _ h ⟨⟨s, t⟩, _⟩ e
    obtain rfl : h = l.app s := congrArg (·.val.1) e
    obtain ⟨_, rfl, rfl⟩ := sq.exists_app s t (congrArg (·.val.2) e)
    exact ⟨_, rfl, rfl⟩
  exact BaseStable.factor QuasiCompact t (qcqsMap a).qc (pb.isPullback ..)
    (ofPoint ⟨(x, y), rfl⟩)
    (by erw [ofPoint_comp]; exact congrArg ofPoint (Subtype.ext (Prod.ext hx hy)))

omit p in
private lemma selfSq (hl : OpenImm l) : IsPullback (𝟙 X) (𝟙 X) l l :=
  have := hl.mono
  isPullback_of_app rfl (fun _ _ _ e _ => e)
    (fun _ _ _ e => ⟨_, rfl, app_injective l e⟩)

lemma qcqs [Zariski Z] [QcqsScheme X] [QcqsScheme Y] [QcqsScheme W] : QcqsScheme Z where
  toIsScheme := IsScheme.of_cover (f := two l r)
    (by rintro (_|_); exact p.right; exact p.left)
    (fun z => (p.cover z).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩))
    (by rintro (_|_); exact inferInstanceAs (IsScheme Y); exact inferInstanceAs (IsScheme X))
  compact := by
    have h : Set.range (ptMap l) ∪ Set.range (ptMap r) = Set.univ :=
      Set.eq_univ_of_forall p.cover
    exact ⟨h ▸ (isCompact_range (continuous_ptMap l)).union
      (isCompact_range (continuous_ptMap r))⟩
  quasiSeparated := by
    refine ⟨TargetLocal.mk_local (relZariski _) ?_⟩
    intro _ z
    refine ((p.joint z.val.1).and (p.joint z.val.2)).mono ?_
    rintro _ φ ⟨⟨_|_, x, hx⟩, ⟨_|_, y, hy⟩⟩
    · exact piece (selfSq p.right) x y hx hy
    · exact piece p.sq.flip x y hx hy
    · exact piece p.sq x y hx hy
    · exact piece (selfSq p.left) x y hx hy

/-- Cartesian data for the two pieces and their intersection glue uniquely. -/
lemma model [Zariski Z] {l' : A ⟶ C} {r' : B ⟶ C} {u' : T ⟶ A} {v' : T ⟶ B}
    (q : OpenPair l' r' u' v') [Zariski C]
    {S L : Space k} [Zariski L] [ZariskiSep S] {f : C ⟶ S} {g : Z ⟶ L} {a : L ⟶ S}
    {x : X ⟶ A} {y : Y ⟶ B} {w : W ⟶ T}
    (tx : IsPullback x (l ≫ g) (l' ≫ f) a)
    (ty : IsPullback y (r ≫ g) (r' ≫ f) a)
    (tu : IsPullback w u u' x) (tv : IsPullback w v v' y) :
    ∃ b, IsPullback b g f a := by
  have t := pb.isPullback f a
  obtain ⟨i, e₁, e₂⟩ := t.exists_lift (x ≫ l') (l ≫ g) (by rw [Category.assoc, tx.w])
  obtain ⟨j, e₃, e₄⟩ := t.exists_lift (y ≫ r') (r ≫ g) (by rw [Category.assoc, ty.w])
  have ti : IsPullback x i l' (pb.fst f a) :=
    .of_bot (e₂.symm ▸ tx) e₁.symm t
  have tj : IsPullback y j r' (pb.fst f a) :=
    .of_bot (e₄.symm ▸ ty) e₃.symm t
  have sq : IsPullback u v i j := by
    refine .of_right ?_ ?_ ti
    · rw [← tu.w, e₃]
      exact tv.paste_horiz q.sq
    · apply t.hom_ext
      · rw [Category.assoc, Category.assoc, e₁, e₃, ← Category.assoc, ← tu.w, Category.assoc,
          q.sq.w, ← Category.assoc, tv.w, Category.assoc]
      · rw [Category.assoc, Category.assoc, e₂, e₄, ← Category.assoc, p.sq.w, Category.assoc]
  obtain ⟨e, h₁, h₂⟩ := p.iso (show OpenPair i j u v from
    ⟨q.left.base ti, q.right.base tj, sq, fun z => by
      rw [ti.flip.range_ptMap, tj.flip.range_ptMap]; exact q.cover _⟩)
  have eg : e.hom ≫ pb.snd f a = g := p.ext
    (by rw [← Category.assoc, h₁, e₂]) (by rw [← Category.assoc, h₂, e₄])
  subst g
  exact ⟨e.hom ≫ pb.fst f a, t.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)⟩

end OpenPair
end OAI.NumberTheory.Langlands.AG
