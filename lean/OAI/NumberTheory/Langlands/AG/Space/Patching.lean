module

public import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# Effective descent of spaces

Glue over a jointly fpqc family. Input is a transition rule taking
a local point to a point over another base point with the same image.
The glued presheaf on test rings consists of all compatible assignments,
including ones after arbitrary base changes. Smallness follows from
determination on a single flat cover.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Space

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} {I : Type*} {U V : I → Space k}
  (f : ∀ i, U i ⟶ X) (g : ∀ i, V i ⟶ U i)

/-- Descent data (not requiring sheaf axioms here). -/
public structure Patching where
  move {A i j} (v : V i A) (u : U j A)
    (e : (g i ≫ f i).app v = (f j).app u) : V j A
  over {A i j} (v : V i A) (u : U j A) (e) :
    (g j).app (move v u e) = u
  map {A B i j} (φ : A ⟶ B) (v : V i A) (u : U j A) (e) :
    (V j).map φ (move v u e) = move ((V i).map φ v) ((U j).map φ u)
      (by rw [Hom.naturality, Hom.naturality, e])
  self {A i} (v : V i A) : move v ((g i).app v) rfl = v
  trans {A i j l} (v : V i A) (u : U j A) (w : U l A) (e e') :
    move (move v u e) w (by rw [comp_app, over, ← e]; exact e') = move v w e'

namespace Patching

variable {f g} (p : Patching f g) {A B : CommAlgCat.{0} k}

private structure Raw (A : CommAlgCat.{0} k) where
  x : X A
  read {B i} (φ : A ⟶ B) (u : U i B) (e : X.map φ x = (f i).app u) : V i B
  over {B i} (φ : A ⟶ B) (u : U i B) (e) :
    (g i).app (read φ u e) = u
  map {B C i} (φ : A ⟶ B) (u : U i B) (e) (ψ : B ⟶ C) :
    (V i).map ψ (read φ u e) =
      read (φ ≫ ψ) ((U i).map ψ u) (by rw [map_comp, e, Hom.naturality])
  move {B i j} (φ : A ⟶ B) (u : U i B) (w : U j B) (e e') :
    p.move (read φ u e) w (by rw [comp_app, over, ← e]; exact e') = read φ w e'

private def single {i} (v : V i A) : Raw p A where
  x := (g i ≫ f i).app v
  read φ u e := p.move ((V i).map φ v) u ((Hom.naturality ..).trans e)
  over _ _ _ := p.over ..
  map _ _ _ _ := by simp only [p.map, map_comp]
  move _ _ _ _ _ := p.trans ..

variable {p}

private lemma Raw.ext {s t : Raw p A} (h : s.x = t.x)
    (eq : ∀ {B i} (φ : A ⟶ B) (u : U i B) (e e'), s.read φ u e = t.read φ u e') :
    s = t := by
  cases s; cases t; cases h; congr
  funext B i φ u e
  exact eq ..

private def shift (φ : A ⟶ B) (s : Raw p A) : Raw p B where
  x := X.map φ s.x
  read ψ u e := s.read (φ ≫ ψ) u ((map_comp ..).trans e)
  over _ _ _ := s.over ..
  map _ _ _ _ := by simp only [s.map, Category.assoc]
  move _ _ _ _ _ := s.move ..

private lemma shift_comp {C} (φ : A ⟶ B) (ψ : B ⟶ C) (s : Raw p A) :
    shift (φ ≫ ψ) s = shift ψ (shift φ s) :=
  Raw.ext (map_comp ..) fun _ _ _ _ => by simp only [shift, Category.assoc]

private lemma shift_single {i} (φ : A ⟶ B) (v : V i A) :
    single p ((V i).map φ v) = shift φ (single p v) :=
  Raw.ext ((g i ≫ f i).naturality ..) fun _ _ _ _ => by simp only [shift, single, map_comp]

private lemma single_read (s : Raw p A) {i} (φ : A ⟶ B) (u : U i B) (e) :
    single p (s.read φ u e) = shift φ s := by
  refine Raw.ext (by simp [single, shift, s.over, e]) fun _ _ _ _ => ?_
  simp only [single, shift, s.map]
  exact s.move ..

private lemma shift_id (s : Raw p A) : shift (𝟙 _) s = s :=
  Raw.ext (map_id ..) fun _ _ _ _ => by simp only [shift, Category.id_comp]

private lemma inj {i} {v w : V i A} (h : (g i).app v = (g i).app w)
    (e : single p v = single p w) : v = w := by
  have H (v : V i A) :
      ∃ he, (single p v).read (𝟙 _) ((g i).app v) he = v :=
    ⟨map_id .., by simp [single, p.self]⟩
  have t := H v
  simp only [e, h] at t
  exact t.choose_spec.symm.trans (H w).choose_spec

private lemma single_move {i j} (v : V i A) (u : U j A) (e) :
    single p (p.move v u e) = single p v := by
  refine Raw.ext (by simp only [single, comp_app, p.over]; exact e.symm) fun _ _ _ _ => ?_
  simp only [single, p.map]
  exact p.trans ..

variable [FpqcSheaf X] [∀ i, FpqcSheaf (V i)]

private lemma sep {s t : Raw p A} (h : FLocal A fun φ => shift φ s = shift φ t) : s = t := by
  refine Raw.ext (FpqcSheaf.eq (h.mono fun _ e => congrArg Raw.x e)) ?_
  intro B i φ u _ _
  refine FpqcSheaf.eq ((h.base φ).mono ?_)
  intro C ψ e
  apply inj (p := p)
  · rw [Hom.naturality, Hom.naturality, s.over, t.over]
  · simp only [shift_single, single_read, ← shift_comp, e]

private lemma small (p : Patching f g) (hf : FpqcJoint f) (A) :
    Small.{0} (Raw p A) := by
  have hp (x : X A) : Small.{0} {s : Raw p A // s.x = x} := by
    obtain ⟨c, hc⟩ := (hf x).exists_cover
    choose i u hu using hc
    refine small_of_injective (f := fun s j => s.val.read (c.f j) (u j)
      (by rw [s.property, hu])) fun s t h => Subtype.ext (sep ⟨c, ?_⟩)
    intro j _ φ
    rw [shift_comp, shift_comp]
    have eq := congrArg (single p) (congrFun h j)
    rw [single_read, single_read] at eq
    rw [eq]
  exact small_of_surjective (f := fun t : Σ x, {s : Raw p A // s.x = x} => t.2.val)
    (fun s => ⟨⟨_, s, rfl⟩, rfl⟩)

variable [∀ i, FpqcSheaf (U i)]

private lemma glue (S : Subsp (Spec A)) (hS : FLocal A S.mem)
    (z : ∀ {B}, S.space B → Raw p B)
    (map : ∀ {B C} (u : S.space B) (ψ : B ⟶ C), z (S.space.map ψ u) = shift ψ (z u)) :
    ∃! s : Raw p A, ∀ ⦃B⦄ (u : S.space B), shift u.val s = z u := by
  let a : S.space ⟶ X := {
    app u := (z u).x
    naturality ψ u := congrArg Raw.x (map u ψ) }
  obtain ⟨x, hx, -⟩ := FpqcSheaf.existsUnique_glue S hS a
  have hh {B i} (φ : A ⟶ B) (u : U i B) (e : X.map φ x = (f i).app u) :
      ∃ v : V i B, (g i).app v = u ∧
        ∀ ⦃C⦄ (ψ : B ⟶ C) (h : S.mem (φ ≫ ψ)), shift ψ (single p v) = z ⟨_, h⟩ := by
    let R {C} (ψ : B ⟶ C) (w : V i C) :=
      (g i).app w = (U i).map ψ u ∧
      ∃ h : S.mem (φ ≫ ψ), single p w = z ⟨_, h⟩
    have rex {C} (ψ : B ⟶ C) (h : S.mem (φ ≫ ψ)) : ∃ w, R ψ w := by
      let t := z ⟨_, h⟩
      refine ⟨t.read (𝟙 _) _ ?_, t.over .., h, (single_read ..).trans (shift_id _)⟩
      show X.map _ (a.app ⟨_, h⟩) = _
      rw [map_id, ← hx, map_comp, e, Hom.naturality]
    have cov := (hS.base φ).mono (@rex)
    have rm {C D} (m : C ⟶ D) {ψ w} : R ψ w → R (ψ ≫ m) ((V i).map m w) := by
      rintro ⟨h, h', hw⟩
      unfold R
      rw [Hom.naturality, h, ← map_comp]
      simp only [← Category.assoc]
      exact ⟨trivial, S.map m h', by rw [shift_single, hw]; exact (map ..).symm⟩
    obtain ⟨v, hv⟩ := FpqcSheaf.exists_point R rm (fun h h' =>
      inj (h.1.trans h'.1.symm) (h.2.choose_spec.trans h'.2.choose_spec.symm)) cov
    refine ⟨v, FpqcSheaf.eq (cov.mono ?_), ?_⟩
    · rintro C ψ ⟨w, hw⟩
      rw [← Hom.naturality, hv ψ w hw, hw.1]
    · intro C ψ h
      obtain ⟨w, hw⟩ := rex ψ h
      rw [← shift_single, hv ψ w hw]
      exact hw.2.choose_spec
  choose read over eq using @hh
  let s : Raw p A := {
    x := x
    read := fun φ u e => read φ u e
    over := fun φ u e => over φ u e
    move := fun φ _ _ _ _ => inj ((p.over ..).trans (over ..).symm)
      ((single_move ..).trans (sep ((hS.base φ).mono fun _ h =>
        (eq _ _ _ _ h).trans (eq _ _ _ _ h).symm)))
    map := by
      intro B C i φ u e ψ
      refine inj (p := p) (by rw [Hom.naturality, over, over])
        ((shift_single ..).trans (sep ((hS.base (φ ≫ ψ)).mono ?_)))
      intro D μ h
      rw [← shift_comp, eq _ _ _ μ h]
      simp only [Category.assoc]
      exact eq _ _ _ _ (by simpa only [Category.assoc] using h) }
  have hs {B} (u : S.space B) : shift u.val s = z u := by
    refine Raw.ext (hx _ u.property) ?_
    intro C i ψ v _ _
    refine inj (p := p) ((Raw.over ..).trans (Raw.over ..).symm) ?_
    rw [single_read (z u), ← map]
    dsimp only [shift, s]
    rw [← shift_id (single ..)]
    refine (eq (u.val ≫ ψ) _ _ (𝟙 C) (S.map _ (S.map ψ u.property))).trans
      (congrArg _ (Subtype.ext (Category.comp_id _)))
  exact ⟨s, @hs, fun t ht => sep (hS.mono fun _ h => (ht ⟨_, h⟩).trans (hs _).symm)⟩

public theorem exists_space (p : Patching f g) (hf : FpqcJoint f) :
    ∃ (Y : Space k) (a : Y ⟶ X) (b : ∀ i, V i ⟶ Y), FpqcSheaf Y ∧
    (∀ i, IsPullback (b i) (g i) a (f i)) ∧
    ∀ ⦃A i j⦄ (v : V i A) (u : U j A) (e), (b j).app (p.move v u e) = (b i).app v := by
  have := small p hf
  let E (A) := (equivShrink.{0} (Raw p A)).symm
  let Y : Space k := {
    obj A := Shrink.{0} (Raw p A)
    map φ y := (E _).symm (shift φ (E _ y))
    map_id y := by rw [shift_id, Equiv.symm_apply_apply]
    map_comp _ _ _ := by rw [shift_comp, Equiv.apply_symm_apply] }
  have EM {A B} (φ : A ⟶ B) (y : Y A) :
      E B (Y.map φ y) = shift φ (E A y) := (E _).apply_symm_apply _
  let a : Y ⟶ X := {
    app y := (E _ y).x
    naturality φ y := congrArg Raw.x (EM φ y) }
  let b (i) : V i ⟶ Y := {
    app v := (E _).symm (single p v)
    naturality _ _ := (E _).injective (by rw [EM, Equiv.apply_symm_apply, Equiv.apply_symm_apply, shift_single]) }

  refine ⟨Y, a, b, ⟨?_⟩, ?_, fun _ _ _ _ _ _ => congrArg _ (single_move ..)⟩
  · intro A S h q
    obtain ⟨s, hs, uniq⟩ := glue S h (fun v => E _ (q.app v))
      (fun _ _ => by rw [q.naturality, EM])
    refine ⟨(E _).symm s, ?_, fun t ht => (E _).injective ?_⟩
    · intro B φ hφ
      apply (E _).injective
      rw [EM, Equiv.apply_symm_apply]
      exact hs ⟨φ, hφ⟩
    · rw [Equiv.apply_symm_apply]
      exact uniq _ fun _ v => (EM ..).symm.trans (congrArg _ (ht _ v.property))
  · intro i
    refine isPullback_of_app (hom_ext fun A v =>
        congrArg Raw.x ((E _).apply_symm_apply (single p v)))
      (fun _ _ _ h e => inj e ((E _).symm.injective h)) ?_
    intro A y u h
    refine ⟨(E A y).read (𝟙 A) u ((map_id ..).trans h), ?_, Raw.over ..⟩
    dsimp only [b]
    rw [single_read, shift_id, Equiv.symm_apply_apply]

end Patching
end OAI.NumberTheory.Langlands.AG.Space
