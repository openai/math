module

public import OAI.NumberTheory.Langlands.DG.Hub
public import OAI.NumberTheory.Langlands.DG.PostAssoc

/-!
# Nested hub property

Transport through strict uncurry; no stability assumptions extra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

private def alignIso {C : Type} [Category.{0} C] {x y X Y : C}
    (e : x ≅ y) (a : x = X) (b : y = Y) : X ≅ Y := a ▸ b ▸ e

private lemma alignIso_ok {C : Type} [Category.{0} C] {x y X Y : C}
    (e : x ≅ y) (a : x = X) (b : y = Y) :
    Aligned (alignIso e a b).hom e.hom := by cases a; cases b; constructor

private lemma followsIso {C : Type} [Category.{0} C] {x y X Y : C}
    {f : x ⟶ y} {g : X ⟶ Y} [IsIso f] (a : Aligned f g) : IsIso g := by cases a; assumption

private lemma liftsIso {A B : Type} [Category.{0} A] [Category.{0} B] (p : A ⥤ B)
    [p.IsEquivalence] (x y : A) {X Y : B}
    (e : X ≅ Y) (h : p.obj x = X) (k : p.obj y = Y) :
    ∃ i : x ≅ y, Aligned (p.map i.hom) e.hom := by
  subst X Y
  obtain ⟨f,h⟩ := p.map_surjective e.hom
  have : IsIso (p.map f) := by rw [h]; infer_instance
  have := isIso_of_reflects_iso f p
  exact ⟨asIso f,.of_eq h⟩

section
variable {I : Type} {A D A' D' : Type} {B C B' C' : I → Type}
  [Category.{0} A] [Category.{0} D] [∀ i, Category.{0} (B i)] [∀ i, Category.{0} (C i)]
  [Category.{0} A'] [Category.{0} D'] [∀ i, Category.{0} (B' i)] [∀ i, Category.{0} (C' i)]
  {F : ∀ i, A ⥤ C i} {G : ∀ i, B i ⥤ C i} {p : D ⥤ A} {q : ∀ i, D ⥤ B i}
  {F' : ∀ i, A' ⥤ C' i} {G' : ∀ i, B' i ⥤ C' i} {p' : D' ⥤ A'} {q' : ∀ i, D' ⥤ B' i}
  {e : ∀ i X, (F i).obj (p.obj X) ≅ (G i).obj ((q i).obj X)}
  {e' : ∀ i X, (F' i).obj (p'.obj X) ≅ (G' i).obj ((q' i).obj X)}

private lemma reflect_hub
    (old : IsHub F' G' p' q' e')
    (RA : A ⥤ A') (RB : ∀ i, B i ⥤ B' i) (RC : ∀ i, C i ⥤ C' i) (RD : D ⥤ D')
    [RA.IsEquivalence] [∀ i, (RB i).IsEquivalence]
    [∀ i, (RC i).IsEquivalence] [RD.IsEquivalence]
    (surj : Function.Surjective RD.obj)
    (f : ∀ i, F i ⋙ RC i = RA ⋙ F' i) (g : ∀ i, G i ⋙ RC i = RB i ⋙ G' i)

    (r : p ⋙ RA = RD ⋙ p') (s : ∀ i, q i ⋙ RB i = RD ⋙ q' i)
    (t : ∀ i X, Aligned ((RC i).map (e i X).hom) (e' i (RD.obj X)).hom) :
    IsHub F G p q e where
  natural i X Y h := by
    apply (RC i).map_injective
    rw [Functor.map_comp,Functor.map_comp]
    have a := (Aligned.map_eq (f i) (p.map h)).trans ((Aligned.map_eq r h).map _)
    have b := (Aligned.map_eq (g i) ((q i).map h)).trans ((Aligned.map_eq (s i) h).map _)
    exact Aligned.eq <| (a.comp (t ..)).trans <|
      (.trans (.of_eq (old.natural i (RD.map h))) ((t ..).comp b).symm)
  iso h a b := by
    have : IsIso ((p ⋙ RA).map h) := inferInstanceAs (IsIso (RA.map (p.map h)))
    have also (i) : IsIso ((q i ⋙ RB i).map h) := inferInstanceAs (IsIso ((RB i).map ((q i).map h)))
    have k := old.iso (RD.map h) (followsIso (Aligned.map_eq r h))
      (fun i => followsIso (Aligned.map_eq (s i) h))
    exact isIso_of_reflects_iso h RD
  essSurj x y E := by
    let E' (i) : (F' i).obj (RA.obj x) ≅ (G' i).obj ((RB i).obj (y i)) :=
      alignIso ((RC i).mapIso (E i))
        (congrArg (fun z => Functor.obj z x) (f i)) (congrArg (fun z => Functor.obj z (y i)) (g i))
    obtain ⟨_,a',b',v⟩ := old.essSurj _ _ E'
    rename_i X'
    obtain ⟨X,rfl⟩ := surj X'
    obtain ⟨a,ha⟩ := liftsIso RA (p.obj X) x a' (congrArg (fun z => Functor.obj z X) r) rfl

    choose b hb using fun i =>
      liftsIso (RB i) ((q i).obj X) (y i) (b' i) (congrArg (fun z => Functor.obj z X) (s i)) rfl
    refine ⟨X,a,b,fun i => ?_⟩
    apply (RC i).map_injective
    rw [Functor.map_comp,Functor.map_comp]
    have w : Aligned ((RC i).map (E i).hom) (E' i).hom := by
      exact Aligned.symm <| alignIso_ok ((RC i).mapIso (E i)) _ _
    have aa := (Aligned.map_eq (f i) a.hom).trans (ha.map _)
    have bb := (Aligned.map_eq (g i) (b i).hom).trans ((hb i).map _)
    exact Aligned.eq <| (aa.comp w).trans ((Aligned.of_eq (v i)).trans ((t ..).comp bb).symm)
  full {X Y} a b comm := by
    let a' : p'.obj (RD.obj X) ⟶ p'.obj (RD.obj Y) := Aligned.adjust (RA.map a)
      (congrArg (fun z => Functor.obj z X) r) (congrArg (fun z => Functor.obj z Y) r)
    let b' i : (q' i).obj (RD.obj X) ⟶ (q' i).obj (RD.obj Y) :=
      Aligned.adjust ((RB i).map (b i)) (congrArg (fun z => Functor.obj z X) (s i))
        (congrArg (fun z => Functor.obj z Y) (s i))
    have ha : Aligned (RA.map a) a' := (Aligned.adj ..).symm
    have hb i : Aligned ((RB i).map (b i)) (b' i) := (Aligned.adj ..).symm
    obtain ⟨h,hh,hb'⟩ := old.full a' b' (fun i => by
      have eq := congrArg (RC i).map (comm i)
      rw [Functor.map_comp,Functor.map_comp] at eq

      have aa := (Aligned.map_eq (f i) a).trans (ha.map _)
      have bb := (Aligned.map_eq (g i) (b i)).trans ((hb i).map _)
      exact Aligned.eq <| (aa.comp (t ..)).symm.trans
        ((Aligned.of_eq eq).trans ((t ..).comp bb)))
    obtain ⟨h,rfl⟩ := RD.map_surjective h
    exact ⟨h, RA.map_injective (((Aligned.map_eq r h).trans (.of_eq hh)).trans ha.symm).eq,
      fun i => (RB i).map_injective
        (((Aligned.map_eq (s i) h).trans (.of_eq (hb' i))).trans (hb i).symm).eq⟩

end

namespace Hub

variable {I : Type} {A : DGCat.{0}} {B C : I → DGCat.{0}}
  {F : ∀ i, Enh A (C i)} {G : ∀ i, Enh (B i) (C i)}
  (H : Hub F G) (K L : Shape)

private lemma uc (T : DGCat.{0}) :
    (curry K L T).h ⋙ (uncurry K L T).h = 𝟭 _ := by
  rw [← Strict.comp_h, uncurry_curry, Strict.id_h]

private lemma cu (T : DGCat.{0}) :
    (uncurry K L T).h ⋙ (curry K L T).h = 𝟭 _ := by
  rw [← Strict.comp_h, curry_uncurry, Strict.id_h]

private lemma eqv (T : DGCat.{0}) : (uncurry K L T).h.IsEquivalence :=
  inferInstanceAs ((CategoryTheory.Equivalence.mk _ _ (eqToIso (cu K L T).symm)
    (eqToIso (uc K L T))).functor.IsEquivalence)

private lemma onto (T : DGCat.{0}) : Function.Surjective (uncurry K L T).h.obj :=
  fun x => ⟨_,congrArg (fun f => Functor.obj f x) (uc K L T)⟩

private lemma cmp {S T : DGCat.{0}} (p : Enh S T) :
    ((p.post L).post K).h ⋙ (uncurry K L T).h =
      (uncurry K L S).h ⋙ (p.post (K.tensor L)).h := by
  rw [← Strict.enh_h,← Strict.enh_h,← DGCat.Obj.comp_h, ← DGCat.Obj.comp_h,
    Strict.enh_comp, DGCat.Obj.post_uncurry_post]

private lemma cmp_obj {S T : DGCat.{0}} (p : Enh S T)
    (x : Diag K (L ⤇ S)) :
    (uncurry K L T).h.obj (((p.post L).post K).h.obj x) =
      p.comp ((uncurry K L S).h.obj x) :=
  congrArg (fun f => Functor.obj f x) (cmp K L p)

lemma exists_link₂ (i) (X : Diag K (L ⤇ H.cat)) :
    ∃ a : (((F i).post L).post K).h.obj (((H.p.post L).post K).h.obj X) ≅
        (((G i).post L).post K).h.obj ((((H.q i).post L).post K).h.obj X),
      Aligned ((uncurry K L _).h.map a.hom) (H.link _ i ((uncurry K L _).h.obj X)).hom := by
  have := eqv K L (C i)
  exact liftsIso _ _ _ _ (by rw [cmp_obj,cmp_obj]) (by rw [cmp_obj,cmp_obj])

/-- A link for two layers of diagrams. -/
def link₂ (i) (X : Diag K (L ⤇ H.cat)) :
    (((F i).post L).post K).h.obj (((H.p.post L).post K).h.obj X) ≅
      (((G i).post L).post K).h.obj ((((H.q i).post L).post K).h.obj X) :=
  (exists_link₂ H K L i X).choose

lemma link₂_uncurry (i) (X : Diag K (L ⤇ H.cat)) :
    Aligned ((uncurry K L _).h.map (H.link₂ K L i X).hom)
      (H.link _ i ((uncurry K L _).h.obj X)).hom :=
  (exists_link₂ H K L i X).choose_spec

lemma link₂_vertex (i) (X : Diag K (L ⤇ H.cat)) (v) :
    atV (H.link₂ K L i X).hom v = (H.link L i (X.ob v)).hom := by
  let r := L.inr v
  have uc (T) : (uncurry K L T).h ⋙ (r.pull T).h = (vert _ v).h := by
    rw [← Strict.comp_h,inr_uncurry]
  have h :=
    ((H.link₂_uncurry K L i X).map (r.pull _).h).trans
      (H.pull r i ((uncurry K L _).h.obj X)).symm
  have hx : (r.pull _).obj ((uncurry K L H.cat).h.obj X) = X.ob v :=
    congrArg (fun f => Functor.obj f X) (uc _)
  rw [hx] at h
  exact ((Aligned.map_eq (uc _).symm _).trans h).eq

/-- The hub property at nested diagrams. -/
lemma post₂ :
    IsHub (fun i => (((F i).post L).post K).h) (fun i => (((G i).post L).post K).h)
      ((H.p.post L).post K).h (fun i => (((H.q i).post L).post K).h) (H.link₂ K L) := by
  have inst := eqv K L
  refine reflect_hub (H.post (K.tensor L)) (uncurry K L _).h
    (fun _ => (uncurry K L _).h) (fun _ => (uncurry K L _).h) (uncurry K L _).h
    (onto K L H.cat) (fun i => cmp K L (F i)) (fun i => cmp K L (G i)) 
    (cmp K L H.p) (fun i => cmp K L (H.q i))
    ?_
  exact H.link₂_uncurry K L

end Hub

end OAI.NumberTheory.Langlands.DG
