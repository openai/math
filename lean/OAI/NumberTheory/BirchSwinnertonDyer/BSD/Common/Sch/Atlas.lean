module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub

/-!
# Gluing charts by a partial equivalence relation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

section

universe v
variable {I : Type v} {X : I → Sch R} {Y Z : Sch R}

structure IsCover (u : ∀ i, X i ⟶ Y) : Prop where
  openImmersion : ∀ i, IsOpenImmersion (u i).scheme.left
  covers : ∀ p : Y.scheme.left, ∃ i, p ∈ Set.range (u i).scheme.left

namespace IsCover

variable {u : ∀ i, X i ⟶ Y}

@[instance_reducible]
def cover (h : IsCover u) : Scheme.OpenCover.{v} Y.scheme.left :=
  have := h.openImmersion
  Scheme.Cover.mkOfCovers I _ _ h.covers

lemma exists_lift (h : IsCover u) [IsLocalRing S] {a : R →+* S} (y : Y.pt a) :
    ∃ i x, (u i).app a x = y := by
  have := h.openImmersion
  obtain ⟨i,hi⟩ := h.covers (Y.support y)
  exact ⟨i, ((u i).range_app_local y).mpr hi⟩

lemma of_field (ho : ∀ i, IsOpenImmersion (u i).scheme.left)
    (h : ∀ {K} [Field K] {a : R →+* K} (y : Y.pt a), ∃ i x, (u i).app a x = y) :
    IsCover u := by
  refine ⟨ho,fun p => ?_⟩
  obtain ⟨K,_,a,y,rfl⟩ := exists_support_field p
  obtain ⟨i,x,rfl⟩ := h y
  rw [support_app]
  exact ⟨i,_,rfl⟩

lemma bc (h : IsCover u) (a : R →+* S) :
    IsCover (fun i => (u i).bc a) :=
  of_field (fun i => prop_bc (@IsOpenImmersion) _ (h.openImmersion i) _)
    (fun {_} [_] {b} y => h.exists_lift (a := b.comp a) y)

lemma base_change (h : IsCover u) (z : Z ⟶ Y) {W : I → Sch R}
    (p : ∀ i, W i ⟶ Z) (q : ∀ i, W i ⟶ X i)
    (hpq : ∀ i, PtPullback (p i) (q i) z (u i)) :
    IsCover p := by
  apply of_field (fun i => MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (hpq i).scheme.flip (h.openImmersion i))
  intro K _ a y
  obtain ⟨i,x,hx⟩ := h.exists_lift (z.app _ y)
  obtain ⟨w,e,-⟩ := (hpq i).lift y x hx.symm
  exact ⟨i,w,e⟩

lemma hom_ext (h : IsCover u) {f g : Y ⟶ Z}
    (he : ∀ i, u i ≫ f = u i ≫ g) : f = g := by
  apply (toOver R).map_injective
  ext1
  apply h.cover.hom_ext
  intro i
  have := congrArg NatHom.scheme (he i)
  rw [scheme_comp, scheme_comp] at this
  exact congrArg (·.left) this

private lemma glue_cond {A B C D E : Scheme.{0}} {u : B ⟶ D} {v : C ⟶ D}
    {p : A ⟶ B} {q : A ⟶ C} (sq : IsPullback p q u v)
    {x : B ⟶ E} {y : C ⟶ E} (h : p ≫ x = q ≫ y) :
    pullback.fst u v ≫ x = pullback.snd u v ≫ y := by
  rw [← cancel_epi sq.isoPullback.hom]
  simpa using h

set_option backward.isDefEq.respectTransparency false in
private lemma exists_glue_aux (h : IsCover u) (f : ∀ i, X i ⟶ Z)
    (hf : ∀ i j, pullback.fst (u i).scheme.left (u j).scheme.left ≫ (f i).scheme.left =
      pullback.snd _ _ ≫ (f j).scheme.left) :
    ∃ g : Y ⟶ Z, ∀ i, u i ≫ g = f i := by
  let k : Y.scheme.left ⟶ Z.scheme.left :=
    h.cover.glueMorphisms (fun i => (f i).scheme.left) hf
  have hk (i) : (u i).scheme.left ≫ k = (f i).scheme.left :=
    h.cover.ι_glueMorphisms _ _ i
  have hov : k ≫ Z.scheme.hom = Y.scheme.hom := by
    apply h.cover.hom_ext
    intro i
    change (u i).scheme.left ≫ _ = (u i).scheme.left ≫ _
    rw [← Category.assoc, hk, Over.w, Over.w]
  obtain ⟨g,hg⟩ := exists_natHom _ hov
  refine ⟨g,fun i => (toOver R).map_injective ?_⟩
  ext1
  change (u i ≫ g).scheme.left = (f i).scheme.left
  rw [scheme_comp, Over.comp_left,hg,hk]

lemma exists_glue (h : IsCover u) (f : ∀ i, X i ⟶ Z)
    (hf : ∀ i j {S} [CommRing S] {a : R →+* S} (x : (X i).pt a) (y : (X j).pt a),
      (u i).app a x = (u j).app a y → (f i).app a x = (f j).app a y) :
    ∃ g : Y ⟶ Z, ∀ i, u i ≫ g = f i := by
  apply h.exists_glue_aux f
  intro i j
  apply glue_cond (fiberSquare (u i) (u j)).scheme
  rw [← Over.comp_left, ← scheme_comp, ← Over.comp_left, ← scheme_comp]
  apply congrArg; apply congrArg
  exact Sch.hom_ext fun _ z => hf i j _ _ z.property

end IsCover
end

/-- Open gluing by a partial equivalence relation between charts. -/
structure AtlasRel {I : Type} (X : I → Sch R) where
  rel : ∀ {i j} {S} [CommRing S] {a : R →+* S}, (X i).pt a → (X j).pt a → Prop
  same : ∀ {i S} [CommRing S] {a : R →+* S} {x y : (X i).pt a},
    rel x y ↔ x = y
  symm : ∀ {i j S} [CommRing S] {a : R →+* S} {x : (X i).pt a} {y : (X j).pt a},
    rel x y → rel y x
  trans : ∀ {i j k S} [CommRing S] {a : R →+* S}
      {x : (X i).pt a} {y : (X j).pt a} {z : (X k).pt a},
    rel x y → rel y z → rel x z
  map : ∀ {i j S T} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
      {x : (X i).pt a} {y : (X j).pt a},
    rel x y → ∀ f (h : f.comp a = b), rel ((X i).map f h x) ((X j).map f h y)
  domain : ∀ i j, DefinesOpen (X := X i) (fun x => ∃ y, rel (j := j) x y)

namespace AtlasRel

variable {I : Type}

-- First a categorical gluing lemma directly for schemes. W indexes overlaps,
-- f projects to the first chart, t swaps the chart order.
section

variable (X : I → Scheme.{0}) (W : I × I → Scheme.{0})
  (f : ∀ i j, W (i,j) ⟶ X i)
  (t : ∀ i j, W (i,j) ⟶ W (j,i))

private def CanGlue : Prop :=
  ∃ (Y : Scheme.{0}) (u : ∀ i, X i ⟶ Y),
    (∀ i, IsOpenImmersion (u i)) ∧ (∀ p : Y, ∃ i, p ∈ Set.range (u i)) ∧
    ∀ i j, IsPullback (f i j) (t i j ≫ f j i) (u i) (u j)

private lemma canGlue_data (D : Scheme.GlueData.{0}) : CanGlue D.U D.V D.f D.t :=
  ⟨D.glued,D.ι,fun _ => inferInstance,D.ι_jointly_surjective,
    fun i j => IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)⟩

private lemma canGlue
    (ho : ∀ i j, IsOpenImmersion (f i j))
    (hs : ∀ i, IsIso (f i i))
    (hr : ∀ i, t i i = 𝟙 _)
    (ht : ∀ i j, t i j ≫ t j i = 𝟙 _)
    (h : ∀ i j k, ∃ g : pullback (f i j) (f i k) ⟶ W (j,k),
      g ≫ f j k = pullback.fst _ _ ≫ t i j ≫ f j i ∧
      g ≫ t j k ≫ f k j = pullback.snd _ _ ≫ t i k ≫ f k i) :
    CanGlue X W f t := by
  choose g hg₁ hg₂ using h
  let r (i j k) : pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i) :=
    pullback.lift (g i j k) (pullback.fst _ _ ≫ t i j) (by rw [hg₁, Category.assoc])
  have r₁ (i j k) : r i j k ≫ pullback.fst _ _ = g i j k :=
    pullback.lift_fst _ _ _
  have r₂ (i j k) : r i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ t i j :=
    pullback.lift_snd _ _ _
  have cocycle (i j k) : r i j k ≫ r j k i ≫ r k i j = 𝟙 _ := by
    rw [← cancel_mono (pullback.snd (f i j) (f i k)), ← cancel_mono (f i k)]
    simp only [Category.assoc, Category.id_comp]
    rw [reassoc_of% r₂, reassoc_of% r₁, hg₂, reassoc_of% r₂,
      reassoc_of% ht, pullback.condition]
  exact canGlue_data
    { J := I
      U := X
      V := W
      f := f
      f_id := hs
      t := t
      t_id := hr
      t' := r
      t_fac := r₂
      cocycle := cocycle
      f_open := ho }

end

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.pb_of_scheme {P X Y Z : Sch R}
    {p : P ⟶ X} {q : P ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left) :
    IsPullback p q u v := by
  have e : p.scheme ≫ u.scheme = q.scheme ≫ v.scheme := by ext1; exact h.w
  apply IsPullback.of_map (toOver R)
  · exact (toOver R).map_injective (by rw [Functor.map_comp,Functor.map_comp]; exact e)
  exact IsPullback.of_map (Over.forget _) e h

section

variable {X : I → Sch R} {W : I → I → Sch R}
  (p : ∀ i j, W i j ⟶ X i) (q : ∀ i j, W i j ⟶ X j)
  (Y : Scheme.{0}) (u : ∀ i, (X i).scheme.left ⟶ Y)
  (ho : ∀ i, IsOpenImmersion (u i))
  (hc : ∀ y : Y, ∃ i, y ∈ Set.range (u i))
  (hp : ∀ i j, IsPullback (p i j).scheme.left (q i j).scheme.left (u i) (u j))

include ho hc hp

private lemma glue_base : ∃ s, ∀ i, u i ≫ s = (X i).scheme.hom := by
  let 𝒰 : Scheme.OpenCover.{0} Y := Scheme.Cover.mkOfCovers I _ u hc
  exact ⟨𝒰.glueMorphisms (fun i => (X i).scheme.hom)
    (fun i j => IsCover.glue_cond (hp i j) (by simp)), 𝒰.ι_glueMorphisms _ _⟩

private lemma glue_over : ∃ (Z : Sch R) (v : ∀ i, X i ⟶ Z),
    IsCover v ∧ ∀ i j, IsPullback (p i j) (q i j) (v i) (v j) := by
  obtain ⟨s,hs⟩ := glue_base p q Y u ho hc hp
  obtain ⟨Z,e,he⟩ := exists_with_scheme Y s
  choose v hv using fun i => exists_natHom (Y := X i) (X := Z) (u i ≫ e.inv)
    (by rw [← he, Category.assoc, e.inv_hom_id_assoc, hs])
  refine ⟨Z,v,⟨fun i => ?_, fun z => ?_⟩, fun i j => pb_of_scheme ?_⟩
  · rw [hv]; infer_instance
  · obtain ⟨y,rfl⟩ := e.inv.surjective z
    obtain ⟨i,x,rfl⟩ := hc y
    exact ⟨i,x,by rw [hv]; rfl⟩
  · rw [hv,hv]
    exact (hp i j).of_iso (.refl _) (.refl _) (.refl _) e.symm
      (by simp) (by simp) (by simp) (by simp)

end

section

private abbrev underlying (R : Type) [CommRing R] : Sch R ⥤ Scheme.{0} :=
  toOver R ⋙ Over.forget _

variable (X : I → Sch R) (W : I → I → Sch R)
  (f : ∀ i j, W i j ⟶ X i)
  (t : ∀ i j, W i j ⟶ W j i)

private lemma glue_sch
    (ho : ∀ i j, IsOpenImmersion (f i j).scheme.left)
    (hs : ∀ i, IsIso (f i i))
    (hr : ∀ i, t i i = 𝟙 _)
    (ht : ∀ i j, t i j ≫ t j i = 𝟙 _)
    (h : ∀ i j k, ∃ g : fiberProd (f i j) (f i k) ⟶ W j k,
      g ≫ f j k = fiberFst _ _ ≫ t i j ≫ f j i ∧
      g ≫ t j k ≫ f k j = fiberSnd _ _ ≫ t i k ≫ f k i) :
    ∃ (Z : Sch R) (u : ∀ i, X i ⟶ Z),
      IsCover u ∧ ∀ i j, IsPullback (f i j) (t i j ≫ f j i) (u i) (u j) := by
  let F := underlying R
  have hc : CanGlue (fun i => F.obj (X i)) (fun p => F.obj (W p.1 p.2))
      (fun i j => F.map (f i j)) (fun i j => F.map (t i j)) := by
    refine canGlue _ _ _ _ ho (fun i => ?_) (fun i => ?_) (fun i j => ?_) (fun i j k => ?_)
    · infer_instance
    · rw [hr, F.map_id]
    · rw [← F.map_comp, ht, F.map_id]
    · obtain ⟨g,hg,kg⟩ := h i j k
      have sq := (fiberSquare (f i j) (f i k)).pb.map F
      obtain ⟨l,hl,kl⟩ := sq.exists_lift _ _ (pullback.condition)
      refine ⟨l ≫ F.map g,?_,?_⟩
      · rw [Category.assoc, ← F.map_comp, hg, F.map_comp, F.map_comp, ← Category.assoc, hl]
      · rw [Category.assoc, ← F.map_comp, ← F.map_comp, kg,
          F.map_comp, F.map_comp, ← Category.assoc, kl]
  obtain ⟨Y,u,hu,hc,hp⟩ := hc
  apply glue_over _ _ Y u hu hc
  intro i j
  change IsPullback _ (F.map _) _ _
  rw [F.map_comp]
  exact hp i j

end

variable {X : I → Sch R} (D : AtlasRel X) {a : R →+* S} {i j : I}

@[instance_reducible]
def dom (i j : I) : (X i).OpenSub :=
  ⟨_, D.domain i j⟩

abbrev W (i j : I) := (D.dom i j).obj

lemma rel_unique {x : (X i).pt a} {y z : (X j).pt a}
    (hy : D.rel x y) (hz : D.rel x z) : y = z :=
  D.same.mp (D.trans (D.symm hy) hz)

lemma exists_swap (i j : I) :
    ∃ t : D.W i j ⟶ D.W j i, ∀ {S} [CommRing S] {a : R →+* S} (z : (D.W i j).pt a),
      D.rel z.val (t.app a z).val := by
  have h {S} [CommRing S] (a : R →+* S) (z : (D.W i j).pt a) :
      ∃ w : (D.W j i).pt a, D.rel z.val w.val := by
    obtain ⟨x,y,h⟩ := z
    exact ⟨⟨y,x,D.symm h⟩,h⟩
  choose t ht using @h
  refine ⟨⟨t,?_⟩,fun z => ht _ z⟩
  intro S T _ _ a b k hk z
  exact Subtype.ext (D.rel_unique (ht _ _) (D.map (ht _ z) k hk))

def swap (i j : I) : D.W i j ⟶ D.W j i :=
  (D.exists_swap i j).choose

lemma rel_swap (z : (D.W i j).pt a) : D.rel z.val ((D.swap i j).app a z).val :=
  (D.exists_swap i j).choose_spec z

abbrev left (i j : I) : D.W i j ⟶ X i := (D.dom i j).ι

abbrev right (i j : I) : D.W i j ⟶ X j := D.swap i j ≫ D.left j i

lemma rel_lr (z : (D.W i j).pt a) :
    D.rel ((D.left i j).app a z) ((D.right i j).app a z) :=
  D.rel_swap z

lemma exists_lr {x : (X i).pt a} {y : (X j).pt a} (h : D.rel x y) :
    ∃ z, (D.left i j).app a z = x ∧ (D.right i j).app a z = y := by
  let z : (D.W i j).pt a := ⟨x,y,h⟩
  exact ⟨z,rfl,D.rel_unique (D.rel_lr z) h⟩

lemma lift_lr {Y : Sch R} (x : Y ⟶ X i) (y : Y ⟶ X j)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (v : Y.pt a),
      D.rel (x.app a v) (y.app a v)) :
    ∃ z, z ≫ D.left i j = x ∧ z ≫ D.right i j = y := by
  let z : Y ⟶ D.W i j := (D.dom i j).lift x (fun v => ⟨_,h v⟩)
  exact ⟨z,rfl, hom_ext (fun a v => D.rel_unique (D.rel_lr (z.app a v)) (h v))⟩

lemma swap_same (i) : D.swap i i = 𝟙 _ :=
  hom_ext (fun _ z => Subtype.ext (D.same.mp (D.rel_swap z)).symm)

lemma swap_swap (i j) : D.swap i j ≫ D.swap j i = 𝟙 _ :=
  hom_ext (fun _ z => Subtype.ext (D.rel_unique (D.rel_swap _) (D.symm (D.rel_swap z))))

lemma exists_glue_aux :
    ∃ (Z : Sch R) (u : ∀ i, X i ⟶ Z),
      IsCover u ∧ ∀ i j, IsPullback (D.left i j) (D.right i j) (u i) (u j) := by
  refine glue_sch X D.W D.left D.swap (fun i j => ?_) (fun i => ?_) D.swap_same D.swap_swap ?_
  · exact inferInstanceAs (IsOpenImmersion (D.dom i j).ι.scheme.left)
  · exact (isIso_iff_app _).mpr (fun _ =>
      ⟨Subtype.val_injective, fun x => ⟨⟨x,x,D.same.mpr rfl⟩,rfl⟩⟩)
  intro i j k
  refine D.lift_lr (fiberFst _ _ ≫ D.right i j) (fiberSnd _ _ ≫ D.right i k) ?_
  rintro S _ a ⟨⟨y,z⟩,e⟩
  change (D.left _ _).app a y = (D.left _ _).app a z at e
  exact D.trans (D.symm (D.rel_lr y)) (e.symm ▸ D.rel_lr z)

lemma exists_glue :
    ∃ (Z : Sch R) (u : ∀ i, X i ⟶ Z), IsCover u ∧
      ∀ {i j S} [CommRing S] {a : R →+* S} {x : (X i).pt a} {y : (X j).pt a},
        D.rel x y ↔ (u i).app a x = (u j).app a y := by
  obtain ⟨Z,u,hc,hp⟩ := D.exists_glue_aux
  refine ⟨Z,u,hc,?_⟩
  intro i j S _ a x y
  constructor
  · intro h
    obtain ⟨z,rfl,rfl⟩ := D.exists_lr h
    exact congr($((hp i j).w).app a z)

  intro h
  obtain ⟨z,rfl,rfl⟩ := (PtPullback.of (hp i j)).lift x y h
  exact D.rel_lr z

end AtlasRel
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
