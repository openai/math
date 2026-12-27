module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas

/-!
# Binary gluing and finite presentation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable {X Y Z : Sch R}

/-- Finite presentation: quasi-compact, quasi-separated and locally of finite presentation. -/
structure FP (X : Sch R) : Prop where
  lfp : LocallyOfFinitePresentation X.scheme.hom
  qc : QuasiCompact X.scheme.hom
  qs : QuasiSeparated X.scheme.hom

lemma FP.compact (h : X.FP) : CompactSpace X.scheme.left :=
  (quasiCompact_iff_compactSpace _).mp h.qc

lemma FP.qsSpace (h : X.FP) : QuasiSeparatedSpace X.scheme.left :=
  (quasiSeparated_iff_quasiSeparatedSpace _).mp h.qs

lemma FP.bc (h : X.FP) (a : R →+* S) : (X.bc a).FP where
  lfp := MorphismProperty.of_isPullback (X.isPullback_bc a) h.lfp
  qc := MorphismProperty.of_isPullback (X.isPullback_bc a) h.qc
  qs := MorphismProperty.of_isPullback (X.isPullback_bc a) h.qs

lemma FP.of_map (u : Y ⟶ X) (h : X.FP) [LocallyOfFinitePresentation u.scheme.left]
    [QuasiCompact u.scheme.left] [QuasiSeparated u.scheme.left] : Y.FP := by
  rcases h with ⟨⟩
  constructor <;> rw [← Over.w u.scheme] <;> infer_instance

lemma FP.iso (h : X.FP) (e : X ≅ Y) : Y.FP := by
  have := (isIso_scheme_iff e.inv).mpr inferInstance
  exact FP.of_map e.inv h

lemma FP.of_model (m : X.Model)
    (h : LocallyOfFinitePresentation m.obj.hom ∧ QuasiCompact m.obj.hom ∧
      QuasiSeparated m.obj.hom) : X.FP where
  lfp := (prop_model_iff _ m X.model).mp h.1
  qc := (prop_model_iff _ m X.model).mp h.2.1
  qs := (prop_model_iff _ m X.model).mp h.2.2

lemma fp_trivial (R : Type) [CommRing R] : (trivial R).FP := by
  apply FP.of_model (trivialModel R)
  let u := 𝟙 (Spec (.of R))
  change LocallyOfFinitePresentation u ∧ QuasiCompact u ∧ QuasiSeparated u
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma FP.prod (h : X.FP) (k : Y.FP) : (X.prod Y).FP := by
  rcases h with ⟨⟩
  rcases k with ⟨⟩
  apply FP.of_model (prodModel X.model Y.model)
  let u := pullback.fst X.scheme.hom Y.scheme.hom ≫ X.scheme.hom
  change LocallyOfFinitePresentation u ∧ QuasiCompact u ∧ QuasiSeparated u
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma fp_spec (a : R →+* S) (ha : a.FinitePresentation) : (spec a).FP := by
  apply FP.of_model (specModel a)
  change LocallyOfFinitePresentation (spMap a) ∧ QuasiCompact (spMap a) ∧
    QuasiSeparated (spMap a)
  exact ⟨(LocallyOfFinitePresentation.SpecMap_iff _).mpr ha,inferInstance,inferInstance⟩

lemma fp_of_ft (X : Sch R) [IsNoetherianRing R]
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom] : X.FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma OpenSub.compactSpace_iff (P : X.OpenSub) :
    CompactSpace P.obj.scheme.left ↔ IsCompact (P.opens : Set X.scheme.left) := by
  rw [← isCompact_univ_iff, P.ι.scheme.left.isOpenEmbedding.isCompact_iff,
    Set.image_univ, P.range_ι]

lemma FP.openSub (h : X.FP) (P : X.OpenSub)
    (hp : IsCompact (P.opens : Set X.scheme.left)) : P.obj.FP := by
  have := P.compactSpace_iff.mpr hp
  have := h.qsSpace
  exact FP.of_map P.ι h

section

universe v

variable {I : Type v} {V : I → Sch R} {u : ∀ i, V i ⟶ X}

lemma IsCover.qs [Finite I] (h : IsCover u)
    (hV : ∀ i, QuasiSeparatedSpace (V i).scheme.left)
    (hu : ∀ i, QuasiCompact (u i).scheme.left) :
    QuasiSeparatedSpace X.scheme.left := by
  rw [quasiSeparatedSpace_iff]
  intro A B hA cA hB cB
  let f := fun i => (u i).scheme.left
  have e : A ∩ B = ⋃ i, f i '' (f i ⁻¹' A ∩ f i ⁻¹' B) := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨i,x,rfl⟩ := h.covers z
      exact ⟨i,x,hz,rfl⟩
    · rintro ⟨i,x,hx,rfl⟩
      exact hx
  rw [e]
  exact isCompact_iUnion fun i => (IsCompact.inter_of_isOpen
    (QuasiCompact.isCompact_preimage _ hA cA)
    (QuasiCompact.isCompact_preimage _ hB cB)
    (hA.preimage (f i).continuous) (hB.preimage (f i).continuous)).image (f i).continuous

lemma IsCover.fp [Finite I] (h : IsCover u) (hV : ∀ i, (V i).FP)
    (hh : ∀ i j, ∃ (W : Sch R) (p : W ⟶ V i) (q : W ⟶ V j),
      IsPullback p q (u i) (u j) ∧ CompactSpace W.scheme.left) : X.FP where
  lfp := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation) h.cover]
    intro i
    change LocallyOfFinitePresentation ((u i).scheme.left ≫ _)
    rw [Over.w]
    exact (hV i).lfp
  qc := by
    rw [quasiCompact_iff_compactSpace]
    have : Finite h.cover.I₀ := ‹Finite I›
    have (i : h.cover.I₀) : CompactSpace (h.cover.X i) := (hV i).compact
    exact h.cover.compactSpace
  qs := by
    rw [quasiSeparated_iff_quasiSeparatedSpace]
    have qs i := (hV i).qsSpace
    apply h.qs qs
    intro i
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @QuasiCompact) h.cover]
    intro j
    obtain ⟨W,p,q,sq,hW⟩ := hh i j
    let e := (pb_scheme sq).isoPullback
    change QuasiCompact (pullback.snd (u i).scheme.left (u j).scheme.left)
    rw [← MorphismProperty.cancel_left_of_respectsIso (@QuasiCompact) e.hom]
    infer_instance

end

structure BinaryCover (i : X ⟶ Z) (j : Y ⟶ Z) : Prop where
  left : IsOpenImmersion i.scheme.left
  right : IsOpenImmersion j.scheme.left
  cov {K : Type} [Field K] {a : R →+* K} (z : Z.pt a) :
    z ∈ Set.range (i.app a) ∨ z ∈ Set.range (j.app a)

namespace BinaryCover

variable {i : X ⟶ Z} {j : Y ⟶ Z}

lemma bc (h : BinaryCover i j) (a : R →+* S) : BinaryCover (i.bc a) (j.bc a) where
  left := prop_bc (@IsOpenImmersion) _ h.left _
  right := prop_bc (@IsOpenImmersion) _ h.right _
  cov {_} _ {b} z := h.cov (a := b.comp a) z

lemma iso {X' Y' : Sch R} (h : BinaryCover i j) (e : X' ≅ X) (f : Y' ≅ Y) :
    BinaryCover (e.hom ≫ i) (f.hom ≫ j) where
  left := by
    have := h.left
    have := (isIso_scheme_iff e.hom).mpr inferInstance
    rw [scheme_comp, Over.comp_left]
    infer_instance
  right := by
    have := h.right
    have := (isIso_scheme_iff f.hom).mpr inferInstance
    rw [scheme_comp, Over.comp_left]
    infer_instance
  cov {_} _ {a} z := by
    rcases h.cov z with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨x,rfl⟩ := (isoPt e a).surjective x
      exact .inl ⟨x,hx⟩
    · obtain ⟨y,rfl⟩ := (isoPt f a).surjective y
      exact .inr ⟨y,hy⟩

private abbrev charts (X Y : Sch R) : Bool → Sch R := Bool.rec X Y

private abbrev pair (i : X ⟶ Z) (j : Y ⟶ Z) : ∀ b, charts X Y b ⟶ Z :=
  Bool.rec i j

private lemma isCover (h : BinaryCover i j) : IsCover (pair i j) := by
  apply IsCover.of_field
  · rintro (_ | _)
    · exact h.left
    · exact h.right
  intro _ _ _ z
  rcases h.cov z with a|b
  · exact ⟨false,a⟩
  · exact ⟨true,b⟩

variable {W : Sch R} {p : W ⟶ X} {q : W ⟶ Y}

lemma pushout (h : BinaryCover i j) (sq : IsPullback p q i j) :
    IsPushout p q i j := by
  have := h.left
  have := h.right
  apply IsPushout.mk' sq.w
  · intro _ _ _ hi hj
    exact h.isCover.hom_ext (Bool.rec hi hj)
  intro V f g e
  have a {S} [CommRing S] {a : R →+* S} (x : X.pt a) (y : Y.pt a)
      (hxy : i.app a x = j.app a y) : f.app a x = g.app a y := by
    obtain ⟨z,rfl,rfl⟩ := (PtPullback.of sq).lift x y hxy
    exact congr($(e).app a z)
  obtain ⟨l,hl⟩ := h.isCover.exists_glue (pair f g) (by
    rintro (_ | _) (_ | _) _ _ _ x y hxy
    · exact congrArg _ (i.app_injective_of_mono _ hxy)
    · exact a _ _ hxy
    · exact (a _ _ hxy.symm).symm
    · exact congrArg _ (j.app_injective_of_mono _ hxy))
  exact ⟨l,hl false,hl true⟩

private lemma self_pb (i : X ⟶ Z) (h : IsOpenImmersion i.scheme.left) :
    IsPullback (𝟙 X) (𝟙 X) i i := by
  refine (PtPullback.pb ?_)
  exact ⟨rfl,fun h _ => h, fun x _ e => ⟨x,rfl,i.app_injective_of_mono _ e⟩⟩

lemma fp (h : BinaryCover i j) (sq : IsPullback p q i j)
    (hx : X.FP) (hy : Y.FP) (hw : CompactSpace W.scheme.left) : Z.FP := by
  apply h.isCover.fp (Bool.rec hx hy)
  rintro (_ | _) (_ | _)
  · exact ⟨X,𝟙 _,𝟙 _,self_pb _ h.left,hx.compact⟩
  · exact ⟨W,p,q,sq,hw⟩
  · exact ⟨W,q,p,sq.flip,hw⟩
  · exact ⟨Y,𝟙 _,𝟙 _,self_pb _ h.right,hy.compact⟩

section

variable (p q)

private def rel : ∀ (b c : Bool) {S} [CommRing S] (a : R →+* S),
    (charts X Y b).pt a → (charts X Y c).pt a → Prop
| false, false, _, _, _, x, y => x = y
| false, true, _, _, a, x, y => ∃ z, p.app a z = x ∧ q.app a z = y
| true, false, _, _, a, x, y => ∃ z, q.app a z = x ∧ p.app a z = y
| true, true, _, _, _, x, y => x = y

private lemma dom_refl : DefinesOpen (X := X) (fun x => ∃ y, x = y) :=
  ⟨⊤, fun _ => iff_of_true ⟨_,rfl⟩ (Set.subset_univ _)⟩

private lemma dom_cross [IsOpenImmersion p.scheme.left] :
    DefinesOpen (X := X) (fun x => ∃ y z, p.app _ z = x ∧ q.app _ z = y) := by
  refine ⟨p.scheme.left.opensRange, fun x => Iff.trans ?_ (p.range_app_of_open x)⟩
  exact ⟨fun ⟨_,_,e,_⟩ => ⟨_,e⟩, fun ⟨_,e⟩ => ⟨_,_,e,rfl⟩⟩

variable [IsOpenImmersion p.scheme.left] [IsOpenImmersion q.scheme.left]

private def atlas : AtlasRel (charts X Y) where
  rel := fun {i j} => rel p q i j _
  same := by rintro (_ | _) _ _ _ _ _ <;> exact .rfl
  symm := by
    rintro (_ | _) (_ | _) _ _ _ _ _
    · exact Eq.symm
    · exact fun ⟨z,h,k⟩ => ⟨z,k,h⟩
    · exact fun ⟨z,h,k⟩ => ⟨z,k,h⟩
    · exact Eq.symm
  trans := by
    rintro (_ | _) (_ | _) (_ | _) _ _ _ _ _ _
    all_goals rw [rel,rel,rel]
    all_goals try exact Eq.trans
    all_goals try rintro rfl e; exact e
    all_goals try rintro e rfl; exact e
    · rintro ⟨z,rfl,rfl⟩ ⟨z',e,rfl⟩
      exact congrArg _ (q.app_injective_of_mono _ e).symm
    · rintro ⟨z,rfl,rfl⟩ ⟨z',e,rfl⟩
      exact congrArg _ (p.app_injective_of_mono _ e).symm
  map := by
    rintro (_ | _) (_ | _) _ _ _ _ _ _ _ _
    all_goals simp only [rel]
    · rintro rfl _ _; rfl
    · rintro ⟨z,rfl,rfl⟩ i hi
      exact ⟨_,p.naturality i hi z,q.naturality i hi z⟩
    · rintro ⟨z,rfl,rfl⟩ i hi
      exact ⟨_,q.naturality i hi z,p.naturality i hi z⟩
    · rintro rfl _ _; rfl
  domain := by
    rintro (_ | _) (_ | _)
    · exact dom_refl
    · exact dom_cross p q
    · exact dom_cross q p
    · exact dom_refl

lemma exists_glue :
    ∃ (Z : Sch R) (i : X ⟶ Z) (j : Y ⟶ Z),
      BinaryCover i j ∧ IsPullback p q i j := by
  obtain ⟨Z,u,hc,e⟩ := (atlas p q).exists_glue
  refine ⟨Z,u false,u true,⟨hc.openImmersion false,hc.openImmersion true,?_⟩,?_⟩
  · intro _ _ _ z
    obtain ⟨(_ | _),x,hx⟩ := hc.exists_lift z
    · exact .inl ⟨x,hx⟩
    · exact .inr ⟨x,hx⟩
  · have e' {S} [CommRing S] {a : R →+* S} (x : X.pt a) (y : Y.pt a) :
        (∃ z, p.app a z = x ∧ q.app a z = y) ↔ (u false).app a x = (u true).app a y :=
      e (i := false) (j := true) (x := x) (y := y)
    exact PtPullback.pb
      ⟨hom_ext (fun _ z => (e' _ _).mp ⟨z,rfl,rfl⟩),
       fun h _ => p.app_injective_of_mono _ h, fun _ _ => (e' _ _).mpr⟩

end
end BinaryCover

namespace OpenSub

lemma binary_sup (P Q : X.OpenSub) :
    BinaryCover (inclusion (P := P) (Q := P ⊔ Q) le_sup_left)
      (inclusion (P := Q) le_sup_right) where
  left := inferInstance
  right := inferInstance
  cov := by
    rintro K _ a ⟨x,hx⟩
    rcases (P.contains_sup Q x).mp hx with h|h
    · exact .inl ⟨⟨x,h⟩,rfl⟩
    · exact .inr ⟨⟨x,h⟩,rfl⟩

def topIso (X : Sch R) : (⊤ : X.OpenSub).obj ≅ X :=
  isoOfBijective _ (fun _ =>
    show Function.Bijective ((⊤ : X.OpenSub).ι.app _) from
      ⟨Subtype.val_injective,fun x => ⟨⟨x,contains_top x⟩,rfl⟩⟩)

lemma of_affChart (c : X.AffChart) :
    ofOpens c.opens = ofHom c.hom := by
  apply opens_injective
  rw [opens_ofHom, opens_ofOpens]
  exact SetLike.coe_injective c.range_hom.symm

end OpenSub

open OpenSub in
/-- Induction on fp schemes by covering with two smaller opens. -/
lemma FP.induction (P : Sch R → Prop)
    (iso : ∀ {Y Z}, P Y → (Y ≅ Z) → P Z)
    (aff : ∀ {S} [CommRing S] (a : R →+* S), a.FinitePresentation → P (spec a))
    (glue : ∀ {X Y Z : Sch R} {i : X ⟶ Z} {j : Y ⟶ Z},
      BinaryCover i j → X.FP → Y.FP → Z.FP → P X → P Y → P Z)
    (hx : X.FP) : P X := by
  have := hx.lfp
  have base (V : X.scheme.left.Opens) (hv : IsAffineOpen V) : P (ofOpens V).obj := by
    obtain ⟨c,rfl⟩ := exists_affChart_opens _ hv
    rw [of_affChart]
    exact iso (aff _ c.finitePresentation) (isoOfHom c.hom)
  have fp (V : X.scheme.left.Opens) (h : IsCompact (V : Set X.scheme.left)) :
      (ofOpens V).obj.FP :=
    hx.openSub _ (by rwa [opens_ofOpens])
  apply iso _ (topIso X)
  rw [← show ofOpens (X := X) ⊤ = ⊤ from (orderIso X).symm.map_top]
  have := hx.compact
  refine compact_open_induction_on (P := fun V => P (ofOpens V).obj) ⊤
    isCompact_univ (base _ (isAffineOpen_bot _)) ?_
  rintro V hv ⟨U,hu⟩ ih
  change P (ofOpens (V ⊔ U)).obj
  have k := fp (V ⊔ U) (hv.union hu.isCompact)
  rw [show ofOpens (V ⊔ U) = ofOpens V ⊔ ofOpens U from
    (orderIso X).symm.map_sup V U] at k ⊢
  exact glue (binary_sup _ _) (fp V hv) (fp U hu.isCompact) k ih (base U hu)

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
