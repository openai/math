module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretic images and subgroups
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K : Type} [Field K]

lemma sd_minimal {X Y Z : Scheme.{0}} (f : X ⟶ Y) (i : Y ⟶ Z) [IsClosedImmersion i]
    (h : i.ker = (f ≫ i).ker) :
    IsSchemeTheoreticallyDominant f := by
  have : IsIso f.imageι := by
    refine IsClosedImmersion.isIso_of_ker_eq (f.imageι ≫ i) i _ rfl ?_
    refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
    calc
      _ ≤ (f.toImage ≫ f.imageι ≫ i).ker := Scheme.Hom.le_ker_comp _ _
      _ = _ := by rw [← Category.assoc, f.toImage_imageι, ← h]
  exact ⟨f.ker.ker_subschemeι.symm.trans f.imageι.ker_eq_bot_of_isIso⟩

lemma sd_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) :
    IsSchemeTheoreticallyDominant f.toImage := by
  apply sd_minimal _ f.imageι
  rw [f.toImage_imageι, f.ker.ker_subschemeι]

namespace Sch

variable {X Y Z W : Sch R}

instance : MorphismProperty.RespectsIso (@IsSchemeTheoreticallyDominant) :=
  .mk _ (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

lemma exists_image (u : X ⟶ Y) :
    ∃ (Z : Sch R) (q : X ⟶ Z) (i : Z ⟶ Y),
      IsSchemeTheoreticallyDominant q.scheme.left ∧
      IsClosedImmersion i.scheme.left ∧ q ≫ i = u :=
  u.factor_of_scheme _ _ (sd_toImage _) inferInstance u.scheme.left.toImage_imageι


lemma sd_of_comp (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : IsSchemeTheoreticallyDominant (u ≫ v).scheme.left) :
    IsSchemeTheoreticallyDominant v.scheme.left := by
  constructor
  apply bot_unique
  rw [← h.ker_eq_bot, scheme_comp, Over.comp_left]
  exact Scheme.Hom.le_ker_comp _ _

lemma isIso_of_sd (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    [IsSchemeTheoreticallyDominant i.scheme.left] : IsIso i :=
  (isIso_scheme_iff _).mp (IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.Hom.ker_eq_bot _))

lemma lift_sd (q : W ⟶ X) [IsSchemeTheoreticallyDominant q.scheme.left]
    (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    (u : W ⟶ Y) (v : X ⟶ Z) (e : u ≫ i = q ≫ v) :
    ∃ w : X ⟶ Y, w ≫ i = v := by
  have H := fiberSquare i v
  obtain ⟨t,-,ht⟩ := H.pb.exists_lift u q e
  have := sd_of_comp t _ (by rw [ht]; infer_instance)
  have : IsClosedImmersion (fiberSnd i v).scheme.left :=
    MorphismProperty.of_isPullback H.scheme inferInstance
  have := isIso_of_sd (fiberSnd i v)
  exact ⟨_ ≫ fiberFst i v, by rw [Category.assoc, H.w]; exact IsIso.inv_hom_id_assoc _ _⟩


lemma hom_ext_sd (q : X ⟶ Y) [IsSchemeTheoreticallyDominant q.scheme.left]
    [IsSeparated Z.scheme.hom]
    {u v : Y ⟶ Z} (h : q ≫ u = q ≫ v) : u = v := by
  have := Z.diagonal_isClosedImmersion
  obtain ⟨w,e⟩ := lift_sd q Z.diagonal (q ≫ u) (prodLift u v)
    (hom_ext fun a x ↦ Prod.ext rfl congr(($h).app a x))
  exact hom_ext fun a x ↦
    let H := Prod.mk.inj (show (w.app a x, w.app a x) = (u.app a x, v.app a x)
      from congr(($e).app a x))
    H.1.symm.trans H.2

def cross (u : W ⟶ Y) (v : X ⟶ Z) : W.prod X ⟶ Y.prod Z :=
  prodLift (prodFst W X ≫ u) (prodSnd W X ≫ v)

lemma cross_left (u : W ⟶ Y) (X : Sch R) :
    PtPullback (prodFst W X) (cross u (𝟙 X)) u (prodFst Y X) where
  w := rfl
  ext h k := Prod.ext h (by have := congrArg Prod.snd k; exact this)
  lift w y h := ⟨(w,y.2), rfl, Prod.ext h rfl⟩

lemma cross_right (W : Sch R) (v : X ⟶ Z) :
    PtPullback (prodSnd W X) (cross (𝟙 W) v) v (prodSnd W Z) where
  w := rfl
  ext h k := Prod.ext (by have := congrArg Prod.fst k; exact this) h
  lift x z h := ⟨(z.1,x), rfl, Prod.ext rfl h⟩


lemma cross_prop (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (u : W ⟶ Y) (v : X ⟶ Z)
    (hu : P u.scheme.left) (hv : P v.scheme.left) :
    P (cross u v).scheme.left := by
  rw [show cross u v = cross u (𝟙 X) ≫ cross (𝟙 Y) v from rfl, scheme_comp, Over.comp_left]
  exact P.comp_mem _ _ (P.of_isPullback (cross_left _ _).scheme hu)
    (P.of_isPullback (cross_right _ _).scheme hv)

lemma cross_sd {X Y Z W : Sch K} (u : W ⟶ Y) (v : X ⟶ Z)
    [IsSchemeTheoreticallyDominant u.scheme.left] [QuasiCompact u.scheme.left]
    [IsSchemeTheoreticallyDominant v.scheme.left] [QuasiCompact v.scheme.left] :
    IsSchemeTheoreticallyDominant (cross u v).scheme.left := by
  rw [show cross u v = cross u (𝟙 X) ≫ cross (𝟙 Y) v from rfl, scheme_comp, Over.comp_left]
  have : Flat (prodFst Y X).scheme.left := prodFst_prop _ inferInstance
  have : Flat (prodSnd Y Z).scheme.left := prodSnd_prop _ inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback (cross_left u X).scheme
  have := IsSchemeTheoreticallyDominant.of_isPullback (cross_right Y v).scheme
  infer_instance

end Sch

namespace GS


variable {G H A : GS R} {X : Sch R}

private lemma induced_group {α β : Type} [AddCommGroup β] (i : α → β)
    (hi : Function.Injective i) (hn : Nonempty α)
    (hs : ∀ x y, i x - i y ∈ Set.range i) :
    ∃ _ : AddCommGroup α, ∀ x y, i (x + y) = i x + i y := by
  let L := AddSubgroup.ofSub (Set.range i) (Set.range_nonempty _) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← sub_eq_add_neg]; exact hs x y)
  let e : α ≃ L := Equiv.ofInjective i hi
  let := e.addCommGroup
  exact ⟨e.addCommGroup, fun x y ↦ congrArg Subtype.val (e.addEquiv.map_add x y)⟩

lemma of_subgroup (i : X ⟶ G.space) [Mono i]
    (hn : Nonempty (X.pt (RingHom.id R)))
    (hs : ∀ {S} [CommRing S] (f : R →+* S) (x y : X.pt f),
      @Sub.sub (G.pt f) _ (i.app f x) (i.app f y) ∈ Set.range (i.app f)) :
    ∃ (A : GS R) (j : A ⟶ G),
      (⟨X,i⟩ : Σ X : Sch R, X ⟶ G.space) = ⟨A.space, j.space⟩ := by
  choose g hg using fun {S} [CommRing S] (f : R →+* S) ↦
    induced_group (β := G.pt f) (i.app f)
      ((Sch.mono_iff_app _).mp inferInstance f) (hn.map (X.map f rfl)) (hs f)
  let A : GS R :=
    { pt := X.pt
      group := g
      map := fun {S T} _ _ {a b} j h ↦ AddMonoidHom.mk' (X.map j h) (fun x y ↦ by
        apply (Sch.mono_iff_app i).mp inferInstance b
        rw [hg, i.naturality, i.naturality, i.naturality, hg]
        exact map_add (G.map j h) _ _)
      representable := X.representable }
  exact ⟨A, homOfAdd i hg, rfl⟩


def diffHom (G : GS R) : G.space.prod G.space ⟶ G.space :=
  (prodFst G G - prodSnd G G).space

lemma diffHom_app (f : R →+* S) (x y : G.pt f) :
    G.diffHom.app f (x,y) = x - y := rfl

lemma of_subgroup_diff (i : X ⟶ G.space) [Mono i]
    (hn : Nonempty (X.pt (RingHom.id R))) (d : X.prod X ⟶ X)
    (h : d ≫ i = Sch.cross i i ≫ G.diffHom) :
    ∃ (A : GS R) (j : A ⟶ G),
      (⟨X,i⟩ : Σ X : Sch R, X ⟶ G.space) = ⟨A.space, j.space⟩ :=
  of_subgroup i hn fun f x y ↦ ⟨_, congr(($h).app f (x,y))⟩

lemma lift_space_mono (u : G ⟶ H) (i : A ⟶ H) [Mono i] (v : G.space ⟶ A.space)
    (e : v ≫ i.space = u.space) :
    ∃ q : G ⟶ A, q.space = v ∧ q ≫ i = u := by
  have h {S} [CommRing S] (f : R →+* S) (x : G.pt f) :
      i.app f (spaceApp v f x) = u.app f x := congr(($e).app f x)
  refine ⟨homOfAdd v ?_, rfl, hom_ext h⟩
  intro S _ f x y
  apply (mono_iff_app i).mp inferInstance f
  rw [h, map_add, map_add, h, h]


lemma exists_schematic_image {G H : GS K} (u : G ⟶ H) [QuasiCompact u.scheme.left] :
    ∃ (A : GS K) (q : G ⟶ A) (i : A ⟶ H),
      IsSchemeTheoreticallyDominant q.scheme.left ∧ IsClosedImmersion i.scheme.left ∧
      q ≫ i = u := by
  obtain ⟨X,v,i,hv,hi,e⟩ := Sch.exists_image u.space
  have : QuasiCompact (v.scheme.left ≫ i.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, e]
    infer_instance
  have := QuasiCompact.of_comp v.scheme.left i.scheme.left
  have := Sch.cross_sd v v
  obtain ⟨d, hd⟩ := Sch.lift_sd (Sch.cross v v) i (G.diffHom ≫ v)
    (Sch.cross i i ≫ H.diffHom) (by
      change (G.diffHom ≫ (v ≫ i)) = Sch.cross (v ≫ i) (v ≫ i) ≫ H.diffHom
      rw [e]
      exact Sch.hom_ext fun a x ↦ by
        change G.pt a × G.pt a at x
        exact map_sub (u.app a) x.1 x.2)
  have : Mono i := (Sch.mono_scheme_iff _).mp inferInstance
  obtain ⟨A,j,e'⟩ := of_subgroup_diff i ⟨v.app _ (0 : G.pts K)⟩ d hd
  cases e'
  have : Mono j := (mono_scheme_iff _).mp inferInstance
  obtain ⟨q,rfl,h⟩ := lift_space_mono u j v e
  exact ⟨A,q,j,hv,hi,h⟩


end GS

lemma Sch.separated_iff (X : Sch R) :
    IsSeparated X.scheme.hom ↔ IsClosedImmersion X.diagonal.scheme.left := by
  refine ⟨fun _ ↦ X.diagonal_isClosedImmersion, fun _ ↦ ⟨?_⟩⟩
  let e := (isPullback_prod X X).isoPullback
  have : X.diagonal.scheme.left ≫ e.hom = pullback.diagonal X.scheme.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, (isPullback_prod X X).isoPullback_hom_fst, diagonal_fst,
        pullback.diagonal_fst]
    · rw [Category.assoc, (isPullback_prod X X).isoPullback_hom_snd,
        ← Over.comp_left, ← scheme_comp, pullback.diagonal_snd]
      change (𝟙 X : X ⟶ X).scheme.left = _
      rw [scheme_id]
      rfl
  rw [← this]; infer_instance


lemma Sch.closedImmersion_section {X Y : Sch K} (u : X ⟶ Y) [IsIso X.scheme.hom] :
    IsClosedImmersion u.scheme.left := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion)
    (inv X.scheme.hom)]
  exact isClosedImmersion_of_comp_eq_id Y.scheme.hom _ (by simp)

namespace GS

lemma separated_of_unit (G : GS R)
    (h : IsClosedImmersion (0 : trivial R ⟶ G).scheme.left) : G.Separated := by
  have pb : Sch.PtPullback G.space.diagonal (Sch.toTrivial G.space) G.diffHom
      (0 : trivial R ⟶ G).space := {
    w := Sch.hom_ext fun a x ↦ by
      change G.pt a at x
      exact sub_self x
    ext := fun h _ ↦ (Prod.mk.inj h).1
    lift := by
      intro S _ f x t h
      change G.pt f × G.pt f at x
      change x.1 - x.2 = 0 at h
      have e := sub_eq_zero.mp h
      exact ⟨x.1, Prod.ext rfl e, rfl⟩ }
  exact ⟨G.model, G.space.separated_iff.mpr
    (MorphismProperty.of_isPullback pb.scheme.flip h)⟩

lemma separated_field (G : GS K) : G.Separated := by
  apply separated_of_unit
  have : IsIso (trivial K).space.scheme.hom := Sch.trivial_isIso
  exact Sch.closedImmersion_section _

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
