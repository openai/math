module

public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.Locally

/-! # Cancellation, finite type, and finite presentation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B C : CommAlgCat.{0} k} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Representable.of_comp (h : Representable (f ≫ g)) (hg : Representable g) :
    Representable f :=
  Diag.cancel Representable h hg.diag

lemma RelZariski.of_comp (h : RelZariski (f ≫ g)) (hg : RelZariski g) : RelZariski f :=
  Diag.cancel RelZariski h hg.diag

lemma RelFpqc.of_comp (h : RelFpqc (f ≫ g)) (hg : RelFpqc g) : RelFpqc f :=
  Diag.cancel RelFpqc h hg.diag

variable {P Q : RingProperty}

/-- If `f;g` has property P and g has Q, and cancellation holds at the
ring level. Used e.g. for locally of finite presentation. -/
lemma Locally.cancel [LocalRingProperty P] (h : Locally P (f ≫ g))
    (hg : Locally Q g)
    (cancel : ∀ ⦃A B C : CommAlgCat.{0} k⦄ (a : A ⟶ B) (b : B ⟶ C),
      P.holds (a ≫ b) → Q.holds a → P.holds b) :
    Locally P f := by
  have hz := h.representable.of_comp hg.representable
  refine ⟨hz, Relative.of_pb ?_⟩
  intro A j
  let i := j ≫ g
  let Y' := pb g i
  let X' := pb f (pb.fst g i)
  let g' : Y' ⟶ _ := pb.snd g i
  let f' : X' ⟶ Y' := pb.snd _ _
  have G : Locally Q g' := hg.pb_snd i
  have F : Locally P (f' ≫ g') :=
    h.base ((pb.isPullback ..).paste_vert (pb.isPullback ..))
  have : IsScheme Y' := G.representable.scheme
  have : IsScheme X' := F.representable.scheme
  have H : Locally P f' := .of_chart (by
    intro B C x y hx hy b e
    apply cancel (g'.app y) b _ (G.onCharts y hy)
    rw [show (g'.app y : A ⟶ B) ≫ b = g'.app (f'.app x) by
      rw [← e, g'.naturality]; rfl]
    exact F.onCharts x hx)
  exact (BaseStable.factor (Locally P) (pb.isPullback ..) H
    (pb.isPullback _ _) (pb.lift j (𝟙 _) rfl) rfl).charts

lemma Locally.cancel_repr [LocalRingProperty P] (h : Locally P (f ≫ g))
    (hg : Representable g)
    (cancel : ∀ ⦃A B C : CommAlgCat.{0} k⦄ (a : A ⟶ B) (b : B ⟶ C),
      P.holds (a ≫ b) → P.holds b) :
    Locally P f :=
  Locally.cancel (Q := fun _ => True) h
    ⟨hg, fun _ _ _ _ _ _ _ _ _ => trivial⟩ (fun _ _ _ a b h _ => cancel a b h)

lemma LocallyFiniteType.of_comp (h : LocallyFiniteType (f ≫ g))
    (hg : Representable g) : LocallyFiniteType f :=
  h.cancel_repr hg (fun _ _ _ a _ =>
    RingHom.FiniteType.of_comp_finiteType (f := a.hom.toRingHom))

lemma LocallyFinitePresentation.of_comp (h : LocallyFinitePresentation (f ≫ g))
    (hg : LocallyFiniteType g) : LocallyFinitePresentation f :=
  h.cancel hg (fun _ _ _ a _ => RingHom.FinitePresentation.of_comp_finiteType a.hom.toRingHom)

lemma AffineWith.locally [LocalRingProperty P] (h : AffineWith P f) :
    Locally P f := by
  refine ⟨h.representable, Relative.of_pb ?_⟩
  intro A j
  obtain ⟨B, φ, i, sq⟩ := h.affine.exists_sq j
  exact (BaseStable.factor (Locally P) sq (locally_spec.mpr (h.ring sq))
    (pb.isPullback ..) (𝟙 _) (Category.id_comp _)).charts

lemma Affine.with_of_locally (h : Affine f) (hp : Locally P f) : AffineWith P f :=
  ⟨h, fun _ _ _ _ _ sq => (hp.base sq).spec⟩

instance : BaseStable (k := k) FiniteType where
  base h sq := ⟨h.locallyFiniteType.base sq, h.quasiCompact.base sq⟩

lemma FiniteType.base {f : X ⟶ Z} (h : FiniteType f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : FiniteType b :=
  BaseStable.base (P := FiniteType) h sq

lemma FiniteType.pb_snd {f : X ⟶ Z} (h : FiniteType f) (g : Y ⟶ Z) :
    FiniteType (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma FiniteType.pb_fst {f : X ⟶ Z} (h : FiniteType f) (g : Y ⟶ Z) :
    FiniteType (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma FiniteType.comp (hf : FiniteType f) (hg : FiniteType g) : FiniteType (f ≫ g) :=
  ⟨hf.locallyFiniteType.comp hg.locallyFiniteType,
    hf.quasiCompact.comp hg.quasiCompact⟩

instance : CompStable (k := k) FiniteType where
  id _ := ⟨CompStable.id _, CompStable.id _⟩
  comp := FiniteType.comp

lemma FiniteType.of_isIso (f : X ⟶ Y) [IsIso f] : FiniteType f :=
  BaseStable.of_iso FiniteType _

instance : TargetLocal (k := k) FiniteType where
  mk_local hz h :=
    ⟨TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.locallyFiniteType),
      TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.quasiCompact)⟩

instance : BaseStable (k := k) FinitePresentation where
  base h sq := ⟨h.locallyFinitePresentation.base sq, h.quasiCompact.base sq, h.quasiSeparated.base sq⟩

lemma FinitePresentation.base {f : X ⟶ Z} (h : FinitePresentation f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : FinitePresentation b :=
  BaseStable.base (P := FinitePresentation) h sq

lemma FinitePresentation.pb_snd {f : X ⟶ Z} (h : FinitePresentation f) (g : Y ⟶ Z) :
    FinitePresentation (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma FinitePresentation.pb_fst {f : X ⟶ Z} (h : FinitePresentation f) (g : Y ⟶ Z) :
    FinitePresentation (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma FinitePresentation.comp (hf : FinitePresentation f) (hg : FinitePresentation g) : FinitePresentation (f ≫ g) :=
  ⟨hf.locallyFinitePresentation.comp hg.locallyFinitePresentation,
    hf.quasiCompact.comp hg.quasiCompact,
    hf.quasiSeparated.comp hg.quasiSeparated⟩

instance : CompStable (k := k) FinitePresentation where
  id _ := ⟨CompStable.id _, CompStable.id _, CompStable.id _⟩
  comp := FinitePresentation.comp

lemma FinitePresentation.of_isIso (f : X ⟶ Y) [IsIso f] : FinitePresentation f :=
  BaseStable.of_iso FinitePresentation _

instance : TargetLocal (k := k) FinitePresentation where
  mk_local hz h :=
    ⟨TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.locallyFinitePresentation),
      TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.quasiCompact),
      TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.quasiSeparated)⟩

instance : BaseStable (k := k) Proper where
  base h sq := ⟨h.finiteType.base sq, h.separated.base sq, h.universallyClosed.base sq⟩

lemma Proper.base {f : X ⟶ Z} (h : Proper f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : Proper b :=
  BaseStable.base (P := Proper) h sq

lemma Proper.pb_snd {f : X ⟶ Z} (h : Proper f) (g : Y ⟶ Z) :
    Proper (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma Proper.pb_fst {f : X ⟶ Z} (h : Proper f) (g : Y ⟶ Z) :
    Proper (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma Proper.comp (hf : Proper f) (hg : Proper g) : Proper (f ≫ g) :=
  ⟨hf.finiteType.comp hg.finiteType,
    hf.separated.comp hg.separated,
    hf.universallyClosed.comp hg.universallyClosed⟩

instance : CompStable (k := k) Proper where
  id _ := ⟨CompStable.id _, CompStable.id _, CompStable.id _⟩
  comp := Proper.comp

lemma Proper.of_isIso (f : X ⟶ Y) [IsIso f] : Proper f :=
  BaseStable.of_iso Proper _

lemma FiniteType.representable (h : FiniteType f) : Representable f :=
  h.locallyFiniteType.representable

lemma FinitePresentation.finiteType (h : FinitePresentation f) : FiniteType f :=
  ⟨h.locallyFinitePresentation.locallyFiniteType, h.quasiCompact⟩

lemma FiniteType.of_comp (h : FiniteType (f ≫ g)) (r : Representable g)
    (s : QuasiSeparated g) : FiniteType f :=
  ⟨h.locallyFiniteType.of_comp r, h.quasiCompact.of_comp s⟩

lemma FinitePresentation.of_comp (h : FinitePresentation (f ≫ g))
    (t : LocallyFiniteType g) (s : QuasiSeparated g) : FinitePresentation f :=
  ⟨h.locallyFinitePresentation.of_comp t, h.quasiCompact.of_comp s, h.quasiSeparated.of_comp⟩

lemma finiteType_spec (φ : A ⟶ B) :
    FiniteType (Spec.map φ) ↔ φ.hom.toRingHom.FiniteType :=
  ⟨fun h => h.locallyFiniteType.spec, fun h =>
    ⟨locally_spec.mpr h, (affine_spec φ).quasiCompact⟩⟩

lemma finitePresentation_spec (φ : A ⟶ B) :
    FinitePresentation (Spec.map φ) ↔ φ.hom.toRingHom.FinitePresentation :=
  ⟨fun h => h.locallyFinitePresentation.spec, fun h =>
    ⟨locally_spec.mpr h, (affine_spec φ).quasiCompact,
      (affine_spec φ).separated.quasiSeparated⟩⟩

lemma FiniteMap.finiteType (h : FiniteMap f) : FiniteType f :=
  ⟨AffineWith.locally ⟨h.affine, fun _ _ _ _ _ sq => (h.ring sq).finiteType⟩,
    h.affine.quasiCompact⟩

lemma FiniteMap.proper (h : FiniteMap f) : Proper f :=
  ⟨h.finiteType, h.affine.separated, h.universallyClosed⟩

lemma Proper.of_comp (h : Proper (f ≫ g)) (s : Separated g) : Proper f :=
  Diag.cancel Proper h s.diagonal.finiteMap.proper

lemma IntegralMap.finiteMap_of (h : IntegralMap f) (t : LocallyFiniteType f) :
    FiniteMap f :=
  ⟨h.affine, fun _ _ _ _ _ sq => RingHom.finite_iff_isIntegral_and_finiteType.mpr
    ⟨h.ring sq, (t.base sq).spec⟩⟩


lemma universallyClosed_spec (φ : A ⟶ B) :
    UniversallyClosed (Spec.map φ) ↔ φ.hom.toRingHom.IsIntegral := by
  refine ⟨fun h => ?_, fun h => ((integralMap_spec φ).mpr h).universallyClosed⟩
  let c (A : CommAlgCat.{0} k) : A ⟶ CommAlgCat.of k (Polynomial A) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom _ _ _)
  let ψ := CommAlgCat.ofHom (Polynomial.mapAlgHom φ.hom)
  have sq : IsPushout φ (c A) (c B) ψ := by
    apply isPushout_cr.mpr
    algebraize [φ.hom.toRingHom, Polynomial.mapRingHom φ.hom.toRingHom]
    exact CommRingCat.isPushout_of_isPushout A B (Polynomial A) (Polynomial B)
  exact PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom _
    ((closed_ptMap_spec ψ).mp (h sq.spec))

lemma UniversallyClosed.integralMap (h : UniversallyClosed f) (ha : Affine f) :
    IntegralMap f :=
  ⟨ha, fun _ _ _ _ _ sq => (universallyClosed_spec _).mp (h.base sq)⟩

lemma Proper.finiteMap (h : Proper f) (ha : Affine f) : FiniteMap f :=
  (h.universallyClosed.integralMap ha).finiteMap_of h.finiteType.locallyFiniteType

lemma proper_spec (φ : A ⟶ B) : Proper (Spec.map φ) ↔ φ.hom.toRingHom.Finite :=
  (show _ ↔ FiniteMap (Spec.map φ) from
    ⟨fun h => h.finiteMap (affine_spec φ), FiniteMap.proper⟩).trans (finiteMap_spec φ)

end OAI.NumberTheory.Langlands.AG
