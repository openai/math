module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fam
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Present
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.DownSlice
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Compactify
import all OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Proper
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.QC.Projective


noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

variable [IsAlgClosed k] (S : ModuliSpace X)

-- Positive characteristic case adapted from ModuliSpace.proper.
lemma properPart [Resolution.Available]
    [ConnectedSpace X.X] [Smooth X.π] [IsProjective X.π] :
    IsProper S.part.hom := by
  rcases (ringChar k).eq_zero_or_pos with h|h
  · have : CharP k 0 := by rw [← h]; infer_instance
    have := CharP.charP_to_charZero k
    have := OAI.NumberTheory.Transcendence.Resolution.assemblyStep
    exact S.proper
  obtain ⟨T,_,_,_,f,hf⟩ := ModuliSpace.affine_source S.part
  have := IsQuasiProjective.of_affine T.hom
  have := T.hom.isIntegral_of_smooth
  obtain ⟨Y,i,g,_,_,_,_,_,hi⟩ := Resolution.smooth_compactify h T.hom
  have : IsProper (base g).hom := IsProjective.isProper g
  have : Smooth (base g).hom := inferInstanceAs (Smooth g)
  have : ConnectedSpace (base g).left := inferInstanceAs (ConnectedSpace Y)
  let j : T ⟶ base g := Over.homMk i hi
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion i)
  exact S.proper_of_cover f hf j

lemma in_link [ConnectedSpace T.left] (f : T ⟶ S.P) (t : Over.mk i ⟶ T)
    (h : S.classify (t ≫ f) = 0) : S.In f := by
  have e : t ≫ f = toStar _ ≫ S.zero :=
    S.classify.injective (by rw [h, S.classify_comp, S.classify_zero, map_zero])
  let a : (Over.mk i).left := default (α := ↥(Sp K))
  have ha := (S.in_zero.comp (toStar (Over.mk i)))
  rw [← e] at ha
  have hx : f.left (t.left a) ∈ connectedComponent (center S.zero) := ha ⟨a,rfl⟩
  change Set.range _ ⊆ connectedComponent (center S.zero)
  rw [connectedComponent_eq hx]
  exact (isPreconnected_range f.left.continuous).subset_connectedComponent ⟨_,rfl⟩

lemma in_field {f : Over.mk i ⟶ S.P} (p : Lines X (Over.mk i))
    (e : S.classify f = toFam X p)
    (hp : AlgTrivial (X.baseChange i) (fiberEquiv (X.cart i) p)) : S.In f := by
  obtain ⟨Y,hY,L,s,t,hs,ht⟩ := algTrivial_iff.mp hp
  obtain ⟨M,rfl⟩ := (promote (X.cart i) _).surjective L
  rw [atRat_promote, ← fiberEquiv_specialize] at hs ht
  rw [← map_zero (fiberEquiv (X.cart i))] at ht
  obtain ⟨g,hg⟩ := S.classify.surjective (toFam X M)
  have : ConnectedSpace (down i (over Y)).left := hY
  have hg' : S.In g := in_link S g (downPoint i t) (by
    rw [S.classify_comp, hg, ← toFam_specialize, (fiberEquiv _).injective ht, map_zero])
  have eq : f = downPoint i s ≫ g := S.classify.injective (by
    rw [e, S.classify_comp, hg, ← toFam_specialize, (fiberEquiv _).injective hs])
  rw [eq]
  exact hg'.comp _

/-- Neutral families give morphisms into the neutral component. -/
lemma in_of_neutral {f : T ⟶ S.P}
    (p : Lines X T) (e : S.classify f = toFam X p)
    (hp : Neutral X p) : S.In f := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨K,_,_,g,hg⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K)
      (g : Sp K ⟶ T.left), g default = a := by
    let K := AlgebraicClosure (T.left.residueField a)
    let j := Sp.map (algebraMap (T.left.residueField a) K)
    exact ⟨K, _, inferInstance, j ≫ T.left.fromSpecResidueField a,
      Scheme.fromSpecResidueField_apply a (j default)⟩
  let t : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g rfl
  have h : S.In (t ≫ f) := in_field S (specializeLine X t p)
    (by rw [S.classify_comp, e, toFam_specialize])
    ((neutral_field_iff ..).mp (hp.specialize t))
  exact h ⟨(default : Sp K), congrArg f.left hg⟩

lemma component [IsProper S.part.hom] (x : star k ⟶ X) :
    GeometricallyConnected S.variety.π ∧
    ∃ p, Presents X x S.variety p := by
  have hc : GeometricallyConnected S.variety.π :=
    S.part.hom.geometricallyConnected_iff_of_algClosed.mpr inferInstance
  obtain ⟨q,hq⟩ := toFam_surjective (S.classify S.j)
  let p : Lines X (over S.variety) := normalize x q
  have hb : Based X x p := based_normalize ..
  have hp : toFam X p = S.classify S.j := (toFam_normalize ..).trans hq
  have key (T : Over (Sp k)) (f : T ⟶ over S.variety) :
      S.classify (f ≫ S.j) = toFam X (specializeLine X f p) := by
    erw [S.classify_comp, toFam_specialize, hp]
    rfl
  have hn : Neutral X p := by
    obtain ⟨g,hg⟩ := (S.in_iff _).mp S.in_zero
    let y : star k ⟶ S.variety := ⟨g.left, Over.w g⟩
    have : Unique (over (star k)).left := inferInstanceAs (Unique (Sp k))
    have e : specializeLine X (toOver y) p = 0 :=
      toFam_injective_of_unique (by
        rw [← key, show toOver y ≫ S.j = S.zero from hg, S.classify_zero, map_zero])
    apply neutral_of_conn (y := y)
    rw [atRat, ← fiberEquiv_specialize, e, map_zero]
  refine ⟨hc, p, ⟨hn,hb⟩, ?_⟩
  intro T L hL
  obtain ⟨u,hu⟩ := S.classify.surjective (toFam X L)
  obtain ⟨f,hf⟩ := (S.in_iff u).mp (in_of_neutral S L hu hL.1)
  refine ⟨f, (hb.specialize f).toFam_ext hL.2 ?_, ?_⟩
  · exact (key T f).symm.trans ((congrArg S.classify hf).trans hu)
  · intro g hg
    apply cancel_right S.j
    rw [hf]
    exact S.classify.injective ((key T g).trans (by rw [hu]; exact congrArg _ hg))

public theorem exists_closed [Resolution.Available] (X : SchFT k)
    [ConnectedSpace X.X] [Smooth X.π] [IsProjective X.π]
    (x : star k ⟶ X) :
    ∃ (D : AGp (Sp k)) (P : Lines X (over D.alg)),
      IsProper D.alg.π ∧ GeometricallyConnected D.alg.π ∧ RepresentsZero X x D P := by
  have : QC.CohFinite.{0} := QC.CohFinite.assemblyStep
  obtain ⟨S⟩ := represented (X := X)
  have := properPart S
  obtain ⟨hc,P,r⟩ := component S x
  exact ⟨r.agp, P, ‹IsProper S.part.hom›, hc, r.represents⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
