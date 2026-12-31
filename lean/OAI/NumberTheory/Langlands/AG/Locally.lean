module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.RingProperty
import OAI.NumberTheory.Langlands.AG.Presentation
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Local morphism properties

`Locally P` is well behaved for a local ring property. We prove stability,
locality, and criteria on charts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {P Q : RingProperty} {A B C : CommAlgCat.{0} k}

instance : BaseStable (k := k) (Locally P) where
  base h sq := ⟨h.representable.base sq, h.charts.base sq⟩

lemma Locally.base {f : X ⟶ Z} (h : Locally P f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : Locally P b :=
  BaseStable.base (P := Locally P) h sq

lemma Locally.pb_snd {f : X ⟶ Z} (h : Locally P f) (g : Y ⟶ Z) :
    Locally P (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma Locally.pb_fst {f : X ⟶ Z} (h : Locally P f) (g : Y ⟶ Z) :
    Locally P (pb.fst g f) :=
  h.base (pb.isPullback g f).flip


lemma Locally.imp {f : X ⟶ Y} (h : Locally P f)
    (i : ∀ ⦃A B : CommAlgCat.{0} k⦄ (φ : A ⟶ B), P.holds φ → Q.holds φ) :
    Locally Q f :=
  ⟨h.representable, h.charts.imp fun _ t _ x hx => i _ (t x hx)⟩

lemma Locally.onCharts {f : X ⟶ Spec A} (h : Locally P f) : OnCharts k P f :=
  h.charts.here

lemma Locally.chart {f : X ⟶ Y} (h : Locally P f)
    {x : X B} {y : Y A} (hx : IsChart x) (hy : IsChart y)
    {φ : A ⟶ B} (e : Y.map φ y = f.app x) :
    P.holds φ :=
  (h.pb_snd (ofPoint y)).onCharts ⟨(x, φ), e.symm⟩
    ((hy.pb_fst f).isChart_iff.mp hx)

lemma Locally.spec {φ : A ⟶ B} (h : Locally P (Spec.map φ)) : P.holds φ :=
  h.onCharts _ (isChart_id _)


lemma OnCharts.restrict {f : X ⟶ Spec A} (h : OnCharts k P f) {a : Y ⟶ X} (ha : OpenImm a) :
    OnCharts k P (a ≫ f) :=
  fun _ _ hy => h _ (ha.isChart_iff.mpr hy)

variable [LocalRingProperty P]

lemma OnCharts.of_local {f : X ⟶ Spec A}
    (h : ∀ p : X.Pt, ∃ (W : _) (a : W ⟶ X), OpenImm a ∧
      p ∈ Set.range (ptMap a) ∧ OnCharts k P (a ≫ f)) :
    OnCharts k P f := by
  intro B x hx
  refine P.of_away fun q => ?_
  obtain ⟨W, a, ha, t, g⟩ := h (point x q)
  obtain ⟨s, hs, w, e⟩ := (ha.near t).exists_away
  have hw : IsChart w := ha.isChart_iff.mp (e.symm ▸ hx.away s)
  have H : P.holds (f.app (a.app w)) := g w hw
  rw [e, f.naturality] at H
  exact ⟨s, hs, H⟩

lemma OnCharts.post {f : X ⟶ Spec A} (h : OnCharts k P f)
    {φ : B ⟶ A} (hφ : P.holds φ) : OnCharts k P (f ≫ Spec.map φ) :=
  fun _ x hx => P.comp hφ (h x hx)

lemma OnCharts.of_spec {φ : A ⟶ B} (hφ : P.holds φ) :
    OnCharts k P (Spec.map φ) :=
  fun _ _ hx => P.comp hφ (P.of_open hx)

lemma OnCharts.of_open {f : X ⟶ Spec A} (h : OpenImm f) :
    OnCharts k P f :=
  fun _ _ hx => P.of_open (h.isChart_iff.mpr hx)

lemma OnCharts.of_chart {f : X ⟶ Spec A}
    (h : ∀ p : X.Pt, ∃ (B : _) (x : X B), IsChart x ∧
      p ∈ Set.range (ptMap (ofPoint x)) ∧ P.holds (f.app x)) :
    OnCharts k P f := by
  apply of_local
  intro p
  obtain ⟨B, x, hx, hp, t⟩ := h p
  exact ⟨_, _, hx, hp, by rw [ofPoint_comp]; exact of_spec t⟩

lemma Locally.of_onCharts {f : X ⟶ Spec A} [IsScheme X] (h : OnCharts k P f) :
    Locally P f := by
  refine ⟨AG.representable f, ?_⟩
  intro B W a g j sq
  obtain ⟨φ, rfl⟩ := Spec.map_surjective j
  obtain ⟨D⟩ := Param.Base.nonempty sq
  refine OnCharts.of_chart fun p => ?_
  obtain ⟨c, hp⟩ := Chart.cover (ptMap a p)
  let x : Param X := ⟨c.A, c.x⟩
  refine ⟨_, (D.obj x).pt, c.openImm.base (D.sq x),
    ?_, P.base (D.pushout sq x) (h c.x c.isChart)⟩
  rw [(D.sq x).flip.range_ptMap, range_ptMap_ofPoint]
  exact hp

lemma OpenImm.locally {f : X ⟶ Y} (h : OpenImm f) (P : RingProperty) [LocalRingProperty P] :
    Locally P f :=
  ⟨h.representable, fun _ _ _ _ _ sq => .of_open (h.base sq)⟩

lemma locally_spec {φ : A ⟶ B} : Locally P (Spec.map φ) ↔ P.holds φ :=
  ⟨Locally.spec, fun h => .of_onCharts (.of_spec h)⟩

lemma OnCharts.pre [IsScheme Y] {g : Y ⟶ Spec A} (h : OnCharts k P g)
    {f : X ⟶ Y} (hf : Locally P f) : OnCharts k P (f ≫ g) := by
  refine of_local fun p => ?_
  obtain ⟨B, y, hy, t⟩ := IsScheme.exists_chart (ptMap f p)
  refine ⟨_, _, hy.pb_fst f, ?_, ?_⟩
  · rw [(pb.isPullback ..).range_ptMap, range_ptMap_ofPoint]
    exact t
  · rw [← Category.assoc, pb.condition, Category.assoc, ofPoint_comp]
    exact (hf.pb_snd _).onCharts.post (h y hy)

lemma Locally.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Locally P f) (hg : Locally P g) : Locally P (f ≫ g) := by
  refine ⟨hf.representable.comp hg.representable, ?_⟩
  intro A T a b j sq
  have := (hg.pb_snd j).representable.scheme
  let c : T ⟶ pb g j := pb.lift (a ≫ f) b (by rw [Category.assoc, sq.w])
  have k : Locally P c := hf.base (IsPullback.of_bot sq rfl (pb.isPullback ..))
  exact (hg.pb_snd j).onCharts.pre k

instance : CompStable (k := k) (Locally P) where
  id _ := (OpenImm.of_isIso _).locally _
  comp := Locally.comp

instance : TargetLocal (k := k) (Locally P) where
  mk_local := by
    intro X Y f hz h
    refine ⟨TargetLocal.mk_local hz (fun _ y => (h y).mono fun _ t => t.representable), ?_⟩
    intro A T i g j sq
    refine OnCharts.of_local fun p => ?_
    obtain ⟨s, hs, t⟩ := ((HoldsLocally.test (P := Locally P) h sq)
      (ptSpec A (ptMap g p))).exists_away
    refine ⟨_, _, (openImm_toAway s).pb_fst g, ?_, ?_⟩
    · rw [(pb.isPullback ..).range_ptMap, range_ptMap_Spec_map, range_primeMap_toAway]
      exact hs
    · rw [pb.condition]
      exact t.onCharts.post (P.away s)

lemma Locally.of_chart [IsScheme X] [IsScheme Y] {f : X ⟶ Y}
    (h : ∀ ⦃A B⦄ (x : X B) (y : Y A), IsChart x → IsChart y →
      ∀ φ, Y.map φ y = f.app x → P.holds φ) :
    Locally P f :=
  TargetLocal.of_chart (Locally P) (relZariski f) fun _ y hy => of_onCharts fun _ w hw =>
    h _ y ((hy.pb_fst f).isChart_iff.mpr hw) hy _ w.property.symm

lemma Locally.of_local {f : X ⟶ Y} (r : Representable f)
    (h : ∀ p : X.Pt, ∃ (W : _) (a : W ⟶ X), OpenImm a ∧
      p ∈ Set.range (ptMap a) ∧ Locally P (a ≫ f)) :
    Locally P f := by
  refine ⟨r, ?_⟩
  intro A T i g j sq
  refine OnCharts.of_local fun p => ?_
  obtain ⟨W, a, ha, t, h'⟩ := h (ptMap i p)
  exact ⟨_, _, ha.pb_snd i, by rw [(pb.isPullback ..).flip.range_ptMap]; exact t,
    h'.charts ((pb.isPullback ..).paste_vert sq)⟩

lemma Locally.of_chart_cover [IsScheme X] [IsScheme Y] {f : X ⟶ Y}
    (h : ∀ p : X.Pt, ∃ (A B : _) (x : X B) (y : Y A), IsChart x ∧ IsChart y ∧
      p ∈ Set.range (point x) ∧ ∃ φ, Y.map φ y = f.app x ∧ P.holds φ) :
    Locally P f := by
  refine of_local (AG.representable f) fun p => ?_
  obtain ⟨A, B, x, y, hx, hy, t, φ, e, u⟩ := h p
  refine ⟨_, _, hx, by rw [range_ptMap_ofPoint]; exact t, ?_⟩
  rw [ofPoint_comp, ← e, ofPoint_map]
  exact (locally_spec.mpr u).comp (hy.locally _)


instance : LocalRingProperty RingHom.FiniteType where
  containsIdentities := RingHom.FiniteType.id
  stableUnderComposition := RingHom.finiteType_stableUnderComposition
  isStableUnderBaseChange := RingHom.finiteType_isStableUnderBaseChange
  ofLocalizationSpanTarget := RingHom.finiteType_ofLocalizationSpanTarget
  holdsForLocalizationAway := RingHom.finiteType_holdsForLocalizationAway


instance : LocalRingProperty RingHom.FinitePresentation where
  containsIdentities := RingHom.FinitePresentation.id
  stableUnderComposition := RingHom.finitePresentation_stableUnderComposition
  isStableUnderBaseChange := RingHom.finitePresentation_isStableUnderBaseChange
  ofLocalizationSpanTarget := RingHom.finitePresentation_ofLocalizationSpanTarget
  holdsForLocalizationAway := RingHom.finitePresentation_holdsForLocalizationAway


lemma Locally.locallyFiniteType {f : X ⟶ Y} (h : LocallyFinitePresentation f) :
    LocallyFiniteType f :=
  h.imp (fun _ _ _ => RingHom.FiniteType.of_finitePresentation)

end OAI.NumberTheory.Langlands.AG
