module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Covering

/-!
# Geometry of Light fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

variable (f : Y ⟶ B)
open Sch QP

theorem eventually_light (hy : Y.Dim 1) (hb : B.Dim 1)
    (h : ConnectedSpace (B.space.pt v)) :
    ∀ᶠ b : B.space.pt v in cofinite, Light f b :=
  have := Cell.integral (B.bc v) h
  Cell.finite_critical (f.bc v) (hy.bc v) (hb.bc v)

/-- Diagram presenting the Light values away from a specified point. -/
structure Grid (v : k →+* ℂ) (f : Y ⟶ B) (c : B.space.pt v) where
  V : QP k
  W : QP k
  j : V ⟶ B
  i : W ⟶ Y
  g : W ⟶ V
  pb : PB i g f j
  open_j : IsOpenImmersion j.hom.scheme.left
  etale : Etale g.hom.scheme.left
  finite : IsFinite g.hom.scheme.left
  conn : ConnectedSpace (V.space.pt v)
  range (b : B.space.pt v) :
    b ∈ Set.range (j.hom.app v) ↔ b ≠ c ∧ Light f b

namespace Grid

attribute [instance] open_j etale finite conn

variable {f} {c : B.space.pt v} (G : Grid v f c)

instance : IsOpenImmersion G.i.hom.scheme.left := by
  exact MorphismProperty.of_isPullback G.pb.scheme.flip inferInstance

lemma comm : G.i ≫ f = G.g ≫ G.j := hom_ext G.pb.w

lemma covering : IsCoveringMap (G.g.hom.app v) := G.g.hom.isCoveringMap_app _


def fiberEquiv (p : G.V.space.pt v) :
    {w // G.g.hom.app v w = p} ≃ {x // f.hom.app v x = G.j.hom.app v p} :=
  Equiv.ofBijective
    (fun w => ⟨G.i.hom.app _ w.val, congr($(G.pb.w).app _ w.val).trans
      (congrArg _ w.property)⟩) ⟨fun x y e =>
        Subtype.ext (G.pb.ext (congrArg Subtype.val e) (x.property.trans y.property.symm)), by
        rintro ⟨x,hx⟩
        obtain ⟨w,h,h'⟩ := G.pb.lift x p hx
        exact ⟨⟨w,h'⟩,Subtype.ext h⟩⟩


include G in
lemma card_eq {b b' : B.space.pt v}
    (hb : b ≠ c) (lb : Light f b) (hb' : b' ≠ c) (lb' : Light f b') :
    Nat.card {x // f.hom.app v x = b} = Nat.card {x // f.hom.app v x = b'} := by
  obtain ⟨p,rfl⟩ := (G.range b).mpr ⟨hb,lb⟩
  obtain ⟨q,rfl⟩ := (G.range b').mpr ⟨hb',lb'⟩
  rw [← Nat.card_congr (G.fiberEquiv p), ← Nat.card_congr (G.fiberEquiv q)]
  let g := G.g.hom.app v
  have lc : IsLocallyConstant (fun p => Nat.card (g ⁻¹' {p})) := by
    refine fun s => isOpen_iff_mem_nhds.mpr fun z hz => ?_
    obtain ⟨d,U,hz',ho,r⟩ := G.covering z
    refine mem_of_superset (ho.mem_nhds hz') fun y hy => ?_
    have he : IsEvenlyCovered g y (g ⁻¹' {z}) := ⟨d,U,hy,ho,r⟩
    change Nat.card (g ⁻¹' {y}) ∈ s
    rw [← Nat.card_congr he.fiberHomeomorph.toEquiv]
    exact hz
  exact lc.apply_eq_of_preconnectedSpace p q

end Grid


lemma Light.finite {f : Y ⟶ B} {b : B.space.pt v} (h : Light f b) :
    (f.hom.app v ⁻¹' {b}).Finite := by
  let i := Y.incl f.hom.tangentLocus inferInstance
  have : Etale (i ≫ f).hom.scheme.left := f.hom.etale_tangentLocus
  have := Krull.lqf_unramified (i ≫ f).hom.scheme.left
  refine ((Cell.finite_fiber (i ≫ f) b).image (i.hom.app v)).subset fun x hx => ?_
  exact ⟨⟨x,(f.hom.tangentLocus_contains x).mpr (h x hx)⟩,hx,rfl⟩

lemma Light.finite_type {f : Y ⟶ B} {b : B.space.pt v} (h : Light f b) :
    Finite {x // f.hom.app v x = b} := h.finite.to_subtype


namespace Cell

lemma ultrafilter_exists {A : Type} [TopologicalSpace A] (U : Ultrafilter A)
    (h : ¬ (↑U : Filter A) ≤ cocompact A) :
    ∃ a, (↑U : Filter A) ≤ 𝓝 a := by
  by_contra! hn
  refine h fun s hs => ?_
  obtain ⟨t,ht,le⟩ := mem_cocompact.mp hs
  rcases U.mem_or_compl_mem t with e|e
  · obtain ⟨x,-,hx⟩ := ht.ultrafilter_le_nhds U (le_principal_iff.mpr e)
    exact (hn x hx).elim
  · exact mem_of_superset e le

lemma pb_proper {i : X ⟶ Y} {g : X ⟶ Z} {j : Z ⟶ B} [IsOpenImmersion j.hom.scheme.left]
    (pb : PB i g f j) (c : B.space.pt v) (hc : c ∉ Set.range (j.hom.app v))
    (h : Tendsto (f.hom.app v) (cocompact _) (𝓝 c)) :
    IsProper g.hom.scheme.left := by
  rw [proper_iff g v, isProperMap_iff_ultrafilter]
  refine ⟨g.hom.continuous_app _, ?_⟩
  intro U z hu
  have := B.space.t2Space_pt v
  have e : Tendsto (f.hom.app v ∘ i.hom.app v) U (𝓝 (j.hom.app v z)) := by
    rw [show f.hom.app v ∘ i.hom.app v = j.hom.app v ∘ g.hom.app v from
      congr($(pb.w).app v)]
    exact ((j.hom.continuous_app v).tendsto z).comp hu

  obtain ⟨y,hy⟩ := ultrafilter_exists (U.map (i.hom.app v))
    (fun le => hc ⟨z,tendsto_nhds_unique e (h.comp le)⟩)
  change Tendsto (i.hom.app v) U (𝓝 y) at hy
  obtain ⟨x,rfl,hx⟩ := pb.lift y z
    (tendsto_nhds_unique (((f.hom.continuous_app v).tendsto y).comp hy) e)
  have : IsOpenImmersion i.hom.scheme.left :=
    MorphismProperty.of_isPullback pb.scheme.flip inferInstance
  exact ⟨x,hx,tendsto_id'.mp ((i.hom.isOpenEmbedding_app v).tendsto_nhds_iff.mpr hy)⟩


lemma puncture (v : k →+* ℂ) (e : B.space.pt (.id k)) :
    ∃ V : B.space.OpenSub,
      ∀ b : B.space.pt v, V.contains b ↔ b ≠ B.space.map v rfl e := by
  let i := (QP.trivial k).const e
  have r : Set.range (i.hom.app v) = {B.space.map v rfl e} :=
    Set.Subset.antisymm (by rintro _ ⟨_,rfl⟩; rfl) (Set.singleton_subset_iff.mpr ⟨⟨⟩,rfl⟩)
  refine ⟨OpenSub.ofOpens ⟨_,(closed_range i.hom (v := v)
    (by rw [r]; exact Set.finite_singleton _)).isOpen_compl⟩,fun b => ?_⟩
  rw [OpenSub.contains_local, OpenSub.opens_ofOpens]
  change B.space.support b ∉ Set.range _ ↔ _
  rw [← range_app_ac, r]
  rfl

lemma clean_open (h : ∀ᶠ b : B.space.pt v in cofinite, Light f b) :
    ∃ V : B.space.OpenSub, (∀ b : B.space.pt v, V.contains b ↔ Light f b) ∧
      V.pull f.hom ≤ f.hom.tangentLocus := by
  obtain ⟨A,i,_,_,r⟩ := exists_reduced_closed _ f.hom.tangentLocus.opens.isOpen.isClosed_compl
  have : LocallyOfFiniteType A.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  let m := i ≫ f.hom
  have : LocallyOfFiniteType m.scheme.left := by rw [scheme_comp, Over.comp_left]; infer_instance

  have e : Set.range (m.app v) = {b | Light f b}ᶜ := by
    ext b
    simp only [Set.mem_compl_iff, _root_.Set.mem_ofPred_eq, Light, ← NatHom.tangentLocus_contains,
      OpenSub.contains_local, not_forall]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨i.app v x,rfl,r.le ⟨_,(support_app i x).symm⟩⟩
    · rintro ⟨y,rfl,hy⟩
      obtain ⟨x,rfl⟩ := (range_app_ac i y).mpr (r.ge hy)
      exact ⟨x,rfl⟩
  refine ⟨OpenSub.ofOpens ⟨_,(closed_range m (v := v) (by rw [e]; exact h)).isOpen_compl⟩,
    fun b => ?_,?_⟩
  · rw [OpenSub.contains_local, OpenSub.opens_ofOpens]
    change B.space.support b ∉ Set.range _ ↔ _
    rw [← range_app_ac, e]
    exact not_not
  · change (OpenSub.pull _ _).opens ≤ _
    rw [OpenSub.opens_pull, OpenSub.opens_ofOpens]
    refine fun p hp => by_contra fun hn => hp ?_
    obtain ⟨q,rfl⟩ := r.ge hn
    exact ⟨q,by rw [scheme_comp, Over.comp_left]; rfl⟩


lemma etale_restrict (V : B.space.OpenSub) (le : V.pull f.hom ≤ f.hom.tangentLocus) :
    Etale (V.restrict f.hom).scheme.left := by
  let T := f.hom.tangentLocus
  let m := T.lift (V.pull f.hom).ι fun x => OpenSub.contains_mono le x.property
  have hi : IsOpenImmersion (m ≫ T.ι).scheme.left :=
    inferInstanceAs (IsOpenImmersion (V.pull f.hom).ι.scheme.left)
  rw [scheme_comp, Over.comp_left] at hi
  have := IsOpenImmersion.of_comp m.scheme.left T.ι.scheme.left
  have : Etale (T.ι ≫ f.hom).scheme.left := f.hom.etale_tangentLocus
  have : Etale ((V.restrict f.hom).scheme.left ≫ V.ι.scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp]
    change Etale (m ≫ (T.ι ≫ f.hom)).scheme.left
    rw [scheme_comp, Over.comp_left]
    infer_instance
  exact Etale.of_comp _ V.ι.scheme.left

end Cell


theorem exists_grid (hy : Y.Dim 1) (hb : B.Dim 1)
    (h : ConnectedSpace (B.space.pt v)) (e : B.space.pt (.id k))
    (ht : Tendsto (f.hom.app v) (cocompact _) (𝓝 (B.space.map v rfl e))) :
    Nonempty (Grid v f (B.space.map v rfl e)) := by
  let c : B.space.pt v := B.space.map v rfl e
  have ev := eventually_light f hy hb h
  obtain ⟨P,hP⟩ := Cell.puncture v e
  obtain ⟨Q,hQ,le⟩ := Cell.clean_open f ev
  let A := P ⊓ Q
  let V := B.onOpen A inferInstance
  let W := Y.onOpen (A.pull f.hom) inferInstance
  let j := B.incl A inferInstance
  let i := Y.incl (A.pull f.hom) inferInstance
  let g : W ⟶ V := ⟨A.restrict f.hom⟩
  have pb : PB i g f j := PtPullback.of ((realizes_incl A inferInstance).pb
    (p := g) (u := f) (realizes_incl _ inferInstance) rfl).pb.flip
  have range (b : B.space.pt v) :
      b ∈ Set.range (j.hom.app v) ↔ b ≠ c ∧ Light f b := by
    erw [A.range_ι_app, OpenSub.contains_inf, hP, hQ]
  have et : Etale g.hom.scheme.left :=
    Cell.etale_restrict f A ((show A.pull f.hom ≤ Q.pull f.hom by
      change (A.pull _).opens ≤ (Q.pull _).opens
      rw [OpenSub.opens_pull, OpenSub.opens_pull]
      exact fun _ hx => (show A ≤ Q from inf_le_right) hx).trans le)

  have := Krull.lqf_unramified g.hom.scheme.left
  have := Cell.pb_proper f pb c (fun hc => ((range c).mp hc).1 rfl) ht
  have := Cell.infinite_pt (v := v) hb ⟨c⟩
  have ne : ∀ᶠ b in cofinite, b ≠ c := by simp
  obtain ⟨b,hb⟩ := (ne.and ev).exists
  obtain ⟨p,-⟩ := (range b).mpr hb
  exact ⟨V,W,j,i,g,pb,inferInstance,et,IsFinite.of_isProper_of_locallyQuasiFinite _,
    Cell.connected_open j h ⟨p⟩,range⟩


theorem eventually_bijective [LocallyQuasiFinite f.hom.scheme.left]
    (hy : Y.Dim 1) (hb : B.Dim 1) (h : ConnectedSpace (B.space.pt v)) :
    ∀ᶠ x : Y.space.pt v in cofinite, Function.Bijective (f.hom.tangent x) := by
  have t : Tendsto (f.hom.app v) cofinite cofinite :=
    .cofinite_of_finite_preimage_singleton (Cell.finite_fiber f)
  exact (t.eventually (eventually_light f hy hb h)).mono fun _ hx => hx _ rfl

theorem eventually_bijective_ga (j : Y ⟶ ga k) (hy : Y.Dim 1)
    (fin : IsFinite j.hom.scheme.left) (v : k →+* ℂ) :
    ∀ᶠ x : Y.space.pt v in cofinite, Function.Bijective (j.hom.tangent x) := by
  apply eventually_bijective j hy (ga_dim _)
  change @ConnectedSpace ℂ ((GS.Ga k).pointTopology v)
  rw [GS.Ga.pointTopology_eq]
  infer_instance

end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
