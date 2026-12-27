module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import Mathlib.Topology.IsLocalHomeomorph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.StandardEtaleTopology
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Étale morphisms on points; local analytic charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

set_option autoImplicit false

namespace BSD.Common.Sch

open scoped Analytic

variable {R : Type} [CommRing R] {X Y : Sch R}
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
  {f : R →+* K} {x : E → X.pt f} {a : E} {ι : Type}

namespace NatHom

/-- Étale morphisms induce local homeomorphisms on points. -/
theorem isLocalHomeomorph_app (u : X ⟶ Y) [Etale u.scheme.left] (f : R →+* K) :
    IsLocalHomeomorph (u.app f) :=
  EtaleImpl.isLocalHomeomorph_app _ _

/-- Continuous lifts along étale morphisms are analytic. -/
theorem analyticPtAt_of_etale (u : X ⟶ Y) [Etale u.scheme.left]
    (hc : ContinuousAt x a) (ha : Y.AnalyticPtAt (fun t => u.app f (x t)) a) :
    X.AnalyticPtAt x a :=
  EtaleImpl.analyticPtAt_of_etale u hc ha

end NatHom

namespace AffChart

variable (c : X.AffChart) (v : ι → c.S)

/-- The given coordinate functions, totalized by zero outside the affine chart. -/
def coords {S : Type} [CommRing S] {g : R →+* S} (z : X.pt g) (i : ι) : S := c.coord (v i) z

omit [CompleteSpace K] in
lemma coords_app (z : (spec c.a).pt f) :
    c.coords v (c.hom.app f z) = (c.toAffine v).app f z :=
  funext fun _ => c.coord_app _ z

omit [CompleteSpace K] in
lemma exists_local_homeo' {B : Type} [TopologicalSpace B] {g : X.pt f → B}
    (h : IsLocalHomeomorph (g ∘ c.hom.app f)) {p : X.pt f} (hp : c.contains p) :
    ∃ e : OpenPartialHomeomorph (X.pt f) B, p ∈ e.source ∧ (⇑e) = g ∧
      ∀ z ∈ e.source, c.contains z := by
  obtain ⟨e,he,eq⟩ := IsLocalHomeomorphOn.of_comp_right
    (s := Set.univ) h.isLocalHomeomorphOn
    (c.isOpenEmbedding f).isLocalHomeomorph.isLocalHomeomorphOn
    p ⟨_, True.intro, c.app_liftPt hp⟩
  exact ⟨e.restrOpen _ (c.isOpen_contains f), ⟨he,hp⟩, eq.symm, fun _ h => h.2⟩

lemma exists_local_homeo [Etale (c.toAffine v).scheme.left] {p : X.pt f} (hp : c.contains p) :
    ∃ e : OpenPartialHomeomorph (X.pt f) (ι → K), p ∈ e.source ∧ (⇑e) = c.coords v ∧
      ∀ z ∈ e.source, c.contains z := by
  refine c.exists_local_homeo' ?_ hp
  have e : c.coords v ∘ c.hom.app f =
      (AffineSpace.homeo ι f) ∘ (c.toAffine v).app f :=
    funext (c.coords_app v)
  rw [e]
  exact (AffineSpace.homeo ι f).isLocalHomeomorph.comp
    ((c.toAffine v).isLocalHomeomorph_app f)

lemma exists_local_homeo_rel (u : X ⟶ Y) [Etale (c.toRelative u v).scheme.left]
    {p : X.pt f} (hp : c.contains p) :
    ∃ e : OpenPartialHomeomorph (X.pt f) (Y.pt f × (ι → K)), p ∈ e.source ∧
      (⇑e) = (fun z => (u.app f z,c.coords v z)) ∧ ∀ z ∈ e.source, c.contains z := by
  let g := (Y.prodHomeo _ f).trans
    ((Homeomorph.refl _).prodCongr (AffineSpace.homeo ι f))
  refine c.exists_local_homeo' ?_ hp
  have e : (fun z => (u.app f z,c.coords v z)) ∘ c.hom.app f =
      g ∘ (c.toRelative u v).app f :=
    funext fun _ => Prod.ext rfl (c.coords_app v _)
  rw [e]
  exact g.isLocalHomeomorph.comp ((c.toRelative u v).isLocalHomeomorph_app f)

omit [CompleteSpace K] in
lemma analytic_coords [Fintype ι] (hx : c.contains (x a)) (h : X.AnalyticPtAt x a) :
    AnalyticAt K (fun t => c.coords v (x t)) a :=
  AnalyticAt.pi (fun i => h.coord c hx (v i))

omit [CompleteSpace K] in
lemma analytic_aux [Fintype ι] (hx : c.contains (x a)) (hc : ContinuousAt x a)
    (hv : AnalyticAt K (fun t => c.coords v (x t)) a) :
    ∃ z : E → (spec c.a).pt f, (fun t => c.hom.app f (z t)) =ᶠ[𝓝 a] x ∧
      ContinuousAt z a ∧
      (affineSpace R ι).AnalyticPtAt (fun t => (c.toAffine v).app f (z t)) a := by
  obtain ⟨z,hz⟩ := exists_eventually_lift
    ((hc.eventually (c.eventually_contains hx)).mono
      (fun _ ht => (c.contains_iff_range _).mp ht))
  refine ⟨z,hz,(c.isOpenEmbedding f).isInducing.continuousAt_iff.mpr (hc.congr hz.symm),
    (AffineSpace.analyticPtAt_iff f).mpr (hv.congr ?_)⟩
  exact hz.symm.mono fun _ ht => (congrArg (c.coords v) ht).trans (c.coords_app v _)

lemma analytic_of_coords [Fintype ι] [Etale (c.toAffine v).scheme.left]
    (hx : c.contains (x a)) (hc : ContinuousAt x a)
    (hv : AnalyticAt K (fun t => c.coords v (x t)) a) :
    X.AnalyticPtAt x a := by
  obtain ⟨z,hz,h,hv'⟩ := c.analytic_aux v hx hc hv
  exact (((c.toAffine v).analyticPtAt_of_etale h hv').app c.hom).congr hz

lemma analytic_of_coords_rel (u : X ⟶ Y) [Fintype ι] [Etale (c.toRelative u v).scheme.left]
    (hx : c.contains (x a)) (hc : ContinuousAt x a)
    (hu : Y.AnalyticPtAt (fun t => u.app f (x t)) a)
    (hv : AnalyticAt K (fun t => c.coords v (x t)) a) :
    X.AnalyticPtAt x a := by
  obtain ⟨z,hz,h,hv'⟩ := c.analytic_aux v hx hc hv
  refine (((c.toRelative u v).analyticPtAt_of_etale h
    (analyticPtAt_prod.mpr ⟨hu.congr ?_,hv'⟩)).app c.hom).congr hz
  exact hz.symm.mono (fun _ ht => congrArg (u.app f) ht)

end AffChart

/-! ## Absolute charts -/

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup F'] [NormedSpace K F']

/-- A local homeomorphism to a normed space identifying analytic plots. -/
def IsAnalyticChart (e : OpenPartialHomeomorph (X.pt f) F) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace K E] {x : E → X.pt f} {a : E},
    x a ∈ e.source → ContinuousAt x a → (X.AnalyticPtAt x a ↔ AnalyticAt K (e ∘ x) a)

namespace IsAnalyticChart

variable {e : OpenPartialHomeomorph (X.pt f) F} {z : E → F}
omit [CompleteSpace K]

lemma analytic (he : IsAnalyticChart e) (hx : x a ∈ e.source)
    (h : X.AnalyticPtAt x a) : AnalyticAt K (fun t => e (x t)) a :=
  (he hx h.continuousAt).mp h

lemma symm_analytic (he : IsAnalyticChart e) (hz : z a ∈ e.target)
    (h : AnalyticAt K z a) : X.AnalyticPtAt (fun t => e.symm (z t)) a :=
  (he (x := fun t => e.symm (z t)) (e.map_target hz)
    ((e.symm.continuousAt hz).comp h.continuousAt)).mpr
      (h.congr ((h.continuousAt.eventually (e.open_target.mem_nhds hz)).mono
        (fun _ ht => (e.right_inv ht).symm)))

lemma symm_analyticPtAt (he : IsAnalyticChart e) {p : F} (hp : p ∈ e.target) :
    X.AnalyticPtAt e.symm p :=
  he.symm_analytic (z := id) hp analyticAt_id

lemma trans_homeomorph (he : IsAnalyticChart e) (g : F ≃ₜ F')
    (hg : ∀ p, AnalyticAt K g p) (hs : ∀ p, AnalyticAt K g.symm p) :
    IsAnalyticChart (e.trans g.toOpenPartialHomeomorph) := by
  intro E _ _ x a hx hc
  rw [he hx.1 hc]
  constructor
  · exact fun h => (hg _).comp h
  · intro h
    exact ((hs _).comp h).congr (.of_forall fun _ => g.left_inv _)

lemma trans_cle (he : IsAnalyticChart e) (g : F ≃L[K] F') :
    IsAnalyticChart (e.trans g.toHomeomorph.toOpenPartialHomeomorph) :=
  he.trans_homeomorph _ g.analyticAt g.symm.analyticAt

lemma center (he : IsAnalyticChart e) {p : X.pt f} (hp : p ∈ e.source) :
    ∃ g : OpenPartialHomeomorph (X.pt f) F, p ∈ g.source ∧ g p = 0 ∧ IsAnalyticChart g :=
  ⟨e.trans (Homeomorph.subRight (e p)).toOpenPartialHomeomorph, ⟨hp,Set.mem_univ _⟩, sub_self _,
    he.trans_homeomorph (Homeomorph.subRight (e p))
      (fun _ => analyticAt_id.sub analyticAt_const)
      (fun _ => analyticAt_id.add analyticAt_const)⟩

end IsAnalyticChart

lemma AffChart.exists_chart (c : X.AffChart) [Fintype ι] (v : ι → c.S)
    [Etale (c.toAffine v).scheme.left] {p : X.pt f} (hp : c.contains p) :
    ∃ e : OpenPartialHomeomorph (X.pt f) (ι → K), p ∈ e.source ∧ (⇑e) = c.coords v ∧
      (∀ z ∈ e.source, c.contains z) ∧ IsAnalyticChart e := by
  obtain ⟨e,h,eq,hs⟩ := c.exists_local_homeo v hp
  refine ⟨_,h,eq,hs,?_⟩
  intro E _ _ x a hx hc
  rw [eq]
  exact ⟨c.analytic_coords v (hs _ hx), c.analytic_of_coords v (hs _ hx) hc⟩

lemma exists_chart (X : Sch R) [Smooth X.scheme.hom] (p : X.pt f) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (X.pt f) (Fin n → K)),
      p ∈ e.source ∧ e p = 0 ∧ IsAnalyticChart e := by
  obtain ⟨c,n,v,hp,h⟩ := X.exists_etale_chart p
  obtain ⟨e,h,-,-,he⟩ := c.exists_chart v hp
  exact ⟨_, he.center h⟩

lemma exists_chart_dim (X : Sch R) (n : ℕ) [SmoothOfRelativeDimension n X.scheme.hom]
    (p : X.pt f) :
    ∃ e : OpenPartialHomeomorph (X.pt f) (Fin n → K),
      p ∈ e.source ∧ e p = 0 ∧ IsAnalyticChart e := by
  obtain ⟨c,v,hp,h⟩ := X.exists_etale_chart_dim n p
  obtain ⟨e,h,-,-,he⟩ := c.exists_chart v hp
  exact he.center h

lemma exists_chart_one (X : Sch R) [SmoothOfRelativeDimension 1 X.scheme.hom]
    (p : X.pt f) :
    ∃ e : OpenPartialHomeomorph (X.pt f) K, p ∈ e.source ∧ e p = 0 ∧ IsAnalyticChart e := by
  obtain ⟨e,h,-,he⟩ := X.exists_chart_dim 1 p
  exact (he.trans_cle (.funUnique _ _ _)).center ⟨h,Set.mem_univ _⟩

lemma locallyPathConnected_pt (X : Sch R) [Smooth X.scheme.hom] (f : R →+* K)
    [∀ n : ℕ, LocallyPathConnectedSpace (Fin n → K)] :
    LocallyPathConnectedSpace (X.pt f) where
  path_connected_basis p := by
    obtain ⟨n,e,h,-⟩ := X.exists_chart p
    have he := e.symm.map_nhds_eq (e.map_source h)
    rw [e.left_inv h] at he
    rw [hasBasis_self, ← he]
    intro S hS
    obtain ⟨t,⟨ht,hpt⟩,k⟩ := (path_connected_basis (e p)).mem_iff.mp
      (inter_mem (mem_map.mp hS) (e.open_target.mem_nhds (e.map_source h)))
    exact ⟨_, image_mem_map ht, hpt.image' (e.symm.continuousOn.mono (fun _ hz => (k hz).2)),
      Set.image_subset_iff.mpr (fun _ hz => (k hz).1)⟩

lemma pathConnected_pt (X : Sch R) [Smooth X.scheme.hom] (f : R →+* K)
    [∀ n : ℕ, LocallyPathConnectedSpace (Fin n → K)] [ConnectedSpace (X.pt f)] :
    PathConnectedSpace (X.pt f) :=
  have := X.locallyPathConnected_pt f
  PathConnectedSpace.of_locallyPathConnectedSpace

/-! ## Smooth morphisms -/

namespace NatHom

variable (u : X ⟶ Y) [Smooth u.scheme.left]

lemma exists_local_section (p : X.pt f) :
    ∃ (s : Y.pt f → X.pt f) (U : Set (Y.pt f)), s (u.app f p) = p ∧
      IsOpen U ∧ u.app f p ∈ U ∧ ContinuousOn s U ∧
      (∀ y ∈ U, u.app f (s y) = y) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace K E] {y : E → Y.pt f} {a : E},
        y a ∈ U → Y.AnalyticPtAt y a → X.AnalyticPtAt (fun t => s (y t)) a := by
  obtain ⟨c,n,v,hc,het⟩ := u.exists_etale_chart p
  obtain ⟨e,h,eq,hs⟩ := c.exists_local_homeo_rel v u hc
  let g (y : Y.pt f) := (y, c.coords v p)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  let U := g ⁻¹' e.target
  let s := e.symm ∘ g
  have ho : IsOpen U := e.open_target.preimage hg
  have hcont : ContinuousOn s U := e.symm.continuousOn.comp hg.continuousOn (fun _ hy => hy)
  have hp : g (u.app f p) = e p := (congrFun eq p).symm
  have hsec (y) (hy : y ∈ U) : (u.app f (s y), c.coords v (s y)) = g y :=
    (congrFun eq (s y)).symm.trans (e.right_inv hy)
  refine ⟨s,U,(congrArg _ hp).trans (e.left_inv h),ho,
    show _ ∈ e.target from hp.symm ▸ e.map_source h, hcont,
    fun y hy => congrArg Prod.fst (hsec y hy), ?_⟩
  intro E _ _ y a hy ha
  have hn := ho.mem_nhds hy
  have he := ha.continuousAt.eventually hn
  exact c.analytic_of_coords_rel v u (hs _ (e.map_target hy))
    ((hcont.continuousAt hn).comp ha.continuousAt)
    (ha.congr (he.mono (fun _ ht => congrArg Prod.fst (hsec _ ht).symm)))
    (analyticAt_const.congr (he.mono (fun _ ht => congrArg Prod.snd (hsec _ ht).symm)))

lemma exists_analytic_lift {y : E → Y.pt f} (ha : Y.AnalyticPtAt y a)
    (p : X.pt f) (hp : u.app f p = y a) :
    ∃ x : E → X.pt f, X.AnalyticPtAt x a ∧ x a = p ∧
      ∀ᶠ t in 𝓝 a, u.app f (x t) = y t := by
  obtain ⟨s,U,h,ho,hy,-,he,han⟩ := u.exists_local_section p
  rw [hp] at h hy
  exact ⟨_, han hy ha, h,
    (ha.continuousAt.eventually (ho.mem_nhds hy)).mono (fun _ ht => he _ ht)⟩

lemma isOpenMap_app (f : R →+* K) : IsOpenMap (u.app f) := by
  apply IsOpenMap.of_nhds_le
  intro p S hS
  obtain ⟨s,U,h,ho,hy,hc,he,-⟩ := u.exists_local_section p
  have hn := ho.mem_nhds hy
  have ht := (hc.continuousAt hn).tendsto
  rw [h] at ht
  filter_upwards [hn, ht (mem_map.mp hS)] with y hy e
  rw [← he y hy]; exact e

end NatHom
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
