module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Line universal cover

For cofinite `U : Set ℂ`, using `[Fact Uᶜ.Finite]`.
For `a : U`, the space `Univ a` of paths from `a` up to homotopy
is a surface. `Line.z` the coordinate maps étale onto U. Fibers are
orbits of `Loop a`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
namespace Line
open BSD.Common.TruncPath

variable {U : Set ℂ} [Fact Uᶜ.Finite] {a : U}


lemma quotient : IsQuotientCoveringMap (Univ.proj (a:=a)) (Loop a) := by
  apply Univ.covering
  intro x
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (lineOpen U) x x.prop
  refine ⟨Subtype.val ⁻¹' ball (x:ℂ) r, mem_ball_self hr,
    isOpen_ball.preimage continuous_subtype_val, ?_⟩
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_of_subset
    (by simpa using h)]
  have := (convex_ball (x:ℂ) r).contractibleSpace ⟨_,mem_ball_self hr⟩
  unfold IsSimplyConnected
  infer_instance

lemma covering : IsCoveringMap (Univ.proj (a:=a)) := quotient.isCoveringMap

def z (x : Univ a) : ℂ := x.proj

section
omit [Fact Uᶜ.Finite]
@[simp] lemma z_mem (x : Univ a) : z x ∈ U := x.proj.prop

@[fun_prop] lemma continuous_z : Continuous (z (a:=a)) :=
  continuous_subtype_val.comp Univ.continuous_proj

@[simp] lemma z_smul (g : Loop a) (x : Univ a) : z (g • x) = z x := rfl
end

lemma z_eq {x y : Univ a} : z x = z y ↔ ∃ g : Loop a, g • x = y := by
  unfold z
  rw [Subtype.val_inj, eq_comm, quotient.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]

@[simp] lemma range_z : range (z (a:=a)) = U := by
  change range (Subtype.val ∘ Univ.proj) = U
  rw [range_comp, Univ.surjective_proj.range_eq, image_univ, Subtype.range_val]

instance : IsCancelSMul (Loop a) (Univ a) := quotient.isCancelSMul


lemma local_z : IsLocalHomeomorph (z (a:=a)) :=
  (lineOpen U).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp covering.isLocalHomeomorph

instance : Surface (Univ a) := Surface.pull local_z

lemma ét_z (x : Univ a) : ÉtAt z x := Surface.ét_pull local_z x

lemma ét_smul (g : Loop a) (x : Univ a) : ÉtAt (g • ·) x := by
  rw [← (ét_z _).comp_étAt_iff (continuous_const_smul g).continuousAt]
  exact ét_z x

instance : T2Space (Univ a) where
  t2 x y h := by
    by_cases he : x.proj = y.proj
    · exact covering.isSeparatedMap _ _ he h
    obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation he
    exact ⟨_,_,hu.preimage Univ.continuous_proj,hv.preimage Univ.continuous_proj,
      hx,hy,hd.preimage _⟩

instance : LocallyCompactSpace (Univ a) := Surface.locallyCompact _

instance : SimplyConnectedSpace (Univ a) := Univ.simply_connected covering

instance : LocallyPathConnectedSpace (Univ a) :=
  BSD.Common.locallyPathConnected_of_localHomeo local_z

section
omit [Fact Uᶜ.Finite]
instance : MeasurableSpace (Univ a) := borel _
instance : BorelSpace (Univ a) := ⟨rfl⟩
end


open TopologicalSpace

open unitInterval in
private lemma lindelof : LindelofSpace (Univ a) := by
  let x : Univ a := ⟨a,.refl _⟩
  let P := {p : C(I, U) // p 0 = a}
  let H : C(I × P, U) := ⟨fun y ↦ y.2.val y.1, by dsimp [P]; fun_prop⟩
  let f := ContinuousMap.const P x
  have h : ∀ p, H (0,p) = (f p).proj := fun p ↦ p.2
  let L := covering.liftHomotopy H f h
  refine LindelofSpace.of_continuous_surjective
    (show Continuous (fun p ↦ L (1,p)) from L.continuous.comp (by fun_prop)) ?_
  intro y
  let q := PathConnectedSpace.somePath x y
  let p : P := ⟨⟨_, Univ.continuous_proj.comp q.continuous⟩, congrArg Univ.proj q.source⟩
  have he : (fun t ↦ L (t,p)) = q := by
    refine covering.eq_of_comp_eq (L.continuous.comp (by fun_prop)) q.continuous ?_ 0 ?_
    · exact funext fun t ↦ congrFun (covering.liftHomotopy_lifts H f h) (t,p)
    · exact (covering.liftHomotopy_zero H f h p).trans q.source.symm
  exact ⟨p, (congrFun he 1).trans q.target⟩


instance : SecondCountableTopology (Univ a) := by
  have := lindelof (a:=a)
  obtain ⟨s,hs,h⟩ := isLindelof_univ.elim_countable_subcover (fun c : Chart (Univ a) ↦ c.target)
    (fun c ↦ c.open_target) (fun x _ ↦ mem_iUnion.mpr (exists_chart x))
  have := hs.to_subtype
  have : ∀ i : s, SecondCountableTopology i.val.target := fun i ↦
    i.val.toOpen.toHomeomorphSourceTarget.symm.isInducing.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun i : s ↦ i.val.open_target)
    (by simpa [iUnion_subtype] using h)


instance : Countable (Loop a) := by
  let e : Univ.proj (a:=a) ⁻¹' {a} := ⟨⟨a,.refl _⟩, rfl⟩
  have := (covering (a:=a) a).discreteTopology_fiber
  have : Countable ↥(Univ.proj (a:=a) ⁻¹' {a}) :=
    separableSpace_iff_countable.mp inferInstance
  exact (quotient.fiberEquivGroup e).surjective.countable

section
variable {D : Type*} [TopologicalSpace D] {f : D → ℂ} {s : Set D}

lemma exists_lift [LocallyPathConnectedSpace D] (hs : IsOpen s) (hc : IsSimplyConnected s)
    (hf : ContinuousOn f s) (hm : MapsTo f s U)
    {y : D} (hy : y ∈ s) {x : Univ a} (he : z x = f y) :
    ∃ F : D → Univ a, ContinuousOn F s ∧ EqOn (z ∘ F) f s ∧ F y = x := by
  classical
  have : SimplyConnectedSpace s := hc
  have := hs.locallyPathConnectedSpace
  let f' : C(s, U) := ⟨_,hf.domRestrict.subtype_mk (fun w ↦ hm w.prop)⟩
  obtain ⟨L,⟨hy',h⟩,_⟩ := covering.existsUnique_continuousMap_lifts f' ⟨y,hy⟩ x (Subtype.ext he)
  let F (w : D) := if hw : w ∈ s then L ⟨w,hw⟩ else x
  have hF {w : D} (hw : w ∈ s) : F w = L ⟨w,hw⟩ := _root_.dite_eq_left hw
  refine ⟨F,?_,?_,(hF hy).trans hy'⟩
  · exact _root_.continuousOn_iff_continuous_domRestrict.mpr
      ((show s.domRestrict F = L from funext fun w ↦ hF w.prop).symm ▸ L.continuous)

  · intro w hw
    rw [Function.comp_apply,hF hw]
    exact congrArg Subtype.val (congrFun h ⟨w,hw⟩)

lemma exists_lift' [LocallyPathConnectedSpace D] (a : U)
    (hs : IsOpen s) (hc : IsSimplyConnected s)
    (hf : ContinuousOn f s) (hm : MapsTo f s U) :
    ∃ F : D → Univ a, ContinuousOn F s ∧ EqOn (z ∘ F) f s := by
  have : SimplyConnectedSpace s := hc
  obtain ⟨⟨y,hy⟩⟩ := (inferInstance : Nonempty s)
  obtain ⟨x,hx⟩ : f y ∈ range (z (a:=a)) := by rw [range_z]; exact hm hy
  obtain ⟨F,h₁,h₂,_⟩ := exists_lift hs hc hf hm hy hx
  exact ⟨F,h₁,h₂⟩

variable {F G : D → Univ a}

lemma lift_eq (hc : IsPreconnected s) (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (h : EqOn (z ∘ F) (z ∘ G) s) {y : D} (hy : y ∈ s) (he : F y = G y) : EqOn F G s :=
  covering.eqOn_of_comp_eqOn hc hF hG (fun _ hw ↦ Subtype.ext (h hw)) hy he

lemma smul_lift (hc : IsConnected s) (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (h : EqOn (z ∘ F) (z ∘ G) s) : ∃! g : Loop a, ∀ y ∈ s, g • F y = G y := by
  obtain ⟨y,hy⟩ := hc.nonempty
  obtain ⟨g,hg⟩ := z_eq.mp (h hy)
  have he := lift_eq hc.isPreconnected ((continuous_const_smul g).comp_continuousOn hF) hG h hy hg
  exact ⟨g,fun _ hw ↦ he hw, fun g' hg' ↦ IsCancelSMul.right_cancel' _ _ _ ((hg' y hy).trans hg.symm)⟩

end

lemma proper (s : Set (Univ a)) (hs : IsCompact s) :
    {g : Loop a | ∃ x ∈ s, g • x ∈ s}.Finite := by
  have h := (hs.prod hs).inter_right (isClosed_eq
    (continuous_z.comp continuous_fst) (continuous_z.comp continuous_snd))
  let P (g : Loop a) : Set (Univ a × Univ a) :=
    {q | ∀ g' : Loop a, g' • q.1 = q.2 → g' = g}
  obtain ⟨t,ht⟩ := h.elim_finite_subcover (fun g ↦ interior (P g)) (fun _ ↦ isOpen_interior) (by
    rintro ⟨x,y⟩ ⟨_,he⟩
    obtain ⟨g,hg⟩ := z_eq.mp (show z x = z y from he)
    subst y
    obtain ⟨u,hu,hd⟩ := quotient.disjoint (g • x)
    refine mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hx : Tendsto (fun p : Univ a × Univ a ↦ g • p.1) (𝓝 (x,g • x)) (𝓝 (g • x)) :=
      ((continuous_const_smul g).comp continuous_fst).continuousAt
    filter_upwards [hx hu, continuous_snd.continuousAt hu] with q h₁ h₂ g' hg'
    rw [← mul_inv_eq_one]
    refine hd _ ⟨_,⟨_,h₁,rfl⟩,?_⟩
    simp only
    rw [mul_smul,inv_smul_smul,hg']; exact h₂)
  refine t.finite_toSet.subset ?_
  rintro g ⟨x,hx,hy⟩

  obtain ⟨g',hg',h⟩ := mem_iUnion₂.mp (@ht (x,g • x) ⟨⟨hx,hy⟩,rfl⟩)
  have he := (interior_subset h : (x,g • x) ∈ P g') g rfl
  exact he.symm ▸ hg'


lemma compact_lift {s : Set ℂ} (hs : IsCompact s) (hu : s ⊆ U) (a : U) :
    ∃ t : Set (Univ a), IsCompact t ∧ s ⊆ z '' t := by
  let X := Univ a
  obtain ⟨t,h⟩ := hs.elim_finite_subcover
    (fun K : {K : Set X // IsCompact K} ↦ interior (z '' K.val))
    (fun _ ↦ isOpen_interior) (by
      intro w hw
      obtain ⟨x,rfl⟩ : w ∈ range (z (a:=a)) := by rw [range_z]; exact hu hw
      obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
      refine mem_iUnion.mpr ⟨⟨K,hK⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
      rw [← (ét_z x).map_nhds_eq]
      exact image_mem_map hx)
  refine ⟨⋃ K ∈ t, K.val, t.finite_toSet.isCompact_biUnion (fun K _ ↦ K.prop), ?_⟩
  rw [image_iUnion₂]
  exact h.trans (iUnion₂_mono fun _ _ ↦ interior_subset)

end Line
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
