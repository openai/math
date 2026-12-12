import OAI.Geometry.DiskEmbedding.BidiskEmbedding
import OAI.Geometry.DiskEmbedding.RadialMotion
import OAI.Topology.SmoothArcs

/-!
An attaching chart carries framed regions from complex coordinates into the model sphere.
Compressing disjoint spines gives the small child regions required to refine a stage.
-/

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Function Set Metric _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion Replication
  OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private def normalizeEquiv (f : E ≃L[ℝ] F) (x : E) := (‖x‖/‖f x‖) • f x

variable (f : E≃L[ℝ] F) (x : E)

private theorem norm_normalizeEquiv : ‖normalizeEquiv f x‖ = ‖x‖ := by
 by_cases e : x = 0; subst x; simp [normalizeEquiv]
 rw [normalizeEquiv, norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖/‖f x‖),
     div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e))]

private theorem normalizeEquiv_zero : normalizeEquiv f 0 = 0 := by simp [normalizeEquiv]

private theorem continuous_normalizeEquiv : Continuous (normalizeEquiv f) :=
  continuous_iff_continuousAt.mpr (fun x => by
 by_cases e : x = 0
 · subst x; rw [Metric.continuousAt_iff]; refine fun ε h => ⟨ε, h, fun _ v => ?_⟩
   rwa [normalizeEquiv_zero, dist_zero_right, norm_normalizeEquiv, ←dist_zero_right]
 apply ContinuousAt.smul _ f.continuous.continuousAt; exact continuousAt_id.norm.div (f.continuous.continuousAt.norm)
   (norm_ne_zero_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e)))

private theorem normalizeEquiv_inverse : normalizeEquiv f.symm (normalizeEquiv f x) = x := by
 by_cases e : x = 0; subst x; rw [normalizeEquiv_zero, normalizeEquiv_zero]
 have i := norm_pos_iff.mpr e; have v := norm_pos_iff.mpr ((EmbeddingLike.map_ne_zero_iff (f := f)).mpr e)
 have b : f.symm (normalizeEquiv f x)=(‖x‖/‖f x‖) • x := by rw [normalizeEquiv,map_smul,f.symm_apply_apply]
 rw [normalizeEquiv, norm_normalizeEquiv, b, norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖/‖f x‖),
     smul_smul]
 field_simp; simp

private def radialHomeo : E≃ₜ F :=
  ⟨⟨normalizeEquiv f, normalizeEquiv f.symm, normalizeEquiv_inverse f,
        normalizeEquiv_inverse f.symm⟩, continuous_normalizeEquiv f, continuous_normalizeEquiv _⟩

end

def complexToSquare : ℂ≃ₜ OAI.Topology.Cell.Plane := radialHomeo Complex.equivRealProdCLM

@[simp] theorem norm_complexToSquare (x : ℂ) : ‖complexToSquare x‖ = ‖x‖ := norm_normalizeEquiv _ _

@[simp] theorem norm_complexToSquare_symm (x : Topology.Cell.Plane) :
    ‖complexToSquare.symm x‖ = ‖x‖ := by
  simpa using (norm_complexToSquare (complexToSquare.symm x)).symm

lemma complexToSquare_smul (x : ℂ) (r : ℝ) : complexToSquare (r • x) = r • complexToSquare x := by
 change normalizeEquiv _ _ = _ • normalizeEquiv _ _; unfold normalizeEquiv; rw [map_smul, norm_smul, norm_smul]
 by_cases h : r = 0; subst r; simp
 rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr h), smul_comm]

lemma complexToSquare_symm_smul (x : Topology.Cell.Plane) (r : ℝ) :
    complexToSquare.symm (r • x) = r • complexToSquare.symm x := by
 apply complexToSquare.injective; rw [Homeomorph.apply_symm_apply, complexToSquare_smul, Homeomorph.apply_symm_apply]

/-- Identify complex coordinates with two copies of the plane carrying the maximum norm. -/
abbrev squareCoords : Ambient≃ₜ ProductPlane := complexToSquare.prodCongr complexToSquare

abbrev sphereChart (x : Ambient) : ModelSphere := point (squareCoords x)

lemma sphereChart_openEmbedding : IsOpenEmbedding sphereChart :=
  OnePoint.isOpenEmbedding_coe.comp squareCoords.isOpenEmbedding

abbrev toCircle (x : Topology.Cell.SquareCircle) : UnitCircle :=
  ⟨complexToSquare.symm (circleVec x), mem_sphere_zero_iff_norm.mpr (by simp)⟩

def squareCircleHomeo : Topology.Cell.SquareCircle≃ₜ UnitCircle where
 toFun := toCircle
 invFun x := squareSphereHomeo.symm ⟨complexToSquare (circleVal x), mem_sphere_zero_iff_norm.mpr (by simp)⟩
 left_inv x := by apply Subtype.ext ∘ Subtype.ext; apply complexToSquare.apply_symm_apply
 right_inv x := by apply Subtype.ext; apply complexToSquare.symm_apply_apply
 continuous_toFun := (complexToSquare.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
 continuous_invFun := squareSphereHomeo.symm.continuous.comp ((complexToSquare.continuous.comp continuous_subtype_val).subtype_mk _)

namespace AttachingChart
variable (p : AttachingChart)

abbrev attachingMap (x : Topology.Cell.SquareCircle × Topology.Cell.Disk) :=
  sphereChart (p (attachingPoint (squareCircleHomeo x.1) (complexToSquare.symm x.2.val)))

lemma isEmbedding_attachingMap : IsEmbedding p.attachingMap := by
 have f : MapsTo (fun x : Topology.Cell.SquareCircle × Topology.Cell.Disk=> attachingPoint (squareCircleHomeo x.1) (complexToSquare.symm x.2.val)) univ (HandleStages.attachingRegion 1) := fun x _=> by simp [Topology.Cell.ball_bound]
 apply sphereChart_openEmbedding.toIsEmbedding.comp
 apply IsClosedEmbedding.isEmbedding; exact Continuous.isClosedEmbedding (continuousOn_univ.mp (p.regularEmbeddingOn.continuousOn.comp
   (((continuous_subtype_val.comp (squareCircleHomeo.continuous.comp continuous_fst)).prodMk
    (complexToSquare.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousOn) f)) (injOn_univ.mp (p.regularEmbeddingOn.inj.comp ((IsEmbedding.prodMap
    (IsEmbedding.subtypeVal.comp squareCircleHomeo.isEmbedding) (complexToSquare.symm.isEmbedding.comp IsEmbedding.subtypeVal)).injective.injOn) f))

lemma attachingMap_polar {r : Replication.HeightInterval} (d : Replication.RadiusParam r)
    (x y : Topology.Cell.SquareCircle) (s : ℝ) (h : s ∈ r.full) :
    p.attachingMap (x, d.disk y h) = sphereChart (p (polarPoint (squareCircleHomeo x)
          (squareCircleHomeo y) (d.r s))) := by
 dsimp only [attachingMap, RadiusParam.disk]; rw [complexToSquare_symm_smul]; rfl

end AttachingChart

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.EmbeddedArc OAI.Topology.InvarianceOfDomain Replication
  OAI.Topology.InvarianceOfDomain.OnePointInversion OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section

structure StageCondition where
 holds : AttachingChart→ Set Ambient→ Prop
 map {p U} : holds p U → ∀g : AmbientDiffeo Ambient, holds (p.postcomp g) (g '' U)

structure CompactStage (H : StageCondition) (p : AttachingChart) (K : Set Ambient) : Prop where
 valid : H.holds p (interior K)
 inward : p.FacesInward (interior K)
 compact : IsCompact K
 attaching_subset : MapsTo p (HandleStages.attachingRegion 1) K
 avoids_interior : MapsTo p (HandleStages.attachingRegion 1) (interior K)ᶜ

variable {K U V : Set Ambient} {p : AttachingChart} {H : StageCondition} {bars Z : HeightInterval}

abbrev radiusRange (a : RadiusParam bars) := Icc (a.r bars.left) (a.r bars.right)

lemma radius_mem_Ioo (a : RadiusParam bars) (s : ℝ) (h : s ∈ bars.full) : a.r s ∈ Ioo 0 1 :=
 ⟨lt_of_lt_of_le a.pos (a.strictMonoOn.monotoneOn bars.left_mem h h.1),
     lt_of_le_of_lt (a.strictMonoOn.monotoneOn h bars.right_mem h.2) a.bound⟩

lemma image_radius (a : RadiusParam bars) : a.r '' bars.full = radiusRange a :=
 Subset.antisymm (image_subset_iff.mpr (fun s h => show a.r s ∈ radiusRange a from
  ⟨a.strictMonoOn.monotoneOn bars.left_mem h h.1, a.strictMonoOn.monotoneOn h bars.right_mem h.2⟩)) (intermediate_value_Icc bars.lt.le a.cont)

def restrictRadius (a : RadiusParam bars) (h : Z.full ⊆ bars.full) : RadiusParam Z := {
 r := a.r
 cont := a.cont.mono h
 strictMonoOn := a.strictMonoOn.mono h
 pos := (radius_mem_Ioo a Z.left (h Z.left_mem)).1
 bound := (radius_mem_Ioo a Z.right (h Z.right_mem)).2 }

abbrev torusPoint (p : AttachingChart) (x y : Topology.Cell.SquareCircle) (r : ℝ) :=
  p (polarPoint (squareCircleHomeo x) (squareCircleHomeo y) r)

lemma mem_openAttachingRegion {x y : Topology.Cell.SquareCircle} {t : ℝ} (h : t ∈ Ioo 0 1) : polarPoint (squareCircleHomeo x) (squareCircleHomeo y) t ∈ openAttachingRegion := by simp [polarPoint,abs_of_pos h.1,h.2]

/-- An identification of the torus complement times a height interval with prescribed boundary
markings. -/
structure MarkedPatch (p : AttachingChart) {ι : Type} [Finite ι] (C : DisjointTori ι)
    (a : RadiusParam bars) (K U : Set Ambient) (w : ι→ AttachingChart)
  (b : ι→ RadiusParam bars) where
 graph : Topology.CompactGraph (C.complement ×ˢ bars.full) K
 outer_marking (x y : Topology.Cell.SquareCircle) (s) (h : s ∈ bars.full) : graph.rel ((circleVec x, y), s) (torusPoint p x y (a.r s))
 inner_marking (i : ι) (x y : Topology.Cell.SquareCircle) (s) (h : s ∈ bars.full) : graph.rel ((C.embedding i).e (circleVec x, y), s) (torusPoint (w i) x y ((b i).r s))
 outside_subset : K\U ⊆ {k|∃ (x y : Topology.Cell.SquareCircle) (s : ℝ), s∈bars.full ∧ k=torusPoint p x y (a.r s)}

structure StageSpine (K U : Set Ambient) (H : StageCondition) (w : AttachingChart)
    (Pith : Set Ambient) :
    Prop where
 hasArcSpine : HasArcSpine U Pith
 stage_in_nhds (S : Set Ambient) (o : IsOpen S) (t : Pith ⊆ S) : ∃ A, A ⊆ S ∧ CompactStage H w A ∧ Disjoint (interior A) K

structure SpinedPatch (p : AttachingChart) (U : Set Ambient) (H : StageCondition)
    {s : HeightInterval} (a : RadiusParam s) (δ : ℝ) where
 Index : Type
 [fin : Finite Index]
 tori : DisjointTori Index
 carrier : Set Ambient
 child : Index→AttachingChart
 radii (i : Index) : RadiusParam s
 patch : MarkedPatch p tori a carrier U child radii
 small_tori (i : Index) : SmallImage δ id (tori.embedding i).solid
 plugs (i : Index) : Nonempty (TorusPlug tori i)
 spines : Index→ Set Ambient
 isStageSpine (i) : StageSpine carrier U H (child i) (spines i)
 disjoint_spines : Pairwise (Disjoint on spines)

attribute [instance] SpinedPatch.fin

structure RepeatablePatch (p : AttachingChart) (U : Set Ambient) (H : StageCondition) (δ : ℝ) where
 interval : HeightInterval
 radius : RadiusParam interval
 patch : SpinedPatch p U H radius δ
 scale : ℝ
 pos : 0 < scale
 bound : scale < radius.r interval.left
 subregion : Set Ambient
 subset : subregion ⊆ U
 inward : (p.scale scale pos ((bound.trans (radius_mem_Ioo radius interval.left interval.left_mem).2).le)).FacesInward subregion
 disjoint : Disjoint subregion (patch.carrier ∪ ⋃ i, patch.spines i)
 valid : H.holds (p.scale scale pos ((bound.trans (HandleStages.radius_mem_Ioo radius interval.left interval.left_mem).2).le)) subregion

namespace StageCondition

def Replicates (H : StageCondition) : Prop :=
  ∀ p U, p.FacesInward U → H.holds p U → ∀ δ > 0, Nonempty (RepeatablePatch p U H δ)

end StageCondition

namespace CompactStage

lemma image (b : CompactStage H p K) (g : AmbientDiffeo Ambient) :
    CompactStage H (p.postcomp g) (g '' K) := by
 have e : interior (g '' K) = g '' interior K := (g.toHomeo.image_interior _).symm
 refine ⟨e.symm ▸ H.map b.valid g, e.symm ▸ b.inward.image g, b.compact.image g.toHomeo.continuous,
  fun _ x => mem_image_of_mem _ (b.attaching_subset x), fun y x => ?_⟩
 rw [e]; exact fun x' => b.avoids_interior x (g.toHomeo.injective.mem_set_image.mp x')

end CompactStage

lemma StageSpine.image {A} (b : StageSpine K U H p A) (t : AmbientDiffeo Ambient)
    (u : MapsTo t U V) :
    StageSpine (t '' K) V H (p.postcomp t) (t '' A) where
 hasArcSpine := b.hasArcSpine.image t u
 stage_in_nhds S i j := by
   obtain ⟨A, j, d, g⟩ :=
     b.stage_in_nhds _ (i.preimage t.toHomeo.continuous) (image_subset_iff.mp j)
   refine ⟨_, image_subset_iff.mpr j, d.image t, ?_⟩; rw [← t.toHomeo.image_interior]; exact disjoint_image_of_injective t.toHomeo.injective g

lemma StageSpine.mono {A} (b : StageSpine K U H p A) (v : U ⊆ V) : StageSpine K V H p A :=
  ⟨b.hasArcSpine.mono v, b.stage_in_nhds⟩

namespace MarkedPatch
variable {ι : Type} [Finite ι] {C : DisjointTori ι} {s : HeightInterval} {a a' : RadiusParam s}
  {p' : AttachingChart} {w : ι→AttachingChart}
  {b : ι→ RadiusParam s} (r : MarkedPatch p C a K U w b)

def move (g : AmbientDiffeo Ambient) (h : MapsTo g U V)
  (m : ∀ x y : Topology.Cell.SquareCircle, ∀ r ∈ s.full, g (torusPoint p x y (a.r r)) =
      torusPoint p' x y (a'.r r)) :
    MarkedPatch p' C a' (g '' K) V (fun i => (w i).postcomp g) b where
 graph := r.graph.trans (Topology.CompactGraph.ofContinuousOn r.graph.ran_compact g g.toHomeo.continuous.continuousOn rfl g.toHomeo.injective.injOn)
 outer_marking x y s h := ⟨_, r.outer_marking x y s h, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨r.graph.mem_ran (r.outer_marking x y s h), m _ _ _ h⟩⟩
 inner_marking i x y s h := ⟨_, r.inner_marking i x y s h, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨r.graph.mem_ran (r.inner_marking i x y s h), rfl⟩⟩
 outside_subset x := by
   rintro ⟨⟨u, m', rfl⟩, v⟩; obtain ⟨x, y, s, v', rfl⟩ := r.outside_subset ⟨m', mt (fun a => h a) v⟩; exact ⟨x, y, s, v', m _ _ _ v'⟩

end MarkedPatch

namespace SpinedPatch
variable {a a' : RadiusParam bars} {p'} {δ : ℝ} (r : SpinedPatch p U H a δ)

def move (g : AmbientDiffeo Ambient) (h : MapsTo g U V) (m : ∀ x y : Topology.Cell.SquareCircle,
      ∀ r ∈ bars.full, g (torusPoint p x y (a.r r)) = torusPoint p' x y (a'.r r)) :
     SpinedPatch p' V H a' δ where
 Index := r.Index; tori := r.tori; carrier := g '' r.carrier; child i := (r.child i).postcomp g; radii := r.radii
 patch := r.patch.move g h m; spines i := g '' r.spines i
 isStageSpine i := (r.isStageSpine i).image g h
 disjoint_spines _ _ h := disjoint_image_of_injective g.toHomeo.injective (r.disjoint_spines h)
 small_tori := r.small_tori; plugs := r.plugs

end SpinedPatch

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.InvarianceOfDomain Replication OAI.Topology.InvarianceOfDomain.OnePointInversion
  OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section
variable {K U V : Set Ambient} {p : AttachingChart} {H : StageCondition} {I T : HeightInterval}
  {a : RadiusParam I} {b : RadiusParam T}

private def radiusGraph (a : RadiusParam I) :=
  Topology.CompactGraph.ofContinuousOn isCompact_Icc a.r a.cont (image_radius a)
    a.strictMonoOn.injOn

structure HeightChange (I T : HeightInterval) where
 toFun : ℝ→ℝ
 strictMonoOn : StrictMonoOn toFun I.full
 cont : ContinuousOn toFun I.full
 image_eq : toFun '' I.full = T.full

namespace HeightChange
variable (r : HeightChange I T)
include r
lemma mapsTo {x} (d : x ∈ I.full) : r.toFun x ∈ T.full := r.image_eq ▸ mem_image_of_mem _ d

lemma surjOn (x) (d : x ∈ T.full) : ∃ y ∈ I.full, r.toFun y = x :=
  (r.image_eq.symm ▸ d : x ∈ r.toFun '' I.full)

omit r in
lemma exists_matching_radii (h : radiusRange a = radiusRange b) :
    ∃ r : HeightChange I T, EqOn (b.r ∘ r.toFun) a.r I.full := by
 let q := (radiusGraph a).trans ((radiusGraph b).symm.cast h.symm rfl)
 let u (x : ℝ) : ℝ := if d : x ∈ I.full then (q.map ⟨x, d⟩).val else 0
 have w (x : ℝ) (d : x ∈ I.full) : u x = (q.map ⟨x, d⟩).val := dite_eq_left d
 have l (x : ℝ) (d : x ∈ I.full) : u x ∈ T.full := (w x d).symm ▸ (q.map ⟨x, d⟩).prop
 have k (x : ℝ) (d : x ∈ I.full) : b.r (u x) = a.r x := by
   obtain ⟨y, v, p⟩ := (show q.rel x (u x) from (w x d).symm ▸ (q.rel_map ⟨x, d⟩))
   exact (Topology.CompactGraph.ofContinuousOn_rel.mp (show (radiusGraph b).rel
         (u x) y from p)).2.trans (Topology.CompactGraph.ofContinuousOn_rel.mp v).2.symm
 refine ⟨⟨u, fun x v y w h => b.strictMonoOn.lt_iff_lt (l x v) (l y w) |>.1 ?_, ?_,
       Subset.antisymm (image_subset_iff.mpr (fun x v => l x v)) ?_⟩, fun x => k x⟩
 · rw [k x v, k y w]; exact a.strictMonoOn v w h
 · apply continuousOn_iff_continuous_domRestrict.mpr; rw [show I.full.domRestrict u = (fun x => (q.map x).val) by funext x; exact w _ x.prop]
   exact continuous_subtype_val.comp q.map.continuous
 rintro x v; let y := q.map.symm ⟨x, v⟩
 exact ⟨y, y.prop, (w y y.prop).trans (congrArg Subtype.val (q.map.apply_symm_apply ⟨x, v⟩))⟩

def pullback (a : RadiusParam T) : RadiusParam I where
 r := a.r ∘ r.toFun
 cont := a.cont.comp r.cont (fun _ v => r.mapsTo v)
 strictMonoOn := a.strictMonoOn.comp r.strictMonoOn (fun _ v => r.mapsTo v)
 pos := (radius_mem_Ioo a _ (r.mapsTo I.left_mem)).1; bound := (radius_mem_Ioo a _ (r.mapsTo I.right_mem)).2

end HeightChange

def MarkedPatch.changeHeight {ι : Type} [Finite ι] {C : DisjointTori ι} {d u}
    (e : MarkedPatch p C b K U d u)
    (r : HeightChange I T) (l : EqOn (b.r ∘ r.toFun) a.r I.full) : MarkedPatch p C a K U d
      (fun i => r.pullback (u i)) where
 graph := ((Topology.CompactGraph.refl C.compact_complement).prod (Topology.CompactGraph.ofContinuousOn isCompact_Icc r.toFun r.cont r.image_eq r.strictMonoOn.injOn)).trans e.graph
 outer_marking x y s h := by
   have E := e.outer_marking x y _ (r.mapsTo h)
   exact ⟨((circleVec x, y), r.toFun s), ⟨Topology.CompactGraph.refl_rel.mpr ⟨(e.graph.mem_dom E).1,
           rfl⟩, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨h, rfl⟩⟩,
       (show b.r (r.toFun s) = a.r s from l h) ▸ E⟩
 inner_marking i x y s h := by
   have F := e.inner_marking i x y _ (r.mapsTo h); exact ⟨((C.embedding i).e (circleVec x, y), r.toFun s), ⟨Topology.CompactGraph.refl_rel.mpr ⟨(e.graph.mem_dom F).1, rfl⟩, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨h, rfl⟩⟩, F⟩
 outside_subset x t := by
   obtain ⟨z, y, s, v, e'⟩ := e.outside_subset t
   obtain ⟨r, u, rfl⟩ := r.surjOn s v
   exact ⟨z, y, r, u, e'.trans (congrArg (torusPoint p z y) (l u))⟩

variable {δ : ℝ}
namespace SpinedPatch
variable (e : SpinedPatch p U H b δ)

def changeHeight (r : HeightChange I T) (l : EqOn (b.r ∘ r.toFun) a.r I.full) :
    SpinedPatch p U H a δ where
 Index := e.Index; tori := e.tori; carrier := e.carrier; spines := e.spines; child := e.child; radii i := r.pullback (e.radii i); patch := e.patch.changeHeight r l
 small_tori := e.small_tori; plugs := e.plugs; isStageSpine := e.isStageSpine; disjoint_spines := e.disjoint_spines

end SpinedPatch

def moveRadius (b : RadiusParam I) (g : RadialMotion p U) : RadiusParam I where
 r := g.radiusChange ∘ b.r; cont := g.radiusChange.continuous.comp_continuousOn b.cont; strictMonoOn := g.radiusChange.strictMono.comp_strictMonoOn b.strictMonoOn
 pos := (g.mem_Ioo_iff _ |>.2 (radius_mem_Ioo b _ I.left_mem)).1; bound := (g.mem_Ioo_iff _ |>.2 (radius_mem_Ioo b _ I.right_mem)).2

def SpinedPatch.moveRadially (e : SpinedPatch p U H b δ) (g : RadialMotion p U) :
    SpinedPatch p U H (moveRadius b g) δ :=
  e.move g.motion
 (fun x v => (g.preserves_region x).2 v) (fun _x _y _r v => g.polar_eq _ _ _
     (Ioo_subset_Icc_self (radius_mem_Ioo b _ v)))

def scaleRadius (b : RadiusParam I) (r : ℝ) (h : 0 < r) (t : r ≤ 1) : RadiusParam I where
 r s := r*b.r s; cont := continuousOn_const.mul b.cont; strictMonoOn _ _ _ _ i := mul_lt_mul_of_pos_left (b.strictMonoOn (by assumption) (by assumption) i) h
 pos := mul_pos h b.pos; bound := lt_of_lt_of_le (mul_lt_mul_of_pos_left b.bound h) (by simpa)

def SpinedPatch.rescale {u a' b'} (g : SpinedPatch (p.scale u a' b') U H b δ) (w : U ⊆ V) :
    SpinedPatch p V H (scaleRadius b u a' b') δ where
 Index := g.Index; tori := g.tori; carrier := g.carrier; spines := g.spines; child := g.child; radii := g.radii
 small_tori := g.small_tori; plugs := g.plugs; isStageSpine i := (g.isStageSpine i).mono w; disjoint_spines := g.disjoint_spines; patch := {
   graph := g.patch.graph
   inner_marking := g.patch.inner_marking
   outer_marking := by
     intro x y s v; dsimp only [torusPoint, polarPoint, attachingPoint, scaleRadius]; rw [mul_smul]; exact g.patch.outer_marking x y s v
   outside_subset := by
     rintro z ⟨e, n⟩; obtain ⟨x, y, s, v, e⟩ := g.patch.outside_subset ⟨e, fun t => n (w t)⟩
     refine ⟨x, y, s, v, e.trans ?_⟩; dsimp only [torusPoint, polarPoint, attachingPoint, scaleRadius]; rw [mul_smul]; rfl }

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.InvarianceOfDomain Replication OAI.Topology.InvarianceOfDomain.OnePointInversion
  OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section
variable {K U V : Set Ambient} {p : AttachingChart} {H : StageCondition} {I T : HeightInterval}
  {δ : ℝ}
  {a : RadiusParam I} {b : RadiusParam T} {k : Replication.Split I}

def SpinedPatch.support (q : SpinedPatch p U H a δ) := q.carrier ∪ ⋃ i, q.spines i

namespace SpinedPatch
variable (q : SpinedPatch p U H a δ) (h : p.FacesInward U)

lemma outer_contact {x : Ambient} (m : x ∈ q.support\U) :
    ∃ (w y : Topology.Cell.SquareCircle) (r : ℝ), r ∈ I.full ∧ x = torusPoint p w y (a.r r) := by
 rcases m with ⟨t,h⟩; rcases t with t|t; · exact q.patch.outside_subset ⟨t,h⟩
 obtain ⟨i, t⟩ := mem_iUnion.mp t; exact False.elim (h ((q.isStageSpine i).hasArcSpine.inside t))

lemma support_moveRadially (g : RadialMotion p U) :
    (q.moveRadially g).support = g.motion '' q.support := by
 change (g.motion '' q.carrier)∪ (⋃ i, g.motion '' (q.spines i)) = _; rw [support, image_union, image_iUnion]

end SpinedPatch

namespace StageCondition
variable (p0 : H.Replicates) (h : p.FacesInward U) (s : H.holds p U) (v : 0 < δ) (a : RadiusParam I)
  (b : RadiusParam T)
include p0 h s v

private lemma exists_patch (a : RadiusParam T) : Nonempty (SpinedPatch p U H a δ) := by
 obtain ⟨p⟩ := p0 _ _ h s _ v; let x := p.radius.r p.interval.left; let y := p.radius.r p.interval.right
 obtain ⟨g, u, w⟩ :=
   RadialMotion.match_pair h x y (a.r T.left) (a.r T.right) p.radius.pos
     (p.radius.strictMonoOn p.interval.left_mem p.interval.right_mem p.interval.lt)
     p.radius.bound a.pos (a.strictMonoOn T.left_mem T.right_mem T.lt) a.bound
 obtain ⟨r, c⟩ := HeightChange.exists_matching_radii (a := a) (b := moveRadius p.radius g) (by change _ = Icc (g.radiusChange x) (g.radiusChange y); rw [u, w])
 exact ⟨(p.patch.moveRadially g).changeHeight r c⟩

theorem exists_disjoint_patches (x : a.r I.right < b.r T.left) :
    ∃ (e : SpinedPatch p U H a δ) (g : SpinedPatch p U H b δ), Disjoint e.support g.support := by
 obtain ⟨g⟩ := p0 _ _ h s _ v
 let d := g.scale; let D := g.subregion; let q := p.scale d g.pos (g.bound.trans (radius_mem_Ioo g.radius g.interval.left g.interval.left_mem).2).le
 obtain ⟨e⟩ := p0 q D g.inward g.valid _ v
 let S :=
   scaleRadius e.radius d g.pos (g.bound.trans (radius_mem_Ioo g.radius g.interval.left
         g.interval.left_mem).2).le
 let E : SpinedPatch p U H S δ := e.patch.rescale g.subset
 have z : S.r e.interval.right < g.radius.r g.interval.left :=
   lt_trans (lt_of_lt_of_le (mul_lt_mul_of_pos_left e.radius.bound g.pos)
    (mul_one d).le) g.bound
 have V : Disjoint E.support g.patch.support := disjoint_left.mpr (fun r u v => by
   by_cases t : r ∈ D; · exact disjoint_left.mp g.disjoint t v
   obtain ⟨w, y, s, v', d'⟩ :=
     e.patch.outer_contact (show r ∈ e.patch.support \ g.subregion from ⟨u, t⟩)
   have l : S.r s ∈ Ioo 0 1 := radius_mem_Ioo S s v'
   replace d' : r = torusPoint p w y (S.r s) := d'.trans (by dsimp only [torusPoint, polarPoint, attachingPoint, S, scaleRadius]; rw [mul_smul]; rfl)
   obtain ⟨c, f, t, w', B⟩ :=
     g.patch.outer_contact (show r ∈ g.patch.support\U from ⟨v, d'.symm ▸ h.attaching_notMem _
           (mem_openAttachingRegion l)⟩)
   have L := radius_mem_Ioo g.radius t w'
   have C :=
     p.regularEmbeddingOn.inj (openAttachingRegion_subset (mem_openAttachingRegion (x := w)
           (y := y) l)) (openAttachingRegion_subset (mem_openAttachingRegion (x := c) (y := f) L))
       (d'.symm.trans B)
   replace C := congrArg (fun x : Ambient => ‖x.2‖) C; simp only [norm_smul_circleVal, abs_of_pos l.1, abs_of_pos L.1] at C
   have a := g.radius.strictMonoOn.monotoneOn g.interval.left_mem w' w'.1; have b := S.strictMonoOn.monotoneOn v' e.interval.right_mem v'.2; linarith )
 obtain ⟨t, z, a', b', c⟩ :=
   RadialMotion.match_four h S.pos (S.strictMonoOn e.interval.left_mem e.interval.right_mem
       e.interval.lt) z (g.radius.strictMonoOn g.interval.left_mem g.interval.right_mem
       g.interval.lt) g.radius.bound a.pos
   (a.strictMonoOn I.left_mem I.right_mem I.lt) x (b.strictMonoOn T.left_mem T.right_mem T.lt) b.bound
 obtain ⟨u, U'⟩ := HeightChange.exists_matching_radii (a := a) (b := moveRadius S t) (by change _ = Icc (t.radiusChange (S.r _)) (t.radiusChange (S.r _)); rw [z, a'])
 obtain ⟨w, W'⟩ := HeightChange.exists_matching_radii (a := b) (b := moveRadius g.radius t) (by change _ = Icc (t.radiusChange (g.radius.r _)) (t.radiusChange (g.radius.r _)); rw [b', c])
 refine ⟨(E.moveRadially t).changeHeight u U', (g.patch.moveRadially t).changeHeight w W', ?_⟩; change Disjoint (E.moveRadially t).support (g.patch.moveRadially t).support
 rw [SpinedPatch.support_moveRadially, SpinedPatch.support_moveRadially]; exact disjoint_image_of_injective t.motion.toHomeo.injective V

end StageCondition

lemma band_subset (x : k.bands) : x.val.full ⊆ I.full := (subset_iUnion₂
 (s := fun (p : HeightInterval) (_ : p ∈ k.bands) => p.full) x.val x.prop).trans k.remainder_subset

structure BandPatches (k : Replication.Split I) (p : AttachingChart) (U : Set Ambient)
    (H : StageCondition) (δ : ℝ) (a : RadiusParam I) where
 patch (x : k.bands) : SpinedPatch p U H (restrictRadius a (band_subset x)) δ
 disjoint : Pairwise (fun i j => Disjoint (patch i).support (patch j).support)

namespace BandPatches
variable (f : H.Replicates) (h : p.FacesInward U) (j : H.holds p U) (u : 0 < δ)
include f h j u

lemma exists_patches : Nonempty (BandPatches k p U H δ a) := by
 classical
 cases k with
 | none=>
   let _ : Subsingleton ↥(Replication.Split.bands (p := I) none) :=
     ⟨fun x y => Subtype.ext (Set.subsingleton_singleton x.prop y.prop)⟩
   exact ⟨⟨fun i => (StageCondition.exists_patch f h j u _).some, fun x y k => False.elim
         (k (Subsingleton.elim x y))⟩⟩
 | some v=>
   let W := ↥(Replication.Split.bands (some v)); let A : W := ⟨v.leftBand, Or.inl rfl⟩; let B : W := ⟨v.rightBand, Or.inr rfl⟩
   let J (x : W) := restrictRadius a (band_subset x)
   obtain ⟨R, S, d⟩ := StageCondition.exists_disjoint_patches f h j u (J A) (J B) (a.strictMonoOn
      (band_subset A v.leftBand.right_mem) (band_subset B v.rightBand.left_mem) v.interval.lt)
   have e : A≠ B := fun m=> by have x : v.leftBand.left=v.rightBand.left := congrArg (fun x:W=>x.val.left) m; exact ((v.lo.trans v.interval.lt).ne) x
   have c x : x = A ∨ x = B := by
     have L : x.val = v.leftBand ∨ x.val ∈ {v.rightBand} := x.prop
     exact L.imp Subtype.ext fun h => Subtype.ext (mem_singleton_iff.mp h)
   let p0 (x : W) : SpinedPatch p U H (J x) δ :=
     if h : x = A then h.symm ▸ R else (c x |>.resolve_left h).symm ▸ S
   have a : p0 A=R := by simp [p0]
   have b : p0 B=S := by simp [p0,e.symm]
   refine ⟨⟨p0, fun x y z => ?_⟩⟩; change Disjoint (p0 x).support (p0 y).support
   rcases c x with L|L <;> rcases c y with N|N <;> rw [L,N] at z ⊢ <;>
       first | exact False.elim (z rfl) | (rw [a,b]; first | exact d | exact d.symm)

end BandPatches

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.InvarianceOfDomain Replication OAI.Topology.InvarianceOfDomain.OnePointInversion
  OAI.Topology.EmbeddedArc OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section
variable {K U V : Set Ambient} {p : AttachingChart} {H : StageCondition} {I T : HeightInterval}
  {δ : ℝ}
  {a : RadiusParam I} {b : RadiusParam T} {k : Replication.Split I}

namespace BandPatches
variable (q : BandPatches k p U H δ a)

abbrev ChildIndex := Σ i : k.bands, (q.patch i).Index

instance finite_bands : Finite ↥k.bands := k.finite

instance : Finite q.ChildIndex := inferInstanceAs (Finite (Σ i : k.bands, (q.patch i).Index))

abbrev spine (i : q.ChildIndex) := (q.patch i.1).spines i.2

abbrev childChart (i : q.ChildIndex) := (q.patch i.1).child i.2

abbrev patchSet (i : k.bands) := (q.patch i).carrier

def SupportedMotion (_q : BandPatches k p U H δ a) := {r : AmbientDiffeo Ambient // r.SupportedIn U}

private theorem disjoint_spines (i j : q.ChildIndex) (h : i ≠ j) :
    Disjoint (q.spine i) (q.spine j) := by
 rcases i with ⟨i, x⟩; rcases j with ⟨j, y⟩
 by_cases l : i = j
 · subst j; apply (q.patch i).disjoint_spines; rintro rfl; contradiction
 exact (q.disjoint l).mono ((subset_iUnion (q.patch i).spines x).trans subset_union_right)
   ((subset_iUnion (q.patch j).spines y).trans subset_union_right)

structure SupportedMotion.SmallChildren (d : SupportedMotion q) where
 child (i : q.ChildIndex) : Set Ambient
 compactStage i : CompactStage H ((q.childChart i).postcomp d.val) (child i)
 avoids_interior i : Disjoint (d.val '' q.patchSet i.1) (interior (child i))
 avoids_other_patches i j : i.1 ≠ j → Disjoint (child i) (d.val '' q.patchSet j)
 center : q.ChildIndex → Ambient
 radius (i : q.ChildIndex) : ℝ
 pos i : 0 < radius i
 ball_subset i : closedBall (center i) (radius i) ⊆ U
 small_ball i : SmallImage δ sphereChart (closedBall (center i) (radius i))
 child_subset i : child i ⊆ ball (center i) (radius i)
 disjoint_balls : Pairwise (Disjoint on fun i => closedBall (center i) (radius i))

lemma exists_small_children (v : 0 < δ) (h : IsOpen U) :
    ∃ d : SupportedMotion q, Nonempty (SupportedMotion.SmallChildren q d) := by
 classical
 let f (i : q.ChildIndex) := ((q.patch _).isStageSpine i.2)
 obtain ⟨O, H, W, m⟩ :=
   disjoint_open_expansion (fun i j h => q.disjoint_spines i j h)
     (fun i => (f i).hasArcSpine.compact)
 let V i := O i∩ U; have KU i : q.spine i ⊆ V i := subset_inter (m i) (f i).hasArcSpine.inside
 have a (i) : IsOpen (V i) := (H i).inter h
 obtain ⟨w, H, S⟩ :=
   compress_disjoint_spines (p := q.spine) (O := V) (fun i => (f i).hasArcSpine) a h
     (fun i => inter_subset_right) KU
    (fun i j t => Disjoint.mono inter_subset_left inter_subset_left (W t)) (by simp [Ambient])
 choose r u Y g using show ∀ i : q.ChildIndex, ∃ r : ℝ, 0 < r ∧ closedBall (w i) r ⊆ V i ∧ SmallImage δ sphereChart (closedBall (w i) r) from fun i => by
   obtain ⟨r, u, m⟩ := Metric.mem_nhds_iff.mp (inter_mem ((a i).mem_nhds (H i))
     (sphereChart_openEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (sphereChart (w i)) (half_pos v))))
   have k : closedBall (w i) (r/2) ⊆ ball (w i) r := closedBall_subset_ball (half_lt_self u)
   refine ⟨r/2, half_pos u, k.trans (m.trans inter_subset_left), fun x y w' h' => ?_⟩

   exact lt_of_le_of_lt (dist_triangle_right _ _ (sphereChart (w i)))
     (show dist (sphereChart x) _+ _ < δ from by
     have a : dist (sphereChart x) (sphereChart (w i)) < δ/2 := (m (k y)).2
     have B : dist (sphereChart w') (sphereChart (w i)) < δ/2 := (m (k h')).2; linarith)
 obtain ⟨d0, h0, L0⟩ :=
   S (fun i => ball (w i) (r i)) (fun i => isOpen_ball) (fun i => mem_ball_self (u _))
 let d : SupportedMotion q := ⟨d0, h0⟩
 let D (i : q.ChildIndex) := ball (w i) (r i) \ ⋃ j ∈ ({i.1}ᶜ : Set ↥k.bands), d.val '' q.patchSet j

 have v i : d.val '' q.spine i ⊆ D i := by
   intro x v; refine ⟨image_subset_iff.mpr (L0 i) v, fun m => ?_⟩
   obtain ⟨j, g, m⟩ := mem_iUnion₂.mp m
   exact disjoint_left.mp (disjoint_image_of_injective d.val.toHomeo.injective
       (show Disjoint (q.spine i) (q.patchSet j) from
     (q.disjoint (Ne.symm (show j ≠ _ from g))).mono ((subset_iUnion (q.patch i.1).spines i.2).trans subset_union_right) subset_union_left)) v m
 choose A z p w using fun i : q.ChildIndex => ((f i).image d.val (V := U) (fun x o => (d.prop.mem_iff x).2 o)).stage_in_nhds
    _ (isOpen_ball.sdiff ((toFinite _).isClosed_biUnion (fun j _ => (((q.patch j).patch.graph.ran_compact).image d.val.toHomeo.continuous).isClosed))) (v i)

 refine ⟨d, ⟨⟨A, p, fun i => (w i).symm, fun i j a => disjoint_left.mpr ?_, _, r, u,
         fun i => (Y i).trans inter_subset_right, g,
     fun i => (z i).trans sdiff_subset, fun i j h => Disjoint.mono ((Y i).trans inter_subset_left) ((Y j).trans inter_subset_left) (W h) ⟩⟩⟩
 exact fun x t u => (z i t).2 (mem_iUnion₂.mpr ⟨j, a.symm, u⟩)

end BandPatches

end

end OAI.Geometry.DiskEmbedding.HandleStages

namespace OAI.Geometry.DiskEmbedding.HandleStages

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold.LocalDiffeomorphism
  OAI.Topology.InvarianceOfDomain Replication OAI.Topology.InvarianceOfDomain.OnePointInversion
  OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section
variable {K U V : Set Ambient} {p : AttachingChart} {H : StageCondition} {I T : HeightInterval}
  {δ : ℝ}
  {a : RadiusParam I} {b : RadiusParam T} {k : Replication.Split I}

namespace CompactStage
variable (u : CompactStage H p K)

def framedRegion : FramedRegion where
 carrier := sphereChart '' K
 attachingMap := p.attachingMap
 embedding := p.isEmbedding_attachingMap
 compact := u.compact.image sphereChart_openEmbedding.continuous
 mem_carrier x := mem_image_of_mem sphereChart (u.attaching_subset (show attachingPoint (squareCircleHomeo x.1) (complexToSquare.symm x.2.val) ∈ HandleStages.attachingRegion 1 from by simp [Topology.Cell.ball_bound]))
 notMem_interior x := by
   rw [interior_image _ sphereChart_openEmbedding]
   exact fun a => u.avoids_interior (show attachingPoint (squareCircleHomeo x.1)
       (complexToSquare.symm x.2.val) ∈ HandleStages.attachingRegion
       1 from by simp [Topology.Cell.ball_bound])
     (sphereChart_openEmbedding.injective.mem_set_image.mp a)

lemma interior_eq : interior u.framedRegion.carrier = sphereChart '' interior K :=
  interior_image _ sphereChart_openEmbedding

end CompactStage
namespace StageCondition

def IsRealized (p : StageCondition) (x : FramedRegion) : Prop :=
  ∃ K q, ∃ (g : CompactStage p q K), x = g.framedRegion

end StageCondition
variable (u : CompactStage H p K) (q : BandPatches k p (interior K) H δ a)
namespace BandPatches.SupportedMotion
variable (r : SupportedMotion q) (b : SmallChildren q r)

private abbrev movedChart := sphereChart ∘ r.val

private lemma chart_torusPoint (x y : Topology.Cell.SquareCircle) (s) (w : s ∈ I.full) :
   movedChart q r (torusPoint p x y (a.r s)) = u.framedRegion.attachingMap (x, a.disk y w) := by
 rw [show u.framedRegion.attachingMap = p.attachingMap from rfl, p.attachingMap_polar]
 exact congrArg sphereChart (r.prop.fixes_compl _ (u.inward.attaching_notMem _
       (mem_openAttachingRegion (radius_mem_Ioo a s w))))

private lemma chart_openEmbedding : IsOpenEmbedding (movedChart q r) :=
  sphereChart_openEmbedding.comp r.val.toHomeo.isOpenEmbedding

private abbrev patchGraph (i) :
    Topology.CompactGraph ((q.patch i).tori.complement ×ˢ i.val.full)
      (movedChart q r '' q.patchSet i) :=
 let v := (q.patch i).patch.graph
 v.trans (Topology.CompactGraph.ofContinuousOn v.ran_compact (movedChart q r)
     (chart_openEmbedding q r).continuous.continuousOn rfl
     (chart_openEmbedding q r).injective.injOn)

private theorem outer_contact i : (movedChart q r '' q.patchSet i) \ interior u.framedRegion.carrier ⊆ {z| ∃ (x y : Topology.Cell.SquareCircle) (s : ℝ) (h : s∈ i.val.full), z=u.framedRegion.attachingMap (x,a.disk y (band_subset i h))} := by
 rintro _ ⟨⟨y, v, rfl⟩, f⟩
 obtain ⟨z, y', t, v', w⟩ :=
   (q.patch i).patch.outside_subset ⟨v, (fun l => f (u.interior_eq ▸ mem_image_of_mem sphereChart
           ((r.prop.mem_iff _).2 l)))⟩
 exact ⟨z, y', t, v', (congrArg (movedChart q r) w).trans (chart_torusPoint u q r _ _ _
       (band_subset i v'))⟩

private theorem patch_subset i : movedChart q r '' q.patchSet i ⊆ u.framedRegion.carrier := by
 intro x t; by_cases H : x ∈ interior u.framedRegion.carrier; exact interior_subset H
 obtain ⟨z, y, s, v, rfl⟩ := outer_contact u q r i ⟨t, H⟩; exact u.framedRegion.mem_carrier _

abbrev enclosingBall i := sphereChart '' closedBall (b.center i) (b.radius i)

private lemma ball_subset_interior i : enclosingBall q r b i ⊆ interior u.framedRegion.carrier :=
  u.interior_eq.symm ▸ image_mono (b.ball_subset i)

private theorem child_inside_ball i :
    (b.compactStage i).framedRegion.carrier ⊆ interior (enclosingBall q r b i) := by
 rw [enclosingBall, interior_image _ sphereChart_openEmbedding, interior_closedBall _ (b.pos i).ne']; exact image_mono (b.child_subset i)

def patchData (i : k.bands) : PatchData u.framedRegion a H.IsRealized i.val (band_subset i) where
 Index := (q.patch i).Index
 tori := (q.patch i).tori
 patch := movedChart q r '' q.patchSet i
 graph := patchGraph q r i
 subset_carrier := patch_subset u q r i
 outer_marking x y s h := by
   have g := (q.patch i).patch.outer_marking x y s h
   exact ⟨_, g, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨(q.patch i).patch.graph.mem_ran g,
         chart_torusPoint u q r x y s (band_subset i h)⟩⟩
 outer_contact := outer_contact u q r i
 child v := (b.compactStage ⟨i, v⟩).framedRegion
 child_valid v := ⟨_, _, b.compactStage _, rfl⟩
 childRadius := (q.patch i).radii
 inner_marking j x y s h := by
   have g := (q.patch i).patch.inner_marking j x y s h
   refine ⟨_, g, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨(q.patch i).patch.graph.mem_ran g, ?_⟩⟩; exact
      (AttachingChart.attachingMap_polar (((q.patch i).child j).postcomp r.val) ((q.patch i).radii j) x y s h).symm
 childBall v := ⟨_, IsChartBall.image_closedBall (by simp [Ambient]) sphereChart_openEmbedding _ (b.pos ⟨i, v⟩), ball_subset_interior u q r b _⟩
 child_subset_interior v := child_inside_ball q r b ⟨i, v⟩
 avoids_child_interior v := by
   rw [(b.compactStage ⟨i, v⟩).interior_eq, image_comp]; exact disjoint_iff_inter_eq_empty.mp (disjoint_image_of_injective sphereChart_openEmbedding.injective (b.avoids_interior ⟨i, v⟩))
 plugs := (q.patch i).plugs

def refinement : Refinement H.IsRealized u.framedRegion I a k δ where
 patchData := patchData u q r b
 patches_disjoint i j d := disjoint_image_of_injective (chart_openEmbedding q r).injective ((q.disjoint d).mono
   (show q.patchSet i ⊆ (q.patch i).support from subset_union_left) (show q.patchSet j ⊆ (q.patch j).support from subset_union_left))
 children_avoid_patches i j d l := by
   change Disjoint (sphereChart '' b.child ⟨i, l⟩) ((sphereChart ∘ r.val) '' q.patchSet j); rw [image_comp]
   exact disjoint_image_of_injective sphereChart_openEmbedding.injective
     (b.avoids_other_patches ⟨i, l⟩ j d)
 balls_disjoint i j h := disjoint_image_of_injective sphereChart_openEmbedding.injective (b.disjoint_balls (i := i) h)
 small_tori i := (q.patch i).small_tori
 small_balls i v := by
   rintro _ ⟨x, v, rfl⟩ _ ⟨y, q, rfl⟩; exact b.small_ball _ _ v _ q

end BandPatches.SupportedMotion

namespace StageCondition

theorem admitsRefinement (h : H.Replicates) : AdmitsRefinement H.IsRealized := by
 rintro t ⟨K, p, u, rfl⟩ I a k δ v
 obtain ⟨q⟩ := BandPatches.exists_patches (k := k) (a := a) h u.inward u.valid v
 obtain ⟨d, f⟩ := q.exists_small_children v isOpen_interior
 exact ⟨BandPatches.SupportedMotion.refinement u q d f.some⟩

end StageCondition

end

end OAI.Geometry.DiskEmbedding.HandleStages
