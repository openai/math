import OAI.Analysis.CriticalValues
import OAI.Geometry.Skein.SeparatingCut.Cutting
import OAI.Geometry.Skein.SeparatingCut.FrameField

/-!
At a transverse point of a framed surface, height is a local coordinate. A Hausdorff dimension bound
on critical values gives regular levels in every open band free of input balls.
-/

/-! ## General transverse cut -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

abbrev Ambient.dHeight (S : Ambient) (x : S.X) : AmbientSpace →L[ℝ] ℝ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℝ) S.height x

/-- The height is regular on the sheet here, in ambient terms. -/
def TransverseAt (p : FramedSubmanifold AmbientSpace S.X 2) (x : S.X) :=
  ∃ v, p.frame x v = 0 ∧ S.dHeight x v ≠ 0

namespace RelativeFilling
/-- A transverse, port-free cut of a closed filling. -/
structure Transverse (F : ClosedFilling S) (t : ℝ) : Prop where
  level : t ∈ levels
  free : F.AvoidsSlots t
  regular : ∀ x ∈ F.sheet.support, S.height x = t → TransverseAt F.sheet x

variable {F : ClosedFilling S} {t : ℝ}

lemma mem_exteriorSupport_of_free (h : F.AvoidsSlots t) {x} (hx : x ∈ F.sheet.support)
    (e : S.height x = t) : x ∈ exteriorSupport S.lo S.hi F.slots F.sheet :=
  ⟨hx, S.gap_subset_slab (S.bounds x), fun q => h x (holes_subset _ q) e⟩

lemma Transverse.open_off_support {x} (h : F.Transverse t) (e : S.height x = t)
    (v : x ∉ F.sheet.support) :
    ∀ᶠ y in 𝓝 x, y ∉ F.sheet.support := by
  filter_upwards [F.valid.bounded.isClosed.isOpen_compl.mem_nhds (show x ∈ _ᶜ from fun j => v j.1),
    (S.height_cont.continuousAt (x := x)).eventually
      (e.symm ▸ free_nhds h.level h.free :
        (levels ∩ {r | F.AvoidsSlots r}) ∈ 𝓝 (S.height x))] with y g w i
  exact g (mem_exteriorSupport_of_free (show F.AvoidsSlots (S.height y) from w.2) i rfl)

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Flattening coordinate calculations -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

structure SurfaceChart (p : FramedSubmanifold AmbientSpace S.X 2) where
  chart : Manifold.SmoothPartialEquiv AmbientSpace (SliceModel 2) S.X (SliceModel 2)
  fits {x : S.X} : x ∈ chart.source → (((chart x).2 = 0 ↔ x ∈ p.support) ∧
    (x ∈ p.support → p.frame x = (normalProjection 2).comp (chart.tangent x)))

namespace SurfaceChart

variable {p : FramedSubmanifold AmbientSpace S.X 2} (c : SurfaceChart p)

lemma covers {x} (hx : x ∈ p.support) :
    ∃ a : SurfaceChart p, x ∈ a.chart.source :=
  let ⟨a, v, j⟩ := p.exists_flattening_chart _ hx
  ⟨⟨a, fun h => j _ h⟩, v⟩

def heightCoord : SliceModel 2 → ℝ := S.height ∘ c.chart.symm

lemma smooth {w} (hw : w ∈ c.chart.target) :
    ContDiffAt ℝ ∞ c.heightCoord w :=
  (S.height_smooth.contMDiffAt.comp _ (c.chart.symm.contMDiffAt hw)).contDiffAt

lemma deriv {w} (hw : w ∈ c.chart.target) :
    fderiv ℝ c.heightCoord w = (S.dHeight (c.chart.symm w)).comp (c.chart.symm.tangent w) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp w (S.height_smooth.mdifferentiable (by simp) _)
    (c.chart.symm.mdifferentiableAt (by simp) hw)

lemma transverseAt_iff {x} (hx : x ∈ c.chart.source) (q : x ∈ p.support) :
    TransverseAt p x ↔ ∃ v : Euclidean 2, fderiv ℝ c.heightCoord (c.chart x) (v, 0) ≠ 0 := by
  rw [deriv _ (c.chart.mem_target hx), c.chart.symm_apply_apply hx]
  unfold TransverseAt
  rw [(c.fits hx).2 q]
  constructor
  · rintro ⟨v, e, g⟩
    refine ⟨(c.chart.tangent x v).1, ?_⟩
    rw [← show (c.chart.tangent x v).2 = 0 from e, Prod.mk.eta, ContinuousLinearMap.comp_apply]
    simpa [(show c.chart.symm.tangent _ (c.chart.tangent x v) = v from
      (c.chart.tangentIso hx).symm_apply_apply v)] using g
  rintro ⟨v, g⟩
  refine ⟨c.chart.symm.tangent (c.chart x) (v, 0), ?_, g⟩
  exact congrArg Prod.snd ((c.chart.tangentIso hx).apply_symm_apply (v, 0))

end SurfaceChart

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Latitude charts in X -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {p : FramedSubmanifold AmbientSpace S.X 2}

abbrev Latitude := ℝ × SliceModel 1

abbrev normalProjection : Latitude →L[ℝ] Euclidean 2 :=
  (Skein.normalProjection 1).comp (ContinuousLinearMap.snd ℝ ℝ (SliceModel 1))

lemma with_strand (a : Euclidean 2 →L[ℝ] ℝ)
    (h : ∃ v, a v ≠ 0) :
    ∃ b : Euclidean 2 →L[ℝ] Euclidean 1, ∀ u, a u = 0 → b u = 0 → u = 0 := by
  let A := a.toLinearMap
  let K := A.ker
  obtain ⟨v, j⟩ := h
  have k : Module.finrank ℝ K = Module.finrank ℝ (Euclidean 1) := by
    have r : A.range = ⊤ :=
      A.range_eq_top_of_surjective (LinearMap.surjective_of_ne_zero
        (fun u => j (DFunLike.congr_fun u v)))
    have d := A.finrank_range_add_finrank_ker
    rw [r, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at d
    rw [finrank_euclideanSpace_fin]
    unfold K
    omega
  let T := ContinuousLinearEquiv.ofFinrankEq k
  refine ⟨T.toContinuousLinearMap.comp K.orthogonalProjectionOnto, ?_⟩
  intro u hu hw
  let y : K := ⟨u, hu⟩
  change T (K.orthogonalProjectionOnto y) = 0 at hw
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    map_eq_zero_iff T T.injective] at hw
  exact congrArg (Subtype.val (p := fun x => x ∈ K)) hw

def strand (b : Euclidean 2 →L[ℝ] Euclidean 1) : SliceModel 2 →L[ℝ] SliceModel 1 :=
  (b.comp (ContinuousLinearMap.fst ℝ _ _)).prod (Skein.normalProjection 2)

lemma latitude_deriv (l : SliceModel 2 →L[ℝ] ℝ)
    (e : ∃ v, l (v, 0) ≠ 0) :
    ∃ b, (l.prod (strand b)).IsInvertible := by
  obtain ⟨b, h⟩ := with_strand (l.comp (ContinuousLinearMap.inl ℝ (Euclidean 2) (Euclidean 2))) e
  refine ⟨b, invertible_of_embeddings _ ?_ ?_⟩
  · apply (injective_iff_map_eq_zero (l.prod (strand b))).mpr
    rintro ⟨u, v⟩ g
    change (l (u, v), b u, v) = 0 at g
    have j : v = 0 := congrArg (Prod.snd ∘ Prod.snd) g
    subst v
    exact Prod.ext (h u (congrArg Prod.fst g) (congrArg (Prod.fst ∘ Prod.snd) g)) rfl
  · simp [SliceModel, Euclidean, Module.finrank_prod]

/-- Flattening on which height is the first coordinate. -/
structure LevelChart (p : FramedSubmanifold AmbientSpace S.X 2) where
  chart : Manifold.SmoothPartialEquiv AmbientSpace Latitude S.X Latitude
  height {x} : x ∈ chart.source → (chart x).1 = S.height x
  support_iff {x} : x ∈ chart.source → ((chart x).2.2 = 0 ↔ x ∈ p.support)
  frames {x} : x ∈ chart.source → x ∈ p.support → p.frame x = SeparatingCut.normalProjection.comp (chart.tangent x)

namespace SurfaceChart

variable (u : SurfaceChart p) {x : S.X}

/-- Coordinate change on a patch. -/
def shift (b : Euclidean 2 →L[ℝ] Euclidean 1) (w : SliceModel 2) : Latitude :=
  (u.heightCoord w, strand b w)

lemma adapted (hx : x ∈ u.chart.source)
    (q : x ∈ p.support) (e : TransverseAt p x) :
    ∃ b, ∃ (φ : Manifold.SmoothPartialEquiv (SliceModel 2) Latitude (SliceModel 2) Latitude),
      x ∈ (u.chart.trans φ).source ∧ EqOn (u.shift b) φ φ.source := by
  obtain ⟨b, d⟩ := latitude_deriv _ ((u.transverseAt_iff hx q).mp e)
  have g := u.chart.mem_target hx
  have t : ∀ᶠ y in 𝓝 (u.chart x),
      ContDiffAt ℝ ∞ (u.shift b) y := by
    filter_upwards [u.chart.open_target.mem_nhds g] with y i
    exact (u.smooth i).prodMk (strand b).contDiff.contDiffAt
  have j := (((u.smooth g).differentiableAt (by simp)).hasFDerivAt.prodMk
      (strand b).hasFDerivAt).fderiv
  obtain ⟨φ, v, r⟩ := Manifold.isLocalDiffeomorphAt_of_invertible_fderiv t (j.symm ▸ d)
  exact ⟨b, φ, ⟨hx, v⟩, r⟩

lemma normal (b : Euclidean 2 →L[ℝ] Euclidean 1)
    (φ : Manifold.SmoothPartialEquiv (SliceModel 2) Latitude (SliceModel 2) Latitude)
    (r : EqOn (u.shift b) φ φ.source)
    {z} (hz : z ∈ (u.chart.trans φ).source) :
    SeparatingCut.normalProjection.comp ((u.chart.trans φ).tangent z) =
      (Skein.normalProjection 2).comp (u.chart.tangent z) := by
  have t : u.chart z ∈ φ.source := hz.2
  have j := (((u.smooth (u.chart.mem_target hz.1)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (strand b).hasFDerivAt)
  have k := (j.congr_of_eventuallyEq (r.symm.eventuallyEq_of_mem
      (φ.open_source.mem_nhds t))).fderiv
  rw [tangent_trans _ _ hz]
  change fderiv ℝ _ _ = _ at k
  rw [← mfderiv_eq_fderiv] at k
  unfold tangent
  rw [k]
  rfl

end SurfaceChart

theorem LevelChart.exists_chart {x} (q : x ∈ p.support) (e : TransverseAt p x) :
    ∃ d : LevelChart p, x ∈ d.chart.source := by
  obtain ⟨u, hx⟩ := SurfaceChart.covers q
  obtain ⟨b, φ, v, r⟩ := u.adapted hx q e
  let f := u.chart.trans φ
  have g {y} (w : y ∈ f.source) :
      f y = (S.height y, strand b (u.chart y)) := by
    rw [show f y = u.shift b (u.chart y) from (r w.2).symm]
    exact Prod.ext (congrArg S.height (u.chart.symm_apply_apply w.1)) rfl
  refine ⟨⟨f, fun w => congrArg Prod.fst (g w), ?_, ?_⟩, v⟩
  · intro y w; rw [g w]; exact (u.fits w.1).1
  · intro y w z
    rw [u.normal b φ r w]
    exact (u.fits w.1).2 z

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField

variable {S : Ambient} {p : FramedSubmanifold AmbientSpace S.X 2}

/-- Sheet frame in time-coordinates. -/
def collarFrame (p : FramedSubmanifold AmbientSpace S.X 2) :
    FrameField TimeSpaceModel (TimeSpace S) :=
  pull TimeSpaceModel S.collar p.frame

/-- Slice frame on Y. -/
def levelFrame (p : FramedSubmanifold AmbientSpace S.X 2) (t : ℝ) : FrameField (Euclidean 3) S.Y :=
  pull (Euclidean 3) (base t) (collarFrame p)

open Classical in
def standardFrame : FrameField (SliceModel 1) (SliceModel 1) := fun v =>
  if v.2 = 0 then Skein.normalProjection 1 else 0

namespace LevelChart

variable (d : LevelChart p)

def timeChart : Manifold.SmoothPartialEquiv TimeSpaceModel Latitude (TimeSpace S) Latitude :=
  S.collar.trans d.chart

lemma preserves_height {z} (e : z ∈ d.timeChart.source) : (d.timeChart z).1 = z.1 :=
  (d.height e.2).trans (S.collar_height z e.1)

lemma reverse {w} (e : w ∈ d.timeChart.target) :
    (d.timeChart.symm w).1 = w.1 := by
  rw [← d.preserves_height (d.timeChart.mem_source e), d.timeChart.apply_symm_apply e]

def transverseCoord (z : TimeSpace S) : SliceModel 1 := (d.timeChart z).2

lemma smooth_transverseCoord {z} (e : z ∈ d.timeChart.source) :
    SmoothNear timeModel 𝓘(ℝ, SliceModel 1) d.transverseCoord z :=
  (.of contDiff_snd.contMDiff : SmoothNear 𝓘(ℝ, Latitude) _ _ _).comp (chartSM _ e)

lemma frame_eq_pullback {z} (e : z ∈ d.timeChart.source) :
    collarFrame p z = pull TimeSpaceModel d.transverseCoord standardFrame z := by
  classical
  let snd : Latitude →L[ℝ] SliceModel 1 := ContinuousLinearMap.snd ℝ _ _
  have q :
      mfderiv timeModel 𝓘(ℝ, SliceModel 1) d.transverseCoord z =
        snd.comp (d.timeChart.tangent z) := by
    show mfderiv timeModel 𝓘(ℝ, SliceModel 1) (snd ∘ d.timeChart) z = _
    rw [mfderiv_comp z (snd.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (d.timeChart.mdifferentiableAt (by simp) e), mfderiv_eq_fderiv, snd.hasFDerivAt.fderiv]
    rfl
  unfold collarFrame pull standardFrame
  by_cases a : S.collar z ∈ p.support
  · have k : (d.transverseCoord z).2 = 0 := (d.support_iff e.2).mpr a
    rw [d.frames (x := S.collar z) e.2 a, q, ite_eq_left k]
    unfold timeChart
    rw [tangent_trans _ _ e]
    rfl
  have k : (d.transverseCoord z).2 ≠ 0 := mt (d.support_iff e.2).mp a
  rw (transparency := .default) [p.frame_zero_off_support _ a, ite_eq_right k,
      ContinuousLinearMap.zero_comp]

private lemma timeChart_eq {t} {y : S.Y} (h : (t, y) ∈ d.timeChart.source) :
    d.timeChart (t, y) = (t, d.transverseCoord (t, y)) :=
  Prod.ext (d.preserves_height h) rfl

private lemma reverse_base {t} {w : SliceModel 1} (h : (t, w) ∈ d.timeChart.target) :
    d.timeChart.symm (t, w) = (t, (d.timeChart.symm (t, w)).2) :=
  Prod.ext (d.reverse h) rfl

def sliceChart (t : ℝ) :
    Manifold.SmoothPartialEquiv (Euclidean 3) (SliceModel 1) S.Y (SliceModel 1) where
  toFun := d.transverseCoord ∘ base t
  invFun := Prod.snd ∘ d.timeChart.symm ∘ Prod.mk t
  source := Prod.mk t ⁻¹' d.timeChart.source
  target := Prod.mk t ⁻¹' d.timeChart.target
  open_source := d.timeChart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := d.timeChart.open_target.preimage (continuous_const.prodMk continuous_id)
  map_source' y e := by
    change (t, d.transverseCoord (t, y)) ∈ d.timeChart.target
    rw [← d.timeChart_eq e]; exact d.timeChart.mem_target e
  map_target' w g := by
    change (t, (d.timeChart.symm (t, w)).2) ∈ d.timeChart.source
    rw [← d.reverse_base g]; exact d.timeChart.mem_source g
  left_inv' y e := by
    change (d.timeChart.symm (t, d.transverseCoord (t, y))).2 = y
    rw [← d.timeChart_eq e, d.timeChart.symm_apply_apply e]
  right_inv' w g := by
    change (d.timeChart (t, (d.timeChart.symm (t, w)).2)).2 = w
    rw [← d.reverse_base g, d.timeChart.apply_symm_apply g]
  contMDiffOn_toFun y e := (((d.smooth_transverseCoord e).comp_at (smooth_base t) rfl).contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun w g := by
    have v : ContDiff ℝ ∞ (Prod.mk t : SliceModel 1 → Latitude) :=
      contDiff_const.prodMk contDiff_id
    exact (sm_snd.contMDiffAt.comp w ((d.timeChart.symm.contMDiffAt g).comp w
      v.contMDiff.contMDiffAt)).contMDiffWithinAt

lemma source_sliceChart {t} {y} (h : y ∈ (d.sliceChart t).source) :
    (d.sliceChart t y).2 = 0 ↔ S.collar (t, y) ∈ p.support :=
  d.support_iff h.2

lemma sliceFrame_eq_pullback {t} {y} (h : y ∈ (d.sliceChart t).source) :
    levelFrame p t y = pull (Euclidean 3) (d.sliceChart t) standardFrame y :=
  calc
    _ = pull (Euclidean 3) (base t) (pull TimeSpaceModel d.transverseCoord standardFrame) y :=
      congrArg (fun v : TimeSpaceModel →L[ℝ] Euclidean 2 =>
        v.comp (mfderiv (𝓡 3) timeModel (base t) y)) (d.frame_eq_pullback h)
    _ = _ := pull_comp_pt _ (d.smooth_transverseCoord h).contMDiffAt (smooth_base t).contMDiffAt

lemma frames_sliceChart {t} {y} (h : y ∈ (d.sliceChart t).source)
    (a : S.collar (t, y) ∈ p.support) :
    levelFrame p t y = (Skein.normalProjection 1).comp ((d.sliceChart t).tangent y) := by
  classical
  rw [d.sliceFrame_eq_pullback h]; unfold pull standardFrame
  rw [ite_eq_left ((d.source_sliceChart h).mpr a)]

end LevelChart

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Regular heights -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {p : FramedSubmanifold AmbientSpace S.X 2}

def criticalSet (p : FramedSubmanifold AmbientSpace S.X 2) : Set S.X := {x | x ∈ p.support ∧ ¬TransverseAt p x}

lemma chart_critical_values_bound (c : SurfaceChart p) :
    dimH (S.height '' (c.chart.source ∩ criticalSet p)) ≤ 2/3 := by
  let L := ContinuousLinearMap.inl ℝ (Euclidean 2) (Euclidean 2)
  let g := c.heightCoord ∘ L
  let K := (c.chart.source ∩ criticalSet p)
  let q : S.X → Euclidean 2 := Prod.fst ∘ c.chart
  have i {x} (e : x ∈ K) : L (q x) = c.chart x :=
    Prod.ext rfl (((c.fits e.1).1).mpr e.2.1).symm
  have j {x} (e : x ∈ K) :
      ContDiffAt ℝ ∞ c.heightCoord (L (q x)) := by
    rw [i e]; exact c.smooth (c.chart.mem_target e.1)
  have m : ∀ y ∈ q '' K, ContDiffAt ℝ ∞ g y := by
    rintro _ ⟨_, e, rfl⟩
    exact (j e).comp _ L.contDiff.contDiffAt
  have z : ∀ y ∈ q '' K, fderiv ℝ g y = 0 := by
    rintro _ ⟨x, e, rfl⟩
    unfold g
    rw [fderiv_comp (q x) ((j e).differentiableAt (by simp)) L.differentiableAt,
      i e, L.hasFDerivAt.fderiv]
    ext v
    by_contra d
    exact e.2.2 ((c.transverseAt_iff e.1 e.2.1).mpr ⟨v, d⟩)
  have v : g '' (q '' K) = S.height '' K := by
    rw [image_image]
    apply EqOn.image_eq
    intro x e
    show S.height (c.chart.symm (L (q x))) = _
    rw [i e, c.chart.symm_apply_apply e.1]
  change dimH (S.height '' K) ≤ _
  rw [← v]
  apply (Analysis.CriticalValues.dimH_image_le_third_of_fderiv_eq_zero z m).trans
  have : dimH (q '' K) ≤ 2 :=
    (dimH_mono (subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; norm_num)
  gcongr

lemma critical_values_bound {K} (e : IsCompact K) (u : K ⊆ p.support) :
    dimH (S.height '' (K ∩ criticalSet p)) ≤ 2/3 := by
  obtain ⟨s, v⟩ := e.elim_finite_subcover (fun c : SurfaceChart p => c.chart.source)
    (fun c => c.chart.open_source)
    (fun _ h => mem_iUnion.mpr (SurfaceChart.covers (u h)))
  let f := fun c : SurfaceChart p => S.height '' (c.chart.source ∩ criticalSet p)
  have g : S.height '' (K ∩ criticalSet p) ⊆ ⋃ c ∈ (s : Set (SurfaceChart p)), f c := by
    rintro _ ⟨x, ⟨hx, k⟩, rfl⟩
    obtain ⟨c, cs, h⟩ := mem_iUnion₂.mp (v hx)
    exact mem_iUnion₂.mpr ⟨c, cs, mem_image_of_mem _ (show x ∈ _ ∩ _ from ⟨h, k⟩)⟩
  apply (dimH_mono g).trans
  rw [dimH_bUnion s.countable_toSet f]
  exact iSup₂_le fun c _ => chart_critical_values_bound c

namespace RelativeFilling

lemma FreeBand.transverse {F : ClosedFilling S} {J : Band}
    (h : F.FreeBand J) :
    ∃ t ∈ Ioo J.lo J.hi, F.Transverse t := by
  have e := critical_values_bound F.valid.bounded (p := F.sheet) inter_subset_left
  have d : (2 : ENNReal)/3 < Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, ENNReal.div_lt_iff] <;> norm_num
  have v := dense_compl_of_dimH_lt_finrank (e.trans_lt d)
  obtain ⟨t, a, r⟩ := v.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr J.lt)
  let ht := h (Ioo_subset_Icc_self r)
  refine ⟨t, r, J.levels (Ioo_subset_Icc_self r), ht, ?_⟩
  intro x g b
  by_contra w
  exact a ⟨x, ⟨mem_exteriorSupport_of_free ht g b, g, w⟩, b⟩

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut
