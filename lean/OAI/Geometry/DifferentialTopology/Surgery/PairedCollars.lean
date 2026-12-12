import OAI.Geometry.DifferentialTopology.Surgery.DetourArcs

/-!
Shift paired torus collars apart using detours in their normal charts while retaining the required
meridian fillings.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev ThickTorus := TwoTorus × ℂ

def thickAxes (δ : ℝ) : Set ThickTorus := axes ×ˢ coordinateSquare δ

def TorusAxis.offsetLoop (r : TorusAxis) (z : UnitCircle×ℝ) : ThickTorus :=
  (r.loop z.1, (r.signed z.2 : ℝ))

structure CollarPair {V : Set ComplexPlanePair} (a b : ExteriorCollar V)
    (χ : ThickTorus→ComplexPlanePair) (δ : ℝ) :
    Prop where
 isOpen : IsOpen V
 pos : 0 < δ
 lt_one : δ < 1
 regular : InjectiveRegularOn χ (thickAxes δ)
 exterior_iff : ∀x ∈ thickAxes δ, χ x ∈ V ↔ x.2 ≠ 0
 first_collar:a.collar=(χ ∘ TorusAxis.first.offsetLoop) '' band (Ioc 0 δ)
 second_collar : b.collar = (χ ∘ TorusAxis.second.offsetLoop) '' band (Ioc 0 δ)
 first_boundary: AgreesNearCircle a.root.chart (χ ∘ TorusAxis.first.collarChart ∘ scaleBase (1-δ))
 second_boundary : AgreesNearCircle b.root.chart (χ ∘ TorusAxis.second.collarChart ∘ scaleBase (1-δ))

lemma isCompact_thickAxes (δ) : IsCompact (thickAxes δ) :=
  isCompact_axes.prod (isCompact_coordinateSquare δ)

lemma thickAxes_mono {δ r : ℝ} (h : δ ≤ r) : thickAxes δ ⊆ thickAxes r :=
  fun _ x => ⟨x.1, x.2.1.trans h, x.2.2.trans h⟩

namespace TorusAxis
variable {r : TorusAxis} {δ : ℝ}

@[fun_prop] lemma smoothAt_offsetLoop(r : TorusAxis) (z) : SmoothAt r.offsetLoop z := by
  unfold offsetLoop;fun_prop

lemma offsetLoop_inj(r : TorusAxis) : Injective r.offsetLoop := fun _ _ e => Prod.ext
    (r.loop_injective (Prod.mk.inj e).1) (r.signed_inj (Complex.ofReal_injective (Prod.mk.inj e).2))

@[simp] lemma offsetLoop_a(z):first.offsetLoop z=((z.1,1), (z.2 :ℂ)):=rfl

@[simp] lemma offsetLoop_b(z) : second.offsetLoop z = ((1, z.1), - (z.2 : ℂ)) := by
  simp [offsetLoop, signed]

lemma offsetLoop_thickAxes(r : TorusAxis) : MapsTo r.offsetLoop (band (Icc 0 δ)) (thickAxes δ) := by
 intro z h
 refine ⟨arc_axes .., ?_⟩
 have d := h.2.1; have w := h.2.2
 cases r <;> simp [offsetLoop_a, offsetLoop_b, coordinateSquare] <;> exact ⟨abs_le.mpr ⟨by linarith, w⟩, by linarith⟩

lemma collarChart_scaleBase (r : TorusAxis) (h : δ < 1) (v) :
    r.collarChart (scaleBase (1-δ) (rootParam v)) = r.offsetLoop (v, δ) := by
 have w:0<1-δ:=by linarith
 simp only[scaleBase_eq, rootParam, collarChart, direction_smul w, norm_smul, Real.norm_eq_abs,
     abs_of_pos w]
 simp [offsetLoop, loop]

end TorusAxis

def swapReflected (z : ThickTorus) : ThickTorus := (z.1.swap, complexMk (-z.2.re) z.2.im)

@[simp] lemma swapReflected_twice(z : ThickTorus) : swapReflected (swapReflected z) = z := by
  simp [swapReflected]

@[fun_prop] lemma smoothAt_swapReflected(z) : SmoothAt swapReflected z := by
  unfold swapReflected Prod.swap;fun_prop

lemma thickAxes_swapReflected (δ) : MapsTo swapReflected (thickAxes δ) (thickAxes δ) := by
 intro z m
 refine ⟨m.1.symm, ?_⟩
 simpa [swapReflected, coordinateSquare] using m.2

lemma swapReflected_snd(z : ThickTorus) : (swapReflected z).2 = 0 ↔ z.2 = 0 := by
  simp [swapReflected, Complex.ext_iff]

lemma swapReflected_regularAt(z) : RegularAt swapReflected z :=
   (show SmoothInverseAt swapReflected swapReflected z from
    ⟨⟨smoothAt_swapReflected _, smoothAt_swapReflected _, Eventually.of_forall swapReflected_twice⟩,
          Eventually.of_forall swapReflected_twice⟩).regularAt

namespace CollarPair
variable {V : Set ComplexPlanePair} {a b : ExteriorCollar V} {χ : ThickTorus→ComplexPlanePair}
  {δ : ℝ}

lemma flip (d : CollarPair a b χ δ) : CollarPair b a (χ ∘ swapReflected) δ := by
 have e: swapReflected ∘ TorusAxis.first.collarChart=TorusAxis.second.collarChart:=by
   ext z : 1
   simp [TorusAxis.collarChart, swapReflected, TorusAxis.signed]
 have f: swapReflected ∘ TorusAxis.second.collarChart=TorusAxis.first.collarChart:=by
   ext z : 1
   simp [TorusAxis.collarChart, swapReflected, TorusAxis.signed]
 have i: swapReflected ∘ TorusAxis.first.offsetLoop=TorusAxis.second.offsetLoop:=by
   ext z : 1
   simp[swapReflected]
 have j: swapReflected ∘ TorusAxis.second.offsetLoop=TorusAxis.first.offsetLoop:=by
   ext z : 1
   simp[swapReflected]

 have s : InjectiveRegularOn swapReflected (thickAxes δ) :=
   ⟨fun _ _ => swapReflected_regularAt _, (show LeftInverse
    swapReflected swapReflected from swapReflected_twice).injective.injOn⟩
 refine ⟨d.isOpen, d.pos, d.lt_one, s.compWith d.regular (thickAxes_swapReflected δ),
    fun x h => (d.exterior_iff _ (thickAxes_swapReflected _ h)).trans (swapReflected_snd x).not,
    by rw[comp_assoc,i,d.second_collar],by rw[comp_assoc,j,d.first_collar],?_,?_⟩
 · rw[←comp_assoc, comp_assoc χ swapReflected, e, comp_assoc]; exact d.second_boundary
 rw [←comp_assoc, comp_assoc χ swapReflected, f, comp_assoc]; exact d.first_boundary

variable (d : CollarPair a b χ δ)
include d
lemma first_circle:a.root.circle=pullbackSign (χ ∘ TorusAxis.first.offsetLoop) δ:= by
 rw[FramedLoop.circle, d.first_boundary.rootParam_eq]
 exact funext fun v=>congr_arg χ (TorusAxis.first.collarChart_scaleBase d.lt_one v)

lemma second_circle : b.root.circle = pullbackSign (χ ∘ TorusAxis.second.offsetLoop) δ := by
 rw[FramedLoop.circle, d.second_boundary.rootParam_eq]
 exact funext fun v => congr_arg χ (TorusAxis.second.collarChart_scaleBase d.lt_one v)

lemma torusAxis_cont (r : TorusAxis) : ContinuousOn (χ∘r.offsetLoop) (band (Icc 0 δ)) :=
 d.regular.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (r.smoothAt_offsetLoop _).cont)
   (r.offsetLoop_thickAxes)

lemma torusAxis_inj(r : TorusAxis) : InjOn (χ∘r.offsetLoop) (band (Icc 0 δ)) :=
    d.regular.inj.comp r.offsetLoop_inj.injOn r.offsetLoop_thickAxes

lemma axis_mapsTo(r : TorusAxis) : MapsTo (χ∘r.offsetLoop) (band (Ioc 0 δ)) V := by
 intro z m
 exact (d.exterior_iff _ (r.offsetLoop_thickAxes (δ := δ) ⟨m.1, m.2.1.le, m.2.2⟩)).mpr (by cases r <;> simp [m.2.1.ne'])

lemma openCollar_eq:a.openCollar=(χ ∘ TorusAxis.first.offsetLoop) '' band (Ioo 0 δ):=by
 rw[ExteriorCollar.openCollar, d.first_collar, FramedLoop.image_eq_range, d.first_circle]
 ext y
 constructor
 · rintro ⟨⟨⟨x, t⟩, m, rfl⟩, n⟩
   refine ⟨_, ⟨trivial, m.2.1, lt_of_le_of_ne m.2.2 ?_⟩, rfl⟩
   intro h
   exact n ⟨x, (show δ = t from h.symm) ▸ rfl⟩
 rintro ⟨⟨x, t⟩, m, rfl⟩
 exact ⟨⟨_, ⟨trivial, m.2.1, m.2.2.le⟩, rfl⟩, fun ⟨v, e⟩ =>
   m.2.2.ne <| Prod.mk.inj (d.torusAxis_inj _ (show (x,t)∈band _ from
    ⟨trivial, m.2.1.le, m.2.2.le⟩) (show (v, δ) ∈ band _ from
      ⟨trivial, d.pos.le, le_refl δ⟩) e.symm)|>.2⟩

lemma killsCompactLoops (h : BoundsIn V a.root.circle) : KillsCompactLoops V a.collar := by
 rw[d.first_circle] at h
 rw[d.first_collar]
 exact band_killsCompactLoops d.pos.le d.isOpen (d.torusAxis_inj _) (d.torusAxis_cont _)
   (d.axis_mapsTo _) h

def collarImage(χ : ThickTorus→ComplexPlanePair) (r δ : ℝ) : Set ComplexPlanePair :=
 (χ ∘ TorusAxis.second.offsetLoop) '' band (Icc r δ)

def innerLoop(χ : ThickTorus→ComplexPlanePair) (r : ℝ) : CircleMap :=
  pullbackSign (χ ∘ TorusAxis.second.offsetLoop) r
/-- Closed collar of the root curve. -/
def neighborhood(χ : ThickTorus→ComplexPlanePair) (r : ℝ) : Set ComplexPlanePair :=
  χ '' thickAxes (2*r)

variable {r : ℝ} (i : 0 < r) (j : r ≤ δ)

omit d in lemma shrink {r δ:ℝ} (i:0<r): band (Icc r δ)⊆band (Ioc 0 δ):=
 prod_mono Subset.rfl (Icc_subset_Ioc_left i)
omit d in lemma band_subset {δ:ℝ}: band (Ioc 0 δ) ⊆band (Icc 0 δ):=
 prod_mono Subset.rfl Ioc_subset_Icc_self

include i
lemma collarImage_sub : collarImage χ r δ ⊆ b.collar := by
 rw[d.second_collar]
 exact image_mono (shrink i)

lemma isCompact_collarImage : IsCompact (collarImage χ r δ) :=
  (isCompact_band _ _).image_of_continuousOn
 ((d.torusAxis_cont _).mono ((shrink i).trans band_subset))
include j
lemma innerLoop_homotopic :
    DifferentialTopology.HomotopicOn (innerLoop χ r) b.root.circle univ (collarImage χ r δ) := by
 rw[d.second_circle]
 exact homotopic_slices (left_mem_Icc.mpr j) (right_mem_Icc.mpr j)
     ((d.torusAxis_cont _).mono ((shrink i).trans band_subset))

lemma collarImage_killsNearbyLoops (h : BoundsIn V b.root.circle) :
    KillsNearbyLoops V (collarImage χ r δ) :=
 band_killsNearbyLoops d.isOpen (right_mem_Icc.mpr j)
   ((d.torusAxis_inj _).mono ((shrink i).trans band_subset)) ((d.torusAxis_cont _).mono
       ((shrink i).trans band_subset))
   ((d.axis_mapsTo _).mono_left (shrink i)) (d.second_circle ▸ h)
omit j
lemma collarImage_smoothDimLE : SmoothDimLE 2 (collarImage χ r δ) :=
    band_smoothDimLE fun _ m => (TorusAxis.second.smoothAt_offsetLoop _).compWith
      (d.regular.regularAt _
     (TorusAxis.second.offsetLoop_thickAxes (band_subset (shrink i m)))).smoothAt

lemma cover_neighborhood : b.collar ⊆ collarImage χ r δ ∪ neighborhood χ r := by
 rw[d.second_collar]
 rintro _ ⟨z, m, rfl⟩
 by_cases h : r ≤ z.2
 · exact Or.inl ⟨_, ⟨trivial, h, m.2.2⟩, rfl⟩
 exact Or.inr (mem_image_of_mem _ <| TorusAxis.second.offsetLoop_thickAxes (by
   refine ⟨trivial, m.2.1.le, ?_⟩
   linarith))
omit i
lemma closed_neighborhood (m : 2*r ≤ δ) :
    IsClosed (neighborhood χ r) :=
   ((isCompact_thickAxes _).image_of_continuousOn (d.regular.cont.mono (thickAxes_mono m))).isClosed

lemma free_neighborhood {C : Set ComplexPlanePair} (k : IsCompact C) (c : C ⊆ V) :
   ∀ᶠ r in 𝓝 (0 : ℝ), Disjoint (neighborhood χ r) C := by
 have y : ∀ᶠr in 𝓝 (0 : ℝ), ∀x ∈ thickAxes r, χ x ∉ C :=
   eventually_on_small_square isCompact_axes ?_

 · filter_upwards[(tendsto_id.const_mul 2).eventually (show ∀ᶠr in 𝓝 (2*(0 : ℝ)), _ from
         (mul_zero (2 : ℝ)).symm ▸ y)] with r n
   exact disjoint_left.mpr <| by rintro _ ⟨_,b,rfl⟩; exact n _ b
 intro x m
 have t : (x, (0 : ℂ)) ∈ thickAxes δ := ⟨m, by simp [coordinateSquare, d.pos.le]⟩
 exact (d.regular.regularAt _ t).smoothAt.cont.eventually (show ∀ᶠz in 𝓝 (χ (x, 0)), z ∉ C from
    k.isClosed.isOpen_compl.mem_nhds fun h => ((d.exterior_iff _ t).mp (c h)) rfl)

structure OneSidedRegion (a b : ExteriorCollar V) (χ : ThickTorus→ComplexPlanePair)
  (δ r : ℝ)(W C : Set ComplexPlanePair) : Prop extends CollarPair a b χ δ where
 radius_pos : 0 < r
 small : 2*r < δ
 collar_subset : a.collar ⊆ W
 subset_union : W ⊆ a.collar∪ C
 isOpen_compl : IsOpen (V\W)
 openCollar_regular : a.openCollar ⊆ regularSheetLocus W
 disjoint_second : Disjoint b.collar W
 compact : IsCompact C
 disjoint_core : Disjoint (neighborhood χ r) C

lemma start {W C : Set ComplexPlanePair} (k : IsCompact C) (c : C ⊆ V)
   (u : a.collar ⊆ W)(v : W ⊆ a.collar∪C)(o : IsOpen (V\W))(h : a.openCollar ⊆ regularSheetLocus W)
   (y : Disjoint b.collar W) :
  ∃r, OneSidedRegion a b χ δ r W C := by

 obtain ⟨r, i, w, p⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually ((d.free_neighborhood k c).and
     (eventually_lt_nhds (_root_.half_pos d.pos)))).exists
 exact ⟨r, d, i, by linarith, u, v, o, h, y, k, w⟩

omit d in lemma OneSidedRegion.le {C W:Set ComplexPlanePair} (p:OneSidedRegion a b χ δ r W C):r≤δ:=
  have := p.radius_pos
  have := p.small
  by linarith

end CollarPair

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! The crossing paths. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace CollarPair

def detour(χ : ThickTorus→ComplexPlanePair) (r η : ℝ) : UnitCircle×ℝ→ComplexPlanePair :=
  χ ∘ detourSurface r η

def detourImage(χ : ThickTorus→ComplexPlanePair) (r η : ℝ) : Set ComplexPlanePair :=
  detour χ r η '' band (Icc halfRange.left halfRange.right)

def center(χ : ThickTorus→ComplexPlanePair) (r η : ℝ) : ComplexPlanePair := detour χ r η (1, 0)

def boundaryLoop(χ : ThickTorus→ComplexPlanePair) (r η : ℝ) (i : Bool) : CircleMap :=
  pullbackSign (detour χ r η) (rangeEnd i)

def detourChart(χ : ThickTorus→ComplexPlanePair) (r η : ℝ) := χ ∘ detourParam r η

variable {V W C : Set ComplexPlanePair} {a b : ExteriorCollar V} {χ : ThickTorus→ComplexPlanePair}
  {δ r η θ : ℝ}

lemma detourSurface_thickAxes(e : 0 < η) (h : η ≤ r) :
    MapsTo (detourSurface r η) (band (Icc halfRange.left halfRange.right)) (thickAxes (2*r)) := by
 intro z m
 have ⟨⟨i, j⟩, k⟩ := detourArc_fit m.2 e h
 exact ⟨Or.inl rfl,(show |(detourArc r η z.2).re| ≤ _ from abs_le.mpr ⟨by linarith,by linarith⟩),
   k.trans (by linarith)⟩

lemma center_eq:center χ r η=χ (TorusAxis.first.offsetLoop (1,r+η)):=by simp [center,detour,detourSurface]

lemma center_detourChart : center χ r η = detourChart χ r η 0 := by
  simp [center, detour, detourChart, detourParam]

lemma detourImage_in : MapsTo (detourChart χ r η) centeredSquare (detourImage χ r η) :=
  fun _ m => ⟨_, ⟨trivial, m.2⟩, rfl⟩

namespace OneSidedRegion
variable (p : OneSidedRegion a b χ δ r W C)
include p

lemma shift_mem {η : ℝ} (e : 0 < η) (h : η ≤ r) : r+η ∈ Ioo 0 δ :=
  ⟨add_pos p.radius_pos e, (by linarith [p.small])⟩

lemma detour_in_panel (e : 0 < η) (h : η ≤ r) :
    MapsTo (Surgery.detourSurface r η) (band (Icc halfRange.left halfRange.right)) (thickAxes δ) :=
      (detourSurface_thickAxes e h).mono_right (thickAxes_mono p.small.le)
omit p in lemma detour_subset(e:0<η)(h:η≤r):detourImage χ r η⊆neighborhood χ r:= by
 rintro _ ⟨_, m, rfl⟩; exact mem_image_of_mem _ (detourSurface_thickAxes e h m)
lemma detourParam_mapsTo(e : 0 < η) (h : η ≤ r) :
    MapsTo (detourParam r η) centeredSquare (thickAxes δ) :=
 fun _ m => p.detour_in_panel e h ⟨trivial, m.2⟩

variable (e : 0 < η) (h : η ≤ r)
include e h
lemma center_mem : center χ r η ∈ a.openCollar := by
  rw[p.openCollar_eq, center_eq];exact ⟨_, ⟨trivial, p.shift_mem e h⟩, rfl⟩

lemma regularSheetAt : RegularSheetAt W (center χ r η) := p.openCollar_regular (p.center_mem e h)

lemma continuousOn_detour :
    ContinuousOn (detour χ r η) (band (Icc halfRange.left halfRange.right)) :=
 p.regular.cont.comp (continuousOn_of_forall_continuousAt fun _
     _ => (smoothAt_detourSurface ..).cont)
    (p.detour_in_panel e h)

lemma isCompact_detourImage : IsCompact (detourImage χ r η) :=
 (isCompact_band ..).image_of_continuousOn (p.continuousOn_detour e h)

lemma transverse_on_band : MapsTo (detour χ r η) (band (Icc halfRange.left halfRange.right)) V :=
 fun _ m => (p.exterior_iff _ (p.detour_in_panel e h m)).mpr (detourArc_ne p.radius_pos e)

lemma detourImage_sub : detourImage χ r η ⊆ V := (p.transverse_on_band e h).image_subset

lemma injective_detour : InjOn (detour χ r η) (band (Icc halfRange.left halfRange.right)) :=
 p.regular.inj.comp (detourSurface_inj e).injOn (p.detour_in_panel e h)

lemma unique_intersection {z : UnitCircle×ℝ} (m : z ∈ band (Icc halfRange.left halfRange.right))
   (w : detour χ r η z ∈ W) : z = (1, 0) := by
 have y : detour χ r η z ∈ a.collar := Or.resolve_right (p.subset_union w)
     (disjoint_left.mp p.disjoint_core (detour_subset e h <| mem_image_of_mem _ m))
 rw[p.first_collar] at y
 obtain ⟨u, n, k⟩ := y
 have b:TorusAxis.first.offsetLoop u = detourSurface r η z:= p.regular.inj (TorusAxis.first.offsetLoop_thickAxes (band_subset n)) (p.detour_in_panel e h m) k
 exact Prod.ext (Prod.mk.inj (Prod.mk.inj b).1).2.symm
    (detourArc_real e <| by simpa using congr_arg Complex.im (Prod.mk.inj b.symm).2)

omit p e h in lemma zero_centeredSquare:(0:RealPlane)∈centeredSquare:=⟨by constructor <;> norm_num [halfRange],by constructor <;> norm_num [halfRange]⟩
lemma punctured_mapsTo : MapsTo (detourChart χ r η) (puncturedPlane centeredSquare) (V\W) := by
 intro z m
 refine ⟨p.transverse_on_band e h ⟨trivial, m.1.2⟩, ?_⟩
 intro w
 have g := Prod.mk.inj (p.unique_intersection e h ⟨trivial, m.1.2⟩ w)
 exact m.2 (Prod.ext (turn_eq_zero m.1 g.1) g.2)

lemma wall_germ :
    ∀ᶠ y in 𝓝 (detourParam r η 0), χ y ∈ W ↔ y.1.2 = 1 ∧ y.2.im = 0 := by
 have j : (0 : RealPlane) ∈ centeredSquare := zero_centeredSquare
 have k := p.detourParam_mapsTo e h j
 obtain ⟨N, u, l, s⟩ := p.regular.exists_open_extension (isCompact_thickAxes _)
 have near : ∀ᶠ y in 𝓝 (detourParam r η 0), y.2.re ∈ Ioo 0 δ :=
   (Complex.continuous_re.comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simpa using p.shift_mem e h))
 filter_upwards[near, u.eventually_mem (l k), (p.regular.regularAt _ k).smoothAt.cont.eventually
    (show ∀ᶠx in 𝓝 (χ (detourParam r η 0)), x ∉ C from
       p.compact.isClosed.isOpen_compl.mem_nhds
          (disjoint_left.mp p.disjoint_core (detour_subset e h (detourImage_in j))))] with y z n f
 constructor

 · intro m
   have a := Or.resolve_right (p.subset_union m) f
   rw[p.first_collar] at a
   obtain ⟨_, i, h⟩ := a
   rw[←s.inj (l (TorusAxis.first.offsetLoop_thickAxes (band_subset i))) n h]
   simp
 rintro ⟨i, g⟩
 refine p.collar_subset <| p.first_collar.symm ▸ ⟨(y.1.1,y.2.re),⟨trivial,z.1,z.2.le⟩,?_⟩
 exact congr_arg χ (Prod.ext (Prod.ext rfl i.symm) (Complex.ext (by simp) (by simp [g])))

lemma puncturedSquare : PuncturedSquare W (center χ r η) (detourChart χ r η) := by
 rw[center_detourChart]
 exact PuncturedSquare.detour e (p.regular.regularAt _
     (p.detourParam_mapsTo e h zero_centeredSquare))
    (p.regular.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (smoothAt_detourParam ..).cont) (p.detourParam_mapsTo e h))
    ((p.punctured_mapsTo e h).mono_right inter_subset_right) (p.wall_germ e h)

def parallelParam (r : ℝ) (z : UnitCircle×ℝ) : ThickTorus := ((1, z.1), complexMk (-r) z.2)
omit p e h
@[fun_prop] lemma smoothAt_parallelParam r z : SmoothAt (parallelParam r) z := by
  unfold parallelParam;fun_prop

lemma parallelParam_zero(r) (v) : parallelParam r (v, 0) = TorusAxis.second.offsetLoop (v, r) := by
  simp [parallelParam]

lemma parallelParam_end(r η) (i) (v) :
    detourSurface r η (v,rangeEnd i)=parallelParam r (v,signedParameter η i):=by simp [detourSurface,parallelParam,detourArc_end]

include p
lemma parallelParam_thickAxes : MapsTo (parallelParam r) (band (Icc (-r) r)) (thickAxes (2*r)) := by
 intro z m
 refine ⟨Or.inl rfl, ?_⟩
 have := abs_le.mpr (show z.2 ∈ Icc (-r) r from m.2)
 simp [coordinateSquare, parallelParam, abs_of_pos p.radius_pos];constructor <;>linarith [p.radius_pos]

lemma mapsTo_parallel :
    MapsTo (χ∘parallelParam r) (band (Icc (-r) r)) (V\W) := by
 intro z t
 have i := thickAxes_mono p.small.le (p.parallelParam_thickAxes t)
 refine ⟨(p.exterior_iff _ i).mpr (fun j=>p.radius_pos.ne' <| by simpa[parallelParam] using congr_arg Complex.re j),
      fun j => ?_⟩
 have y : (χ ∘ parallelParam r) z ∉ C :=
   disjoint_left.mp p.disjoint_core ⟨_, p.parallelParam_thickAxes t, rfl⟩
 have x := Or.resolve_right (p.subset_union j) y

 rw[p.first_collar] at x
 obtain ⟨w, m, g⟩ := x
 have h : w.2 = -r := by
   have b :TorusAxis.first.offsetLoop w=parallelParam r z:= p.regular.inj (TorusAxis.first.offsetLoop_thickAxes (band_subset m)) i g
   simpa [parallelParam, TorusAxis.signed] using congr_arg Complex.re (Prod.mk.inj b).2
 linarith [p.radius_pos, m.2.1]

include e h
omit p in lemma signed_mem(i:Bool):signedParameter η i∈Icc (-r) r:=by
 cases i<;> simp only [signedParameter_false, signedParameter_true, mem_Icc]<;>constructor<;>linarith
lemma homotopic_exit(i : Bool) :
    DifferentialTopology.HomotopicOn (boundaryLoop χ r η i) b.root.circle univ (V\W) := by
 have x : boundaryLoop χ r η i = pullbackSign (χ∘parallelParam r) (signedParameter η i) :=
    funext fun _ => congr_arg χ (parallelParam_end ..)
 have y : innerLoop χ r = pullbackSign (χ∘parallelParam r) 0 :=
    funext fun _ => congr_arg χ (parallelParam_zero ..).symm
 rw[x]
 refine HomotopicOn.trans (g := innerLoop χ r) ?_ ((p.innerLoop_homotopic p.radius_pos p.le).weaken
     Subset.rfl
     ((p.collarImage_sub p.radius_pos).trans <| subset_sdiff.mpr ⟨b.subset,p.disjoint_second⟩)
     Subset.rfl)
 rw[y]
 exact (homotopic_slices (signed_mem e h i) (show 0 ∈ Icc (-r) r from by simp[p.radius_pos.le])
    (p.regular.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (smoothAt_parallelParam ..).cont)
       (p.parallelParam_thickAxes.mono_right (thickAxes_mono p.small.le)))).weaken Subset.rfl
       (p.mapsTo_parallel.image_subset) Subset.rfl

lemma meridians_trivial
    (u : BoundsIn (V\W) b.root.circle) :
     TrivialMeridiansAt V W (center χ r η) :=
  (p.puncturedSquare e h).trivialMeridiansAt (p.isOpen.mem_nhds (a.subset (p.center_mem e h).1))
     (detourImage_in.mono_right (p.detourImage_sub e h)) (p.regularSheetAt e h)
     (PuncturedSquare.fillable_of_center (c := Function.curry (detour χ r η)) (fun _ => rfl)
       (BoundsIn.from (p.homotopic_exit e h false) u) (BoundsIn.from (p.homotopic_exit e h true) u))

lemma protectedFilling
    (u : BoundsIn V b.root.circle) :
    ProtectedFilling V W (center χ r η) (detourImage χ r η) (boundaryLoop χ r η) := by
 refine ProtectedFilling.of_cylinder (c := Function.curry (detour χ r η)) p.isOpen p.isOpen_compl
   (p.regularSheetAt e h) (p.isCompact_detourImage e h)
     (band_killsNearbyLoops p.isOpen (paramLoop_mem false) (p.injective_detour e h)
       (p.continuousOn_detour e h) (p.transverse_on_band e h)
       (BoundsIn.from ((p.homotopic_exit e h false).weaken Subset.rfl sdiff_subset Subset.rfl) u))
     (p.puncturedSquare e h) (fun _ => rfl) detourImage_in ?_ rfl rfl
 rintro _ ⟨⟨z, m, rfl⟩, v⟩
 rw[p.unique_intersection e h m v]
 exact ⟨_, zero_centeredSquare, center_detourChart.symm⟩

lemma detourImage_b : Disjoint (detourImage χ r η) b.collar := by
 rw[p.second_collar]
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, l, rfl⟩ ⟨w, m, k⟩
 have b : detourSurface r η z = TorusAxis.second.offsetLoop w :=
   p.regular.inj (p.detour_in_panel e h l) (TorusAxis.second.offsetLoop_thickAxes (band_subset m))
     k.symm
 obtain v | v:=detourArc_avoids_ray (s:=z.2) p.radius_pos e
 · have : (detourArc r η z.2).re = -w.2:=by simpa [TorusAxis.signed] using congr_arg Complex.re (Prod.mk.inj b).2
   linarith [m.2.1]
 exact v (by simpa using congr_arg Complex.im (Prod.mk.inj b).2)

lemma detourImage_each (k : 0 < θ) (j : θ ≤ r) (n : η ≠ θ) :
    Disjoint (detourImage χ r η) (detourImage χ r θ) := by
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, m, rfl⟩ ⟨w, l, t⟩
 exact n <| detourArc_unique_height p.radius_pos e k m.2 l.2
     (Prod.mk.inj (p.regular.inj (p.detour_in_panel e h m) (p.detour_in_panel k j l) t.symm)).2

end OneSidedRegion

/-- The test cylinder reduces a meridian filling to trivial transport on the boundary. -/
lemma preservesFillings {t : CollaredGrope V} (p : CollarPair t.collar b χ δ) {d : t.CapFamily}
    (s : t.CappedPresentation d)
    (j : Disjoint b.collar (t.toFamily.cappedSupport d))
    (h : BoundsIn (V\t.toFamily.cappedSupport d) b.root.circle) :
    PreservesFillings (V\t.toFamily.cappedSupport d) V := by

 have u:t.toFamily.cappedSupport d=t.collar.collar∪t.cappedSupport d:=by rw[GropeFamily.cappedSupport,t.toFamily_w,CollaredGrope.support,union_assoc];rfl
 obtain ⟨r, tg⟩ :=
   p.start s.compact (CollaredGrope.cappedSupport_subset.trans s.caps.support_subset)
      (u.symm ▸ subset_union_left) u.le (s.caps.isOpen_diff p.isOpen)
      (s.caps.propagation.collars_regular ()) j
 apply s.caps.propagation.preservesFillings p.isOpen tg.isOpen_compl s.caps.support_subset
 exact fun _ => ⟨_, tg.meridians_trivial tg.radius_pos le_rfl h, tg.center_mem tg.radius_pos le_rfl⟩

end CollarPair

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace HeightShift

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 {q : HeightShift}{z : X× ℂ}

lemma AdaptedChartAt.comp_of_regularAt
  {u : X× ℂ→Y× ℂ}{w : Y× ℂ→ComplexPlanePair}
  (a : q.AdaptedChartAt w (u z))(c : ContinuousAt u z)(t : Equivariant u)
  (b : RegularAt (w∘u) z) : q.AdaptedChartAt (w∘u) z := by
 refine ⟨b, ?_, ?_⟩
 · filter_upwards[c.eventually a.height_eq] with p h using h.trans (t.preserves_height _)
 filter_upwards[(continuous_fst.continuousAt.prodMk_nhds
   (c.comp continuous_snd.continuousAt)).eventually a.equivariant] with p h
 rw[comp_apply, comp_apply, t.commutes];exact h

end HeightShift

namespace TorusAxis

lemma collarChart_cont(r : TorusAxis) {z} (h : z.1 ≠ 0) : ContinuousAt r.collarChart z :=
 (show SmoothAt r.collarChart z from by unfold collarChart;fun_prop (disch := assumption)).cont

end TorusAxis

namespace CollarPair
open HeightShift
variable {V W C : Set ComplexPlanePair} {a b : ExteriorCollar V} {χ : ThickTorus→ComplexPlanePair}
  {δ r η θ : ℝ}

def secondCollar (r δ : ℝ) : Set ThickTorus := TorusAxis.second.offsetLoop '' band (Icc r δ)

lemma collarImage_eq : collarImage χ r δ = χ '' secondCollar r δ := by
  rw[collarImage, secondCollar, image_comp]

lemma secondCollar_sub(i : 0 < r) : secondCollar r δ ⊆ thickAxes δ :=
 (TorusAxis.second.offsetLoop_thickAxes.mono_left ((shrink i).trans band_subset)).image_subset

lemma isCompact_secondCollar(r δ) : IsCompact (secondCollar r δ) :=
  (isCompact_band _ _).image_of_continuousOn
 (continuousOn_of_forall_continuousAt fun _ _ => (TorusAxis.second.smoothAt_offsetLoop _).cont)

lemma secondCollar_euclideanRetract(x) (m : x ∈ secondCollar r δ) : x.2.im = 0 := by
 obtain ⟨_, _, rfl⟩ := m;simp

lemma adapted_root {q : HeightShift}
   (d : CollarPair a b χ δ)
   (j : r ≤ δ)
   (h : ∀x ∈ secondCollar r δ, q.AdaptedChartAt χ x) :
   q.AdaptedRoot b.root := by
 rintro _ ⟨v, rfl⟩

 have c := d.second_boundary.eventuallyEq_at (rootParam_rootCircle v)
 refine ((h _ ⟨(v, δ), ⟨trivial, j, le_rfl⟩,
      (TorusAxis.second.collarChart_scaleBase d.lt_one v).symm⟩).comp_of_regularAt (u := TorusAxis.second.collarChart∘scaleBase (1-δ))
       ?_ ((show HeightShift.Equivariant (scaleBase (1-δ)) from ⟨fun _ => rfl, fun _ _ => rfl⟩).comp TorusAxis.second.equivariant)
       ((b.root.regular.regularAt _ (rootParam_rootCircle v)).congr c.symm)).congr c
 refine (TorusAxis.second.collarChart_cont ?_).comp (scaleBase _).continuous.continuousAt
 simp only[scaleBase_eq, rootParam]
 exact smul_ne_zero (sub_ne_zero.mpr d.lt_one.ne') v.coe_ne_zero

structure AdaptedShift (q : HeightShift) (χ : ThickTorus→ComplexPlanePair) (r δ : ℝ) : Prop where
 adapted : ∀x ∈ secondCollar r δ, q.AdaptedChartAt χ x
 movesOff : q.MovesOff (collarImage χ r δ) (collarImage χ r δ)

lemma exists_shift (d : CollarPair a b χ δ) (i : 0 < r) : ∃q, AdaptedShift q χ r δ := by
 obtain ⟨q, h, z⟩ :=
   exists_translation (d.regular.mono (secondCollar_sub i)) (isCompact_secondCollar r δ)
     secondCollar_euclideanRetract
 exact ⟨q, h, by rwa[collarImage_eq]⟩

def compatibleShifts(q : HeightShift) (χ : ThickTorus→ComplexPlanePair) (r δ : ℝ) : Set ℝ :=
 {η|∀z∈secondCollar r δ,q.step η (χ z)=χ (shiftNormal η z)}

def admissibleShifts(q : HeightShift) (χ : ThickTorus→ComplexPlanePair) (r δ : ℝ) : Set ℝ :=
 Ioc 0 r ∩ {η|∀i:Bool,signedParameter η i∈compatibleShifts q χ r δ}

variable {q : HeightShift}

lemma small_admissibleShifts (s : AdaptedShift q χ r δ) (i : 0 < r) :
    admissibleShifts q χ r δ ∈ 𝓝[>] 0 := by
 have h : compatibleShifts q χ r δ∈𝓝 0 :=
   (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_secondCollar r δ)) fun x
     m => (s.adapted x m).equivariant
 exact inter_mem (Ioc_mem_nhdsGT i) (nhdsWithin_le_nhds (by
    filter_upwards[h, (continuous_neg.tendsto' _ _ neg_zero).eventually h] with η y z i
    cases i;exact z;exact y))

def lift_b (η : ℝ) (z : UnitCircle×ℝ) : ThickTorus := ((1, z.1), complexMk (-z.2) η)

lemma lift_thickAxes (i:0<r)(h: |η|≤δ):
    MapsTo (lift_b η) (band (Icc r δ)) (thickAxes δ) :=
 fun z m => ⟨Or.inl rfl, by
   have t := i.trans_le m.2.1
   change 0 < z.2 at t
   simpa [lift_b, coordinateSquare, abs_of_pos t] using And.intro m.2.2 h⟩

lemma lift_eq_shift (η z) : lift_b η z = shiftNormal η (TorusAxis.second.offsetLoop z) := by
 simp [lift_b, shiftNormal, Complex.ext_iff]

namespace OneSidedRegion
variable (p : OneSidedRegion a b χ δ r W C)

lemma shift_eq {z} (h : η ∈ admissibleShifts q χ r δ) (m : z ∈ band (Icc r δ)) (i : Bool) :
      q.step (signedParameter η i) ((χ∘TorusAxis.second.offsetLoop) z) =
        χ (lift_b (signedParameter η i) z) := by
 rw[lift_eq_shift];exact h.2 i _ (mem_image_of_mem _ m)
include p
lemma bounds (h:η∈admissibleShifts q χ r δ) (i:Bool): |signedParameter η i|≤δ :=
  (abs_le.mpr (signed_mem h.1.1 h.1.2 i)).trans p.le

lemma shift_innerLoop (h : η ∈ admissibleShifts q χ r δ) (i : Bool) :
    q.step (signedParameter η i)∘innerLoop χ r = boundaryLoop χ r η i := by
 ext v : 1
 change q.step _ ((χ∘TorusAxis.second.offsetLoop) (v, r)) = χ (detourSurface r η (v, _))
 rw[shift_eq h (show (v, r) ∈ band _ from ⟨trivial, le_rfl, p.le⟩) i, parallelParam_end]
 rfl

lemma disjoint_shift (h : η ∈ admissibleShifts q χ r δ) (i : Bool) :
   Disjoint (q.step (signedParameter η i) '' collarImage χ r δ) b.collar := by
 rw[p.second_collar]
 apply disjoint_left.mpr
 rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩ ⟨w, l, t⟩

 rw[shift_eq h m i] at t
 have g : lift_b (signedParameter η i) z = TorusAxis.second.offsetLoop w :=
   p.regular.inj (lift_thickAxes p.radius_pos (p.bounds h i) m) (TorusAxis.second.offsetLoop_thickAxes (band_subset l)) t.symm
 have e := congrArg (fun x : ThickTorus => x.2.im) g
 cases i <;> simp [lift_b] at e <;> exact h.1.1.ne' e

lemma mem_shifted_sheet (h : η ∈ admissibleShifts q χ r δ) (w : θ ∈ admissibleShifts q χ r δ)
   (i : Bool){x : ComplexPlanePair}
   (m : x ∈ detourImage χ r η)
   (n : x ∈ q.step (signedParameter θ i) '' collarImage χ r δ) :
   η = θ ∧ x ∈ range (q.step (signedParameter θ i)∘innerLoop χ r) := by
 obtain ⟨_, ⟨⟨v, t⟩, l, rfl⟩, rfl⟩ := n
 obtain ⟨z, m, y⟩ := m
 rw[shift_eq w l i] at y
 have g := p.regular.inj (p.detour_in_panel h.1.1 h.1.2 m) (lift_thickAxes p.radius_pos (p.bounds w i) l) y
 obtain ⟨k, u, _⟩ := detourArc_edge h.1.1 h.1.2 w.1.1 m.2 l.2.1 _ (Prod.mk.inj g).2
 change t = r at u
 subst t
 exact ⟨k, v, rfl⟩

omit p
lemma parallelFillings {t : CollaredGrope V}
   (p : OneSidedRegion a t.collar χ δ r W C)
   (s : AdaptedShift q χ r δ)
   (u : BoundsIn V t.collar.root.circle) :
   t.HasParallelFillings W a.openCollar (collarImage χ r δ) (neighborhood χ r)
     (innerLoop χ r) q := by
 refine CollaredGrope.hasParallelFillings (x := center χ r) (L := detourImage χ r)
    (small_admissibleShifts s p.radius_pos) (fun _ m => m.1.1)
    (fun η h => ?_)
    (fun _ h _ k => p.detourImage_each h.1.1 h.1.2 k.1.1 k.1.2)
    (fun _ h => ⟨p.center_mem h.1.1 h.1.2, detour_subset h.1.1 h.1.2, p.detourImage_b h.1.1 h.1.2⟩)
    (fun η h i => Subset.antisymm (fun _ z => (p.mem_shifted_sheet h h i z.1 z.2).2) ?_)
    (fun _ h => p.disjoint_shift h)
    (fun _ h _ k n i => disjoint_left.mpr fun _ x y => n (p.mem_shifted_sheet h k i x y).1)
 · simp_rw[p.shift_innerLoop h]
   exact p.protectedFilling h.1.1 h.1.2 u
 rintro _ ⟨v, rfl⟩
 exact ⟨by rw[p.shift_innerLoop h]; exact ⟨_,⟨trivial,paramLoop_mem i⟩,rfl⟩,
    mem_image_of_mem _ ⟨(v, r), ⟨trivial, le_rfl, p.le⟩, rfl⟩⟩

end OneSidedRegion

lemma fillable {t : CollaredGrope V} {d : t.CapFamily}
   (x : CollarPair a t.collar χ δ)
   (s : t.CappedPresentation d)
   (j : a.collar ⊆ W)
   (o : IsOpen (V\W))
   (w : ∃K ⊆ V, IsCompact K ∧ W ⊆ a.collar∪K)
   (f : Disjoint W (t.toFamily.cappedSupport d))
   (g : a.openCollar ⊆ regularSheetLocus W)
   (c : AgreeNear a.openCollar a.openCollar W) :
   FinitelyFillable V W (possibleCapUnions t W) a.openCollar := by
 obtain ⟨K, m, k, h⟩ := w
 obtain ⟨r, p⟩ := x.start (k.union s.compact)
   (union_subset m (CollaredGrope.cappedSupport_subset.trans s.caps.support_subset))
   j (h.trans (union_subset_union_right _ subset_union_left)) o g
   (f.symm.mono_left <| t.collar_subset.trans <| t.toFamily_w.symm ▸ subset_union_left)
 obtain ⟨q, y⟩ := p.exists_shift p.radius_pos
 have d_ : BoundsIn V t.collar.root.circle := (s.caps.root_bounds ()).mono s.caps.support_subset
 have l : t.CollarDisplacement d (collarImage χ r δ) (neighborhood χ r) (innerLoop χ r) q :=
    ⟨p.isCompact_collarImage p.radius_pos, p.collarImage_smoothDimLE p.radius_pos, p.collarImage_killsNearbyLoops p.radius_pos p.le d_, p.collarImage_sub p.radius_pos,
      p.innerLoop_homotopic p.radius_pos p.le, y.movesOff, p.adapted_root p.le y.adapted,
      p.closed_neighborhood p.small.le,
      p.disjoint_core.mono_right subset_union_right, p.cover_neighborhood p.radius_pos⟩
 exact l.finitelyFillable (p.parallelFillings y d_) s o f x.isOpen
   (h.trans (union_subset a.subset m))
    ⟨g, c⟩ a.preconnected

lemma fillableCollars(x : CollarPair a b χ δ) : FillableCollars a b := by
 refine ⟨x.isOpen, x.killsCompactLoops, ?_, ?_⟩
 · intro t h d
   subst b
   exact x.flip.preservesFillings
 intro t h d s _
 subst b
 exact x.fillable s

end CollarPair

end

end OAI.Geometry.DifferentialTopology.Surgery
