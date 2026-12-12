import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.ExoticSphere.Disk.CouponCharts

/-!
Shrinking and sliding charts along their axes compares presentations at a common small scale.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}
variable {I : Type} {c d : I → Chart o} {w v : Frame M} {x : I → M.X}

structure Rescaling (a t s : ℝ) : Prop where
  axial_pos : 0 < t
  contained : |a| + t ≤ 1
  radial_pos : 0 < s
  le : s ≤ 1

namespace Rescaling
variable {a t s : ℝ} (h : Rescaling a t s)
include h

def inset : Inset :=
  ⟨rescaling a t s, (fun x _ => (rescaling_pos h.axial_pos h.radial_pos).pointwise x),
    (rescaling_inj h.axial_pos.ne' h.radial_pos.ne').injOn⟩

lemma maps : MapsTo (rescaling a t s) barrel barrel :=
  rescaling_barrel h.axial_pos.le h.radial_pos.le h.contained h.le

def chart (c : Chart o) : Chart o :=
  c.nest h.inset (image_subset_iff.mpr h.maps)

lemma area (c : Chart o) : (h.chart c).area ⊆ c.area := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨_, h.maps m, rfl⟩

lemma mid (c : Chart o) :
    midpoint (h.chart c) = c.f ((a, 0), 0) := by
  change c.f (rescaling ..) = _
  simp [rescaling]

lemma alignedChart {c : Chart o} (u : AlignedChart g K r c) :
    AlignedChart g K (r*s) (h.chart c) := by
  refine ⟨(h.area _).trans u.inside,
    mem_nhdsSet_iff_forall.mpr fun x m => ?_⟩
  filter_upwards [(h.inset.regular m).smoothAt.continuous.eventually
      (u.align.filter_mono (nhds_le_nhdsSet (h.maps m)))]
    with y q
  exact q.trans (by change r • radial (rescaling a t s y) = _; rw [rescaling_radial, mul_smul])

end Rescaling

abbrev collect (c : I → Chart o) {a t : I → ℝ} {s : ℝ}
    (h : ∀ i, Rescaling (a i) (t i) s) :=
  fun i => (h i).chart (c i)

lemma SeparatedCharts.collect {a t : I → ℝ} {s : ℝ} (u : SeparatedCharts m g K r c)
    (p : s ∈ Ioc (0 : ℝ) 1) (h : ∀ i, Rescaling (a i) (t i) s) :
    SeparatedCharts m g K (r*s) (collect c h) where
  toRegularRadius := regularRadius_shrink u.toRegularRadius (mul_pos u.pos p.1)
    (mul_le_of_le_one_right u.pos.le p.2)
  apart _i _j e := (u.apart e).mono ((h _).area _) ((h _).area _)
  alignedChart i := (h i).alignedChart (u.alignedChart i)

def phaseIn (x b : ℝ) := 1-x+x*b

lemma phase_in {x b : ℝ} (p : x ∈ seg) (q : b ∈ Ioc (0 : ℝ) 1) :
    phaseIn x b ∈ Ioc (0 : ℝ) 1 := by
  rcases p.1.lt_or_eq with h|h
  · unfold phaseIn; constructor
    · nlinarith [p.2, q.1]
    · nlinarith [q.2]
  · simp [phaseIn, ← h]

lemma smoothAt_phaseIn (b x) : SmoothAt R R (fun x => phaseIn x b) x :=
  ((smoothAt_const (B := R) _).sub smoothAt_id).add
    ((smoothAt_id (A := R)).mul (smoothAt_const (B := R) b))

lemma Rescaling.phase {a t s x : ℝ} (h : Rescaling a t s) (p : x ∈ seg) :
    Rescaling (x*a) (phaseIn x t) (phaseIn x s) := by
  have le : t ≤ 1 := by linarith [h.contained,abs_nonneg a]
  obtain ⟨u, v⟩ := phase_in p ⟨h.radial_pos, h.le⟩
  refine ⟨(phase_in p ⟨h.axial_pos, le⟩).1, ?_, u, v⟩
  rw [abs_mul, abs_of_nonneg p.1, phaseIn]
  nlinarith [mul_le_mul_of_nonneg_left h.contained p.1]

variable [T2Space M.X]

lemma SeparatedCharts.equivalent_rescaling {a t : I → ℝ} {s : ℝ} (u : SeparatedCharts m g K r c)
    (p : s ∈ Ioc (0 : ℝ) 1) (h : ∀ i, Rescaling (a i) (t i) s) :
    ChartEquivalence c (parallelFrame m g K r)
      (CouponChart.collect c h) (parallelFrame m g K (r*s)) := by
  have station x (k : x ∈ seg) := u.collect (phase_in k p) (fun i => (h i).phase k)
  have wide := family_ref (fun x k => (station x k).toRegularRadius)
    (fun _ _ y m => smoothAt_snd.comp_smoothMap (u.smoothAt y m))
    (fun x _ => (smoothAt_const (B := R) _).mul (smoothAt_phaseIn s x))
  obtain ⟨c₀, c₁, w, l, r'⟩ := equivalent_endpoints (fun x i => (c i).f ∘
    rescaling (x*a i) (phaseIn x (t i)) (phaseIn x s))
    (fun x k => ⟨_, (station x k).centeredPresentation.markedFrame, fun _ => rfl⟩)
    (by
       intro x k i y n
       have f := smoothAt_fst (A := R) (B := ambientSpace) (z := (x, y))
       exact ((smoothAt_rescaling (f.mul (smoothAt_const (B := R) (a i)))
         (f.comp_smoothMap (smoothAt_phaseIn (t i) x))
         (f.comp_smoothMap (smoothAt_phaseIn s x)) smoothAt_snd).comp_smoothMap
         ((c i).regular (((h i).phase k).maps n)).smoothAt).smoothGermWithin
      ) wide
  simp [phaseIn, rescaling_id] at l r' w
  rwa [chart_ext l, show c₁ = CouponChart.collect c h from chart_ext r'] at w

def unscale (c : Chart o) (r : ℝ) :=
  fun p : Solid => c.f (r⁻¹ • p)

omit [T2Space M.X] in
lemma AlignedChart.unscale {c : Chart o} (s : AlignedChart g K r c) (p : 0 < r) :
    AdaptedChart o g (midpoint c) (unscale c r) := by
  have z : (0 : Solid) ∈ barrel := by
    simp [barrel, axisCoord, normalCoords, zip2_zero]
  have pow := (pos_scale (inv_pos.mpr p)).pointwise (0 : Solid)
  have y : r⁻¹ • (0:Solid) ∈ barrel := by simpa
  refine ⟨by simp [CouponChart.unscale, midpoint], pow.comp (c.pos _ y), ?_⟩
  filter_upwards [(LocalDiffeoAt.smoothAt pow.regular).continuous.eventually
    (s.align.filter_mono (nhds_le_nhdsSet y))]
    with q h
  exact h.trans (by rw [radial_smul, smul_inv_smul₀ p.ne'])

omit [T2Space M.X] in
lemma SeparatedCharts.localCharts (u : SeparatedCharts m g K r c) :
    LocalCharts o m g (centers c) (fun i => unscale (c i) r) :=
  ⟨u.centeredPresentation.distinctCenters, fun i => (u.alignedChart i).unscale u.pos⟩

lemma SeparatedCharts.exists_rescaling (u : SeparatedCharts m g K r c) {r' : ℝ}
    (p : r' ∈ Ioc (0 : ℝ) r) :
    ∃ d, SeparatedCharts m g K r' d ∧
      ChartEquivalence c (parallelFrame m g K r) d (parallelFrame m g K r') ∧
      ∀ i, Casts r' (unscale (c i) r) (d i) := by
  let s : ℝ := r⁻¹ * r'

  have q : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos (inv_pos.mpr u.pos) p.1, (inv_mul_le_one₀ u.pos).mpr p.2⟩
  have e : r*s = r' := mul_inv_cancel_left₀ u.pos.ne' _
  have b : Rescaling 0 s s := ⟨q.1, by simpa using q.2, q.1, q.2⟩
  refine ⟨CouponChart.collect c (fun _ => b), e ▸ u.collect q (fun _ => b),
    e ▸ u.equivalent_rescaling q (fun _ => b), ?_⟩
  intro i; change (c i).f ∘ rescaling 0 s s = _
  funext p; rw [rescaling_scale]
  exact congrArg _ (mul_smul _ _ p)

abbrev axisPoint (c : Chart o) (a : ℝ) : M.X :=
  c.f ((a, 0), 0)

omit [T2Space M.X] in
lemma spine_mem (a : ℝ) (p : |a| ≤ 1) :
    ((a, 0), 0) ∈ barrel :=
  ⟨p, by simp [normalCoords, zip2_zero]⟩

omit [T2Space M.X] in
lemma SeparatedCharts.axisPoint_mem (u : SeparatedCharts m g K r c) (i : I) (a : ℝ) (p : |a| ≤ 1) :
    axisPoint (c i) a ∈ TangleCategory.support m.red := by
  have d := spine_mem a p
  exact u.zero _ (interior_subset ((u.alignedChart i).inside ⟨_, d, rfl⟩))
    ((subset_of_mem_nhdsSet (u.alignedChart i).align d).trans (by simp [radial, zip2_zero]))

omit [T2Space M.X] in
lemma SeparatedCharts.near_center (u : SeparatedCharts m g K r c) (i : I) :
    ∀ᶠ y in 𝓝[TangleCategory.support m.red] (centers c i),
      ∃ a : ℝ, |a| < 1/8 ∧ axisPoint (c i) a = y := by
  rw [eventually_nhdsWithin_iff]
  have z : (0 : Solid) ∈ barrel := spine_mem 0 (by norm_num)
  change ∀ᶠ y in 𝓝 ((c i).f 0), _
  rw [← ((c i).regular z).map, eventually_map]
  filter_upwards [((u.alignedChart i).align.filter_mono (nhds_le_nhdsSet z)),
    continuous_axisCoord.abs.continuousAt.eventually (gt_mem_nhds
      (show |axisCoord 0| < 1/8 from by norm_num [axisCoord]))]
    with y e p m
  refine ⟨_, p, congrArg (c i).f (axisCoordRadial_injective (Prod.ext rfl ?_))⟩
  have : radial y = 0 :=
    (smul_eq_zero_iff_right u.pos.ne').mp (e.symm.trans (u.definingMap _ m).zero)
  change radial _ = radial y; rw [this]; simp [radial, zip2_zero]

/-- Center movement, with chart sizes allowed to change. -/
lemma CenteredPresentation.slide {P : Type*} {ℓ : Filter P} {y : P → I → M.X} [Finite I]
    (u : CenteredPresentation m x c w)
    (h : ∀ i, Tendsto (fun p => y p i) ℓ (𝓝[TangleCategory.support m.red] (x i))) :
    ∀ᶠ p in ℓ, ∃ d v, CenteredPresentation m (y p) d v ∧ ChartEquivalence c w d v := by
  obtain ⟨rfl, _, _, _, t, rfl⟩ := u
  filter_upwards [eventually_all.mpr fun i => (h i).eventually (t.near_center i)]
    with p f
  choose a p' e using f
  have k (i) : Rescaling (a i) (1/2) 1 :=
    ⟨by norm_num, by linarith [p' i], by norm_num, le_rfl⟩
  have j : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨_, _, ?_, t.equivalent_rescaling j k⟩
  have eq : centers (collect c k) = y p :=
    funext fun i => ((k i).mid _).trans (e i)
  exact eq ▸ (t.collect j k).centeredPresentation

lemma SeparatedCharts.equivalent_at_small_scale [Finite I] (u : SeparatedCharts m g K r c)
    {L : Set M.X} (win : TubularNeighborhood m g L)
    (f : I → Solid → M.X)
    (e : ∀ i, unscale (c i) r =ᶠ[𝓝 0] f i) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : I → Chart o,
      (∀ i, Casts s (f i) (d i)) →
      SeparatedCharts m g L s d →
      ChartEquivalence c (parallelFrame m g K r) d (parallelFrame m g L s) := by
  have h := eventually_all.mpr (fun i => concentrate (e i))
  filter_upwards [u.toTubularNeighborhood.ref_eq win, Ioc_mem_nhdsGT u.pos,
      h.filter_mono nhdsWithin_le_nhds]
    with s eq p e d casts stat
  obtain ⟨_, u', w, casts'⟩ := u.exists_rescaling p
  rw [eq] at w
  refine w.trans (.germ (eq ▸ u'.centeredPresentation.markedFrame)
      stat.centeredPresentation.markedFrame ?_)
  intro i; rw [casts' i, casts i]; exact e i

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

structure AxialRescaling where
  a : ℝ
  t : ℝ
  pos : 0 < t
  short : |a| + t < 1

namespace AxialRescaling
variable (p : AxialRescaling)

lemma rescaling : Rescaling p.a p.t (1/2) :=
  ⟨p.pos, p.short.le, by norm_num, by norm_num⟩

abbrev inset := p.rescaling.inset

abbrev low := p.a - p.t

abbrev high := p.a + p.t

lemma span : -1 < p.low ∧ p.low < p.high ∧ p.high < 1 := by
  dsimp [low, high]; have := p.short
  constructor
  · linarith [neg_le_abs p.a]
  exact ⟨by linarith [p.pos], by linarith [le_abs_self p.a]⟩

lemma bore : p.inset.area ⊆ bore :=
  image_subset_iff.mpr (rescaling_bore p.pos.le p.rescaling.radial_pos.le p.short (by norm_num))

lemma span_area {x} (h : x ∈ p.inset.area) :
    axisCoord x ∈ Icc p.low p.high := by
  obtain ⟨y, n, rfl⟩ := h
  have a := abs_le.mp n.1
  change p.a + p.t * axisCoord y ∈ _
  exact ⟨by unfold low; nlinarith [p.pos, a.1], by unfold high; nlinarith [p.pos, a.2]⟩

end AxialRescaling

abbrev halfScale : AxialRescaling :=
  ⟨0, 1/2, by norm_num, by norm_num⟩

abbrev doubleBoundaryBig := doubleBoundaryWide (show (1 : ℝ) ≤ 2 by norm_num)

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

variable {I J : Type}

structure DistinguishedSlot (c : Chart o) (tail : J → Chart o) (w : Frame M) : Prop where
  read : c.read w =ᶠ[𝓝ˢ barrel] doubleBoundaryBig.line
  apart (j) : Disjoint c.area (tail j).area

abbrev subcharts (c : Chart o) (tail : J → Chart o) (p : I → AxialRescaling) : I ⊕ J → Chart o :=
  Sum.elim (fun i => (p i).rescaling.chart c) tail

abbrev trailing (c : Unit ⊕ J → Chart o) : J → Chart o :=
  fun j => halfScale.rescaling.chart (c (.inr j))

abbrev firstChart (c : Unit ⊕ J → Chart o) :=
  c (.inl ())

abbrev refineFirst (c : Unit ⊕ J → Chart o) (p : I → AxialRescaling) :=
  subcharts (firstChart c) (trailing c) p

abbrev singleScale := fun _ : Unit => halfScale

abbrev AxialRescalingApart (p : I → AxialRescaling) :=
  Pairwise fun i j => Disjoint (p i).inset.area (p j).inset.area

variable {c : Unit ⊕ J → Chart o}

lemma SeparatedCharts.small (h : SeparatedCharts m g K r c) :
    RegularRadius m g K (r*(1/2)) :=
  regularRadius_shrink h.toRegularRadius (by linarith [h.pos]) (by linarith [h.pos])

lemma SeparatedCharts.distinguishedSlot (h : SeparatedCharts m g K r c) :
    DistinguishedSlot (firstChart c) (trailing c) (parallelFrame m g K (r*(1/2))) where
  read := AlignedChart.line_scale
    (by rw [show (r*(1/2))*2 = r by ring]; exact h.alignedChart _) h.small (doubleBoundaryWide_line _)
  apart j := (h.apart (show Sum.inl () ≠ .inr j by simp)).mono_right (halfScale.rescaling.area _)

lemma SeparatedCharts.refine_half_scale (h : SeparatedCharts m g K r c) {p : I → AxialRescaling}
    (d : AxialRescalingApart p) :
    SeparatedCharts m g K (r*(1/2)) (refineFirst c p) where
  toRegularRadius := h.small
  alignedChart
    | .inl i => (p i).rescaling.alignedChart (h.alignedChart _)
    | .inr _ => halfScale.rescaling.alignedChart (h.alignedChart _)
  apart := by
    rintro (i|i) (j|j) n
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
      have eq : (p j).inset.f y = (p i).inset.f x :=
        (firstChart c).inj ((p j).rescaling.maps b) ((p i).rescaling.maps a) e
      exact disjoint_left.mp (d (fun t => n (congrArg Sum.inl t)))
        ⟨x, a, rfl⟩ ⟨y, b, eq⟩
    · exact (h.distinguishedSlot.apart j).mono_left ((p i).rescaling.area _)
    · exact (h.distinguishedSlot.apart i).symm.mono_right ((p j).rescaling.area _)
    · exact (h.apart (by simpa using n)).mono (halfScale.rescaling.area _)
        (halfScale.rescaling.area _)

lemma lead_apart : AxialRescalingApart singleScale :=
  fun _ _ n => False.elim (n (Subsingleton.elim ..))

lemma centers_lead (c : Unit ⊕ J → Chart o) :
    centers (refineFirst c singleScale) = centers c := by

  exact funext (fun | .inl () => halfScale.rescaling.mid _ | .inr _ => halfScale.rescaling.mid _)

abbrev OrderedAxialRescaling (p : Bool → AxialRescaling) :=
  (p false).high < (p true).low

lemma OrderedAxialRescaling.apart {p : Bool → AxialRescaling} (o : OrderedAxialRescaling p) :
    AxialRescalingApart p :=
  have d : Disjoint (p false).inset.area (p true).inset.area :=
    disjoint_left.mpr fun _ i j =>
      o.not_ge (((p true).span_area j).1.trans ((p false).span_area i).2)
  by rintro (_|_) (_|_) n; exact (n rfl).elim; exact d; exact d.symm; exact (n rfl).elim

lemma doubleStrand_axialRescaling (z : ℝ) (nz : z ≠ 0) (sm : |z| < 1/8) :
    ∃ p : Bool → AxialRescaling, OrderedAxialRescaling p ∧
      (p (decide (z < 0))).a = 0 ∧
      (p (!decide (z < 0))).a = z := by
  have pos : 0 < |z|/4 := by positivity
  let c : AxialRescaling := ⟨0, _, pos, by rw [abs_zero]; linarith⟩
  let d : AxialRescaling := ⟨z, _, pos, by linarith⟩
  rcases lt_or_gt_of_ne nz with h|h
  · rw [decide_eq_true h]
    refine ⟨(fun | true => c | false => d), ?_,rfl,rfl⟩
    change z + |z|/4 < 0 - |z|/4; rw [abs_of_neg h]; linarith

  · rw [decide_eq_false h.not_gt]
    refine ⟨(fun | true => d | false => c), ?_,rfl,rfl⟩
    change 0 + |z|/4 < z - |z|/4; rw [abs_of_pos h]; linarith

lemma doubleStrand_range (c : Unit ⊕ J → Chart o) {b : Bool} {p : Bool → AxialRescaling}
    {z : ℝ} (hq : (p b).a = 0) (hz : (p (!b)).a = z) :
    centers (refineFirst c p) (.inl b) = centers c (.inl ()) ∧
      range (centers (refineFirst c p)) = insert (axisPoint (firstChart c) z)
        (range (centers c)) := by
  have e (j) : centers (refineFirst c p) (.inl j) = axisPoint (firstChart c) (p j).a :=
    (p j).rescaling.mid _
  have v j : centers (refineFirst c p) (.inr j) = centers c (.inr j) :=
    halfScale.rescaling.mid _
  have u : centers (refineFirst c p) (.inl b) = centers c (.inl ()) := by rw [e,hq]; rfl
  have y := e (!b); rw [hz] at y
  refine ⟨u, subset_antisymm ?_ (insert_subset ⟨_, y⟩ ?_)⟩
  · rintro _ ⟨j|j,rfl⟩
    · rcases (show j = b ∨ j = !b by cases j <;> cases b <;> simp) with t|t
      · exact .inr ⟨_, t.symm ▸ u.symm⟩
      · exact .inl (t.symm ▸ y)
    · exact .inr ⟨_, (v j).symm⟩
  · rintro _ ⟨_|j,rfl⟩
    · exact ⟨_, u⟩
    · exact ⟨_, v j⟩

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere
