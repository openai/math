import OAI.Geometry.Skein.WeightedTangle.Crossing.StackingStrands

/-!
Stacking braid rows gives weighted operations with matching seam conditions. Their underlying
operations are recovered by forgetting weights.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open Cylinder CylinderReparam LittleDisks

variable {I : Type}

namespace EndpointConfig

variable [Finite I]

def unitSite (r : EndpointConfig I) : WeightedTangle.Site Manifold.Collars.planeCylinder :=
  braidSite (fun _ => 1) (fun _ => r) r.realizable

lemma singleWeight (r : EndpointConfig I) : SingleWeight 1 r.unitSite :=
  braidSite_singleWeight _ _ _

abbrev equalBoundaries (r : EndpointConfig I) := bars (fun _ => r)

abbrev pin (r : EndpointConfig I) (i : I) (b : Bool) :=
  (r.points i).port b 1 one_ne_zero

lemma is_pin (r : EndpointConfig I) {P : Topology.Prism}
    {u : P → Port Manifold.Collars.planeCylinder}
    (h : IsPortSection (fun _ => r.unitSite) u) :
    ∃ i b, u = fun _ => r.pin i b := by
  obtain ⟨j, f, e⟩ := h
  have : u = fun _ => r.unitSite.port (j P.point) :=
    funext fun x => (e x).trans (congrArg _ (Fin.ext (f x P.point)))
  rw [this]
  let t := portIndex (fun _ => 1) (j P.point)
  exact ⟨t.2, t.1, rfl⟩

lemma runs_pin (r : EndpointConfig I) (i : I) (b : Bool) {P : Topology.Prism} :
    IsPortSection (fun _ : P => r.unitSite) (fun _ => r.pin i b) := by
  obtain ⟨j, e⟩ := (portIndex (fun _ => 1)).surjective (b, ⟨i, one_ne_zero⟩)
  refine ⟨fun _ => j, fun _ _ => rfl, fun _ => ?_⟩
  exact (congrArg (portAt _ (fun _ => r)) e).symm

variable (r : EndpointConfig I) (i : I)

lemma patch_axis :
    pullFrame PortSpace ((r.points i).chart ∘ Prod.fst) r.spots.w =ᶠ[𝓝 (0 : PortCoordinates)]
      axis := by
  let p := (r.points i).chart
  have h : LocalDiffeoAt (TangleCategory.Euclidean 2) DiskManifold p 0 :=
    (r.points i).chart_positive.regular
  obtain ⟨u, hu, inj⟩ := h.inj
  have j : ∀ᶠ v in 𝓝 0, ∀ a, p v = r.pt a → p v = p 0 := by
    apply eventually_all.mpr
    intro a
    by_cases m : p 0 = r.pt a
    · exact .of_forall fun _ w => w.trans m.symm
    exact (h.continuous.eventually (eventually_ne_nhds m)).mono fun _ n e => (n e).elim
  have d : Tendsto Prod.fst (𝓝 (0 : PortCoordinates)) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [d.eventually h.near, d hu, d.eventually j] with z hz uz jz
  erw [← smoothAt_fst.pullFrame_comp hz.smoothAt, pullFrame_fst, pullFrame_eq]
  by_cases e : z.1 = 0
  · erw [axis,indicator_of_mem (show z ∈ {x : PortCoordinates | x.1 = 0} from e),e]
    erw [FramedPoint.chart_zero, r.eval, FramedPoint.chart_frame]
    rfl
  have y : r.spots.w (p z.1) = 0 :=
    not_not.mp fun w => by
      obtain ⟨a, s⟩ := (r.supp _).mp w
      exact e (inj uz (mem_of_mem_nhds hu) (jz a s.symm))
  erw [y,axis,indicator_of_notMem (show z ∉ {x : PortCoordinates | x.1 = 0} from e)]
  rfl

end EndpointConfig

namespace Stacking

def interval (i : Bool) : Interval :=
  ⟨⟨cond i (1/2) (-1/2), 1/4, by norm_num⟩, by
    cases i <;> norm_num⟩

def stackIntervals : OrderedPair :=
  ⟨Stacking.interval false, Stacking.interval true, by
    rw [Homothety.hi_eq, Homothety.lo_eq]
    change -1/2 + 1/4 ≤ (1 : ℝ)/2 - 1/4; norm_num⟩

lemma wings (i) : StackingBoundaries.placements stackIntervals i = Stacking.interval i := by
  cases i <;> rfl

def endpointTime (i b : Bool) := (Stacking.interval i).f (tip b)

def collarTime (i b : Bool) (x : ℝ) := endpointTime i b + 1/4 * x

lemma collarTime_eq (i b : Bool) (x : ℝ) :
    collarTime i b x = (Stacking.interval i).f (tip b + x) := by
  simp only [collarTime, endpointTime, Stacking.interval, Homothety.f, smul_eq_mul]
  ring

lemma collarTime_mem (i b : Bool) {x} (h : |x| < 1) :
    collarTime i b x ∈ Ioo (-1) 1 := by
  obtain ⟨l, r⟩ := abs_lt.mp h
  cases i <;> cases b <;>
    simp [collarTime, endpointTime, Stacking.interval, Homothety.f, tip] <;> constructor <;> linarith

def uncovered : Set ℝ :=
  {x | x ≤ -3/4 ∨ |x| ≤ 1/4 ∨ 3/4 ≤ x}

lemma uncovered_no (i : Bool) (t : Band) :
    ((Stacking.interval i).bandMap t).val ∉ uncovered := by
  have h := StackingBoundaries.enter (Stacking.interval i) t
  generalize ((Stacking.interval i).bandMap t).val = x at *
  rw [Homothety.lo_eq, Homothety.hi_eq, Stacking.interval] at h
  cases i <;> simp only [Bool.cond_false, Bool.cond_true] at h <;>
    rintro (a|a|a)
  all_goals try rw [abs_le] at a
  all_goals linarith

lemma boundary (x : ℝ) (m : x ∈ uncovered) :
    uncovered ∈ 𝓝 x ∨ ∃ i b, x = endpointTime i b := by
  rcases m with h|h|h
  · rcases h.eq_or_lt with rfl|h
    · exact .inr ⟨false, false, by norm_num [endpointTime, Stacking.interval, Homothety.f, tip]⟩
    exact .inl ((gt_mem_nhds h).mono fun _ t => Or.inl (le_of_lt t))
  · rcases abs_le.mp h with ⟨l, r⟩
    rcases l.eq_or_lt with rfl|l
    · exact .inr ⟨false, true, by norm_num [endpointTime, Stacking.interval, Homothety.f, tip]⟩
    rcases r.eq_or_lt with rfl|r
    · exact .inr ⟨true, false, by norm_num [endpointTime, Stacking.interval, Homothety.f, tip]⟩
    exact .inl (Eventually.mono (Ioo_mem_nhds l r) fun _ t => Or.inr (.inl (abs_lt.mpr t).le))
  · rcases h.eq_or_lt with rfl|h
    · exact .inr ⟨true, true, by norm_num [endpointTime, Stacking.interval, Homothety.f, tip]⟩
    exact .inl ((lt_mem_nhds h).mono fun _ t => Or.inr (.inr (le_of_lt t)))

def interiorRadiusX (b : Bool) (t : OpenUnit) : ℝ :=
  if b then -t.val else t.val

lemma interiorRadius_mem (b) (t : OpenUnit) : |interiorRadiusX b t| < 1 := by
  cases b <;> simp [interiorRadiusX, abs_of_pos t.property.1, t.property.2]

lemma opposite (i b : Bool) (t : OpenUnit) :
    collarTime i b (interiorRadiusX (!b) t) ∈ uncovered := by
  have := t.property.1
  have := t.property.2
  cases i <;> cases b <;> simp [collarTime, endpointTime, tip, Homothety.f, interiorRadiusX, Stacking.interval, uncovered, abs_le]
  · left; linarith
  · right; left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; linarith

lemma endpointTime_un (i b : Bool) : endpointTime i b ∈ uncovered := by
  cases i <;> cases b <;> norm_num [endpointTime, Stacking.interval, tip, Homothety.f, uncovered]

lemma outer (b : Bool) (t : OpenUnit) (h : t.val < 1/4) :
    tip b + interiorRadiusX b t ∈ uncovered := by
  cases b <;> simp [tip, interiorRadiusX, uncovered]
  · left; linarith
  · right; right; linarith

lemma gap_un {x k} (g : StackingBoundaries.Gap stackIntervals x k) : x ∈ uncovered := by
  cases g <;>
    simp only [Homothety.lo_eq, Homothety.hi_eq, stackIntervals, Stacking.interval, Bool.cond_false,
        Bool.cond_true] at *
  · left; linarith
  · right; left; rw [abs_le]; constructor <;> linarith
  · right; right; linarith

def depthChart (i b : Bool) (x : ℝ) : Band :=
  if h : |x| < 1 then ⟨_,collarTime_mem i b h⟩ else 0

lemma depthChart_val (i b : Bool) {x} (h : |x| < 1) :
    (depthChart i b x).val = collarTime i b x := by
  rw [depthChart, dite_eq_left h]

lemma depthChart_zero (i b : Bool) : (depthChart i b 0).val = endpointTime i b := by
  rw [depthChart_val i b (by simp)]
  simp [collarTime]

lemma depthChart_here (i b : Bool) :
    LocalDiffeoAt R openBand (depthChart i b) 0 := by
  let a : Homothety ℝ := ⟨endpointTime i b, 1/4, by norm_num⟩
  have h : LocalDiffeoAt R R (Subtype.val ∘ depthChart i b) 0 := by
    have n := (a.smoothAt 0).localDiffeoAt_inj (by
      rw [a.d_eq]
      intro x y e
      exact smul_right_injective ℝ a.pos.ne' e) rfl
    apply n.congr
    change a.f =ᶠ[𝓝 (0 : ℝ)] _
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact (depthChart_val _ _ (abs_lt.mpr hx)).symm
  have s : SmoothAt R openBand (depthChart i b) 0 := smoothAt_band.mpr h.smoothAt
  apply s.localDiffeoAt_inj _ rfl
  intro v w e
  apply h.bij.1
  erw [(band_localDiffeoAt (depthChart i b 0)).smoothAt.d_comp s]
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]

  rfl

variable [Finite I] (r : EndpointConfig I)

abbrev underlyingOp := (EndpointConfig.equalBoundaries r).mix stackIntervals

abbrev inputs (r : EndpointConfig I) : Bool → WeightedTangle.Site Manifold.Collars.planeCylinder :=
  fun _ => r.unitSite

abbrev z (r : EndpointConfig I) (x : DecoratedTangle r.unitSite.boundary) :=
  (RegularTangle.withWeight r.singleWeight x).toColoredTangle

def sample : Sample (Stacking.inputs r) r.unitSite where
  e := (underlyingOp r).placements
  disjoint_ranges := (underlyingOp r).disjoint_ranges
  nondegenerateInputs _ := .inl ⟨(⟨0, mem_ball_zero_iff.mpr (by simp)⟩, 0)⟩
  x _ := z r r.through
  z := z r ((underlyingOp r).insert (fun _ => r.through))
  read i c := by
    rcases eq_or_ne c 1 with rfl|n
    · rw [RegularTangle.withWeight_w, RegularTangle.withWeight_w]
      exact congrArg Field.frame ((underlyingOp r).pull_insert (fun _ => r.through) i)
    rw [RegularTangle.withWeight_supportedAt _ _ c n, RegularTangle.withWeight_supportedAt _ _ c n]
    exact pullFrame_zero ..

def part : ColoredOp (Stacking.inputs r) r.unitSite := (sample r).coloredOp

lemma supportedAt : SupportedAt 1 (Stacking.part r).profile :=
  (sample r).coloredOp_supportedAt (RegularTangle.withWeight_supportedAt r.singleWeight _)

lemma part_aim (i) :
    ((Stacking.part r).placements i).f = Prod.map id (Stacking.interval i).bandMap := by
  rw [← wings]
  exact r.equalBoundaries.mix_aim stackIntervals i

lemma exposed {x : Manifold.Collars.DiskPoint × Band} (m : x.2.val ∈ uncovered) :
    x ∈ Exterior (Stacking.part r).placements := by
  intro e
  obtain ⟨i, y, rfl⟩ := mem_iUnion.mp e
  rw [part_aim] at m
  exact uncovered_no _ _ m

variable {r}

lemma gap_of_exterior {x : Manifold.Collars.DiskPoint × Band}
    (m : x ∈ Exterior (Stacking.part r).placements) :
    ∃ k, StackingBoundaries.Gap stackIntervals x.2.val k := by
  rcases StackingBoundaries.split stackIntervals x.2 with g|⟨i,t,e⟩
  · exact g
  exact (m (mem_iUnion.mpr ⟨i, (x.1, t), by rw [part_aim, ←wings]; exact Prod.ext rfl e⟩)).elim

abbrev constantFrame (r : EndpointConfig I) :=
  pullFrame (cylinder Manifold.Collars.planeDisk) (B := DiskManifold) Prod.fst r.spots.w

lemma rests {x : Manifold.Collars.DiskPoint × Band}
    (m : x ∈ Exterior (Stacking.part r).placements) :
    (Stacking.part r).profile 1 x = constantFrame r x := by
  obtain ⟨y, t⟩ := x
  obtain ⟨k, g⟩ := gap_of_exterior m
  change (Exterior (Stacking.part r).placements).indicator ((z r _).profile 1) _ = _
  rw [indicator_of_mem m, RegularTangle.withWeight_w]
  exact r.equalBoundaries.value_in_gap_act (t := t) g _ _

def seamChart (r : EndpointConfig I) (a : I) (i b : Bool) :
    PortCoordinates → Manifold.Collars.DiskPoint × Band :=
  Prod.map (r.points a).chart (depthChart i b)

omit [Finite I] in
lemma seamChart_here (r : EndpointConfig I) (a : I) (i b : Bool) :
    LocalDiffeoAt PortSpace (cylinder Manifold.Collars.planeDisk) (seamChart r a i b)
      (0 : PortCoordinates) :=
  ((r.points a).chart_positive.regular).prod (depthChart_here i b)

variable (r) (a : I) (i b : Bool)

lemma seamChart_through :
    ∀ᶠ x in 𝓝 (0 : PortCoordinates), seamChart r a i b x ∈ Exterior (Stacking.part r).placements →
      ∀ c, pullFrame PortSpace (B := Inner Manifold.Collars.planeCylinder) (seamChart r a i b)
        ((Stacking.part r).profile c) x = weightedAxis 1 c x := by
  filter_upwards [(seamChart_here r a i b).near, r.patch_axis a] with x h j m c
  rcases eq_or_ne c 1 with rfl|n
  · rw [weightedAxis, ite_eq_left rfl, ← j]
    exact (pullFrame_mono (rests m)).trans (h.smoothAt.pullFrame_comp smoothAt_fst _)
  rw [supportedAt _ _ n, weightedAxis, ite_eq_right n.symm]
  rfl

def along (r : EndpointConfig I) := fun _ : Topology.Prism.unit => Stacking.part r

omit [Finite I] in
lemma pin_half (y : Plane × OpenUnit) :
    ((r.pin a b).half y).1 = (r.points a).chart y.1 ∧
    ((r.pin a b).half y).2.val = tip b + interiorRadiusX b y.2 := by
  unfold Port.half EndpointConfig.pin FramedPoint.port
  dsimp only [comp_apply]
  cases b
  · simp only [cylinderEnd, Bool.cond_false]
    erw [cylinder_rise_inl]
    refine ⟨rfl, ?_⟩
    change y.2.val - 1 = -1 + y.2.val
    ring
  · simp only [cylinderEnd, Bool.cond_true]
    erw [cylinder_rise_inr]
    refine ⟨rfl, ?_⟩
    change -(y.2.val - 1) = 1 + -y.2.val
    ring

lemma pin_portIndex : AtInput (along r) Topology.Prism.unit.point
    (fun _ => seamChart r a i b) 1 b i (fun _ => r.pin a b) := by
  refine ⟨rfl, rfl, .of_forall fun y => ?_⟩
  change ((Stacking.part r).placements i).f ((r.pin a b).half y.2) = _
  rw [part_aim]
  refine Prod.ext (pin_half r a b _).1 (Subtype.ext ?_)
  change (Stacking.interval i).f (((r.pin a b).half y.2).2.val) =
    (depthChart i b (interiorRadiusX b y.2.2)).val
  rw [(pin_half r a b _).2, depthChart_val _ _ (interiorRadius_mem _ _), collarTime_eq]

lemma seam : Seam (along r) Topology.Prism.unit.point
    (fun _ => seamChart r a i b) 1 where
  localDiffeoAt := seamChart_here r a i b
  plot := .const (seamChart_here r a i b).smoothAt
  cut := .of_forall fun y => exposed r (by
    change (depthChart i b 0).val ∈ uncovered
    rw [depthChart_zero]
    exact endpointTime_un i b)
  through := by
    have t : Tendsto Prod.snd (𝓝 (Topology.Prism.unit.point, (0 : PortCoordinates))) (𝓝 0) :=
      continuous_snd.continuousAt
    have h := t.eventually (seamChart_through r a i b)
    exact h
  sides b' := by
    rcases eq_or_ne b' b with rfl|ne
    · exact .inr ⟨i, _, r.runs_pin a b', pin_portIndex r a i b'⟩
    obtain rfl : b' = !b := by cases b' <;> cases b <;> simp_all
    exact .inl (.of_forall fun y => exposed r (by
      change (depthChart i b (interiorRadiusX (!b) y.2.2)).val ∈ uncovered
      rw [depthChart_val _ _ (interiorRadius_mem _ _)]
      exact opposite i b _))

lemma clear : MatchedPorts (along r) Topology.Prism.unit.point where
  input i u h := by
    obtain ⟨a, b, rfl⟩ := r.is_pin h
    exact .inr ⟨_, seam r a i b, pin_portIndex r a i b⟩
  output u h := by
    obtain ⟨a, b, rfl⟩ := r.is_pin h
    have t : Tendsto (fun y => y.2.2.val) (halfGerm Topology.Prism.unit.point) (𝓝 (0 : ℝ)) :=
      tendsto_comap_iff.mp (tendsto_snd.comp tendsto_snd)
    left
    filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))]
      with y hy
    exact exposed r (by rw [(pin_half r a b _).2]; exact outer b _ hy)
  free_or_seam c x _ w := by
    change (Stacking.part r).profile c x ≠ 0 at w
    obtain rfl : c = 1 := by_contra fun n => w (congrFun (supportedAt _ _ n) x)
    have m : x ∈ Exterior (Stacking.part r).placements :=
      by_contra fun n => w ((Stacking.part r).erased 1 n)
    obtain ⟨g, gu⟩ := gap_of_exterior m
    rcases Stacking.boundary _ (gap_un gu) with p|⟨i,b,e⟩
    · left
      exact ((continuous_subtype_val.comp (continuous_snd.comp
              continuous_snd)).continuousAt.eventually
        (eventually_mem_set.mpr p)).mono fun _ h => exposed r h
    right

    have g : r.spots.w x.1 ≠ 0 := by
      intro d
      apply w
      rw [rests m]
      unfold constantFrame
      rw [pullFrame_eq, d]
      rfl
    obtain ⟨a, t⟩ := (r.supp _).mp g
    exact ⟨_, seam r a i b, Prod.ext
      ((r.points a).chart_zero.trans t)
      (Subtype.ext ((depthChart_zero i b).trans e.symm))⟩

end Stacking

namespace EndpointConfig
open Stacking

variable [Finite I]

def stacking (r : EndpointConfig I) : RegularOp (fun _ : Bool => r.unitSite) r.unitSite :=
  ⟨⟨Stacking.part r, clear r⟩, (supportedAt r).disjointWeights⟩

lemma stacking_supportedAt (r : EndpointConfig I) : SupportedAt 1 r.stacking.profile :=
  supportedAt r

lemma stacking_pack (r : EndpointConfig I) :
    r.stacking.pack = r.equalBoundaries.mix stackIntervals := by
  let x : ∀ _ : Bool, RegularTangle r.unitSite :=
    fun _ => RegularTangle.withWeight r.singleWeight r.through
  let y := (underlyingOp r).insert (fun _ => r.through)
  have e : r.stacking.filled x = RegularTangle.withWeight r.singleWeight y :=
    RegularTangle.by_w (congrArg ColoredTangle.profile (sample r).hit)
  refine Insertion.insertionSample_ext rfl (fun i => (x i).all) ?_
  rw [RegularOp.pack_act, e, RegularTangle.all_withWeight]
  simp only [x, RegularTangle.all_withWeight]
  rfl

end EndpointConfig

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
