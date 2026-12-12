import OAI.Geometry.ExoticSphere.Western.CrossingBoxes
import OAI.Geometry.Manifold.PlanarMulticurve.PeripheralCircles

/-!
Return arcs on the two sides of the node join across the collar along smooth families of angles.
-/

/-!
## Gluing returns and angular through lists

Seams are at heights ±1.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts
open scoped _root_.Topology ContDiff

variable {s : ℝ} {b : Bool}

abbrev core := Icc (-1 : ℝ) 1

abbrev belt := Icc (-4 : ℝ) 4

lemma core_subset_belt : core ⊆ belt := Icc_subset_Icc (by norm_num) (by norm_num)

def edge (b : Bool) : ℝ := if b then 1 else -1

def endpointRadius (b : Bool) : ℝ := radiusAtHeight b (edge b)

lemma edge_core (b) : edge b ∈ core := by cases b <;> norm_num [edge, core]

lemma endpointRadius_gt (b) : 1 < endpointRadius b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 12)
  (radiusAtHeight_bounds b (core_subset_belt (edge_core b))).1

lemma edge_cases (s : ℝ) :
    s ∈ core ∨ ∃ b, 1 < edge b * s := by
  rcases lt_or_ge s (-1) with h|h
  · exact Or.inr ⟨false, by dsimp [edge]; linarith⟩
  rcases le_or_gt s 1 with a|a
  · exact Or.inl ⟨h, a⟩
  · exact Or.inr ⟨true, by simpa [edge]⟩

lemma edge_bound (hs : s ∈ core) (b : Bool) : edge b * s ≤ 1 := by
  cases b
  · dsimp [edge]; linarith [hs.1]
  · simpa [edge] using hs.2

lemma edge_same {c : Bool} (hb : 1 ≤ edge b * s) (hc : 1 ≤ edge c * s) : b = c := by
  cases b <;> cases c <;> simp [edge] at * <;> linarith

lemma edge_eq (hb : 1 ≤ edge b * s) (hs : s ∈ core) : s = edge b := by
  have := le_antisymm hb (edge_bound hs b)
  cases b <;> simp [edge] at * <;> linarith

variable {x z : ℂ}

lemma endpointRadius_test (M : PageCharts) (b) (hz : z ∈ twicePuncturedDisk) :
    ‖z‖ ≤ endpointRadius b ↔ 1 ≤ edge b * M.height (M.map b z) := by
  cases b
  · rw [endpointRadius, M.radiusAtHeight_test_p hz]; dsimp [edge]; constructor <;> intro <;> linarith
  · simpa [endpointRadius, edge] using M.radiusAtHeight_test_q hz
      (core_subset_belt (edge_core true))

lemma endpointRadius_height (M : PageCharts) (b) (hz : z ∈ twicePuncturedDisk)
    (eq : ‖z‖ = endpointRadius b) :
    M.height (M.map b z) = edge b := by
  rw [M.height_map _ hz, eq, endpointRadius, heightOfRadius_radiusAtHeight _
      (core_subset_belt (edge_core b))]

lemma span_le (h : 1 ≤ edge b * s) : radiusAtHeight b s ≤ endpointRadius b := by
  cases b
  · dsimp [radiusAtHeight, endpointRadius, edge] at *
    linarith
  · dsimp [radiusAtHeight, endpointRadius, edge] at *
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

def endpoints (D : Bool → Set ℂ) (b : Bool) : Set Circle :=
  {θ | annulusCoords b (θ,edge b) ∈ D b}

/-- Return systems in the two disks. -/
structure ReturnSystem (D : Bool → Set ℂ) : Prop where
  returns : ∀ b, ComponentsSeparatePoles (endpointRadius b) (D b)
  subset_twicePuncturedDisk : ∀ b, D b ⊆ twicePuncturedDisk

def sideCurves (M : PageCharts) (D : Bool → Set ℂ) : Set ℂ := ⋃ b, M.map b '' D b

def joinReturns (M : PageCharts) (D : Bool → Set ℂ) (C : ℝ → Set Circle) : Set ℂ :=
  sideCurves M D ∪ {x | ∃ s ∈ core, ∃ y ∈ C s, M.centralAnnulus (y,s) = x}

/-- Ends match, and constant on outer halves. -/
def MatchesEnds (D : Bool → Set ℂ) (C : ℝ → Set Circle) : Prop :=
  ∀ b s, 1/2 ≤ edge b * s → C s = Checkerboard.endpoints D b

structure SmoothLifts (n : ℕ) (C : ℝ → Set Circle) (X : ℝ → Fin n → ℝ) : Prop where
  orderedLifts : ∀ s, OrderedLifts (X s)
  angleSet_eq : ∀ s, angleSet (X s) = C s
  smooth : ∀ i, ContDiff ℝ ∞ (fun s => X s i)

def HasSmoothLifts (C : ℝ → Set Circle) : Prop := ∃ n X, SmoothLifts n C X

variable {M : PageCharts} {D : Bool → Set ℂ} {C : ℝ → Set Circle}

lemma MatchesEnds.at_edge (h : MatchesEnds D C) (b : Bool) :
    C (edge b) = Checkerboard.endpoints D b :=
  h _ _ (by cases b <;> norm_num [edge])

/-! ## Set properties -/

lemma node_into (hs : s ∈ core) {θ} (h : θ ∈ C s) :
    M.centralAnnulus (θ, s) ∈ joinReturns M D C := .inr ⟨_, hs, _, h, rfl⟩

lemma joinReturns_far (q : M.height x ∉ core) :
    x ∈ joinReturns M D C ↔ x ∈ sideCurves M D := by
  refine ⟨?_, fun h => .inl h⟩
  rintro (m | ⟨s,hs,θ,-,rfl⟩)
  · exact m
  rw [M.centralAnnulus_height _ (core_subset_belt hs)] at q
  exact (q hs).elim

namespace ReturnSystem
variable (d : ReturnSystem D)
include d

lemma sideCurves_side (M : PageCharts) (hz : z ∈ D b) :
    1 ≤ edge b * M.height (M.map b z) :=
  (endpointRadius_test M _ (d.subset_twicePuncturedDisk b hz)).mp (mem_closedBall_zero_iff.mp ((d.returns b).sub hz))

lemma sideCurves_compact (M : PageCharts) : IsCompact (sideCurves M D) :=
  isCompact_iUnion fun b =>
    (d.returns b).compact.image_of_continuousOn (fun _ hz =>
      (show Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) _ from (M.oriented b (d.subset_twicePuncturedDisk b hz)).regular).continuous.continuousWithinAt)

lemma sideCurves_sub (M : PageCharts) : sideCurves M D ⊆ puncturedPlane 3 := by
  intro x hx
  obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp hx
  exact M.sub _ (d.subset_twicePuncturedDisk b hz)

lemma sub (M : PageCharts) (C) : joinReturns M D C ⊆ puncturedPlane 3 := by
  rintro x (m | ⟨s,hs,θ,-,rfl⟩)
  · exact d.sideCurves_sub M m
  · exact M.centralAnnulus_mem _ (core_subset_belt hs)

lemma sideCurves_iff {b} (hz : z ∈ twicePuncturedDisk) (h : 1 ≤ edge b * M.height (M.map b z)) :
    M.map b z ∈ sideCurves M D ↔ z ∈ D b := by
  refine ⟨?_, fun h => mem_iUnion.mpr ⟨b, z, h, rfl⟩⟩
  intro m
  obtain ⟨c, w, r, e⟩ := mem_iUnion.mp m
  have same := edge_same h (e ▸ d.sideCurves_side M r)
  subst c
  rwa [← M.inj b (d.subset_twicePuncturedDisk _ r) hz e]

lemma node_iff (fit : MatchesEnds D C) (M : PageCharts) (hs : s ∈ core) (θ : Circle) :
    M.centralAnnulus (θ, s) ∈ joinReturns M D C ↔ θ ∈ C s := by
  refine ⟨?_, node_into hs⟩
  rintro (m | ⟨t,ht,y,hy,e⟩)
  · obtain ⟨b, z, hz, eq⟩ := mem_iUnion.mp m
    have side := d.sideCurves_side M hz
    rw [eq, M.centralAnnulus_height _ (core_subset_belt hs)] at side
    obtain rfl := edge_eq side hs
    rw [fit.at_edge]
    have ze :=
      M.inj b (d.subset_twicePuncturedDisk _ hz) (annulusCoords_twicePuncturedDisk _ θ (core_subset_belt hs))
      (eq.trans (M.map_annulusCoords _ _ (core_subset_belt hs)).symm)
    exact (ze ▸ hz : annulusCoords b _ ∈ D b)
  · obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (M.centralAnnulus_inj (core_subset_belt ht) (core_subset_belt hs) e)
    exact hy

lemma disjoint_sideCurves {D' : Bool → Set ℂ} (e : ReturnSystem D') (M : PageCharts)
    (sep : ∀ b, Disjoint (D b) (D' b)) : Disjoint (sideCurves M D) (sideCurves M D') := by
  rw [disjoint_left]
  intro x m w
  obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp m
  exact disjoint_left.mp (sep b) hz
    ((e.sideCurves_iff (d.subset_twicePuncturedDisk _ hz) (d.sideCurves_side M hz)).mp w)

/-- Uniformly extends out to a neighborhood of each seam. -/
lemma node_near (fit : MatchesEnds D C) (M : PageCharts) (hs : s ∈ core) :
    ∀ᶠ t in 𝓝 s, ∀ θ, M.centralAnnulus (θ, t) ∈ joinReturns M D C ↔ θ ∈ C t := by
  have key (b : Bool) :
      ∀ᶠ t in 𝓝 s, 1 ≤ edge b * t → ∀ θ,
        annulusCoords b (θ, t) ∈ D b ↔ θ ∈ Checkerboard.endpoints D b := by
    rcases lt_or_ge (edge b * s) 1 with h|h
    · have : ∀ᶠ t in 𝓝 s, edge b * t < 1 :=
        (continuous_const.mul continuous_id').continuousAt (Iio_mem_nhds h)
      exact this.mono (fun _ lt ge => (lt.not_ge ge).elim)
    obtain rfl := edge_eq h hs
    have ct : ContinuousAt (radiusAtHeight b) (edge b) := by
      cases b
      · exact continuousAt_const.add continuousAt_id
      · exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num [edge])
    have near : ∀ᶠ r in 𝓝 (endpointRadius b), r ≤ endpointRadius b → ∀ x,
        polarPoint x r ∈ D b ↔ polarPoint x (endpointRadius b) ∈ D b :=
      eventually_nhdsWithin_iff.mp (d.returns b).radial
    filter_upwards [ct.eventually near] with t r
    intro ht θ
    cases b
    · exact r (span_le ht) θ⁻¹
    · exact r (span_le ht) θ
  have band : ∀ᶠ t in 𝓝 s, t ∈ belt :=
    Icc_mem_nhds (by linarith [hs.1] : (-4 : ℝ) < s) (by linarith [hs.2] : s < 4)
  filter_upwards [band, eventually_all.mpr key] with t ht saw
  intro θ
  by_cases k : t ∈ core
  · exact d.node_iff fit M k θ
  obtain ⟨b, side⟩ := (edge_cases t).resolve_left k
  rw [joinReturns_far (by rwa [M.centralAnnulus_height _ ht]), ← M.map_annulusCoords b θ ht,
    d.sideCurves_iff (annulusCoords_twicePuncturedDisk b θ ht) (by rw [M.map_annulusCoords _ _ ht, M.centralAnnulus_height _ ht];exact side.le),
    fit b t (by linarith)]
  exact saw b side.le θ

end ReturnSystem

lemma mid_chart {k : ℕ} {A B : OpenManifold k} {p : A.X} {f} {U V}
    (here : Skein.FramedFamily.LocalDiffeoAt A B f p) (eq : ∀ᶠ q in 𝓝 p, f q ∈ V ↔ q ∈ U)
    (mid : InteriorPoint A U p) : InteriorPoint B V (f p) := by
  have e := mid.congr (show U =ᶠ[𝓝 p] (f ⁻¹' V) from eq.mono fun _ i => propext i.symm)
  obtain ⟨g, t, rfl, m, h⟩ := e
  refine ⟨_, _, rfl, here.immersionAt.comp m, ?_⟩
  rw [← map_map, h, nhdsWithin, map_inf_principal_preimage, here.map]
  rfl

lemma smoothAt_spin_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s) :
    SmoothAt R Manifold.Surface.smoothCircle (spin ∘ g) s :=
  (spin_here _).smoothAt.comp (smoothAt_of_global hg.contMDiff s)

lemma imm_graph {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s) :
    ImmersionAt R (Manifold.Surface.smoothCircle.prod R) (fun t => (spin (g t), t)) s :=
  localDiffeoAt_id.immersionAt.of_comp ((smoothAt_spin_comp hg s).pair smoothAt_id) smoothAt_snd

lemma HasSmoothLifts.embedded_trace (w : HasSmoothLifts C) {θ} (h : θ ∈ C s) :
    InteriorPoint (Manifold.Surface.smoothCircle.prod R) {p | p.1 ∈ C p.2} (θ,s) := by
  obtain ⟨n, X, r⟩ := w
  rw [← r.angleSet_eq] at h
  obtain ⟨i, rfl⟩ := h
  let f (t) := (spin (X t i), t)
  have im := imm_graph (r.smooth i) s
  let graph : Set (Circle × ℝ) := {p | p.1 ∈ C p.2}
  refine ⟨f, s, rfl, im, le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨im.continuous, ?_⟩) ?_⟩
  · filter_upwards with t
    change spin (X t i) ∈ C t
    rw [← r.angleSet_eq]
    exact ⟨i, rfl⟩
  have near : ∀ᶠ p in 𝓝 (f s), ∀ j, i ≠ j → p.1 ≠ spin (X p.2 j) := by
    simp only [eventually_all]
    intro j ne
    have closed : IsClosed {p : Circle × ℝ | p.1 = spin (X p.2 j)} :=
      isClosed_eq continuous_fst (spin_continuous.comp ((r.smooth j).continuous.comp continuous_snd))
    exact closed.isOpen_compl.mem_nhds ((r.orderedLifts s).inj.ne ne)
  have e : id =ᶠ[𝓝[graph] (f s)] f ∘ Prod.snd := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [near] with p away
    change p.1 ∈ C p.2 → p = f p.2
    rw [← r.angleSet_eq]
    rintro ⟨j, h⟩
    have : i = j := by_contra fun ne => away j ne h.symm
    subst j
    exact Prod.ext h.symm rfl
  change 𝓝[graph] (f s) ≤ Filter.map f (𝓝 s)
  calc
    _ = Filter.map f (Filter.map Prod.snd (𝓝[graph] (f s))) := by
      rw [map_map, ← map_congr e, map_id]
    _ ≤ _ := map_mono (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma node_here (M : PageCharts) (θ) (hs : s ∈ belt) :
    Skein.FramedFamily.LocalDiffeoAt (Manifold.Surface.smoothCircle.prod R) ComplexPlane
      M.centralAnnulus (θ, s) :=
  (M.centralAnnulus_oriented _ hs).regular

lemma continuous_node_strand {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (M : PageCharts) :
    ContinuousOn (fun t => M.centralAnnulus (spin (g t), t)) core := by
  intro t ht
  have here := node_here M (spin (g t)) (core_subset_belt ht)
  have a :=
    ImmersionAt.comp (C := ComplexPlane) (B := Manifold.Surface.smoothCircle.prod R)
      (g := M.centralAnnulus) here.immersionAt (imm_graph hg t)
  exact a.continuous.continuousWithinAt

lemma HasSmoothLifts.exists_continuous_strand (w : HasSmoothLifts C) (M : PageCharts) {θ}
    (h : θ ∈ C s) :
    ∃ f : ℝ → ℂ, ContinuousOn f core ∧ f s = M.centralAnnulus (θ, s) ∧
      ∀ t ∈ core, ∃ y ∈ C t, f t = M.centralAnnulus (y, t) := by
  obtain ⟨n, X, r⟩ := w
  rw [← r.angleSet_eq] at h
  obtain ⟨i, rfl⟩ := h
  refine ⟨fun t => M.centralAnnulus (spin (X t i), t), ?_, rfl, ?_⟩
  · exact continuous_node_strand (r.smooth i) _
  · intro t _
    rw [← r.angleSet_eq]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

lemma ReturnSystem.compact (d : ReturnSystem D) (w : HasSmoothLifts C) (M : PageCharts) :
    IsCompact (joinReturns M D C) := by
  obtain ⟨n, X, r⟩ := w
  let f (i) (t) := M.centralAnnulus (spin (X t i), t)
  have e : joinReturns M D C = sideCurves M D ∪ ⋃ i, f i '' core := by
    apply congrArg (sideCurves M D ∪ ·)
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨s, hs, θ, h, rfl⟩
      rw [← r.angleSet_eq] at h
      obtain ⟨i, rfl⟩ := h
      exact ⟨i, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨s, hs, _, by rw [← r.angleSet_eq]; exact ⟨i, rfl⟩, rfl⟩
  rw [e]
  exact (d.sideCurves_compact M).union (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (continuous_node_strand (r.smooth i) _))

lemma ReturnSystem.plate (d : ReturnSystem D) (fit : MatchesEnds D C) (w : HasSmoothLifts C)
    (M : PageCharts) :
    Multicurve 3 (joinReturns M D C) := by
  suffices mid : ∀ x ∈ joinReturns M D C, InteriorPoint ComplexPlane (joinReturns M D C) x from
    ⟨⟨d.compact w M, fun x h => .inl (mid x h)⟩, mid, d.sub M C⟩
  intro x hx
  by_cases central : M.height x ∈ core
  · generalize ht : M.height x = s at central
    obtain ⟨θ, e⟩ := M.centralAnnulus_reach (d.sub _ _ hx) (core_subset_belt (by rwa [ht]))
    rw [ht] at e
    subst x
    apply mid_chart (node_here M θ (core_subset_belt central)) _
      (w.embedded_trace ((d.node_iff fit _ central _).mp hx))
    filter_upwards [continuous_snd.continuousAt.eventually (d.node_near fit M central)] with p h
    exact h _
  obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp ((joinReturns_far central).mp hx)
  have far : 1 < edge b * M.height (M.map b z) := by
    obtain ⟨c, h⟩ := (edge_cases _).resolve_left central
    rwa [← edge_same (d.sideCurves_side M hz) h.le] at h
  have domez := d.subset_twicePuncturedDisk b hz
  have dry : ‖z‖ < endpointRadius b :=
    (mem_closedBall_zero_iff.mp ((d.returns b).sub hz)).lt_of_ne (fun eq =>
      central (by rw [endpointRadius_height M _ domez eq]; exact edge_core _))
  have here : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) z :=
    (M.oriented _ domez).regular
  apply mid_chart here _ ((d.returns b).toProperCurve.mid ⟨hz, mem_ball_zero_iff.mpr dry⟩)
  have near : ∀ᶠ y in 𝓝 z, 1 < edge b * M.height (M.map b y) :=
    (continuousAt_const.mul ((M.height_continuous (M.sub b domez)).comp here.continuous))
      (Ioi_mem_nhds far)
  filter_upwards [twicePuncturedDisk_open.mem_nhds domez, near] with y hy outside
  rw [joinReturns_far (fun k => outside.not_ge (edge_bound k b))]
  exact d.sideCurves_iff hy outside.le

/-! ## Choosing marked returns -/

lemma endpoints_pair (M : PageCharts) (hc : SeparatesPoles (endpointRadius b) (D b))
    (sub : D b ⊆ twicePuncturedDisk) :
    (Checkerboard.endpoints D b).ncard = 2 := by
  let tips := D b \ Metric.ball 0 (endpointRadius b)
  have count : tips.ncard = 2 := by
    obtain ⟨x, hx⟩ := hc.tipped
    obtain ⟨f, r, -, e⟩ := hc.toProperCurve.properArc_of_conn hc.connected hx
    unfold tips
    rw [← e, r.ends_eq, ncard_pair r.distinct]
  have e := core_subset_belt (edge_core b)
  have bij : BijOn (fun θ => annulusCoords b (θ, edge b)) (Checkerboard.endpoints D b) tips := by
    refine ⟨?_, ?_, ?_⟩
    · intro θ h
      exact ⟨h, by rw [mem_ball_zero_iff, annulusCoords_norm _ _ e]; exact lt_irrefl _⟩
    · intro θ _ y _ eq
      apply M.centralAnnulus_one e
      rw [← M.map_annulusCoords b θ e, ← M.map_annulusCoords b y e]
      exact congrArg _ eq
    · rintro z ⟨hz, dry⟩
      rw [mem_ball_zero_iff] at dry
      have h := endpointRadius_height M b (sub hz) (le_antisymm
        (mem_closedBall_zero_iff.mp (hc.sub hz)) (le_of_not_gt dry))
      obtain ⟨θ, eq⟩ := M.centralAnnulus_reach (M.sub b (sub hz)) (by rwa [h])
      rw [h, ← M.map_annulusCoords b θ e] at eq
      obtain rfl := M.inj b (annulusCoords_twicePuncturedDisk _ θ e) (sub hz) eq
      exact ⟨θ, hz, rfl⟩
  exact bij.ncard_eq.trans count

/-- Disjoint subdivision into a marked pair and complementary returns. -/
structure Bicoloring (D R B : Bool → Set ℂ) : Prop extends ReturnSystem D where
  red : ReturnSystem R
  blue : ReturnSystem B
  union : ∀ b, R b ∪ B b = D b
  disjoint : ∀ b, Disjoint (R b) (B b)
  card : ∀ b, (Checkerboard.endpoints R b).ncard = 2

lemma ReturnSystem.bicoloring (d : ReturnSystem D) (M : PageCharts) (R)
    (choose : ∀ b, R b ∈ components (D b)) :
    ∃ B, Bicoloring D R B := by
  have sub (b) : R b ⊆ D b := by
    obtain ⟨z, -, e⟩ := choose b
    rw [← e]
    exact connectedComponentIn_subset _ _
  have arc (b) := (d.returns b).separatesPoles_arc _ (choose b)
  refine ⟨fun b => D b \ R b, d, ⟨fun b => (d.returns b).of_sub (arc b).toRadialCurve (sub b),
    fun b => (sub b).trans (d.subset_twicePuncturedDisk b)⟩,
    ⟨fun b => (d.returns b).sdiff (choose b),
      fun b => sdiff_subset.trans (d.subset_twicePuncturedDisk b)⟩, ?_, fun _ => disjoint_sdiff_right,
    fun b => endpoints_pair M (arc b) ((sub b).trans (d.subset_twicePuncturedDisk b))⟩
  intro b
  rw [union_sdiff_self, union_eq_self_of_subset_left (sub b)]

namespace Bicoloring
variable {R B} (m : Bicoloring D R B)
include m

lemma endpoints_sub (b) : Checkerboard.endpoints R b ⊆ Checkerboard.endpoints D b :=
  fun _ hx => (show _ ∈ D b by rw [← m.union]; exact Or.inl hx)

lemma endpoints_blue (b) :
    Checkerboard.endpoints B b = Checkerboard.endpoints D b \ Checkerboard.endpoints R b := by
  ext y
  simp only [Checkerboard.endpoints, mem_ofPred_eq, Set.mem_sdiff, ← m.union, mem_union]
  exact ⟨fun h => ⟨.inr h, disjoint_right.mp (m.disjoint b) h⟩,
    fun h => h.1.resolve_left h.2⟩

lemma sideCurves_union (M : PageCharts) : sideCurves M R ∪ sideCurves M B = sideCurves M D := by
  simp only [sideCurves, ← m.union, image_union, iUnion_union_distrib]

lemma sideCurves_disjoint (M : PageCharts) : Disjoint (sideCurves M R) (sideCurves M B) :=
  m.red.disjoint_sideCurves m.blue _ m.disjoint

end Bicoloring

lemma AngularMotion.hasSmoothLifts {n} (f : AngularMotion n) {time} (clock : SmoothRamp time) :
    HasSmoothLifts (f.angles ∘ time) :=
  ⟨n, f.atTime ∘ time, fun s => f.orderedLifts (clock.bounded s), fun _ => rfl,
    fun _ => contDiff_const.add (contDiff_const.mul clock.smooth)⟩

lemma AngularMotion.matchesEnds {n} (f : AngularMotion n) {time} (clock : SmoothRamp time)
    (p : f.angles 0 = Checkerboard.endpoints D false) (q : f.angles 1 =
        Checkerboard.endpoints D true) :
    MatchesEnds D (f.angles ∘ time) := by
  intro b s h
  cases b
  · dsimp [edge] at h
    rw [comp_apply, clock.left _ (by linarith), p]
  · dsimp [edge] at h
    rw [comp_apply, clock.right _ (by linarith), q]

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
