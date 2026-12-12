import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.InverseCharts

/-!
A chart based at a collision remains valid in a neighborhood of the parameter. Its restrictions give
local families of crossing charts.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

structure LocalChartFamily (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) where
  weights : Bool → ℝ
  Chart : P → PortCoordinates → M.inside.X
  offset : P → ℝ
  inverse : P → M.inside.X → PortCoordinates

def LocalChartFamily.cut (D : LocalChartFamily P M) (r : ℝ) (p : P) : LinearChart M :=
  ⟨D.weights, D.Chart p, D.offset p, r⟩

structure BasedAtCollision (w : P → Profile M) (D : LocalChartFamily P M) (p : P) (z : M.inside.X) :
    Prop where
  collision : OrderedCollision (w p) z D.weights
  straightening : Straightening M.inside.orientation (fun i t => w t (D.weights i)) p z D.inverse D.offset
  inverseChart : InverseChart (A := Inner M) (B := ChartSpace) p z (0 : PortCoordinates) D.inverse D.Chart

def profile (x : ∀ p, Term X g (t p) (s p)) (p : P) := (x p).profile

variable {p : P} {z : M.inside.X}

lemma localChartFamily (a : Plot x) (safe : TransverseDoublePoints (x p).profile)
    (hit : Collision (x p).profile z) :
    ∃ D, BasedAtCollision (profile x) D p z := by
  obtain ⟨k, h⟩ := hit.orderedCollision
  obtain ⟨q, e, f⟩ := straightening M.inside.orientation (w := fun i t => (x t).profile (k i))
    (fun i => a.filament (a.collision_field hit) _) h.2
    (fun _ => safe.indep (key_ne h.1) (h.2 _) (h.2 _))
  have r : LocalDiffeoAt (Inner M) ChartSpace (q p) z :=
    f.plot.smoothGerm.self_of_nhds.localDiffeoAt f.positiveCoordinates.pos.bij
  exact ⟨⟨k, _, e, q⟩, h, f, inverseChart f.plot r f.base⟩

lemma axialProjection_smoothGerm (v : PortCoordinates) : SmoothAt ChartSpace R axialProjection v :=
  (smoothAt_self_iff ..).mpr (.of_forall fun _ => axialProjection.contDiff.contDiffAt)

lemma trace_wire {w} (h : Filament (A := ChartSpace) w p (0 : PortCoordinates))
    (n : w p (0 : PortCoordinates) ≠ 0) (s : positiveFrame (w p) 0)
    {i} {e : P → ℝ} (l : ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0),
      w y.1 y.2 ≠ 0 → OnLine i (e y.1) y.2) :
    ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0),
      OnLine i (e y.1) y.2 → w y.1 y.2 ≠ 0 := by
  obtain ⟨u, a⟩ := h.strand n (PlotAt.const (axialProjection_smoothGerm 0)) (by
    have d : derivAt ChartSpace R axialProjection (0 : PortCoordinates) = axialProjection :=
      (d_self ..).trans axialProjection.hasFDerivAt.fderiv
    rw [d]
    exact OrientedIso.bij s)
  have st : Tendsto (fun y : P × PortCoordinates => (y.1, axialProjection y.2))
      (𝓝 (p, 0)) (𝓝 (p, axialProjection 0)) :=
    (continuous_fst.prodMk (axialProjection.continuous.comp continuous_snd)).continuousAt
  have patch : Tendsto (fun y : P × ℝ => (y.1, u y.1 y.2))
      (𝓝 (p, axialProjection 0)) (𝓝 (p, (0 : PortCoordinates))) := by
    simpa only [show u p (axialProjection 0) = (0 : PortCoordinates) from a.1] using!
      a.2.1.tendsto_graph
  filter_upwards [st.eventually (Solution.on a), (patch.comp st).eventually l]
    with y b g c
  change w y.1 (u y.1 (axialProjection y.2)) ≠ 0 ∧ axialProjection (u y.1 (axialProjection y.2)) =
    axialProjection y.2 at b
  have eq :
      u y.1 (axialProjection y.2) = linePoint i (e y.1) (axialProjection
          (u y.1 (axialProjection y.2))) :=
    g b.1
  rw [b.2] at eq
  rw [← eq.trans c.symm]
  exact b.1

def LocalChartFamily.pulledFrame (D : LocalChartFamily P M) (w : P → Profile M) (i : Bool)
    (p : P) :=
  TangleCategory.pullFrame ChartSpace (D.Chart p) (w p (D.weights i))

namespace BasedAtCollision
variable {w : P → Profile M} {D : LocalChartFamily P M}

lemma pos (h : BasedAtCollision w D p z) :
    Manifold.Orientation.PreservesOrientationAt chartOrientation M.inside.orientation (D.Chart p)
      (0 : PortCoordinates) :=
  h.inverseChart.pos (h.inverseChart.subdivisionTransport.mpr
      h.straightening.positiveCoordinates.pos)

lemma insertion (h : BasedAtCollision w D p z) (i : Bool) :
    positiveFrame (D.pulledFrame w i p) 0 :=
  (h.inverseChart.positive_iff (h.inverseChart.subdivisionTransport.mpr
        h.straightening.positiveCoordinates.pos) _).mpr
    (h.straightening.positiveCoordinates.positiveProjection i)

lemma centeredCollision (h : BasedAtCollision w D p z) (r) :
    CenteredCollision (D.cut r p) z :=
  ⟨h.straightening.center, h.inverseChart.symm.base⟩

variable (h : BasedAtCollision (profile x) D p z) (a : Plot x)
include h a

lemma filament (i) :
    Filament (D.pulledFrame (profile x) i) p (0 : PortCoordinates) := by
  refine Filament.pull h.inverseChart.tgt h.pos ?_
  rw [h.inverseChart.symm.base]
  exact a.filament (a.collision_field h.collision.collision) _

lemma tracks (i) :
    ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0),
      D.pulledFrame (profile x) i y.1 y.2 ≠ 0 ↔ OnLine i (D.offset y.1) y.2 := by
  have flip : LocalDiffeoAt ChartSpace (Inner M) (D.Chart p) (0 : PortCoordinates) := h.pos.regular
  have fwd : ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0),
      D.pulledFrame (profile x) i y.1 y.2 ≠ 0 → OnLine i (D.offset y.1) y.2 := by
    filter_upwards [h.inverseChart.symm.tendsto.eventually (h.straightening.lines i),
        h.inverseChart.right,
      plot_positive h.inverseChart.tgt h.pos] with y v e r b
    rw [← e]
    exact v ((support_back (A := ChartSpace) (B := Inner M) r.regular _).mp b)
  have n : D.pulledFrame (profile x) i p (0 : PortCoordinates) ≠ 0 := by
    apply (support_back flip _).mpr
    rw [h.inverseChart.symm.base]
    exact h.collision.2 i
  filter_upwards [fwd, trace_wire (h.filament a i) n (h.insertion i) fwd]
    with y u v using ⟨u, v⟩

lemma eventually_on_line (i) {S : Set FrameMap}
    (m : S ∈ 𝓝 (transverseFrame (D.pulledFrame (profile x) i p) 0)) :
    ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0), OnLine i (D.offset y.1) y.2 →
      transverseFrame (D.pulledFrame (profile x) i y.1) y.2 ∈ S := by
  let g q t := linePoint i (D.offset q) t
  have v : g p 0 = 0 := by cases i <;> simp [g,linePoint,shift,h.straightening.center]
  have u : PlotAt R ChartSpace g p (0 : ℝ) :=
    (h.straightening.diff.use.prodVec PlotAt.identityMap).apply_smooth _ (linePoint_smooth i) ChartSpace.atlas.dim
  have b := u.tendsto_graph
  rw [v] at b
  have a := Filament.localFrame u (show Filament (D.pulledFrame (profile x) i) p (g p 0) from
    by rw [v]; exact h.filament a i) (by
      filter_upwards [b.eventually (h.tracks a i)] with y e
      exact e.mpr (show OnLine i _ (g _ _) from by unfold OnLine g; rw [axialProjection_linePoint]))
  have t := a.tendsto
  rw [v] at t
  have clk : Tendsto (fun y : P × PortCoordinates => (y.1, axialProjection y.2))
      (𝓝 (p, 0)) (𝓝 (p, (0 : ℝ))) :=
    (continuous_fst.prodMk (axialProjection.continuous.comp continuous_snd)).continuousAt
  filter_upwards [(t.comp clk) m] with y s e
  rw [e]; exact s

variable (safe : TransverseDoublePoints (x p).profile)
include safe

lemma sparse :
    ∀ᶠ y : P × M.inside.X in 𝓝 (p, z),
      ∀ c, (x y.1).profile c y.2 ≠ 0 → c ∈ range D.weights := by
  have u (c) : ∀ᶠ y : P × M.inside.X in 𝓝 (p, z),
      (x y.1).profile c y.2 ≠ 0 → c ∈ range D.weights := by
    by_cases e : (x p).profile c z = 0
    · filter_upwards [(a.filament (a.collision_field h.collision.collision) c).absent e] with y i n
      exact (n i).elim
    exact .of_forall fun _ _ => h.collision.rest safe e
  have m : Set.Finite {c | (fun q => (x q).profile c) ≠ 0} := a.uniformlyFiniteWeights
  filter_upwards [(eventually_all_finite m).mpr (fun c _ => u c)] with y j c n
  refine j _ (fun e => n ?_) n
  exact congrArg (fun f : P → Frame (Inner M) => f y.1 y.2) e

lemma ties :
    ∀ᶠ y : P × PortCoordinates in 𝓝 (p, 0),
      ∀ r, StraightensAt (x y.1).profile (D.cut r y.1) y.2 := by
  filter_upwards [plot_positive h.inverseChart.tgt h.pos,
    h.inverseChart.symm.tendsto.eventually (h.sparse a safe),
    eventually_all.mpr (h.tracks a),
    eventually_all.mpr (fun i => h.eventually_on_line a i
      (det_near ((positiveInsertion_iff ..).mp (h.insertion i))))]
      with y s b n j r
  exact ⟨s, fun i =>
    ((support_back (A := ChartSpace) (B := Inner M) s.regular _).symm.trans (n i)),
    b, fun i e => (positiveInsertion_iff ..).mpr (j i e)⟩

variable (T : ChartBounds)
include T

omit safe in
lemma links :
    ∃ S ∈ 𝓝 (p, (0 : PortCoordinates)), ∀ q v u, (q, v) ∈ S → (q, u) ∈ S →
      ∀ r, Matches T (x q).profile (D.cut r q) v u := by
  have start (i) : ∃ U ∈ 𝓝 (transverseFrame (D.pulledFrame (profile x) i p) 0),
      ∀ f ∈ U, ∀ g ∈ U, f.inverse.comp g ∈ T.admissible := by
    obtain ⟨U, m, V, n, e⟩ := mem_nhds_prod_iff.mp
      (commutingSquare ((positiveInsertion_iff ..).mp (h.insertion i)) T.near)
    exact ⟨_, inter_mem m n, fun f hf g hg => e (show (f, g) ∈ _ ×ˢ _ from ⟨hf.1, hg.2⟩)⟩
  choose U m j using start
  refine ⟨_, eventually_all.mpr (fun i => h.eventually_on_line a i (m i)), ?_⟩
  exact fun _ _ _ v u _ i f g => j i _ (v i f) _ (u i g)

lemma eventually_valid {U} (m : U ∈ 𝓝 z) :
    ∀ᶠ b : P × ℝ in 𝓝 (p, 0), RadiusControlsOffset (D.cut b.2 b.1) →
      ValidChartAt T x (D.cut b.2) b.1 ∧ zone T (D.cut b.2 b.1) ⊆ U := by
  obtain ⟨S, s, link⟩ := h.links a T
  obtain ⟨V, u, W, j, b⟩ := mem_nhds_prod_iff.mp
    (((((h.ties a safe).and h.inverseChart.tgt.around).and h.inverseChart.right).and
      (h.inverseChart.symm.tendsto.eventually (Eventually.and (mem_interior_iff_mem_nhds.mp
        (a.collision_field h.collision.collision) : ∀ᶠ y : P × M.inside.X in 𝓝 (p, z),
          outside (x y.1) y.2)
        ((continuous_snd.continuousAt (x := (p, z))).eventually
          (show ∀ᶠ z in 𝓝 z, z ∈ U from m))))).and (show ∀ᶠ y in 𝓝 (p, (0 : PortCoordinates)), y ∈ S from s))
  obtain ⟨ε, ep, n⟩ := Metric.mem_nhds_iff.mp j
  have c : ∀ᶠ r in 𝓝 (0 : ℝ), T.radiusFactor * r < ε :=
    (continuous_const.mul continuous_id').continuousAt.eventually
      (gt_mem_nhds (by simpa using ep))
  have g := ((continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt
    (x := p)).eventually (PlotAt.around h.straightening.diff)
  filter_upwards [prod_mem_nhds (inter_mem u g) c] with y e room
  have all {v} (m : v ∈ base T (D.cut y.2 y.1)) :=
    b (show (y.1, v) ∈ V ×ˢ W from ⟨e.1.1, n (Metric.mem_ball.mpr
       (by rw [dist_zero_right]; exact lt_trans (show ‖v‖ < T.radiusFactor * y.2 from m) e.2))⟩)
  refine ⟨⟨⟨room, h.collision.1, ?_, ?_, fun m => (all m).1.1.1.1 _, ?_⟩,
    fun m => (all m).1.1.1.2, e.1.2, PlotVal.const _ _⟩, ?_⟩
  · exact fun _ m _ j e => (all m).1.1.2.symm.trans ((congrArg (D.inverse y.1) e).trans
        (all j).1.1.2)
  · rintro _ ⟨_, j, rfl⟩
    exact (all j).1.2.1
  · exact fun m n => link _ _ _ (all m).2 (all n).2 _
  rintro _ ⟨_, j, rfl⟩
  exact (all j).1.2.2

end BasedAtCollision

lemma tube_left {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {K : Set A} {b : B} {f : A × B → Prop}
    (k : IsCompact K) (h : ∀ a ∈ K, ∀ᶠ z in 𝓝 (a, b), f z) :
    ∀ᶠ y in 𝓝 b, ∀ a ∈ K, ∀ᶠ z in 𝓝 (a, y), f z := by
  have m : K ×ˢ {b} ⊆ interior {z | f z} := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    obtain rfl : y = b := v
    exact mem_interior_iff_mem_nhds.mpr (h x u)
  obtain ⟨_, V, _, o, u, v, j⟩ := generalized_tube_lemma k isCompact_singleton isOpen_interior m
  filter_upwards [o.mem_nhds (v (mem_singleton b))] with y e a ha
  exact mem_interior_iff_mem_nhds.mp (j ⟨u ha, e⟩)

lemma cast_localChartFamily (T : ChartBounds) {D : LocalChartFamily P M} {K : Set P}
    (k : IsCompact K)
    (a : Plot x) (safe : ∀ p ∈ K, TransverseDoublePoints (x p).profile)
    (h : ∀ p ∈ K, BasedAtCollision (profile x) D p z)
    {U} (m : U ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      ValidChartAt T x (D.cut r) q ∧ zone T (D.cut r q) ⊆ U := by
  filter_upwards [(tube_left k (fun p b => (h p b).eventually_valid a (safe p b) T m)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr e p b
  have e : 0 < r := e
  filter_upwards [((continuous_id.prodMk continuous_const).continuousAt).eventually (hr p b),
    (show ContinuousAt D.offset p from (h p b).straightening.diff.continuous).abs.eventually
      (gt_mem_nhds (show |D.offset p| < r/4 from by rw [(h p b).straightening.center,abs_zero]; positivity))]
    with q f g
  exact f ⟨e, le_of_lt g⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
