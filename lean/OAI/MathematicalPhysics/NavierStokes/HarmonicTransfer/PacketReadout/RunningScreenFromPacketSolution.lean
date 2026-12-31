module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Screen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderReconstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.ExtendingToPhysicalPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Layer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Junction

/-!
# Binding the strips; running the screen from the packet solution

Apply the seam argument and unroll; transfer equations and launch data.
Use the bulk potential-flow extensions to fill exterior and bore.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.PacketReadout
open Analysis.AsymptoticField InteriorSeam Book Set
open PhysicalExtension (Potential evalReal)
open scoped FastPack

section
variable [Scale]

open Filter Topology StripGridPoint

variable {a b : StripGridPoint} {s : Spot}

/-- Coordinates for graph traces. -/
def face (s : Spot) : PhysicalExtension.WallPoint := ((s.1.1, s.2 0), s.2 1)

lemma mem_slab (hs : s.1 ∈ watch.base) : (s.1.1, s.2 0) ∈ slab.dom :=
  ⟨time_dom hs.1, trivial⟩

/-- Volume readings at a level are also surface readings (via slicing:
in the virtual parameter and the local level). -/
lemma via (ha : s ∈ band a) (g : Vol) :
    view a (g a.block a.strip) s = evalReal (a.dip (a.localQ (s.2 2)) g) (face s) := by
  rw [StripGridPoint.dip_apply]
  refine congrArg cre (Packet.eval_congr fun l => ?_)
  dsimp only [face]
  rw [dipY_apply _ _ (mem_slab ha.1) a.y_mem,
    dipQ_apply (x := ((s.1.1, s.2 0), a.y)) _ l (y := a.localQ (s.2 2))
      ⟨mem_slab ha.1, a.y_mem⟩ ha.2]
  rfl

/-! ## Matching on internal seams -/

lemma error_le {c : 𝓡} (h : ‖s.2 2 - c‖ ≤ wide.margin) :
    ‖(s.2 2 - c) / eta‖ ≤ qBand.margin := by
  rw [norm_div, div_le_iff₀' (norm_pos_iff.mpr eta_pos.ne')]
  exact h

abbrev zone (b : StripGridPoint) :=
  watch.strip (Metric.closedBall b.offset wide.margin)

lemma gap (h : s ∈ zone b) : ‖s.2 2 - b.offset‖ ≤ wide.margin := by
  rw [← dist_eq_norm]; exact h.2

lemma front (h : s ∈ zone b) : s ∈ band b ∧ rim b s :=
  let ⟨h₁, h₂⟩ := edge_rim (p := b) (.inl rfl) (gap h)
  ⟨⟨h.1, h₁⟩, h₂⟩

lemma back (hab : a.Adj b) (h : s ∈ zone b) : s ∈ band a ∧ rim a s :=
  let ⟨h₁, h₂⟩ := edge_rim (.inr (adjacent_upper hab)) (gap h)
  ⟨⟨h.1, h₁⟩, h₂⟩

lemma seam (hab : a.Adj b) (h : s ∈ zone b) (hc : s.2 2 = b.offset)
    (g : Vol) (hg : g.Seam) :
    view a (g a.block a.strip) s = view b (g b.block b.strip) s := by
  rw [via (back hab h).1 g, via (front h).1 g, localQ_stop, hab.offset,
    StripGridPoint.localQ, hc, sub_self, zero_div, stop_zero, start_zero, hg hab]

variable [Book] [Vacuum] [BookLaw]

lemma imp (hab : a.Adj b) (h : s ∈ zone b) :
    view a (impulse a.block a.strip) s = view b (impulse b.block b.strip) s := by
  rw [via (back hab h).1 impulse, via (front h).1 impulse]
  exact congrArg (evalReal · (face s)) (BookLaw.seam_impulse.at_adj hab (gap h))

/-- Direct seam inputs: matching traces, startup mass, launch rules.
`impulse` matches through a whole collar, so for the launch rules on the two
sides we can use one and the same axial shear term (`bias` from one side). -/
lemma match_zone (hab : a.Adj b) :
    MatchOn watch cyl (strip a) (strip b) (Metric.closedBall b.offset wide.margin)
      b.offset where
  height := fun _ h hc => seam hab h hc height BookLaw.stack_height.seam
  pressure := fun _ h hc => seam hab h hc p BookLaw.stack_p.seam
  init := fun _ h hc => seam hab (watch.initial_mem h) hc phi BookLaw.stack_phi.seam
  mass s h ht := by
    change view a (mass a.block a.strip) s = view b (mass b.block b.strip) s
    rw [via (back hab h).1 mass, via (front h).1 mass, localQ_stop, hab.offset]
    exact congrArg cre (Packet.eval_congr fun l =>
      BookLaw.seam_mass hab (error_le (gap h)) l _ (mem_slab h.1) ht)
  momentum := by
    refine ⟨1, bias a, (reg_bias a).mono (fun _ h => (back hab h).1), fun s h => ?_⟩
    obtain ⟨ha, ra⟩ := back hab h
    obtain ⟨hb, rb⟩ := front h
    exact ⟨dirDerivWithin_bias ha, launch ha ⟨Or.inl ra, rfl⟩ _ rfl,
      launch hb ⟨Or.inl rb, rfl⟩ _ (congrArg (· + U) (imp hab (watch.initial_mem h)))⟩

lemma junction : Junction watch cyl spool 0 meter where
  graph := cyl_regular
  regular := regular
  positive := fun _ _ => mass_pos
  surface := fun _ _ => surface
  continuity := fun _ _ => continuity
  collar := fun _ _ => flat
  joined := ⟨_, wide.margin_pos, le_rfl, fun _ _ => match_zone⟩
  caps := caps
  force_reg := fun _ => .const _
  motion := fun _ _ h r => motion h (Or.inl r)

/-! ## Unrolling -/

abbrev layer : Film := spool.whole

lemma unroll : Unrolled watch cyl spool :=
  junction.toSound.unrolled junction.overlap_zero

lemma traffic : Traffic watch wide.dom layer meter :=
  unroll.traffic caps (fun _ _ => mass_lower)

/-- Launch-to-present chart of layer coordinates. -/
lemma current : ∃ F, IsChart watch wide layer meter F := by
  refine traffic.exists_chart (by norm_num [meter]) time_span
    (fun w h => (unroll.ferries ferries w.2 h.2).mono Subset.rfl ?_) unroll.collar
  rw [eta, norm_cpowN, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num [Ex.eta, meter]

lemma on_pin (h : s ∈ stage) (hc : a.Covers (s.2 2)) :
    s ∈ band a ∧ layer =ᶠ[𝓝 s] strip a :=
  ⟨ribbon_mem h hc, unroll.agree h hc⟩

lemma layer_narrow (s : Spot) (h : s ∈ stage) : layer.height s ∈ Icc (1/4) 2 := by
  obtain ⟨a, hc⟩ := exists_cover (s.2 2)
  rw [(Film.height_eq (on_pin h hc).2).self_of_nhds]
  exact narrow a s

lemma layer_periodic (s : Spot) (h : s ∈ stage) (n) (hn : n ∈ cInt) :
    layer (s.1, s.2 + turn n) = layer s := by
  obtain ⟨a, hc⟩ := exists_cover (s.2 2)
  let s' : Spot := (s.1, s.2 + turn n)
  have e : s'.2 2 = s.2 2 := by simp [s']
  have h' : s' ∈ stage := ⟨h.1, show s'.2 2 ∈ wide.dom from e.symm ▸ h.2⟩
  exact ((on_pin h' (e.symm ▸ hc)).2.self_of_nhds.trans (periodic a s hn)).trans
    (on_pin h hc).2.self_of_nhds.symm

/-! ## End collars, taper and launch -/

/-- Pin meeting vacuum. -/
def endPin : Side → StripGridPoint
  | .inner => first
  | .outer => last

variable {i : Side}

omit [Book] [Vacuum] [BookLaw] in
lemma end_near (hc : ‖s.2 2 - level i‖ ≤ wide.margin) :
    (endPin i).Covers (s.2 2) ∧ rim (endPin i) s := by
  cases i with
  | inner =>
    rw [level, sub_zero] at hc
    exact ⟨(first_near hc).1, Or.inl (first_near hc).2⟩
  | outer => exact ⟨(last_near hc).1, Or.inl (last_near hc).2⟩

lemma end_impulse (hc : ‖s.2 2 - level i‖ ≤ wide.margin) :
    (endPin i).dip ((endPin i).localQ (s.2 2)) impulse = 0 := by
  cases i
  · rw [endPin, StripGridPoint.localQ, first_offset]
    exact BookLaw.first_impulse (error_le hc)
  · rw [endPin, localQ_stop, last_offset]
    exact BookLaw.last_impulse (error_le hc)

/-- On the end collars and far taper, we also have momentum
during preparation (`trusted`), with zero impulse correction to launch. -/
lemma halo_pin (h : s ∈ stage) (halo : halo s) :
    ∃ a : StripGridPoint, a.Covers (s.2 2) ∧ Lane.base (site a s) ∈ trusted ∧
      view a (impulse a.block a.strip) s = 0 := by
  rcases halo with hr | hz
  · obtain ⟨j, hj⟩ : ∃ j, ‖s.2 2 - level j‖ ≤ wide.margin :=
      hr.elim (fun k => ⟨.inner, k⟩) (fun k => ⟨.outer, k⟩)
    obtain ⟨hc, r⟩ := end_near hj
    refine ⟨_, hc, Or.inl r, ?_⟩
    rw [via (on_pin h hc).1 impulse, end_impulse hj]
    simp [evalReal]
  have hf : far (s.2 0) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num [limit, meter])) hz
  obtain ⟨a, hc⟩ := exists_cover (s.2 2)
  exact ⟨a, hc, Or.inr (Or.inl hf),
    ((ok a).far_impulse.read (site_mem (on_pin h hc).1) hf).trans (Lane.read_zero _)⟩

lemma layer_motion (h : s ∈ stage) (ht : s.1.1 ∈ Endpoint.times emissionTimescale ∨ halo s) :
    MotionAt layer cyl s 0 := by
  obtain ⟨a, hc, ha⟩ : ∃ a : StripGridPoint, a.Covers (s.2 2) ∧ Lane.base (site a s) ∈ trusted := by
    rcases ht with ht | ht
    · obtain ⟨a, hc⟩ := exists_cover (s.2 2)
      exact ⟨a, hc, Or.inr (Or.inr (lt_trans (by norm_num) ht.1))⟩
    · obtain ⟨a, hc, ha, _⟩ := halo_pin h ht
      exact ⟨a, hc, ha⟩
  obtain ⟨hb, e⟩ := on_pin h hc
  exact (motion hb ha).congr e

lemma layer_launch (h : s ∈ stage) (ht : s.1.1 = watch.start) (hr : halo s) :
    Launch layer s := by
  obtain ⟨a, hc, ha, hi⟩ := halo_pin h hr
  obtain ⟨hb, e⟩ := on_pin h hc
  intro j
  rw [dirDerivWithin_congr_near (Film.init_eq e), dirDerivWithin_congr_near (Film.place_eq e cyl),
    (Film.D_eq e (Film.place_eq e cyl)).self_of_nhds]
  exact launch_of_bias hb ht ha hi j

/-! ## Edges -/

omit [Book] [Vacuum] [BookLaw] in
lemma wall (hc : s.2 2 = level i) (h : s ∈ band (endPin i))
    (g : Vol) {tr} (hg : Stacked g tr) :
    view (endPin i) (g (endPin i).block (endPin i).strip) s = evalReal (tr i) (face s) := by
  rw [via h g]
  cases i
  · rw [endPin, StripGridPoint.localQ, first_offset, hc, level, sub_self, zero_div, start_zero, hg.first]
  · rw [endPin, localQ_stop, last_offset, hc, level, sub_self, zero_div, stop_zero, hg.last]

/-- Reading the layer at end levels gives prescribed traces. -/
lemma traces (h : s ∈ stage) (hc : s.2 2 = level i) :
    layer.height s = evalReal (y i) (face s) ∧
    layer.pressure s = evalReal (pr i) (face s) ∧
    (s.1.1 = watch.start → layer.init s = evalReal (ai i) (face s)) := by
  obtain ⟨he, e⟩ := on_pin h
    (end_near (i := i) (s := s) (by rw [hc, sub_self, norm_zero]; exact wide.margin_pos.le)).1
  rw [(Film.height_eq e).self_of_nhds, (Film.pressure_eq e).self_of_nhds,
    (Film.init_eq e).self_of_nhds]
  refine ⟨wall hc he _ BookLaw.stack_height, wall hc he _ BookLaw.stack_p, fun ht => ?_⟩
  have e₀ : watch.initial s = s := Prod.ext (Prod.ext ht.symm rfl) rfl
  simp only [film_init, e₀]
  exact wall hc he _ BookLaw.stack_phi

lemma layer_edge (h : s ∈ stage) (hc : s.2 2 = level i) :
    layer.place cyl s = PhysicalExtension.edge (y i) (face s) :=
  congrArg (polar (s.2 0) (s.2 1)) (traces h hc).1

lemma layer_flat (h : s ∈ stage) (hc : s.2 2 = level i) : layer.v s 2 = 0 := by
  refine unroll.collar s h ?_
  rw [hc]
  exact level_rim i

variable [ExRad] [Meters] {φ : Potential}

abbrev Serves (i : Side) (φ : Potential) := PhysicalExtension.Output i (y i) (f i) (pr i) (ai i) φ

/-- Pressure, gauge and kinematic matching at the layer/vacuum edge. -/
lemma boundary (h : s ∈ stage) (hc : s.2 2 = level i) (hφ : Serves i φ) :
    BoundaryAt layer φ s := by
  obtain ⟨height, pressure, init⟩ := traces h hc
  obtain ⟨⟨z, θ, d⟩, bern⟩ := hφ.wall (q := face s) (time_dom h.1.1)
  constructor
  · rw [height]
    exact hφ.width _
  · intro ht
    rw [init ht, layer_edge h hc, face, ht]
    exact (hφ.initial _ _).symm
  · rw [pressure, layer_edge h hc]
    exact bern
  -- The vacuum velocity comes from a moving point on the edge;
  -- transfer this directional derivative to layer coordinates.
  let v : AsymptoticVector3 := ![z, θ, 0]
  have e : dirDerivWithin univ ((1, 0), v) (layer.place cyl) s = φ.vel s.1.1 (layer.place cyl s) := by
    have hs := (watch.open_strip wide.isOpen_dom).mem_nhds h
    rw [layer_edge h hc]
    refine Eq.trans ?_ d.eqn
    apply (hasDerivAt_dirDerivWithin_line (unroll.place.regAt hs).diff _).unique
    refine (hasDerivAt_dirDerivWithin_line d.reg.diff _).congr_of_eventuallyEq ?_
    filter_upwards [tendsto_line s ((1, 0), v) hs] with t ht
    exact layer_edge ht (by simp [v, hc])
  refine ⟨layer.v s - v, by simp [layer_flat h hc, v], ?_⟩
  rw [← e, Film.D]
  unfold dirDerivWithin
  rw [← map_sub, Prod.mk_sub_mk, sub_self]

end

public theorem buildCylinder :
    WStep (BookLaw BookProbe ExteriorPotential.API PhysicalExtension.Laws) (: Cylinder) := by
  refine Filter.Eventually.of_forall ?_
  intros
  have ext (i) : ∃ φ, Serves i φ := PhysicalExtension.extension (BookLaw.side i)
  choose φ h using ext
  obtain ⟨F, flow⟩ := current
  constructor
  refine ⟨{
    f := layer
    φ := φ
    F := F
    flow := flow
    surface := unroll.surface
    place := unroll.place
    narrow := layer_narrow
    increasing := unroll.increasing
    periodic := layer_periodic
    motion := fun _ => layer_motion
    launch := fun _ => layer_launch
    vac := fun i => (h i).toHarmonicOnSide
    boundary := fun _ hs i hc => boundary hs hc (h i)
  }, ?_⟩
  intro t ht j
  have htime : t ∈ timeTile.dom :=
    Time.abs_le_mem (by rw [abs_of_nonneg ht.1]; exact ht.2)
  exact ((h .inner).read_bore rfl htime j).trans (BookProbe.read j t ht)

end HarmonicTransfer.PacketReadout

end

end OAI.MathematicalPhysics.NavierStokes
