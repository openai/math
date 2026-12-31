module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseVista
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Construction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Eternal influence through to the gate in actual runs

Sparks are endpoints on the floor of strict signals from **some**
past pin seam. They are
in the reference eternal influence, and persist into the actual runs:
the signal starts on an ancient causal chain that comes along (the actual
chain even has timelike steps). The density lemma gives enough sparks for
lower semicontinuity; the deck tests control the cap and floor edges.

Together with `Transport`, this gives convergence including both bounds
for the gate trace, despite the infinite history in its definition.

Finally we identify these actual influence sets with actual workspace
paint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Middle SmoothBranching.Lor SmoothBranching.Attach SmoothBranching.Glue SmoothBranching.Merger
open scoped Topology Matrix.Norms.Elementwise

open SmoothBranching.Crease (pinTime Orbital)

variable {g : Met} {x : V 3}

/-! ## Chains produce eternal influence -/

lemma floor_of_cofinal [PathTheory]
    (h : ∀ t : ℝ, ∃ p : V 4, p 0 < t ∧ (ofSlice g).Causal eCoords p (tx 0 x)) :
    x ∈ floorSet g := by
  intro t ht
  obtain ⟨p, hp, c, hc, m, rfl, eq⟩ := h t
  have top : t < (c 1 : V 4) 0 := by rw [eq]; simpa
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo zero_le_one
    ((continuous_apply 0).comp_continuousOn hc.continuousOn) ⟨hp, top⟩
  rw [← eq]
  exact ⟨_, hs', hc.causal_of_le m hs.2.le (Icc_subset_Icc hs.1.le le_rfl)⟩

local notation "Tube" g:max => Geometry.Tube g rim stop (Iic 0)

lemma floor_of_chain [PathTheory] {T : ℝ} {z : ℕ → V 3} {k : ℕ}
    (tube : Tube g) (pos : 0 < T)
    (step : ∀ l, (ofSlice g).Causal eCoords
      (tx (pinTime T (l + 1)) (z (l + 1))) (tx (pinTime T l) (z l)))
    (j : (ofSlice g).Chron eCoords (tx (pinTime T k) (z k)) (tx 0 x)) :
    x ∈ floorSet g := by
  refine floor_of_cofinal fun t => ?_
  obtain ⟨l, hl, lt⟩ := ((eventually_ge_atTop k).and
    ((Crease.tendsto_pinTime pos).eventually (eventually_lt_atBot t))).exists
  refine ⟨tx (pinTime T l) (z l), ?_, ?_⟩
  · rwa [tx_zero]
  clear lt
  induction l, hl using Nat.le_induction with
  | base => exact j.causal tube.good
  | succ l _ ih => exact (step l).trans ih

/-! ## Reference sparks fill the floor influence densely -/

open SmoothBranching.BaseStation SmoothBranching.Middle.Deck
open SmoothBranching.ECore (src)

section Reference

variable [BaseStation]

lemma floor_eq : floorSet e = floorSet BaseStation.ge := by
  simp only [floorSet, Crease.Through.same.causal_rel]

lemma reach_eq [Deck] : reach e ref ref.gm = reach BaseStation.ge ref ref.gm := by
  unfold reach; rw [floor_eq]

lemma gate_eq [Deck] : refGate = gate BaseStation.ge ref ref.gm := by
  unfold refGate gate; rw [reach_eq]

lemma ref_tube [Bus] : Tube BaseStation.ge :=
  Crease.Through.tube.mono (subset_univ _)

variable [ECore]

/-- Strict signals to the floor from a pin seam. -/
def sparks : Set (V 3) :=
  {x | ∃ k, (ofSlice e).Chron eCoords (tx (pinTime P k) (src 0)) (tx 0 x)}

variable [BaseOK]

lemma sparks_sub [Bus] [Orbital] [PathTheory] :
    sparks ⊆ floorSet BaseStation.ge := by
  rintro x ⟨k, j⟩
  rw [← Crease.Through.same.chron] at j
  refine floor_of_chain (z := fun _ => src 0) ref_tube BaseOK.P_pos (fun l => ?_) j
  have eq (n : ℕ) : src (pinTime P n) = src 0 := by
    simpa [pinTime, nsmul_eq_mul] using (Orbital.periodic.nsmul n).neg 0
  have le : pinTime P (l + 1) ≤ pinTime P l := by
    rw [Crease.pinTime_succ]
    exact add_le_of_nonpos_right (neg_nonpos.mpr BaseOK.P_pos.le)
  have c := Orbital.causal _ _ le
  rw [eq, eq] at c
  refine c.restrict fun _ _ h => ⟨?_, h.left_mem.2⟩
  have lt := h.temporal_le Crease.Through.tube.temporal
  rw [tx_zero] at lt
  exact lt.trans (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le))

variable [Deck] [DeckTests]

lemma probe : ∃ w k m, pinTime P k < 0 ∧ Probe e ref.gm ref w (pinTime P k) m 1 (src 0) := by
  obtain ⟨w, -, safe⟩ := DeckTests.safe
  obtain ⟨k, hk, m, h⟩ := ((eventually_gt_atTop 0).and (safe 1 zero_lt_one)).exists
  rw [neg_mul] at h
  exact ⟨w, k, m, neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr hk) BaseOK.P_pos), h⟩

lemma high (hx : x ∈ floorSet BaseStation.ge) : 0.135 < rad x := by
  rw [← floor_eq] at hx
  obtain ⟨_, _, _, h, test⟩ := probe
  obtain ⟨_, hp, c⟩ := hx _ h
  exact test.early hp c

variable [Bus] [Orbital] [Target]

lemma sparks_dense [Setup] [SetupOK] [Placement] [CreaseCase] [DenseAPI] :
    floorSet BaseStation.ge ⊆ closure sparks := by
  intro x hx
  rcases (floor_annulus hx).2.eq_or_lt with hs | hs
  · obtain ⟨_, k, _, -, test⟩ := probe
    have mem : tx 0 x ∈ eCoords := tx_mem_eCoords.mpr ⟨le_rfl, floor_annulus hx⟩
    exact subset_closure ⟨k, test.high mem (by simp) (by norm_num [sp_tx, hs, stop])⟩
  have hi : x ∈ interior annulus := by
    have lo : rim < rad x := lt_trans (by norm_num [rim]) (high hx)
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_rad.tendsto x) (Icc_mem_nhds lo hs))
  obtain ⟨z, tan, src_eq⟩ := Placement.extended
  rw [SetupOK.proper.full CreaseCase.branch] at tan
  have first : src 0 = z.1 := by
    rw [← Orbital.periodic 0, zero_add, src_eq, tan.fixed]
  rw [← floor_eq] at hx
  refine mem_closure_iff_nhds.mpr fun _ hu => ?_
  obtain ⟨y, hy, k, -, j⟩ := DenseAPI.dense Bus.etube BaseOK.period_e BaseOK.P_pos tan hx hi hu
  rw [neg_mul, ← first] at j
  exact ⟨y, hy, k, j⟩

variable [DeckOK] [RestMass] [DeckStatic]
  [ReferenceAPI] [PathTheory]

lemma ready : Ready BaseStation.ge ref ref.gm where
  tube := ref_tube
  kit := Crease.Through.of_ref (DeckOK.geom.of_le (by omega) (by decide)) DeckStatic.tail
  tail := ⟨_, DeckStatic.tail⟩
  top z hz := by
    have h : tx 1 z ∈ ref.hold := Crease.Through.hold_tx.mpr ⟨⟨zero_le_one, le_rfl⟩, hz.le⟩
    obtain ⟨_, k, _, -, test⟩ := probe
    obtain ⟨x, hx, j⟩ := test.side h (by rwa [sp_tx])
    refine ⟨x, sparks_sub ⟨k, hx⟩, j.resolve_left (fun eq => ?_)⟩
    simpa using congrArg (fun p => p 0) eq

public theorem reference [Geometry.TubeAPI] : Reference where
  valid := gate_eq.symm ▸ ready.valid
  compact := reach_eq.symm ▸ ready.compact

end Reference

/-! ## Transfer to runs -/

lemma persists [BaseStation] [BaseOK] [Bus] [ECore] [PathTheory] [Geometry.TubeAPI]
    {E : ℕ → Met} (tubes : ∀ᶠ n in atTop, Tube (E n))
    (lim : TendstoLocallyUniformlyOn E BaseStation.ge atTop eCoords)
    (guide : Crease.Guide.HasChain annulus P (src 0) E)
    (hx : x ∈ sparks) :
    ∀ᶠ n in atTop, x ∈ floorSet (E n) := by
  obtain ⟨k, j⟩ := hx
  rw [← Crease.Through.same.chron] at j
  -- The signal persists from all sufficiently close chain starters.
  let l : Filter (ℕ × V 3) := atTop ×ˢ 𝓝 (src 0)
  let f (y : V 3) := tx (pinTime P k) y
  have cf : Continuous f := continuous_const.tx continuous_id
  have ty : Tendsto (f ∘ Prod.snd) l (𝓝 (f (src 0))) :=
    (cf.tendsto _).comp tendsto_snd
  have ev := ref_tube.chron_limit ordConnected_Iic (reindex tendsto_fst lim)
    j ty tendsto_const_nhds
  obtain ⟨_, ens, U, hu, send⟩ := eventually_prod_iff.mp ev
  have chain := guide eCoords (fun _ ht _ hz => tx_mem_eCoords.mpr ⟨ht, hz⟩) U hu
  filter_upwards [tubes, ens, chain] with n tube en chain
  obtain ⟨z, step⟩ := chain
  exact floor_of_chain (z := z) (k := k) tube BaseOK.P_pos
    (fun l => (step l).2.causal tube.good)
    (send en (step k).1 (step k).2.right_mem j.right_mem)

open scoped SmoothBranching.Assembly.Target SmoothBranching.Assembly.Merger in
public theorem sequence
    [BaseStation] [Run] [BaseOK] [Stride] [IField] [ITracks] [EField] [ETracks]
    [Bus] [Network] [ECore] [Orbital] [PinChoice] [PinArcs]
    [Setup] [SetupOK] [Placement] [CreaseCase]
    [Deck] [DeckTests] [DeckOK] [RestMass] [DeckStatic]
    [Mids] [MidsOK]
    [PathTheory] [PushAPI] [Geometry.TubeAPI] [ReferenceAPI] [DenseAPI] :
    Sequence := by
  have lim : TendstoLocallyUniformlyOn Chambers.ge BaseStation.ge atTop eCoords :=
    TendsCOn.tendstoLocallyUniformlyOn (n := order Run.r) fun p _ => ETracks.local p
  have tubes : ∀ᶠ n in atTop, Tube (Chambers.ge n) :=
    Network.tubes.mono fun _ h => h.2.mono (subset_univ _)
  obtain ⟨_, _, k⟩ := ready.kit
  obtain ⟨_, _, glim, kits⟩ :=
    Crease.Through.of_runs k.ok (MidsOK.runs.of_le (by omega)) tendsto_id
  have h : Approximates BaseStation.ge ref ref.gm atTop Chambers.ge Mids.gm := {
    toReady := ready
    tubes := tubes
    lim := lim
    kits := ⟨_, _, kits, glim⟩
    dense := sparks_dense.trans (closure_mono fun _ => persists tubes lim Crease.guide) }
  refine ⟨h.valid, ?_, ?_, ?_⟩
  · exact h.upper_floor {x | 0.135 < rad x} (isOpen_lt continuous_const continuous_rad)
      (fun _ => high)
  · rw [gate_eq]; exact h.converges
  · rw [reach_eq]; exact h.upper_reach

/-! ## Identification on the glued workspace

For a painted point, `paint_prefix` gives a painted ancestor in
E (itself already influenced from the infinite past). We track it
through the closed seams; compare the finite test.
-/

section Survey

variable (v : Crease.Survey)
  (hi : ∀ x ∈ floorSet v.ge, 0.135 < rad x)

lemma exit_mem (hx : x ∈ floorSet v.ge) : tx 0 x ∈ eCoords :=
  tx_mem_eCoords.mpr ⟨le_rfl, floor_annulus hx⟩

lemma foot_mem (hx : x ∈ floorSet v.ge) : tx 0 (invert x) ∈ v.C.mid.W :=
  v.C.start_maps (v.foot_mem (exit_mem v hx))

include hi

lemma seam (hx : x ∈ floorSet v.ge) :
    v.w.ec.symm (tx 0 x) = v.r.mid (tx 0 (invert x)) :=
  v.foot (exit_mem v hx) (Crease.Survey.high_of_radius (hi _ hx).le)

variable [PathTheory]

lemma foot_paint (hx : x ∈ floorSet v.ge) :
    v.r.mid (tx 0 (invert x)) ∈ v.w.paint := by
  rw [← seam v hi hx]
  intro t
  obtain ⟨s, hs⟩ := exists_lt (min t 0)
  obtain ⟨p, hp, c⟩ := hx _ (lt_min_iff.mp hs).2
  refine ⟨v.w.ec.symm p, v.ebox.mapsTo_symm c.left_mem, ?_, ?_⟩
  · rw [Workspace.t, v.ebox.right_inv c.left_mem, hp]
    exact (lt_min_iff.mp hs).1
  · rw [← v.good.same.causal_rel]
    exact (v.matchE.causal_symm v.ebox c).mono v.good.e_W

variable [LowerAPI] [LimitAPI]

/-- If painted beyond E, there is a path from a painted floor foot. -/
lemma passage {i : Glue.Stage} (lt : .slab < i) {y : v.w.N}
    (hy : y ∈ (v.chain.tile i).W) (h : y ∈ v.w.paint) :
    ∃ x ∈ floorSet v.ge, v.w.h.Causal v.w.W (v.r.mid (tx 0 (invert x))) y := by
  obtain ⟨s, hs⟩ := exists_lt (min 0 (v.w.clockC y))
  obtain ⟨hs, le⟩ := lt_min_iff.mp hs
  obtain ⟨_, he, -, h, c⟩ := v.good.paint_prefix h hs le.le
  obtain ⟨x, ae, b, d⟩ := v.pass_floor lt he hy c
  have hx : x ∈ floorSet v.ge := by
    refine floor_of_cofinal fun t => ?_
    obtain ⟨q, hq, tq, c⟩ := v.w.paint_future h b t
    have mem := v.ebox.mapsTo_symm ae.right_mem
    have f := v.matchE.causal v.ebox (v.good.same.causal_rel.symm ▸
      v.chain_ok.within_tile (i := .slab) c hq mem)
    rw [v.ebox.right_inv ae.right_mem] at f
    exact ⟨_, tq, f⟩
  rw [seam v hi hx] at d
  exact ⟨x, hx, d⟩

lemma mid_iff (p) (hp : p ∈ v.B.hold) :
    v.r.mid p ∈ v.w.paint ↔ p ∈ reach v.ge v.B v.c.m := by
  constructor
  · intro h
    obtain ⟨x, hx, c⟩ := passage v hi (i := .inner) (by decide) ⟨p, hp, rfl⟩ h
    have hf := foot_mem v hx
    exact ⟨x, hx, v.ok.placed.mid.causal_of hf hp
      (v.chain_ok.within_tile (i := .inner) c ⟨_, hf, rfl⟩ ⟨_, hp, rfl⟩)⟩
  · rintro ⟨x, hx, c⟩
    exact v.w.paint_future (foot_paint v hi hx)
      (v.ok.placed.mid.iso.map_causal' v.ok.placed.mid.source v.mid_mem c)

lemma far_iff (p) (hp : p ∈ v.C.far.W) :
    v.r.far p ∈ v.w.paint ↔
      ∃ z ∈ gate v.ge v.B v.c.m,
        (Far.farLor v.C.h).Causal v.C.far.W (tx v.C.G z) p := by
  have same : (Far.farLor v.C.h).Causal = v.C.farTab.h.Causal :=
    (Far.tab_same v.ok.canopy.G_pos v.ok.canopy.len_pos).causal_rel.symm
  rw [same]
  constructor
  · intro h
    obtain ⟨x, hx, c⟩ := passage v hi (i := .outer) (by decide) ⟨_, hp, rfl⟩ h
    obtain ⟨z, b, far, -⟩ := v.pass_gate (foot_mem v hx) hp c
    exact ⟨_, ⟨z, ⟨x, hx, b⟩, rfl⟩, far⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, c⟩
    have mem := reach_hold hz
    have mid := (mid_iff v hi _ mem).mpr hz
    have exit : tx 1 z ∈ v.C.mid.exit := ⟨rfl, mem.2⟩
    rw [v.ok.placed.match_eq exit, v.bridge exit] at mid
    exact v.w.paint_future mid
      (v.ok.placed.far.iso.map_causal' v.ok.placed.far.source v.far_mem c)

end Survey

attribute [local instance] Crease.rear fixedLabels fixedTrims makeWorlds

public theorem matchAPI [BaseStation] [Run] [Chambers] [Deck] [Mids] [Sequence]
    [Fars] [Layouts] [LayoutsOK] [Crease.OuterWalls]
    [PathTheory] [LowerAPI] [LimitAPI] :
    Match := by
  refine And.elim Match.mk (eventually_and.mp ?_)
  filter_upwards [Sequence.high, LayoutsOK.ok, Crease.OuterWalls.walls] with n hi ok walls
  let v : Crease.Survey := ⟨ref, Layouts.L n, _, _, _, canopy n, _, ok, walls.1⟩
  exact ⟨mid_iff v hi, far_iff v hi⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance]
  BlackHoleFormation.Joint.Paint.reference BlackHoleFormation.Joint.Paint.sequence BlackHoleFormation.Joint.Paint.matchAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint
