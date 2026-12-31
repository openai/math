module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelLower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Clock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.TrueSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso

/-!
# Final causal assembly

Produce the workspace, with its crossings, sweeps, connectivity and
regularity propagation, by checking that the tiles fit together.
We also source the past tile (in the asymptotically flat case) from the
maximal globally hyperbolic development and transfer the data from there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section

open Set Filter
open scoped ContDiff Topology

/-! ## Past piece -/

namespace Lor.Cauchy

variable {M : Mfd 4} {g : Lor M} {S : Set M} (h : g.Cauchy univ S)
  [PathTheory] [LimitAPI] (hg : g.GoodOn univ)
include h hg

theorem closed_past : IsClosed (g.past univ S) := by
  rw [h.past_eq_diff hg isOpen_univ]
  exact isClosed_univ.sdiff (hg.isOpen_chronFuture isOpen_univ)

theorem closed_future : IsClosed (g.future univ S) := by
  rw [h.future_eq_diff hg isOpen_univ]
  exact isClosed_univ.sdiff (hg.isOpen_chronPast isOpen_univ)

theorem no_ray_past (p : ℝ → M) : ¬ g.Ray (g.past univ S) p := by
  intro hp
  have hp' : g.Ray univ p :=
    hp.of_closed (subset_univ _) (inter_subset_left.trans (h.closed_past hg).closure_subset)
  obtain ⟨q, hq, he⟩ := hp'.extend hg isOpen_univ
  obtain ⟨t, ht, hf⟩ := ((eventually_ge_atTop 0).and
    (h.acausal.eventually_chronFuture_line
      (h.future_eq_union hg isOpen_univ).subset hq (h.meets hq))).exists
  exact h.acausal.not_mem_chronFuture hg (hp.mapsTo ht) (he ht ▸ hf)

theorem clock_nonpos {t : M → ℝ} {x} (hx : x ∈ S)
    (ht : g.TemporalAt t x) (hz : ∀ᶠ y in 𝓝 x, y ∈ S → t y = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ g.past univ S → t y ≤ 0 := by
  have ev := ht.eventually hg (mem_univ x)
  rw [nhdsWithin_univ] at ev
  obtain ⟨U, sub, ho, xu⟩ := mem_nhds_iff.mp (ev.and hz)
  have hu := hg.mono (subset_univ U)
  have temp : g.TemporalOn t U := fun _ hy => (sub hy).1
  obtain ⟨q, hq⟩ := (hu.frequent_chron (ho.mem_nhds xu)).1.exists
  have qf : q ∈ g.future univ S := ⟨x, hx, (hq.causal hu).mono (subset_univ U)⟩
  filter_upwards [hq.eventually_left hu ho] with y hy yp
  obtain ⟨K, hs, hc, yk, qk⟩ := (hy.causal hu).reverse.connect_past
    (S := {z | g.Causal U y z}) (fun _ c => c.of_reverse)
  obtain ⟨z, zk, zp, zf⟩ := isPreconnected_closed_iff.mp hc _ _
    (h.closed_past hg) (h.closed_future hg)
    (fun a _ => h.past_or_future hg isOpen_univ (mem_univ a)) ⟨y, yk, yp⟩ ⟨q, qk, qf⟩
  obtain ⟨a, ha, haz⟩ := zf
  obtain ⟨b, hb, hzb⟩ := zp
  obtain rfl := h.acausal ha hb haz hzb
  have c : g.Causal U y a := hs zk
  exact (c.temporal_le temp).trans (sub c.right_mem |>.2 ha).le

theorem past_tile :
    (Glue.Tile.fill (g.past univ S) ∅ S).Ok g := by
  refine .of_fill (empty_subset _) (subset_past h.subset) (fun _ hx => hx.elim) ?_ ?_ ?_
  · intro x hx
    exact ⟨_, univ_mem, fun _ c ⟨_, hz, cz⟩ => (h.acausal hx hz c cz).symm⟩
  · rintro _ ⟨⟨_, hz, cz⟩, -⟩
    exact ⟨_, univ_mem, fun _ c => ⟨_, hz, c.trans cz⟩⟩
  · rintro x ⟨hx, hn⟩
    rw [h.past_eq_union hg isOpen_univ] at hx ⊢
    exact after_le (mem_of_superset
      ((hg.isOpen_chronPast isOpen_univ).mem_nhds (hx.resolve_left hn)) subset_union_right)

omit h hg [LimitAPI] [PathTheory] in
theorem connected_past (hs : IsConnected S) : IsConnected (g.past univ S) := by
  obtain ⟨⟨x, hx⟩, hc⟩ := hs
  have sub : S ⊆ g.past univ S := subset_past (subset_univ S)
  refine ⟨⟨x, sub hx⟩, isPreconnected_of_forall x ?_⟩
  rintro y ⟨z, hz, c⟩
  obtain ⟨K, hs, hk, zk, yk⟩ := c.connect_past
    (S := g.past univ S) (fun _ hz' => ⟨z, hz, hz'⟩)
  exact ⟨S ∪ K, union_subset sub hs, .inl hx, .inr yk, .union z hz zk hc hk⟩

end Lor.Cauchy

namespace Glue

namespace Under.Good

variable {u : Under} {d : Data} (h : u.Good d)
include h

theorem region (S) : u.X.Region S = S :=
  Set.ext fun _ => and_iff_left ((h.omega_one _).symm ▸ one_pos)

theorem tile :
    u.tile = Tile.fill (u.X.h.past univ (range u.σ)) ∅ (range u.σ) := by
  rw [Under.tile, h.region, h.past, h.all, image_univ]
  rfl

variable [Lor.PathTheory] [Lor.LimitAPI]

theorem surface : u.X.Surface u.K u.σ u.Z := by
  have emb : Topology.IsClosedEmbedding u.σ :=
    ⟨h.mg.embedding, closure_subset_iff_isClosed.mp
      (fun _ hx => h.mg.cauchy.relClosed h.mg.toGoodOn isOpen_univ ⟨mem_univ _, hx⟩)⟩
  rw [h.all, h.past]
  refine ⟨fun _ _ => Lor.subset_past (subset_univ _) (mem_range_self _),
    fun z _ => (h.dataAt z).cd.of_le (by decide), fun z _ => h.mg.spacelike z, ?_,
    h.mg.embedding.injective.injOn⟩
  intro x _ S hx
  rw [univ_inter, emb.isClosedMap.closure_image_eq_of_continuous emb.continuous] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, mem_univ _, rfl, hz⟩

theorem ok_of_clocks [Lor.PushAPI] {k : ℕ∞ω} (hmin : 30 ≤ k) (hmax : k ≤ ∞)
    (hc : ∀ z, ∃ t, u.X.Clock u.σ z t) : u.Ok 0 k where
  margin := by
    rw [h.past]
    apply Tab.Ok.margin _ (subset_univ _) (h.mg.cauchy.closed_past h.mg.toGoodOn)
    have hh := h.mg.toDev.of_le hmax
    refine ⟨hmin, hmax, fun _ => hh.reg _ (mem_univ _), isOpen_univ, hh.toGoodOn,
      (h.mg.toRegular.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).pushOn, ?_, ?_⟩
    · rw [h.omega]
      exact fun _ _ => cdAt_const
    · rw [h.region, h.phys]
      exact hh.toRicciFlat.einstein
  below := by
    refine ⟨h.surface, fun z hz => ?_⟩
    obtain ⟨t, ht, ev⟩ := hc z
    refine ⟨t, ⟨ht, ev⟩, ?_⟩
    rw [h.past]
    refine h.mg.cauchy.clock_nonpos h.mg.toGoodOn (mem_range_self _) ht ?_
    filter_upwards [h.surface.localize hz ev]
    rintro _ hy ⟨w, rfl⟩
    exact hy w (h.all.symm ▸ mem_univ w) rfl
  tile_ok := h.tile.symm ▸ h.mg.cauchy.past_tile h.mg.toGoodOn
  connected := h.tile.symm ▸
    Lor.Cauchy.connected_past (isConnected_range h.mg.embedding.continuous)
  noRay := h.past.symm ▸ h.mg.cauchy.no_ray_past h.mg.toGoodOn
  closed := h.all.symm ▸ isClosed_univ
  wide := h.all.symm ▸ fun _ _ => univ_mem

end Under.Good

public theorem makeUnderAPI [Cau.DevSeed] [Cau.CBG]
    [Lor.PathTheory] [Lor.LimitAPI] [Lor.PushAPI] [ClockAPI] :
    UnderAPI where
  exists_good hd := by
    obtain ⟨N, g, σ, h, hd⟩ := hd.exists_mg
    exact ⟨⟨⟨N, g, 1⟩, g.past univ (range σ), σ, univ⟩, rfl, rfl, h, hd, rfl⟩
  ok h _ hl hu := h.ok_of_clocks hl hu fun z => ClockAPI.exists_clock
    ((h.dataAt z).cd.of_le (by decide)) (h.mg.spacelike z) (h.mg.good _ (mem_univ _))

end Glue

namespace World.Workspace.Frame

variable {w : Workspace}

theorem isOpen_smooth : IsOpen {x | w.Smooth x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U, hx, hg⟩
  exact mem_of_superset (hg.isOpen.mem_nhds hx) fun _ hy => ⟨U, hy, hg⟩

/-- Lift smoothness from sharp fold feet (cf. Am2.2). If smoothness fails,
there is an earliest failure in the upper part; it cannot lie on the fold;
true smoothness propagates there, so smoothness would too. -/
theorem lift_smooth [Lor.PathTheory] [Lor.LimitAPI] [PDE.RegularityPropagation]
    (h : w.Frame) (hv : w.g.RicciFlat 40 w.P)
    (hp : w.h.PastSet w.Upper w.P)
    (hs : ∀ x ∈ w.P \ w.E, w.g.TrueSmooth x → w.Smooth x)
    {y} (hy : y ∈ w.P ∩ w.Upper)
    (feet : ∀ ⦃x⦄, w.fold x = 0 → w.h.Causal w.P x y → w.Smooth x) :
    w.Smooth y := by
  by_contra hn
  obtain ⟨x, hnx, cxy, min⟩ := (h.good.mono (subset_univ _)).exists_earliest
    h.closed_upper.isLocallyClosed hy.2 (fun γ hγ he => h.upper_reverse γ hγ (he.symm ▸ hy.1))
    (isOpen_smooth (w := w)).isClosed_compl hn
  have c := hp.causal cxy hy.1
  have hx : 0 < w.fold x := lt_of_le_of_ne cxy.left_mem.2 fun e => hnx (feet e.symm c)
  have pw : w.P ⊆ w.W := h.PD.trans h.DW
  have ho := (h.fold_cut.continuousOn.mono pw).isOpen_inter_preimage hv.isOpen (isOpen_Ioi (a := 0))
  refine hnx (hs x ⟨c.left_mem, fun he => hx.not_ge (h.fold_of_E he)⟩
    (PDE.RegularityPropagation.trueSmooth_of_past
      (hv.mono ho inter_subset_left) ⟨c.left_mem, hx⟩ ?_))
  intro z cz ne
  rw [h.same.causal_rel] at cz
  have czu : w.h.Causal w.Upper z x :=
    cz.mono fun _ hu => ⟨pw hu.1, le_of_lt hu.2⟩
  obtain ⟨_, hz, hg⟩ : w.Smooth z := by_contra fun hz' => ne (min z hz' czu)
  exact hg.trueSmooth hz

end World.Workspace.Frame

namespace Glue.Under.Good

/-! ### Copy of the past half -/

variable {u : Under} {d : Data} (hg : u.Good d) {Y : Tab} {k : ℕ∞ω}
  {e : OpenPartialHomeomorph u.X.N Y.N} (he : u.X.Patch Y k u.K e)
include hg

theorem mem_K (z) : u.σ z ∈ u.K :=
  hg.past.symm ▸ Lor.subset_past (subset_univ _) (mem_range_self z)

include he

theorem iso : u.X.h.LocalIso Y.g k e.source e.target e :=
  hg.phys ▸ he.phys.toLocalIso

theorem embedding : Topology.IsEmbedding (e ∘ u.σ) := by
  let f : V 3 → e.source := fun z => ⟨u.σ z, he.source (hg.mem_K z)⟩
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hg.mg.embedding
  exact Topology.IsEmbedding.subtypeVal.comp
    (e.toHomeomorphSourceTarget.isEmbedding.comp hf)

theorem pastMax (hk : 1 ≤ k) (hd : Y.g.data (e ∘ u.σ) = d)
    (M) (ho : IsOpen M) (hs : e '' u.K ⊆ M) : Y.g.PastMax M (e ∘ u.σ) := by
  refine ⟨_, _, _, _, _, _, hg.mg, hg.data.trans hd.symm, ?_, subset_univ _,
    ((((hg.iso he).of_le hk).restrict
      (e.continuousOn.isOpen_inter_preimage e.open_source ho) inter_subset_left).maps
      (fun _ hx => hx.2)), rfl⟩
  rw [← hg.past]
  exact fun _ hx => ⟨he.source hx, hs ⟨_, hx, rfl⟩⟩

theorem smooth_mark [CurvatureAPI] (hk : 1 ≤ k)
    (hs : ∀ x ∈ e '' u.K, ∃ M, x ∈ M ∧ Y.g.Regular ∞ M) :
    CdOn (flat 3) Y.N ∞ (e ∘ u.σ) univ := by
  rw [cdOn_univ]
  intro z
  obtain ⟨M, hz, hm⟩ := hs _ ⟨_, hg.mem_K z, rfl⟩
  have ho := e.continuousOn.isOpen_inter_preimage e.open_source hm.isOpen
  have hi :=
    ((((hg.iso he).of_le hk).restrict ho inter_subset_left).maps (fun _ hx => hx.2)).upgrade
    (by decide) (hg.mg.toRegular.mono ho (subset_univ _)) hm
  exact ((hi.cdAt ⟨he.source (hg.mem_K z), hz⟩).of_le le_self_add).comp
    z (hg.mg.cd.cdAt (by simp))

end Glue.Under.Good
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeUnderAPI

end

@[expose] public section
noncomputable section
namespace Glue
open Set World World.Panel
open scoped ContDiff

/-- Layout with two further tiles, attached along the rounded fold.
Either outer can be empty or we can use both tiles for the middle
and far pieces respectively. -/
structure Outline (u : Under) (Y : Tab) extends BaseLayout u Y where
  inner : Tile Y.N
  outer : Tile Y.N

/-- Tiles of the final assembly, in traversal order. -/
inductive Stage
  | past | core | slab | bump | inner | outer
  deriving DecidableEq

namespace Stage

def idx (s : Stage) : Fin 6 := ⟨s.ctorIdx, by cases s <;> decide⟩

theorem injective : Function.Injective idx := by
  intro a b
  cases a <;> cases b <;> decide

instance : LinearOrder Stage := LinearOrder.lift' _ injective

instance : Finite Stage := Finite.of_injective _ injective

theorem exists_iff {P : Stage → Prop} :
    (∃ i, P i) ↔ P past ∨ P core ∨ P slab ∨ P bump ∨ P inner ∨ P outer := by
  constructor
  · rintro ⟨i, hi⟩; cases i <;> simp only [hi, true_or, or_true]
  · rintro (h|h|h|h|h|h) <;> exact ⟨_, h⟩

end Stage

namespace Outline

variable {u : Under} {Y : Tab} (L : Outline u Y)

def pastTile : Tile Y.N := u.tile.image L.e

def chain (s : Trim) : TileChain Y.N Stage where
  tile
    | .past => L.pastTile
    | .core => L.iTile
    | .slab => L.eTile s
    | .bump => L.bTile
    | .inner => L.inner
    | .outer => L.outer

/-- Cut after the past, I, and E tiles. -/
def world (s : Trim) : Workspace where
  N := Y.N
  g := Y.g
  h := Y.h
  W := (L.chain s).W
  D := (L.chain s).D
  P := (L.chain s).P
  start := (L.chain s).cut .past
  ring := (L.chain s).cut .core
  fold := (L.chain s).cut .slab
  σ := L.σ ∘ u.clip
  I := L.iTile.W
  E := (L.eTile s).W
  ann := s.ann
  ic := L.ic
  ec := L.ec

/-- The two further tiles and their overlaps. -/
structure Ok (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) : Prop
    extends base : L.toBaseLayout.Ok Λ k gi ge s where
  inner_ok : L.inner.Ok Y.h
  inner_closed : IsClosed L.inner.W
  inner_P : L.inner.P = Y.Region L.inner.D
  inner_entry : L.inner.entry = L.mark '' topics u s.ann
  seam : L.kernel s ∩ L.inner.W = L.mark '' topics u s.ann
  seam_D : ∀ z ∈ topics u s.ann, L.mark z ∈ L.inner.D ↔ z ∈ labels s.phys
  inner_exit : L.inner.exit = L.outer.entry
  outer_ok : L.outer.Ok Y.h
  outer_closed : IsClosed L.outer.W
  outer_P : L.outer.P = Y.Region L.outer.D
  disjoint : Disjoint (L.kernel s) L.outer.W
  outer_entry : L.outer.entry = L.inner.W ∩ L.outer.W
  outer_D : ∀ x ∈ L.outer.entry, x ∈ L.inner.D ↔ x ∈ L.outer.D
  outer_exit : L.outer.exit = ∅

/-- Flat-at-infinity version, with an outgoing ideal face. -/
structure Flat (k : ℕ∞ω) (gi ge : Metric) (s : Trim) (d : Data) : Prop
    extends outline : L.Ok 0 k gi ge s where
  under_good : u.Good d
  inner_sweep : L.inner.Sweep Y.h
  outer_sweep : L.outer.Sweep Y.h
  inner_full : L.inner.Full Y.h
  outer_full : L.outer.Full Y.h

/-- Reflecting version; no outgoing assumption on the ideal face. -/
structure Reflect (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) : Prop
    extends outline : L.Ok Λ k gi ge s where
  inner_reach : L.inner.Reach
  outer_reach : L.outer.Reach
  inner_sweep : L.inner.StrongSweep Y.h
  outer_sweep : L.outer.StrongSweep Y.h

theorem W_eq (s) :
    (L.world s).W = L.past ∪ (L.iTile.W ∪ ((L.eTile s).W ∪
      (L.bTile.W ∪ (L.inner.W ∪ L.outer.W)))) :=
  Set.ext fun _ => Stage.exists_iff

theorem D_eq (s) :
    (L.world s).D = L.past ∪ (L.iTile.D ∪ ((L.eTile s).D ∪
      (L.bTile.D ∪ (L.inner.D ∪ L.outer.D)))) :=
  Set.ext fun _ => Stage.exists_iff

theorem P_eq (s) :
    (L.world s).P = L.pastTile.P ∪ (L.iTile.P ∪ ((L.eTile s).P ∪
      (L.bTile.P ∪ (L.inner.P ∪ L.outer.P)))) :=
  Set.ext fun _ => Stage.exists_iff

end Outline

namespace Tile

def empty {M : Mfd 4} : Tile M := fill ∅ ∅ ∅

theorem ok_empty {M : Mfd 4} (g : Lor M) : empty.Ok g :=
  .of_fill subset_rfl subset_rfl (fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ h => h.1.elim) (fun _ h => h.1.elim)

theorem sweep_empty {M : Mfd 4} (g : Lor M) : empty.StrongSweep g :=
  ⟨fun _ h => h.zero_mem, fun _ h => h.zero_mem⟩

end Tile

namespace Outline

/-! ### Prefixes and suffixes -/

variable {u : Under} {Y : Tab} (L : Outline u Y)

private def panel (s : Trim) : Set Y.N := L.b '' core s.ann
private def back : Set Y.N := L.inner.W ∪ L.outer.W
private def top : Set Y.N := L.bTile.W ∪ L.back

variable (s : Trim)

private theorem panel_eq :
    L.panel s = L.iTile.W ∪ ((L.eTile s).W ∪ L.bTile.W) := by
  rw [panel, core, image_union, image_union]
  rfl

private theorem kernel_eq :
    L.kernel s = L.past ∪ (L.iTile.W ∪ ((L.eTile s).W ∪ L.bTile.W)) :=
  L.panel_eq s ▸ (show L.kernel s = L.past ∪ L.panel s from rfl)

private structure Parts : Prop where
  left_p : (L.chain s).part (Iio .past) = ∅
  left_i : (L.chain s).part (Iio .core) = L.past
  left_e : (L.chain s).part (Iio .slab) = L.past ∪ L.iTile.W
  left_b : (L.chain s).part (Iio .bump) = L.past ∪ (L.iTile.W ∪ (L.eTile s).W)
  left_in : (L.chain s).part (Iio .inner) = L.kernel s
  left_out : (L.chain s).part (Iio .outer) = L.kernel s ∪ L.inner.W
  right_p : (L.chain s).part (Ioi .past) = L.panel s ∪ L.back
  right_i : (L.chain s).part (Ioi .core) = (L.eTile s).W ∪ L.top
  right_e : (L.chain s).part (Ioi .slab) = L.top
  right_b : (L.chain s).part (Ioi .bump) = L.back
  right_in : (L.chain s).part (Ioi .inner) = L.outer.W
  right_out : (L.chain s).part (Ioi .outer) = ∅

private theorem parts : L.Parts s := by
  constructor <;> apply Set.ext <;> intro x
  all_goals
    simp +decide only [TileChain.part, mem_ofPred, mem_empty_iff_false, Stage.exists_iff, mem_Iio,
      mem_Ioi, kernel_eq, panel_eq, top, back, mem_union, true_and, false_and, or_false, false_or,
      or_assoc] <;> rfl

private theorem past_core (i : Stage) : i ≤ .past ↔ i < .core := by cases i <;> decide

private theorem core_slab (i : Stage) : i ≤ .core ↔ i < .slab := by cases i <;> decide

private theorem through_p : (L.chain s).part (Iic .past) = L.past := by
  rw [show Iic _ = Iio _ from Set.ext past_core, (L.parts s).left_i]

private theorem through_i : (L.chain s).part (Iic .core) = L.past ∪ L.iTile.W := by
  rw [show Iic _ = Iio _ from Set.ext core_slab, (L.parts s).left_e]

variable {L s} {Λ : ℝ} {k : ℕ∞ω} {gi ge : Metric} {x : Y.N} {q : V 4} {z : V 3}

/-! ### Compatibility at seams -/

namespace Ok

variable (h : L.Ok Λ k gi ge s)
include h

private theorem back_iff (hx : x ∈ L.kernel s) :
    x ∈ L.back ↔ x ∈ L.mark '' topics u s.ann := by
  rw [back, mem_union, or_iff_left (disjoint_left.mp h.disjoint hx), ← h.seam,
    mem_inter_iff, and_iff_right hx]

private theorem back_b (hq : q ∈ core s.ann) : L.b q ∈ L.back ↔ roof q = 0 :=
  (h.back_iff (.inr (mem_image_of_mem _ hq))).trans (h.fold_iff hq)

private theorem i_b (hq : q ∈ core s.ann) : L.b q ∈ L.iTile.W ↔ radius q ≤ 0 :=
  (h.inj.mem_image_iff (i_core _) hq).trans (h.trim.extent.i_mem hq)

private theorem e_b (hq : q ∈ core s.ann) :
    L.b q ∈ (L.eTile s).W ↔ time q ≤ 0 ∧ 0 ≤ radius q :=
  (h.inj.mem_image_iff (s₁ := switch ⁻¹' s.ann) (fun _ => core_of_switch) hq).trans
    (h.trim.extent.switch_mem hq)

private theorem top_b (hq : q ∈ core s.ann) : L.b q ∈ L.top ↔ 0 ≤ time q :=
  (or_congr (h.inj.mem_image_iff (bump_core _) hq) (h.back_b hq)).trans
    (h.trim.extent.bump_or_roof hq)

/-! Tile faces are the indicated sign tests within their tiles. -/

private theorem face {S : Set (V 4)} (hq : q ∈ S) (hs : S ⊆ core s.ann) (P : V 4 → Prop) :
    L.b q ∈ L.b '' {a ∈ S | P a} ↔ P q :=
  (h.inj.mem_image_iff (inter_subset_left.trans hs) (hs hq)).trans (and_iff_right hq)

private theorem faces_i (hq : q ∈ iCoords) :
    (L.b q ∈ L.iTile.entry ↔ tau q = 0) ∧ (L.b q ∈ L.iTile.exit ↔ radius q = 0) :=
  ⟨h.face hq (i_core _) (fun a => tau a = 0), h.face hq (i_core _) (fun a => radius a = 0)⟩

private theorem faces_e (hq : q ∈ switch ⁻¹' s.ann) :
    (L.b q ∈ (L.eTile s).entry ↔ radius q = 0) ∧
      (L.b q ∈ (L.eTile s).exit ↔ time q = 0) :=
  ⟨h.face hq (fun _ => core_of_switch) (fun a => radius a = 0),
    h.face hq (fun _ => core_of_switch) (fun a => time a = 0)⟩

private theorem faces_b (hq : q ∈ bump) :
    (L.b q ∈ L.bTile.entry ↔ tau q = 0 ∨ time q = 0) ∧
      (L.b q ∈ L.bTile.exit ↔ roof q = 0) :=
  ⟨h.face hq (bump_core _) (fun a => tau a = 0 ∨ time a = 0),
    h.face hq (bump_core _) (fun a => roof a = 0)⟩

omit h in
private def Aligned (L : Outline u Y) (s : Trim) (i : Stage) : Prop :=
  ∀ x ∈ ((L.chain s).tile i).W,
    (x ∈ ((L.chain s).tile i).entry ↔ x ∈ (L.chain s).part (Iio i)) ∧
    (x ∈ ((L.chain s).tile i).exit ↔ x ∈ (L.chain s).part (Ioi i))

private theorem aligned_i : Aligned L s .core := by
  rintro _ ⟨q, hq, rfl⟩
  have hc := i_core s.ann hq
  have ⟨hu, hr⟩ := i_iff.mp hq
  rw [(L.parts s).left_i, (L.parts s).right_i, mem_union, h.past_iff hc, h.e_b hc, h.top_b hc]
  refine ⟨(h.faces_i hq).1, (h.faces_i hq).2.trans ?_⟩
  constructor
  · exact fun hz => .inl ⟨time_i hq, hz.ge⟩
  · rintro (he|ht)
    · exact hr.antisymm he.2
    · exact hr.antisymm ((add_nonneg hu ht).trans_eq (radius_eq q).symm)

private theorem aligned_e : Aligned L s .slab := by
  rintro _ ⟨q, hq, rfl⟩
  change switch q ∈ s.ann at hq
  have hc := core_of_switch hq
  have ⟨ht, hr⟩ := h.trim.extent.switch_bounds hq
  rw [(L.parts s).left_e, (L.parts s).right_e, mem_union, h.past_iff hc, h.i_b hc, h.top_b hc]
  refine ⟨(h.faces_e hq).1.trans ?_, (h.faces_e hq).2.trans ht.ge_iff_eq.symm⟩
  refine ⟨fun hz => .inr hz.le, fun he => le_antisymm ?_ hr⟩
  rcases he with hu|he
  · rwa [radius_eq, hu, zero_add]
  · exact he

private theorem aligned_b : Aligned L s .bump := by
  rintro _ ⟨q, hq, rfl⟩
  change q ∈ bump at hq
  have hc := bump_core s.ann hq
  have hu := hq.1
  have ht := hq.2.1
  have hr := (add_nonneg hu ht).trans_eq (radius_eq q).symm
  rw [(L.parts s).left_b, (L.parts s).right_b, mem_union, mem_union, h.past_iff hc,
    h.i_b hc, h.e_b hc, h.back_b hc]
  refine ⟨(h.faces_b hq).1.trans (or_congr Iff.rfl ?_), (h.faces_b hq).2⟩
  refine ⟨fun hz => .inr ⟨hz.le, hr⟩, fun he => le_antisymm ?_ ht⟩
  rcases he with hle|he
  · exact (le_add_of_nonneg_left hu).trans ((radius_eq q).symm.trans_le hle)
  · exact he.1

omit h in
private theorem past_exit : L.pastTile.exit = L.σ '' u.Z := image_image _ _ _

omit h in
private theorem outlying (L : Outline u Y) (hz : z ∈ u.Z) (hn : z ∉ baseDisk)
    (ann : Set (V 4)) :
    L.mark z = L.σ z ∧ z ∈ topics u ann :=
  have hr : 1 / 2 < radClock z := lt_of_not_ge hn
  ⟨L.mark_leg (lt_trans (by norm_num) hr), topic_leg hz (le_trans (by norm_num) hr.le)⟩

private theorem aligned_p : Aligned L s .past := by
  intro x hx
  rw [(L.parts s).left_p, (L.parts s).right_p, mem_union, h.back_iff (.inl hx)]
  refine ⟨?_, ?_⟩
  · change x ∈ L.e '' ∅ ↔ _
    rw [image_empty]
  change x ∈ L.pastTile.exit ↔ _
  rw [past_exit]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hd : z ∈ baseDisk
    · exact .inl ((h.σ_panel hz).mpr hd)
    · have ⟨he, ht⟩ := outlying L hz hd s.ann
      exact .inr ⟨z, ht, he⟩
  · have m (hp : x ∈ L.panel s) : x ∈ L.σ '' u.Z :=
      image_mono (fun _ => h.under.mem) (h.past_inter ▸ ⟨hx, hp⟩)
    rintro (hp|⟨z, hz, rfl⟩)
    · exact m hp
    · by_cases hd : z ∈ baseDisk
      · exact m ((h.mark_panel hz).mpr hd)
      · exact ⟨z, hz.2, (outlying L hz.2 hd s.ann).1.symm⟩

private theorem aligned : ∀ i, Aligned L s i
  | .past => h.aligned_p
  | .core => h.aligned_i
  | .slab => h.aligned_e
  | .bump => h.aligned_b
  | .inner => by
    intro x hx
    rw [(L.parts s).left_in, (L.parts s).right_in]
    change (x ∈ L.inner.entry ↔ _) ∧ (x ∈ L.inner.exit ↔ _)
    rw [h.inner_entry, ← h.seam, h.inner_exit, h.outer_entry]
    exact ⟨and_iff_left hx, and_iff_right hx⟩
  | .outer => by
    intro x hx
    rw [(L.parts s).left_out, (L.parts s).right_out, mem_union,
      or_iff_right (disjoint_right.mp h.disjoint hx)]
    change (x ∈ L.outer.entry ↔ _) ∧ (x ∈ L.outer.exit ↔ _)
    rw [h.outer_entry, h.outer_exit]
    exact ⟨and_iff_left hx, .rfl⟩

/-! ### Agreement of domains on tile overlaps -/

private theorem seam_core (hq : q ∈ core s.ann) (hx : L.b q ∈ L.inner.W) :
    L.b q ∈ L.inner.D ↔ q ∈ core s.phys := by
  have roof := (h.back_b hq).mp (.inl hx)
  obtain ⟨z, hz, hd, rfl⟩ := h.trim.extent.roof_label hq roof
  rw [← h.mark_disk hd, h.seam_D z (h.under.topic hz hd), h.trim.mark_phys hz hd]

private theorem e_phys_b (hq : switch q ∈ s.ann) :
    L.b q ∈ (L.eTile s).D ↔ switch q ∈ s.phys :=
  h.inj.mem_image_iff (s₁ := switch ⁻¹' s.phys)
    (fun _ hp => core_of_switch (s.phys_subset hp)) (core_of_switch hq)

private theorem panel_domains (hq : q ∈ core s.ann)
    (i) (hx : L.b q ∈ ((L.chain s).tile i).W) :
    L.b q ∈ ((L.chain s).tile i).D ↔ q ∈ core s.phys := by
  cases i with
  | past =>
    obtain ⟨z, hz, rfl⟩ := h.trim.extent.slice_label hq ((h.past_iff hq).mp hx)
    exact iff_of_true hx (h.trim.phys_extent.slice_mem.mpr hz)
  | core =>
    exact iff_of_true hx (i_core _ ((h.inj.mem_image_iff (i_core _) hq).mp hx))
  | slab =>
    have hp := (h.trim.extent.switch_mem hq).mpr ((h.e_b hq).mp hx)
    exact (h.e_phys_b hp).trans (h.trim.switch_phys hp)
  | bump =>
    exact iff_of_true hx (bump_core _ ((h.inj.mem_image_iff (bump_core _) hq).mp hx))
  | inner => exact h.seam_core hq hx
  | outer => exact (disjoint_right.mp h.disjoint hx (.inr (mem_image_of_mem _ hq))).elim

private theorem seam_past (hp : x ∈ L.past) (hn : x ∉ L.panel s)
    (hx : x ∈ L.inner.W) : x ∈ L.inner.D := by
  obtain ⟨z, hz, rfl⟩ := (h.back_iff (.inl hp)).mp (.inl hx)
  have hd : z ∉ baseDisk := fun h' => hn ((h.mark_panel hz).mpr h')
  exact (h.seam_D z hz).mpr (outlying L hz.2 hd s.phys).2.1

private theorem domains (x : Y.N) :
    ∃ R : Prop, ∀ i, x ∈ ((L.chain s).tile i).W → (x ∈ ((L.chain s).tile i).D ↔ R) := by
  by_cases hp : x ∈ L.panel s
  · obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨_, h.panel_domains hq⟩
  refine ⟨(x ∈ L.inner.W → x ∈ L.inner.D) ∧ (x ∈ L.outer.W → x ∈ L.outer.D), ?_⟩
  have eq (hi : x ∈ L.inner.W) (ho : x ∈ L.outer.W) :=
    h.outer_D x (h.outer_entry.symm ▸ ⟨hi, ho⟩)
  have hn := (L.panel_eq s ▸ hp)
  intro i hx
  cases i with
  | past => exact iff_of_true hx ⟨h.seam_past hx hp,
      fun ho => (disjoint_right.mp h.disjoint ho (.inl hx)).elim⟩
  | core => exact (hn (.inl hx)).elim
  | slab => exact (hn (.inr (.inl hx))).elim
  | bump => exact (hn (.inr (.inr hx))).elim
  | inner => exact ⟨fun hd => ⟨fun _ => hd, fun ho => (eq hx ho).mp hd⟩, fun hy => hy.1 hx⟩
  | outer => exact ⟨fun hd => ⟨fun hi => (eq hi hx).mpr hd, fun _ => hd⟩, fun hy => hy.2 hx⟩

private theorem past_region : L.pastTile.P = Y.Region L.past := by
  have he := h.splice.left
  ext y
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (he.omega a (he.source ha)).symm ▸ hp⟩
  · rintro ⟨⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ⟨ha, (he.omega a (he.source ha)) ▸ hp⟩, rfl⟩

theorem tile_region (i) :
    ((L.chain s).tile i).P = Y.Region ((L.chain s).tile i).D := by
  have unit {S : Set (V 4)} (hs : S ⊆ core s.ann) : L.b '' S = Y.Region (L.b '' S) :=
    Subset.antisymm (fun _ hx => ⟨hx, (h.omega_one (image_mono hs hx)).symm ▸ one_pos⟩)
      (fun _ hx => hx.1)
  cases i with
  | past => exact h.past_region
  | core => exact unit (i_core _)
  | slab => exact unit (S := switch ⁻¹' s.phys) (fun _ hp => core_of_switch (s.phys_subset hp))
  | bump => exact unit (bump_core _)
  | inner => exact h.inner_P
  | outer => exact h.outer_P

theorem region : (L.world s).P = Y.Region (L.world s).D := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    rw [h.tile_region] at hi
    exact ⟨⟨i, hi.1⟩, hi.2⟩
  · rintro ⟨⟨i, hi⟩, hp⟩
    exact ⟨i, (h.tile_region i).symm ▸ ⟨hi, hp⟩⟩

theorem pos (hx : x ∈ (L.world s).P) : 0 < Y.Ω x := (h.region.subset hx).2

/-! ### Chain compatibility -/

private theorem tile_closed : ∀ i, IsClosed ((L.chain s).tile i).W
  | .past => h.closed_past
  | .core => h.closed_i
  | .slab => h.closed_e
  | .bump => h.closed_b
  | .inner => h.inner_closed
  | .outer => h.outer_closed

variable [LowerAPI] [Lor.PathTheory]

private theorem tile_ok : ∀ i, ((L.chain s).tile i).Ok Y.h
  | .past => h.under.tile_ok.image h.splice.left.iso.toLocalIso h.splice.left.source
  | .core => h.tiles.i_ok
  | .slab => h.tiles.e_ok
  | .bump => h.tiles.b_ok
  | .inner => h.inner_ok
  | .outer => h.outer_ok

theorem chain_ok : (L.chain s).Ok Y.h where
  closed := h.tile_closed
  ok := h.tile_ok
  entry i := Set.ext fun x =>
    (and_iff_right_of_imp (fun hx => (h.tile_ok i).entry_W hx)).symm.trans
      (and_congr_right fun hx => (h.aligned i x hx).1)
  exit i := Set.ext fun x =>
    (and_iff_right_of_imp (fun hx => (h.tile_ok i).exit_W hx)).symm.trans
      (and_congr_right fun hx => (h.aligned i x hx).2)
  match_regions := by
    intro i j _ x hi hj
    obtain ⟨_, hm⟩ := h.domains x
    have hd := (hm i hi).trans (hm j hj).symm
    rw [h.tile_region i, h.tile_region j]
    exact ⟨hd, and_congr hd .rfl⟩

theorem past_eq : (L.world s).Past = L.past := by
  rw [← L.through_p s]
  exact Set.ext fun _ =>
    ⟨fun hx => (h.chain_ok.nonpos hx.1).mp hx.2,
     fun hx =>
       have hw := (L.chain s).part_W _ hx
       ⟨hw, (h.chain_ok.nonpos hw).mpr hx⟩⟩

private theorem upper_part : (L.world s).Upper = (L.chain s).part (Ioi .slab) :=
  Set.ext fun _ =>
    ⟨fun hx => (h.chain_ok.nonneg hx.1).mp hx.2,
     fun hx =>
       have hw := (L.chain s).part_W _ hx
       ⟨hw, (h.chain_ok.nonneg hw).mpr hx⟩⟩

theorem upper_eq : (L.world s).Upper = L.bTile.W ∪ (L.inner.W ∪ L.outer.W) :=
  h.upper_part.trans (L.parts s).right_e

theorem e_D (hx : x ∈ (L.world s).E) :
    x ∈ (L.world s).D ↔ x ∈ (L.eTile s).D :=
  h.chain_ok.mem_D (i := .slab) hx

theorem e_P (hx : x ∈ (L.world s).E) :
    x ∈ (L.world s).P ↔ x ∈ (L.eTile s).P :=
  h.chain_ok.mem_P (i := .slab) hx

theorem ec_symm_mem_D {p} (hp : p ∈ s.ann) :
    (L.world s).ec.symm p ∈ (L.world s).D ↔ p ∈ s.phys := by
  change L.ec.symm p ∈ _ ↔ _
  have he : switch (switch p) ∈ s.ann := by rwa [switch_switch]
  rw [h.ec_symm hp, h.e_D ⟨_, he, rfl⟩, h.e_phys_b he, switch_switch]

theorem ec_symm_mem_P {p} (hp : p ∈ s.ann) :
    (L.world s).ec.symm p ∈ (L.world s).P ↔ p ∈ s.phys := by
  have he : (L.world s).ec.symm p ∈ (L.world s).E := h.ebox.mapsTo_symm hp
  exact (h.e_P he).trans ((h.e_D he).symm.trans (h.ec_symm_mem_D hp))

/-! ### Sharp sectors -/

private theorem leg_eq : (L.world s).leg = L.past ∩ L.top :=
  congrArg₂ (· ∩ ·) h.past_eq h.upper_eq

/-- Bypassing I to E lands in the leg as well. -/
private theorem bridge_i :
    (L.chain s).part (Iic .past) ∩ (L.chain s).part (Ioi .core) = (L.world s).leg := by
  rw [L.through_p s, (L.parts s).right_i, h.leg_eq]
  refine Subset.antisymm ?_ (fun _ hx => ⟨hx.1, .inr hx.2⟩)
  rintro _ ⟨hp, ⟨q, hq, rfl⟩|ht⟩
  · change switch q ∈ s.ann at hq
    have hc := core_of_switch hq
    have hr := (h.trim.extent.switch_bounds hq).2
    rw [radius_eq, (h.past_iff hc).mp hp, zero_add] at hr
    exact ⟨hp, (h.top_b hc).mpr hr⟩
  · exact ⟨hp, ht⟩

/-- Bypassing E from I comes from the past as well. -/
private theorem bridge_e :
    (L.chain s).part (Iic .core) ∩ (L.chain s).part (Ioi .slab) = (L.world s).leg := by
  rw [L.through_i s, (L.parts s).right_e, h.leg_eq]
  refine Subset.antisymm ?_ (fun _ hx => ⟨.inl hx.1, hx.2⟩)
  rintro _ ⟨hp|⟨q, hq, rfl⟩, hx⟩
  · exact ⟨hp, hx⟩
  have hc := i_core s.ann hq
  refine ⟨(h.past_iff hc).mpr ?_, hx⟩
  have ⟨hu, hr⟩ := i_iff.mp hq
  rw [radius_eq] at hr
  exact le_antisymm ((le_add_of_nonneg_right ((h.top_b hc).mp hx)).trans hr) hu

private theorem start_zero (hw : x ∈ (L.world s).W) :
    (L.world s).start x = 0 ↔ x ∈ L.σ '' u.Z := by
  change (L.chain s).cut .past x = 0 ↔ _
  rw [← past_exit]
  constructor
  · intro hz
    have hp := (h.chain_ok.nonpos hw).mp hz.le
    rw [L.through_p s] at hp
    exact (h.chain_ok.exit_iff (i := .past) hp).mp hz
  · intro hx
    exact (h.chain_ok.exit_iff ((h.tile_ok .past).exit_W hx)).mpr hx

private theorem range_σ :
    range (L.world s).σ = {x ∈ (L.world s).W | (L.world s).start x = 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz := h.under.clip_mem z
    have hw : L.σ (u.clip z) ∈ (L.world s).W := ⟨.past, h.σ_past hz⟩
    exact ⟨hw, (h.start_zero hw).mpr ⟨_, hz, rfl⟩⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨a, ha, rfl⟩ := (h.start_zero hx).mp hz
    exact ⟨a, congrArg L.σ (Under.clip_eq ha)⟩

private theorem chart_faces_i (hx : x ∈ (L.world s).I) :
    ((L.world s).start x = 0 ↔ L.ic x 0 = 0) ∧
    ((L.world s).ring x = 0 ↔ rad (sp (L.ic x)) = rim) := by
  have he := h.chain_ok.entry_iff past_core hx
  have hf := h.chain_ok.exit_iff (i := .core) hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [show L.ic (L.b q) = q from h.eq (i_core _ hq)]
  exact ⟨he.trans (h.faces_i hq).1, hf.trans ((h.faces_i hq).2.trans radClock_eq_zero)⟩

private theorem chart_faces_e (hx : x ∈ (L.world s).E) :
    ((L.world s).ring x = 0 ↔ rad (sp (L.ec x)) = rim) ∧
    ((L.world s).fold x = 0 ↔ L.ec x 0 = 0) := by
  have he := h.chain_ok.entry_iff core_slab hx
  have hf := h.chain_ok.exit_iff (i := .slab) hx
  obtain ⟨q, hq, rfl⟩ := hx
  change switch q ∈ s.ann at hq
  rw [h.ec_eq (core_of_switch hq), sp_switch]
  exact ⟨he.trans ((h.faces_e hq).1.trans radClock_eq_zero), hf.trans (h.faces_e hq).2⟩

/-! ### Frame -/

theorem einstein : (L.world s).g.Einstein Λ k (L.world s).P :=
  h.ok.einstein.mono (h.chain_ok.open_P h.ok.good) fun _ hx => ⟨mem_univ _, h.pos hx⟩

private theorem connected (hi : L.inner.Reach) (ho : L.outer.Reach) :
    IsConnected (L.world s).P := by
  have hp : u.tile.P ⊆ L.e.source := h.under.tile_ok.PW.trans h.splice.left.source
  refine h.chain_ok.connected .past
    (h.under.connected.image L.e (L.e.continuousOn.mono hp)) (fun j hj => ?_)
  cases j with
  | past => exact (hj rfl).elim
  | core => exact h.tiles.i_reach
  | slab => exact h.tiles.e_reach
  | bump => exact h.tiles.b_reach
  | inner => exact hi
  | outer => exact ho

omit h [LowerAPI] [Lor.PathTheory] in
private theorem last {P : Stage → Prop} (hb : P .bump) (hi : P .inner) (ho : P .outer) :
    ∀ i ∈ Ioi Stage.slab, P i := by
  intro i h
  rw [mem_Ioi] at h
  cases i with
  | past | core | slab => exact False.elim ((by decide : ¬ _) h)
  | bump => exact hb
  | inner => exact hi
  | outer => exact ho

omit [Lor.PathTheory] in
private theorem sweep (hi : L.inner.Sweep Y.h) (ho : L.outer.Sweep Y.h) :
    ∀ i ∈ Ioi Stage.slab, ((L.chain s).tile i).Sweep Y.h :=
  last h.tiles.b_sweep.sweep hi ho

private theorem mkFrame
    (ri : L.inner.Reach) (ro : L.outer.Reach)
    (si : L.inner.Sweep Y.h) (so : L.outer.Sweep Y.h)
    (rev : ∀ γ, Y.h.reverse.Ray (L.world s).Upper γ → γ 0 ∉ (L.world s).P) :
    (L.world s).Frame where
  reg := h.reg
  regular := h.einstein.toRegular.of_le ((by decide : (2:ℕ∞ω) ≤ 30).trans h.ok.min)
  good := h.ok.good
  same := Y.same
  closed_W := h.chain_ok.closed_W
  connected_P := h.connected ri ro
  PD := h.chain_ok.PD
  DW := h.chain_ok.DW
  open_D := h.chain_ok.open_D
  past_D := fun _ hx => ⟨.past, h.past_eq.subset hx⟩
  i_subset := fun _ hx => ⟨.core, hx⟩
  e_phys := fun _ hx => ⟨.slab, (h.e_D hx.1).mp hx.2⟩
  start_cut := h.chain_ok.crossing .past
  ring_cut := h.chain_ok.crossing .core
  fold_cut := h.chain_ok.crossing .slab
  start_neg _ := h.chain_ok.neg (by decide : Stage.past ≤ .core)
  ring_neg _ := h.chain_ok.neg (by decide : Stage.core ≤ .slab)
  ring_pos _ := h.chain_ok.pos (by decide : Stage.past ≤ .core)
  fold_pos _ := h.chain_ok.pos (by decide : Stage.core ≤ .slab)
  range_σ := h.range_σ
  i_union := by
    rw [← h.bridge_i]
    exact Set.ext fun _ => (h.chain_ok.sector past_core).symm
  e_union := by
    rw [← h.bridge_e]
    exact Set.ext fun _ => (h.chain_ok.sector core_slab).symm
  ibox := h.ibox
  ebox := h.ebox
  ann_sub := s.ann_subset
  temporal_τ := h.temporal_τ
  temporal_t := h.temporal_t
  start_i _ hx := (h.chart_faces_i hx).1
  ring_i _ hx := (h.chart_faces_i hx).2
  ring_e _ hx := (h.chart_faces_e hx).1
  fold_e _ hx := (h.chart_faces_e hx).2
  rim_eq _ _ := h.rim_eq
  past_noRay := by
    rw [h.past_eq]
    exact h.splice.left.iso.no_ray_image h.splice.left.source h.under.noRay
  upper_noRay := by
    rw [h.upper_part]
    exact h.chain_ok.no_ray (fun i hi => (h.sweep si so i hi).noRay)
  upper_reverse := rev

end Ok

variable [LowerAPI] [Lor.PathTheory]

namespace Reflect

variable (h : L.Reflect Λ k gi ge s)
include h

theorem no_reverse : ∀ γ, ¬ (L.world s).h.reverse.Ray (L.world s).Upper γ := by
  have hs : ∀ i ∈ Ioi Stage.slab, ((L.chain s).tile i).StrongSweep Y.h :=
    Ok.last h.tiles.b_sweep h.inner_sweep h.outer_sweep
  rw [h.upper_part]
  intro γ hγ
  obtain ⟨i, hi, η, hη, -⟩ := h.chain_ok.reverse_tail hγ
  exact (hs i hi).reverse η hη

theorem frame : (L.world s).Frame :=
  h.mkFrame h.inner_reach h.outer_reach h.inner_sweep.sweep h.outer_sweep.sweep
    (fun γ hγ => (h.no_reverse γ hγ).elim)

end Reflect

namespace Flat

variable {d : Data} (h : L.Flat k gi ge s d)
include h

omit [LowerAPI] [Lor.PathTheory] in
theorem past_P : L.pastTile.P = L.past :=
  congrArg (L.e '' ·) (h.under_good.region u.K)

private theorem past_full : L.pastTile.Full Y.h where
  blocks_P _ hx := (hx.2 (h.past_P.symm ▸ hx.1)).elim
  blocks_D _ hx := (hx.2 hx.1).elim
  prev_all x hx := (h.tile_ok .past).prev x ⟨h.past_P.symm ▸ hx.1, hx.2⟩

/-- Only the rear tile needs an additional hypothesis for full containment
(e.g., we can use the radial barrier there in the crease construction). -/
theorem full_except (i) (hi : i ≠ Stage.slab) : ((L.chain s).tile i).Full Y.h := by
  cases i with
  | past => exact h.past_full
  | core => exact h.tiles.i_full
  | slab => contradiction
  | bump => exact h.tiles.b_full
  | inner => exact h.inner_full
  | outer => exact h.outer_full

theorem full (he : (L.eTile s).Full Y.h) (i) : ((L.chain s).tile i).Full Y.h :=
  if hi : i = .slab then hi.symm ▸ he else h.full_except i hi

theorem blocks (i) : ((L.chain s).tile i).Block Y.h :=
  if hi : i = .slab then hi.symm ▸ L.e_block s else (h.full_except i hi).blocks_P

theorem past_W (he : (L.eTile s).Full Y.h) :
    (L.world s).h.PastSet univ (L.world s).W :=
  h.chain_ok.past_W (h.full he)

theorem past_D (he : (L.eTile s).Full Y.h) :
    (L.world s).h.PastSet (L.world s).W (L.world s).D :=
  h.chain_ok.past_D (h.full he)

theorem upper_past_P : (L.world s).h.PastSet (L.world s).Upper (L.world s).P := by
  rw [h.upper_part]
  exact h.chain_ok.past_P_part h.blocks fun i hi => h.full_except i (ne_of_gt hi)

variable [Lor.LimitAPI]

theorem frame : (L.world s).Frame :=
  h.mkFrame
    (h.inner_ok.reach h.inner_full h.inner_sweep h.inner_closed h.ok.good)
    (h.outer_ok.reach h.outer_full h.outer_sweep h.outer_closed h.ok.good)
    h.inner_sweep h.outer_sweep (by
      have hp := h.upper_past_P
      rw [h.upper_part] at hp ⊢
      exact h.chain_ok.reverse_ray hp (h.sweep h.inner_sweep h.outer_sweep))

theorem good : (L.world s).Good where
  toFrame := h.frame
  past_P := h.chain_ok.past_P h.blocks
  past_subset := fun _ hx => ⟨.past, h.past_P.symm ▸ h.past_eq.subset hx⟩

omit [LowerAPI] [Lor.PathTheory] [Lor.LimitAPI] in
theorem σ_eq : (L.world s).σ = L.σ := by
  change L.σ ∘ u.clip = _
  rw [h.under_good.clip_id, Function.comp_id]

variable [SurfaceAPI]

omit [LowerAPI] [Lor.PathTheory] [Lor.LimitAPI] in
private theorem dataAt (z) : Y.DataAt L.σ d z :=
  h.dataAt_σ (h.under_good.all.symm ▸ mem_univ z) (h.under_good.dataAt z)

omit [LowerAPI] [Lor.PathTheory] [Lor.LimitAPI] in
private theorem data : Y.g.data L.σ = d :=
  funext fun z => (h.dataAt z).eq.self_of_nhds

variable [CurvatureAPI] [PDE.RegularityPropagation] {F : Sky (L.world s).N}

/-- With the completion data additionally verified, the workspace
meets all the requirements for locating its Cauchy horizon. -/
theorem ready (hk : 40 ≤ k)
    (sky : F.Ok (L.world s).g (L.world s).h (L.world s).P (L.world s).D) :
    (L.world s).Ready k d gi F where
  toGood := h.good
  vacuum := ⟨h.einstein.ricciFlat, h.frame.connected_P⟩
  past := by
    rw [h.past_eq, h.σ_eq]
    exact h.under_good.pastMax h.splice.left ((by decide : (1:ℕ∞ω) ≤ 40).trans hk) h.data
  embedding := by
    rw [h.σ_eq]
    exact h.under_good.embedding h.splice.left
  cd := by
    rw [h.σ_eq]
    exact h.under_good.smooth_mark h.splice.left ((by decide : (1:ℕ∞ω) ≤ 40).trans hk)
      (fun _ => h.smooth_past h.under_good)
  spacelike := by
    rw [h.σ_eq]
    exact fun z => (h.dataAt z).space
  data := by
    rw [h.σ_eq]
    exact h.data
  i_match := h.match_i
  past_smooth _ hx := h.smooth_past h.under_good (h.past_eq.subset hx)
  i_smooth _ := h.smooth_i
  lift _ := h.frame.lift_smooth (h.einstein.ricciFlat.of_le hk) h.upper_past_P
    (fun _ hx hs => h.lift _ (h.pos hx.1) hs (by
      rintro ⟨_, hq, rfl⟩
      exact hx.2 ⟨_, hq.1, rfl⟩))
  sky := sky

/-- With fully smooth rear, physical smoothness upgrades everywhere. -/
theorem ready_inf (hk : 40 ≤ k)
    (sky : F.Ok (L.world s).g (L.world s).h (L.world s).P (L.world s).D)
    (fine : ∀ p ∈ s.ann, IsFineE ge p) :
    (L.world s).Ready ∞ d gi F := by
  let w := L.world s
  have r : w.Ready k d gi F := h.ready hk sky
  have smooth {x} (hx : x ∈ w.E) : w.Smooth x := by
    have hp := r.ebox.mapsTo hx
    rw [← w.ec.left_inv (r.ebox.source hx)]
    exact h.smooth_e hp (fine _ hp)
  refine { r with vacuum := ⟨⟨?_, r.vacuum.ricci⟩, r.connected_P⟩ }
  refine Lor.regular_of_locally r.vacuum.reg₂ r.vacuum.isOpen ?_
  have pw : w.P ⊆ w.W := r.PD.trans r.DW
  intro y hy
  rcases r.cover (pw hy) with hp|hi|he|hu
  · exact r.past_smooth hp
  · exact r.i_smooth hi
  · exact smooth he
  · refine r.lift ⟨hy, hu⟩ fun x hz c => ?_
    have hx := pw c.left_mem
    rcases r.mem_e_union.mpr ⟨hx, r.fold_nonneg hx hz.ge, hz.le⟩ with he|hl
    · exact smooth he
    · exact r.past_smooth hl.1

end Flat
end Outline
end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
