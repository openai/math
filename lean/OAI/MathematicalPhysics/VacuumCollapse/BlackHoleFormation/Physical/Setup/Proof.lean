module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Signals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Past cone, rays and outcomes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Physical.Setup
open SmoothBranching
open Filter Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology ContDiff Matrix
variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

/-!
## Thinning the past collar

At minus infinity we need the implication from the collar to dawn,
not just a description of the edge within already glued pieces.
We get this implication locally at the vertex, then propagate it
over the thin collar by connectedness.
-/

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section
open SmoothBranching.Extensions

omit h in
lemma vertex_scri : (0 : V 4) ∈ NP.scri :=
  ⟨rad_zero, by change 0 < NP.topTime; norm_num [NP.topTime]⟩

lemma vertex_tile : ∀ᶠ z in 𝓝 (0 : V 4), z ∈ NP.inside → z ∈ a.b.past.K := by
  have r := h.hearth.past.rig
  have k := r.lower vertex_scri
  have fp := (r.cd_F 0 (r.sub k)).continuousAt.eventually
    (lt_mem_nhds (r.F_pos 0 vertex_scri))
  have s := h.hearth.shape.past
  filter_upwards [r.local_iff 0 k, fp, s.local_iff s.vertex.1,
    (s.label s.vertex.1).2.1 s.vertex.2] with z old f slab v i
  exact slab.mpr ⟨old.mpr ⟨i.1.le, (neg_nonpos.mpr r.wall_pos.le).trans f.le⟩, f.le, v.le⟩

lemma vertex_dawn : ∀ᶠ z in 𝓝 (0 : V 4), u.seat.past z ∈ u.scene.dawn ↔ z ∈ NP.inside := by
  have v := h.hearth.shape.past.vertex
  have o := h.src_past v.1
  have zero := (h.past_sides v.1).2.mpr vertex_scri
  have c := (h.closed_chamber.union h.closed_stairs).union h.foot.closedS
  have n : u.seat.past 0 ∉ (u.chamber ∪ u.stairs) ∪ u.foot.S := by
    rintro (k | s)
    · exact (ne_of_gt (union_subset h.positive_chamber h.positive_stairs k)) zero
    exact v.2.ne ((h.past_S v.1).mp s)
  filter_upwards [h.vertex_tile, u.seat.past.open_source.mem_nhds o,
    u.seat.past.continuousAt o (c.isOpen_compl.mem_nhds n)] with z vz oz nz
  constructor
  · intro d
    have q : u.seat.past z ∈ u.quiet := by
      have w := d.1.1.1.1
      rw [u.early_eq, u.old_eq, low, union_assoc, union_assoc] at w
      exact w.resolve_right (by rwa [← union_assoc])
    have k : z ∈ a.b.past.K := by
      obtain ⟨p, hp, e⟩ := q
      exact u.seat.past.injOn (h.src_past hp) oz e ▸ hp
    exact (h.past_sides k).1.mp d.2
  · intro i
    exact h.quiet_dawn ⟨_, vz i, rfl⟩ (h.physical_arena ((h.past_sides (vz i)).1.mpr i))

variable {C : News.Collar} {e : OpenPartialHomeomorph (V 4) u.X.N}

lemma harbor_inside (g : Harbor u.X u.minus f C e)
    (j : (e : V 4 → u.X.N) =ᶠ[𝓝 0] u.seat.past) (hp : p ∈ NP.scri) :
    ∀ᶠ z in 𝓝 p, e z ∈ u.scene.dawn → z ∈ NP.inside := by
  by_cases v : p = 0
  · subst p
    filter_upwards [h.vertex_dawn, j] with _ k eq d using k.mp (eq ▸ d)
  filter_upwards [g.side p hp v] with _ k d using k.mp d.2

omit h in
lemma vertex_approach : ∃ᶠ z in 𝓝 (0 : V 4), z ∈ NP.inside := by
  have t : Tendsto (fun t => tx t 0) (𝓝[>] 0) (𝓝 (0 : V 4)) := by
    rw [← tx_zero_zero (n := 3)]
    exact (continuous_id.tx continuous_const).continuousWithinAt
  intro n
  obtain ⟨s, k, hs⟩ := ((t.eventually n).and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < NP.topTime by norm_num [NP.topTime]))).exists
  exact k ⟨by rw [sp_tx, rad_zero]; exact hs.1, hs.2⟩

variable [Lor.PathTheory] [Lor.PushAPI] [Finale.API]

lemma harbor_dawn (g : Harbor u.X u.minus f C e)
    (j : (e : V 4 → u.X.N) =ᶠ[𝓝 0] u.seat.past) (hp : p ∈ NP.scri) :
    ∀ᶠ z in 𝓝 p, z ∈ NP.inside → e z ∈ u.scene.dawn := by
  let V := C.U ∩ e ⁻¹' (u.edge ∪ u.foot.D)ᶜ
  have o : IsOpen V :=
    (e.continuousOn.mono g.source).isOpen_inter_preimage g.valid.isOpen
      (h.closed_edge.union h.foot.closedD).isOpen_compl
  have s : NP.scri ⊆ V := by
    intro z hz
    have w := g.scri.le ⟨_, hz, rfl⟩
    exact ⟨g.valid.sub hz, fun k =>
      union_subset (h.positive_edge.trans h.physical_arena) h.deck_arena k w⟩
  obtain ⟨L, l⟩ := (g.valid.barrier_geometry o s inter_subset_left).exists_barrier
  let K := e '' NP.collar L
  have c : IsPreconnected K :=
    l.collar_preconnected.image _
      (e.continuousOn.mono fun _ hz => g.source (l.collar_subset hz).1)
  have k {x} (hx : x ∈ K) (a : x ∈ u.early) : x ∈ u.scene.dawn := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨v, n⟩ := l.collar_subset hz
    have w := g.positive z ⟨v, hz.1⟩
    exact ⟨⟨⟨⟨a, h.physical_arena w⟩, fun d => n (.inl d)⟩, fun d => n (.inr d.2)⟩, w⟩
  obtain ⟨z, ⟨⟨hz, v⟩, eq⟩, m⟩ :=
    (((vertex_approach.and_eventually h.vertex_dawn).and_eventually j).and_eventually
       (l.eventually_collar vertex_scri)).exists
  have d : e z ∈ u.scene.dawn := eq.symm ▸ v.mpr hz
  filter_upwards [l.eventually_collar hp] with y i hy
  by_contra n
  have cov : K ⊆ u.scene.dawn ∪ u.earlyᶜ :=
    fun _ hx => or_iff_not_imp_right.mpr fun nd => k hx (not_not.mp nd)
  have yk : e y ∈ K := ⟨_, i hy, rfl⟩
  obtain ⟨_, _, d', n'⟩ := c _ _ h.open_dawn h.closed_early.isOpen_compl cov
    ⟨_, ⟨_, m hz, rfl⟩, d⟩ ⟨_, yk, (cov yk).resolve_left n⟩
  exact n' d'.1.1.1.1

open scoped Matrix.Norms.Elementwise in
lemma sourced_of_end
    (ends : ∀ p, u.X.g.reverse.Ray u.scene.dawn p → ∃ x ∈ u.minus, Tendsto p atTop (𝓝 x)) :
    Sourced u.X.g u.scene.dawn f := by
  obtain ⟨C, e, g, j⟩ := h.harbor
  let C' := { C with U := C.U ∩ interior {p | p ∈ NP.inside → e p ∈ u.scene.dawn} }
  have sub : C'.U ⊆ C.U := inter_subset_left
  have bs : C'.body ⊆ C.body := fun _ k => ⟨sub k.1, k.2⟩
  have v : C'.Valid f := { g.valid with
    isOpen := g.valid.isOpen.inter isOpen_interior
    sub := fun _ k => ⟨g.valid.sub k, mem_interior_iff_mem_nhds.mpr (h.harbor_dawn g j k)⟩
    cdG := g.valid.cdG.mono sub
    sliced := fun _ k => g.valid.sliced _ (sub k)
    cdΩ := g.valid.cdΩ.mono sub
    positive := fun _ k => g.valid.positive _ (bs k)
    vacuum := fun _ k => g.valid.vacuum _ (bs k) }
  refine ⟨C', e, v, ?_, fun p hp => ?_⟩
  · have o : IsOpen NP.inside :=
      (isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
    exact ((g.iso.mono (v.isOpen.inter o) bs (show MapsTo e C'.body u.scene.dawn from
      fun _ k => interior_subset k.1.2 k.2))).of_le (by decide)
  obtain ⟨x, m, t⟩ := ends p hp
  obtain ⟨z, hz, rfl⟩ := g.scri.ge m
  have s := g.source (g.valid.sub hz)
  have d := (e.continuousAt_symm (e.mapsTo s)).tendsto.comp t
  rw [e.left_inv s] at d
  refine ⟨_, hz, _, d, ?_⟩
  filter_upwards [d.eventually (h.harbor_inside g j hz), d (v.isOpen.mem_nhds (v.sub hz)),
    t (e.open_target.mem_nhds (e.mapsTo s)), eventually_ge_atTop 0] with i k l r hi
  have eq := e.right_inv r
  exact ⟨⟨l, k (Set.mem_of_eq_of_mem eq (hp.mapsTo hi))⟩, eq⟩

end

/-!
## One-way behavior at minus infinity

We use the rising barrier of SB's past-collar argument. Its square
is a nondecreasing test also on the closed side, vanishing precisely
on Scri.
-/

section

omit h in
lemma clock {C : News.Collar} {e : OpenPartialHomeomorph (V 4) u.X.N}
    (g : Harbor u.X u.minus f C e) {L} (l : NP.IsBarrier C.g C.U L)
    (hp : p ∈ NP.collar L ∪ NP.scri) :
    (u.X.h.inChart e.symm).WTimeAt (fun z => L z ^ 2) p := by
  have t : p 0 < NP.topTime := hp.elim (fun k => k.1.2) And.right
  have d := (l.cd p t).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (d.pow 2), fun v hv => ?_⟩
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (fun z => L z ^ 2) p v
  by_cases n : v = 0
  · rw [n, map_zero]
  rw [fderiv_fun_pow 2 (d.differentiableAt (by decide))]
  simp only [smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, nsmul_eq_mul]
  rcases hp with k | k
  · refine mul_nonneg (mul_nonneg (by norm_num) (l.pos p k.1).le)
      (l.time p k.1 (k.2.le.trans (by norm_num)) v ?_ n).le
    have b : p ∈ C.body := ⟨l.collar_subset k, k.1⟩
    have pos := sq_pos_of_pos (inv_pos.mpr (g.valid.positive p b))
    have portal : u.X.h.Portal C.lor e C.body :=
      Glue.Tab.portal (fun _ k => g.source k.1) (g.chart.of_le (by decide))
        (fun _ k => g.iso.cone _ k)
    have v := (portal.causal b).mp hv
    change (Cone.ofSlice ((C.Ω p)⁻¹ ^ 2 • C.g p)).causal _ at v
    rwa [Cone.ofSlice_smul pos, Cone.scale_causal _ pos] at v
  · rw [l.zero p k, mul_zero, zero_mul]

variable [Lor.PathTheory]

lemma minus_past : u.X.h.PastSet (u.scene.dawn ∪ u.minus) u.minus := by
  obtain ⟨C, e, g, j⟩ := h.harbor
  obtain ⟨L, l⟩ := (g.valid.barrier_geometry g.valid.isOpen g.valid.sub
    (Subset.refl C.U)).exists_barrier
  have s := g.valid.sub.trans g.source
  have inv : MapsTo e.symm u.minus NP.scri := by
    rw [← g.scri]
    rintro _ ⟨_, hz, rfl⟩
    rwa [e.left_inv (s hz)]
  intro x y c
  refine c.of_local (fun x y => y ∈ u.minus → x ∈ u.minus)
    (fun f g k => f (g k)) (fun x _ => ?_)
  by_cases a : x ∈ u.minus
  swap
  · exact ⟨_, h.closed_minus.isOpen_compl.mem_nhds a,
      fun _ _ d k => (d.right_mem.2 k).elim⟩
  obtain ⟨z, m, rfl⟩ := g.scri.ge a
  have v := e.mapsTo (s m)
  have t := (e.continuousAt_symm v).tendsto
  rw [e.left_inv (s m)] at t
  have k : ∀ᶠ w in 𝓝 (e z), w ∈ e.target ∧ (w ∈ u.scene.dawn → e.symm w ∈ NP.collar L) := by
    filter_upwards [e.open_target.mem_nhds v, t.eventually (h.harbor_inside g j m),
      t.eventually (l.eventually_collar m)] with _ hw i q
    rw [e.right_inv hw] at i
    exact ⟨hw, fun d => q (i d)⟩
  refine ⟨_, k, fun x y c m => ?_⟩
  have d : (u.X.h.inChart e.symm).Causal (NP.collar L ∪ NP.scri) (e.symm x) (e.symm y) :=
    c.inChart (g.chart.of_le (by decide)) (fun _ r => r.2.1)
      (fun _ r => Or.imp r.2.2 (fun k => inv k) r.1)
  have w := d.test_le (fun _ => clock g l)
  rw [l.zero _ (inv m)] at w
  exact Or.resolve_left c.left_mem.1 fun dx =>
    (sq_pos_of_pos (l.pos _ (c.left_mem.2.2 dx).1)).not_ge (by simpa only [sq, zero_mul] using w)

lemma quiet_minus_past : u.X.h.PastSet u.quiet u.minus := by
  have sub : u.quiet ⊆ u.scene.dawn ∪ u.minus := by
    intro _ q
    exact or_iff_not_imp_right.mpr (h.quiet_dawn q)
  exact fun _ _ c => h.minus_past (c.mono sub)

end

end Input

/-!
## Endpoints in the individual tiles

No forward escape in any tile except I; backward escape in E can
occur only for paths on the edge. Here tiles include the edge itself.
The pulses have an additional exception at infinity, but none to the
future or reached backwards in the physical set.
-/

section
variable (u : Setup a beacon b)

def firstCoord := (u.seat.panel.symm : u.X.N → V 4)
def firstTime (x : u.X.N) := u.firstCoord x 0
def secondTime (x : u.X.N) := u.rearChart.symm x 0
end

lemma compact_time_image {M : Mfd 4} {e : OpenPartialHomeomorph (V 4) M}
    {K : Set (V 4)} {P : Set (V 3)} {D : Set ℝ}
    (s : K ⊆ e.source) (p : IsCompact P) (m : MapsTo sp K P)
    (k : IsClosed K) (d : IsCompact D) :
    IsCompact {x ∈ e '' K | e.symm x 0 ∈ D} := by
  have c : IsCompact {q : V 4 | q 0 ∈ D ∧ sp q ∈ P} :=
    (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (d.prod p)
  have eq : {x ∈ e '' K | e.symm x 0 ∈ D} =
      e '' (K ∩ {q : V 4 | q 0 ∈ D ∧ sp q ∈ P}) := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, t⟩
      rw [e.left_inv (s hq)] at t
      exact ⟨_, ⟨hq, t, m hq⟩, rfl⟩
    · rintro ⟨q, ⟨hq, t, _⟩, rfl⟩
      exact ⟨⟨_, hq, rfl⟩, by rwa [e.left_inv (s hq)]⟩
  rw [eq]
  exact (c.inter_left k).image_of_continuousOn (e.continuousOn.mono (inter_subset_left.trans s))

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section

lemma compact_first_time {T : Set ℝ} (c : IsCompact T) :
    IsCompact {x ∈ u.first | u.firstTime x ∈ T} :=
  compact_time_image h.src_i isCompact_disk (fun _ k => k.2) closed_iCoords c

lemma compact_second_time {T : Set ℝ} (c : IsCompact T) :
    IsCompact {x ∈ u.second | u.secondTime x ∈ T} :=
  compact_time_image h.src_e isCompact_annulus (fun _ k => k.1.2) h.trim.closed_ann c

lemma first_nonneg (hx : x ∈ u.first) : 0 ≤ u.firstTime x :=
  (h.i_portal.back hx).1

variable [Lor.PathTheory]

lemma first_temp : u.X.h.TemporalOn u.firstTime u.first :=
  h.i_portal.temporal h.i_temp

lemma second_temp : u.X.h.TemporalOn u.secondTime u.second :=
  h.e_portal.temporal h.e_temp

lemma second_nonpos (hx : x ∈ u.second) : u.secondTime x ≤ 0 :=
  (h.e_portal.back hx).1.1

variable [Lor.LimitAPI] {r : ℝ → u.X.N}

lemma quiet_strong : u.X.h.StronglyCausal u.quiet :=
  (h.quiet_portal.temporal
    (fun _ hp => temporal_tau_of_slice (h.hearth.past_sliced hp))).stronglyCausal
    (h.tab.good.mono (subset_univ _))

lemma stairs_strong : u.X.h.StronglyCausal u.stairs :=
  (h.stairs_portal.temporal
    (fun _ hp => temporal_tau_of_slice (h.hearth.later_sliced hp))).stronglyCausal
    (h.tab.good.mono (subset_univ _))

lemma rounding_strong : u.X.h.StronglyCausal u.rounding :=
  ((h.room_portal.mono (bump_core _)).temporal (fun _ hp => h.traffic.tau_bump hp)).stronglyCausal
    (h.tab.good.mono (subset_univ _))

lemma first_deep (hr : u.X.h.Ray u.first r) : Tendsto (u.firstTime ∘ r) atTop atTop := by
  have hs := h.first_temp.stronglyCausal (h.tab.good.mono (subset_univ _))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hr.escapes hs (h.compact_first_time (isCompact_Icc (a := 0) (b := b)))
      inter_subset_left, eventually_ge_atTop 0] with t n t0
  exact le_of_not_gt fun lt => n ⟨hr.mapsTo t0, h.first_nonneg (hr.mapsTo t0), lt.le⟩

lemma no_first_back (hr : u.X.h.reverse.Ray u.first r) : False := by
  have hs := h.first_temp.stronglyCausal (h.tab.good.mono (subset_univ _))
  obtain ⟨t, n, t0⟩ := ((hr.escapes hs.reverse
    (h.compact_first_time (isCompact_Icc (a := 0) (b := u.firstTime (r 0))))
      inter_subset_left).and (eventually_ge_atTop 0)).exists
  exact n ⟨hr.mapsTo t0, h.first_nonneg (hr.mapsTo t0),
    (hr.causal le_rfl t0).of_reverse.temporal_le h.first_temp⟩

lemma no_second (hr : u.X.h.Ray u.second r) : False := by
  have hs := h.second_temp.stronglyCausal (h.tab.good.mono (subset_univ _))
  obtain ⟨t, n, t0⟩ := ((hr.escapes hs
    (h.compact_second_time (isCompact_Icc (a := u.secondTime (r 0)) (b := 0)))
      inter_subset_left).and (eventually_ge_atTop 0)).exists
  exact n ⟨hr.mapsTo t0, (hr.causal le_rfl t0).temporal_le h.second_temp,
    h.second_nonpos (hr.mapsTo t0)⟩

lemma no_second_back (hr : u.X.h.reverse.Ray u.second r)
    (d : r 0 ∈ u.scene.dawn) : False := by
  have hs := h.second_temp.stronglyCausal (h.tab.good.mono (subset_univ _))
  have p := h.e_portal
  have a := p.back hr.zero_mem
  have eq := u.rearChart.right_inv (p.target hr.zero_mem)
  obtain ⟨_, _, cert⟩ := h.cert
  obtain ⟨T, k⟩ := cert.brief.finitePast _ a.1
    ((h.rear_E0 a).mp (mem_of_eq_of_mem eq d.1.1))
  obtain ⟨t, n, t0⟩ := ((hr.escapes hs.reverse
    (h.compact_second_time (isCompact_Icc (a := T) (b := 0)))
      inter_subset_left).and (eventually_ge_atTop 0)).exists
  exact n ⟨hr.mapsTo t0, k _
    ((p.causal_back (hr.causal le_rfl t0).of_reverse).mono (fun _ q => q.1)),
    h.second_nonpos (hr.mapsTo t0)⟩

lemma no_quiet (hr : u.X.h.Ray (u.quiet ∩ u.arena) r) : False := by
  refine h.quiet_strong.not_ray h.compact_quiet
    ⟨hr.causalOn, hr.mapsTo.mono_right inter_subset_left, fun x hx t => ?_⟩
  have c : u.X.h.Causal u.quiet (r 0) x :=
    hr.causalOn.causal_upper ordConnected_Ici (hr.mapsTo.mono_right inter_subset_left)
      self_mem_Ici (by rwa [upperEnd_Ici]) hx
  exact hr.future x ⟨hx, fun m => hr.zero_mem.2 (h.quiet_minus_past c m)⟩ t

end

end Input

/-!
## Trapping the part of Scri reached from a fixed start

We control even the closure of the future. Use the
compact causal futures in the pulse stage (still including CH
itself). One must account for paths crossing from other stages;
we identify a suitable compact source at the last entry.
-/

lemma last_entry {M : Mfd 4} {g : Lor M} {K L D : Set M} {x y : M}
    (k : IsClosed K) (l : IsClosed L) (cover : D ⊆ K ∪ L)
    (c : g.Causal D x y) (hy : y ∉ K) :
    ∃ z, (z = x ∨ z ∈ K) ∧ g.Causal D x z ∧ g.Causal (D ∩ L) z y := by
  obtain ⟨p, path, m, rfl, rfl⟩ := c
  by_cases n : (Icc 0 1 ∩ p ⁻¹' K).Nonempty
  · have cl {U} (c : IsClosed U) := path.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc c
    obtain ⟨t, ⟨ht, hk⟩, mx⟩ :=
      (isCompact_Icc.of_isClosed_subset (cl k) inter_subset_left).exists_isMaxOn n continuousOn_id
    have lt := ht.2.lt_of_ne (by rintro rfl; exact hy hk)
    have sub := Icc_subset_Icc_left (b := (1 : ℝ)) ht.1
    have w : Ioc t 1 ⊆ Icc 0 1 ∩ p ⁻¹' L :=
      fun _ s => have a := sub ⟨s.1.le, s.2⟩
                 ⟨a, (cover (m a)).resolve_left fun h => s.1.not_ge (mx ⟨a, h⟩)⟩
    have ws := closure_minimal w (cl l)
    rw [closure_Ioc lt.ne] at ws
    exact ⟨_, .inr hk, path.causal_of_le m ht.1 (Icc_subset_Icc_right ht.2),
      (path.mono sub).causal ht.2 fun _ a => ⟨m (sub a), (ws a).2⟩⟩
  · exact ⟨_, .inl rfl, .refl (m ⟨le_rfl, zero_le_one⟩),
      path.causal zero_le_one fun _ a =>
        ⟨m a, (cover (m a)).resolve_left fun h => n ⟨_, a, h⟩⟩⟩

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

section
variable [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]

public lemma future_cover (hx : x ∈ u.scene.E0) :
    ∃ V ⊆ u.foot.S \ u.foot.M, IsCompact V ∧
      u.X.h.future u.scene.E0 {x} ⊆ u.seat.K a ∪ V := by
  -- Compact future in quiet tile, needed for the lower seam.
  let Q := u.quiet ∩ u.arena
  let A := u.X.h.future Q ({x} ∩ Q)
  have ca : IsCompact A := by
    apply (h.tab.good.mono (subset_univ _)).isCompact_future_of_no_ray
      (show IsLocallyClosed Q from ⟨_, _, h.open_arena, h.closed_quiet, inter_comm ..⟩)
      _ inter_subset_right (fun _ hp => (h.no_quiet hp).elim)
    exact ((finite_singleton x).inter_of_left Q).isCompact

  -- Pulse future from all possible last entries.
  let S := u.foot.S \ u.foot.M
  let seed := insert x (A ∪ u.stairs)
  let V := u.X.h.future S (seed ∩ u.foot.S)
  have ls : IsLocallyClosed S :=
    ⟨_, _, h.foot.closedM.isOpen_compl, h.foot.closedS, inter_comm ..⟩
  have ga := h.tab.good.mono (subset_univ S)
  have into : u.arena ∩ u.foot.S ⊆ S :=
    fun _ k => ⟨k.2, (h.S_minus k.2).not.mp k.1⟩
  have cv : IsCompact V := by
    have si : seed ⊆ u.arena :=
      insert_subset hx.1.2 (union_subset (by rintro _ ⟨_, _, c⟩; exact c.right_mem.2)
        h.stairs_arena)
    exact ga.isCompact_future_of_no_ray ls
      (((ca.union h.compact_stairs).insert x).inter_right h.foot.closedS)
      (fun _ k => into ⟨si k.1, k.2⟩) (fun _ hp => (h.foot.future _ hp).elim)

  have cov : u.X.h.future u.scene.E0 {x} ⊆ u.old ∪ V := by
    rintro y ⟨_, rfl, c⟩
    refine or_iff_not_imp_left.mpr fun n => ?_
    obtain ⟨z, o, l, r⟩ := last_entry h.closed_old h.foot.closedS
      (fun _ k => k.1.1) c n
    have s := r.left_mem.2
    refine ⟨z, ⟨?_, s⟩, r.mono (fun _ k => into ⟨k.1.1.2, k.2⟩)⟩
    rcases o with e | ((q | ch) | st)
    · exact .inl e
    · right
      left
      have k := l.mono (show u.scene.E0 ⊆ u.arena from fun _ k => k.1.2)
      exact ⟨_, ⟨rfl, h.past_quiet k q, k.left_mem⟩, k.restrict
        (fun _ _ d => ⟨h.past_quiet d q, d.left_mem⟩)⟩
    · exact (h.chamber_no_S ch s).elim
    · exact .inr (.inr st)

  have vs : V ⊆ S := by rintro _ ⟨_, _, c⟩; exact c.right_mem
  exact ⟨V, vs, cv, cov⟩

lemma scri_future (hx : x ∈ u.scene.E0) {p : ℝ → u.X.N}
    (hp : u.X.h.reverse.Ray u.scene.E0 p)
    (m : MapsTo p (Ici 0) (closure (u.X.h.future u.scene.E0 {x}) ∩ u.scene.scri)) :
    False := by
  -- The ray would be trapped in the compact pulse future.
  let S := u.foot.S \ u.foot.M
  have ls : IsLocallyClosed S :=
    ⟨_, _, h.foot.closedM.isOpen_compl, h.foot.closedS, inter_comm ..⟩
  have ga := h.tab.good.mono (subset_univ S)
  obtain ⟨V, vs, cv, cov⟩ := h.future_cover hx
  change V ⊆ S at vs
  have pv : MapsTo p (Ici 0) V := fun _ t =>
    (closure_minimal cov (h.closed_old.union cv.isClosed) (m t).1).resolve_left fun o =>
      (m t).2.2 (h.old_arena o (hp.mapsTo t).1.2)
  have sc : u.X.h.StronglyCausal S := fun _ k =>
    ga.strongAt_of_no_ray ls k (fun _ hp => (h.foot.future _ hp).elim)
  obtain ⟨y, yv, t⟩ := sc.reverse.tendsto_upper hp.causalOn ordConnected_Ici
    (pv.mono_right vs) cv vs (by
      rw [upperEnd_Ici]
      exact ((eventually_ge_atTop 0).mono (fun _ i => pv i)).frequently)
  rw [upperEnd_Ici] at t
  have z : u.X.Ω y = 0 :=
    (isClosed_eq h.omega_cont continuous_const).mem_of_tendsto t
      ((eventually_ge_atTop 0).mono (fun _ i => h.omega_face (h.scri_eq.le (m i).2)))
  have ys := vs yv
  have ar := (h.S_minus ys.1).not.mpr ys.2
  exact hp.future y ⟨⟨.inr ys.1, ar⟩, fun e => (ne_of_gt (h.positive_edge e)) z⟩ t

end

/-!
## Eventual stabilization and exits

Using one-way causality at all seams (past-property of prefixes), we
know every ray in the early tiles eventually lives in a single tile.
This works backwards too. Combine with tile endpoint analysis.
-/

section
variable [Lor.PathTheory] [Lor.PushAPI] {r : ℝ → u.X.N}

omit h [Lor.PathTheory] [Lor.PushAPI] in
lemma stable {P : ℝ → Prop}
    (d : (∀ a b, 0 ≤ a → a ≤ b → P b → P a) ∨
         (∀ a b, 0 ≤ a → a ≤ b → P a → P b)) :
    (∀ᶠ t in atTop, P t) ∨ (∀ᶠ t in atTop, ¬ P t) := by
  rcases d with d | d
  · by_cases k : ∀ t, 0 ≤ t → P t
    · exact .inl (eventually_atTop.mpr ⟨0, k⟩)
    · push Not at k
      obtain ⟨a, a0, n⟩ := k
      exact .inr (eventually_atTop.mpr ⟨a, fun _ l p => n (d _ _ a0 l p)⟩)
  · by_cases k : ∃ t, 0 ≤ t ∧ P t
    · obtain ⟨a, a0, p⟩ := k
      exact .inl (eventually_atTop.mpr ⟨a, fun _ l => d _ _ a0 l p⟩)
    · exact .inr (eventually_atTop.mpr ⟨0, fun _ l p => k ⟨_, l, p⟩⟩)

def TailCase (r : ℝ → u.X.N) (P : Prop) (K : Set u.X.N) :=
  ∀ (s : ℝ), 0 ≤ s → MapsTo (fun t => r (t + s)) (Ici 0) K → P

lemma settle (m : MapsTo r (Ici 0) (u.early ∩ u.arena))
    (d : u.X.h.CausalOn r (Ici 0) ∨ u.X.h.reverse.CausalOn r (Ici 0))
    {P : Prop} (q : TailCase r P u.quiet) (i : TailCase r P u.first)
    (e : TailCase r P u.second) (bump : TailCase r P u.rounding)
    (st : TailCase r P u.stairs) (s : TailCase r P u.foot.S) : P := by
  let End K := (∀ᶠ t in atTop, r t ∈ (K : Set u.X.N)) → P
  have tile {K} (c : TailCase r P K) : End K := by
    intro k
    obtain ⟨a, t⟩ := eventually_atTop.mp (k.and (eventually_ge_atTop 0))
    exact c a (t a le_rfl).2 (fun _ l => (t _ (le_add_of_nonneg_left l)).1)
  have step {K L} (k : u.X.h.PastSet u.arena K) (l : End K) (c : TailCase r P L) :
      End (K ∪ L) := by
    intro w
    have v := m.mono_right inter_subset_right
    have h := stable (P := fun t => r t ∈ K) (Or.imp
      (fun f _ _ a b => k (f.causal_of_le v b (fun _ j => a.trans j.1)))
      (fun f _ _ a b => k (f.causal_of_le v b (fun _ j => a.trans j.1)).of_reverse)
      d)
    exact h.elim l (fun n => tile c ((w.and n).mono (fun _ j => j.1.resolve_left j.2)))
  have low : End u.low := by
    rw [Setup.low, u.chamber_eq, ← union_assoc, ← union_assoc]
    exact step h.past_second (step h.past_first (step h.past_quiet (tile q) i) e) bump
  exact step h.past_old (step h.past_low low st) s
    ((eventually_ge_atTop 0).mono (fun _ l => (m l).1))

variable [Lor.LimitAPI] [Finale.API]

lemma past_endpoint (hr : u.X.h.reverse.Ray u.scene.dawn r) :
    ∃ x ∈ u.minus, Tendsto r atTop (𝓝 x) := by
  by_contra! n
  have m := hr.mapsTo.mono_right (show u.scene.dawn ⊆ u.early ∩ u.arena from
    fun _ d => d.1.1.1)
  -- An endpoint could not be minus by hypothesis; at any other
  -- endpoint we can close up the path and hence stay in the dawn.
  have w : u.X.h.reverse.Ray u.early r := by
    refine ⟨hr.causalOn, m.mono_right inter_subset_left, fun x _ t => ?_⟩
    have c : u.X.h.reverse.Causal u.arena (r 0) x :=
      hr.causalOn.causal_upper ordConnected_Ici (m.mono_right inter_subset_right)
        self_mem_Ici (by rwa [upperEnd_Ici]) (fun m => n x m t)
    exact hr.future x (h.past_dawn c.of_reverse hr.zero_mem) t
  refine h.settle m (.inr hr.causalOn) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ l v => h.quiet_strong.reverse.not_ray h.compact_quiet
      ((w.shift l).mono (u.quiet_sub.trans u.old_sub) v)
  · exact fun _ l v => h.no_first_back
      ((w.shift l).mono ((u.first_sub.trans u.chamber_sub).trans u.old_sub) v)
  · exact fun _ l v => h.no_second_back
      ((w.shift l).mono ((u.second_sub.trans u.chamber_sub).trans u.old_sub) v)
      (hr.shift l).zero_mem
  · exact fun _ l v => h.rounding_strong.reverse.not_ray h.compact_rounding
      ((w.shift l).mono ((u.rounding_sub.trans u.chamber_sub).trans u.old_sub) v)
  · exact fun _ l v => h.stairs_strong.reverse.not_ray h.compact_stairs
      ((w.shift l).mono (u.stairs_sub.trans u.old_sub) v)
  · exact fun _ l v => h.foot.receive _
      ((w.shift l).mono subset_union_right v) (hr.shift l).zero_mem.2

lemma sourced : Sourced u.X.g u.scene.dawn f :=
  have c : u.X.g.reverse.SameCones u.X.h.reverse :=
    ⟨congrArg (fun f x v => f x (-v)) u.X.same.time,
     by ext x v; rw [Lor.reverse_causal, Lor.reverse_causal, u.X.same.causal]⟩
  h.sourced_of_end fun _ hr => h.past_endpoint (c.ray ▸ hr)

omit [Finale.API] in
lemma tip_tail (hr : u.scene.IsTip r) :
    (∀ᶠ t in atTop, r t ∈ u.first) ∧ Tendsto (u.firstTime ∘ r) atTop atTop := by
  -- No endpoint even on edge.
  have w : u.X.h.Ray u.scene.E r :=
    ⟨hr.1.causalOn, hr.1.mapsTo.mono_right h.subE0, hr.2⟩
  have m := hr.1.mapsTo.mono_right (show u.scene.E0 ⊆ u.early ∩ u.arena from fun _ d => d.1)
  have ch : u.chamber ⊆ u.scene.E := fun _ c => (h.chamber_scene c).1.1
  refine h.settle m (.inl w.causalOn) ?_ ?_ ?_ ?_ ?_ ?_
  · intro a l v
    have q : u.quiet ∩ u.arena ⊆ u.scene.E := fun _ k => (h.old_scene (u.quiet_sub k.1) k.2).1.1
    exact (h.no_quiet ((w.shift l).mono q (fun _ k => ⟨v k, (m (add_nonneg k l)).2⟩))).elim
  · intro a l v
    constructor
    · refine eventually_atTop.mpr ⟨a, fun t k => ?_⟩
      simpa only [sub_add_cancel] using v (show t - a ∈ Ici 0 from sub_nonneg.mpr k)
    · have t : Tendsto ((u.firstTime ∘ r) ∘ (· + a)) atTop atTop :=
        h.first_deep ((w.shift l).mono (u.first_sub.trans ch) v)
      rwa [← tendsto_map'_iff, map_add_atTop_eq] at t
  · exact fun _ l v => (h.no_second ((w.shift l).mono (u.second_sub.trans ch) v)).elim
  · exact fun _ l v => (h.rounding_strong.not_ray h.compact_rounding
      ((w.shift l).mono (u.rounding_sub.trans ch) v)).elim
  · exact fun _ l v => (h.stairs_strong.not_ray h.compact_stairs
      ((w.shift l).mono (fun _ k => (h.stairs_scene k).1.1) v)).elim
  · intro a l v
    have s : u.foot.S \ u.foot.M ⊆ u.scene.E := fun _ k =>
      h.early_in (.inr k.1) ((h.S_minus k.1).not.mpr k.2)
    exact (h.foot.future _ ((w.shift l).mono s
      (fun _ k => ⟨v k, (h.S_minus (v k)).not.mp (m (add_nonneg k l)).2⟩))).elim

end

/-!
## Outcomes for the early spacetime

The compact seam of entry into the chamber supplies senders even
for the singular tip and high curvature. For diamonds along a tip
path we eventually have the chamber steep time; the continuous
obstruction also comes from the I chamber.
-/

section

lemma launch_compact : IsCompact (u.quiet ∩ u.chamber) :=
  h.compact_quiet.inter_right h.closed_chamber

lemma launch_dawn : u.quiet ∩ u.chamber ⊆ u.scene.dawn :=
  fun _ k => h.quiet_dawn k.1 (h.chamber_arena k.2)

lemma dawn_AW : u.scene.dawn ⊆ u.scene.A ∩ u.scene.W :=
  fun _ d => ⟨.inl (h.subE0 d.1.1), d.2⟩

lemma first_departs (hx : x ∈ u.first) (t : 0 < u.firstTime x) : x ∉ u.quiet := by
  obtain ⟨p, hp, rfl⟩ := hx
  unfold firstTime firstCoord at t
  rw [u.seat.panel.left_inv (h.src_i hp)] at t
  exact fun q => t.ne' ((h.attached.panel_dawn (i_core _ hp)).mp q)

lemma steep_on_first :
    ∃ F, ∀ z ∈ u.first,
      F z ≤ 0 ∧ CdAt u.X.N line 1 F z ∧ ∀ v, u.X.g.causal z v →
        Real.sqrt (-bil (u.X.g.mat z) v v) ≤ (jac u.X.N line F z *ᵥ v) 0 := by
  obtain ⟨F, k⟩ := h.steep
  obtain ⟨U, s, j⟩ := h.i_margin
  have inv := (j.restrict (j.isOpen.inter u.seat.panel.open_source)
    inter_subset_left).inverse (s := u.firstCoord) (fun _ hp => u.seat.panel.left_inv hp.2)
  refine ⟨F ∘ u.firstCoord, fun z hz => ?_⟩
  have hz' : z ∈ u.seat.panel '' (U ∩ u.seat.panel.source) :=
    image_mono (subset_inter s h.src_i) hz
  obtain ⟨neg, d, w⟩ := k _ (show u.firstCoord z ∈ iCoords from h.i_portal.back hz)
  have dc := (cdAt_iff_contDiffAt (flat 4) line).mpr d
  have di := inv.cdAt_one hz'
  refine ⟨neg, dc.comp z di, fun v hv => ?_⟩
  rw [← inv.bil hz', jac_comp z dc di, ← Matrix.mulVec_mulVec, jac_mulVec (M := flat 4)]
  exact w _ ((inv.causal_iff hz').mpr hv)

variable [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI] [Finale.API]
variable {r : ℝ → u.X.N}

lemma launch_send (d : x ∈ u.scene.dawn) (hx : x ∈ u.chamber) :
    ∃ z ∈ u.quiet ∩ u.chamber, u.X.h.Causal u.scene.dawn z x ∧
      (x ∉ u.quiet → u.X.h.Chron u.scene.dawn z x) := by
  have good := h.tab.good.mono (subset_univ u.scene.dawn)
  obtain ⟨p, l, rfl, t⟩ := (Lor.PathTheory.good_reverse good).exists_timelike_line h.open_dawn d
  obtain ⟨y, m, e⟩ := h.past_endpoint l.ray
  obtain ⟨b, n, b0⟩ := ((e.eventually (h.closed_chamber.isOpen_compl.mem_nhds
    (show y ∉ u.chamber from fun c => h.chamber_arena c m))).and (eventually_ge_atTop 0)).exists
  have c := isPreconnected_Icc (a := 0) (b := b) |>.image p l.continuous.continuousOn
  have low (a : ℝ) (ha : 0 ≤ a) : p a ∈ u.low :=
    h.past_low ((l.causal ha).of_reverse.mono ((h.dawn_AW.trans inter_subset_left).trans u.A_arena))
      (.inr hx)
  have meet := isPreconnected_closed_iff.mp c _ _ h.closed_quiet h.closed_chamber
    (by rintro _ ⟨_, h, rfl⟩; exact low _ h.1)
    ⟨_, ⟨b, ⟨b0, le_rfl⟩, rfl⟩, (low b b0).resolve_right n⟩
    ⟨_, ⟨0, ⟨le_rfl, b0⟩, rfl⟩, hx⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, q, k⟩ := meet
  refine ⟨_, ⟨q, k⟩, (l.causal ha.1).of_reverse, fun no => ?_⟩
  have lt := ha.1.lt_of_ne (by rintro rfl; exact no q)
  exact (t.chron_of_lt (fun a _ => l.mem a) lt (subset_univ _)).of_reverse

lemma tip_escape (hr : u.scene.IsTip r) {M} (g : Lor M) (hg : g.GoodOn univ)
    (e : u.X.N → M) (he : u.X.g.IsoEmb g 0 u.scene.dawn univ e) :
    ∀ x, ¬ Tendsto (e ∘ r) atTop (𝓝 x) := by
  obtain ⟨_, _, cert⟩ := h.cert
  obtain ⟨U, s, j⟩ := h.i_margin
  let V := U ∩ u.seat.panel ⁻¹' u.scene.dawn
  have v : iCoords ⊆ V := subset_inter s (fun _ hp => h.first_dawn ⟨_, hp, rfl⟩)
  have o : IsOpen V :=
    (show ContinuousOn u.seat.panel U from fun _ hp =>
      (j.cdAt_one hp).continuousAt.continuousWithinAt).isOpen_inter_preimage j.isOpen h.open_dawn
  have emb := he.comp ((j.mono o inter_subset_left
    (show MapsTo u.seat.panel V u.scene.dawn from fun _ p => p.2)).of_le (by decide))
  obtain ⟨l, t⟩ := h.tip_tail hr
  have k : Tendsto (u.firstCoord ∘ r) atTop Tip.endI :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr t, tendsto_principal.mpr
      (l.mono fun _ m => h.i_portal.back m)⟩
  have c : Tendsto (e ∘ r) atTop (map (e ∘ u.seat.panel) Tip.endI) :=
    (tendsto_map.comp k).congr' (l.mono fun _ m => congrArg e
      (u.seat.panel.right_inv (h.i_portal.target m)))
  intro x d
  exact (inferInstance : NeBot (map (e ∘ r) atTop)).ne (le_bot_iff.mp
    ((cert.tip.2 (mem_of_superset Tip.iCoords_endI v) emb isOpen_univ hg x
    (mem_univ x)) c d))

lemma tip_steep (hr : u.scene.IsTip r) :
    ∃ x ∈ u.scene.dawn, ∃ f, ∀ᶠ t in atTop,
      u.X.h.Chron u.scene.A x (r t) ∧
      ∀ z, u.X.h.Causal u.scene.A x z → u.X.h.Causal u.scene.A z (r t) →
        f z ≤ 0 ∧ CdAt u.X.N line 1 f z ∧ ∀ v, u.X.g.causal z v →
          Real.sqrt (-bil (u.X.g.mat z) v v) ≤ (jac u.X.N line f z *ᵥ v) 0 := by
  obtain ⟨f, k⟩ := h.steep_on_first
  obtain ⟨l, t⟩ := h.tip_tail hr
  obtain ⟨s, ⟨ls, ts⟩, s0⟩ := ((l.and (t.eventually (eventually_gt_atTop 0))).and
    (eventually_ge_atTop 0)).exists
  have w := ((h.tab.good.mono (subset_univ _)).frequent_chron
    (h.open_dawn.mem_nhds (h.first_dawn ls))).2
  obtain ⟨x, c, n⟩ := (w.and_eventually
    (h.closed_quiet.isOpen_compl.mem_nhds (h.first_departs ls ts))).exists
  refine ⟨x, c.left_mem, f, ?_⟩
  filter_upwards [l, eventually_ge_atTop s] with t lt le
  constructor
  · have d := h.past_dawn.causal ((hr.1.causal s0 le).mono
      (h.shape.E0A.trans u.A_arena)) (h.first_dawn lt)
    exact (h.push_AW.left (c.mono h.dawn_AW) (d.mono h.dawn_AW)).mono inter_subset_left
  · exact fun _ a b => k _ ((h.past_first (b.mono u.A_arena) (.inr lt)).resolve_left
      (fun q => n (h.past_quiet (a.mono u.A_arena) q)))

variable [AddressAPI] [Graph.BarrierAPI]

lemma launch_CH (hx : x ∈ u.scene.CH) :
    ∃ z ∈ u.quiet ∩ u.chamber, u.X.h.Chron (u.scene.A ∩ u.scene.W) z x := by
  obtain ⟨t, left, right⟩ := exists_between (h.shape.a_neg true)
  have k : u.scene.emit true t ∈ u.first := ⟨_, h.emit_i ⟨left, right⟩, rfl⟩
  obtain ⟨z, m, c, _⟩ := h.launch_send (h.first_dawn k) (u.first_sub k)
  exact ⟨_, m, h.push_AW.right (c.mono h.dawn_AW) (h.reaches ⟨left, right⟩ hx)⟩

lemma launch_ray (hr : u.X.h.Ray u.scene.E0 r) :
    ∃ t ≥ 0, r t ∈ u.X.h.chronFuture u.scene.A (u.quiet ∩ u.chamber) := by
  by_cases w : ∀ x ∈ u.scene.E, ¬ Tendsto r atTop (𝓝 x)
  · obtain ⟨l, t⟩ := h.tip_tail ⟨hr, w⟩
    obtain ⟨s, ⟨ls, ts⟩, s0⟩ := ((l.and (t.eventually (eventually_gt_atTop 0))).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨_, m, _, c⟩ := h.launch_send (h.first_dawn ls) (u.first_sub ls)
    exact ⟨_, s0, _, m, (c (h.first_departs ls ts)).mono (h.dawn_AW.trans inter_subset_left)⟩
  push Not at w
  obtain ⟨x, e, t⟩ := w
  have ch : x ∈ u.scene.CH :=
    ⟨⟨mem_closure_of_tendsto t ((eventually_ge_atTop 0).mono fun _ k => hr.mapsTo k), e⟩,
      fun k => hr.future x k t⟩
  obtain ⟨_, m, c⟩ := h.launch_CH ch
  obtain ⟨s, cs, s0⟩ := ((t.eventually
    (c.eventually_right (h.tab.good.mono (subset_univ _)) h.openAW)).and
      (eventually_ge_atTop 0)).exists
  exact ⟨_, s0, _, m, cs.mono inter_subset_left⟩

lemma morning [KAPI] [KBoundAPI] : u.scene.Morning where
  scri _ hx _ := h.scri_future hx
  physical := h.eq_edge.le.trans h.positive_edge
  reaches _ _ ht _ hx := (h.reaches ht hx).mono inter_subset_left
  compact := by
    refine ⟨_, h.launch_dawn, h.launch_compact, fun _ hx => ?_, fun _ => h.launch_ray⟩
    obtain ⟨_, m, c⟩ := h.launch_CH hx
    exact ⟨_, m, c.mono inter_subset_left⟩
  tip_reaches r hr := by
    obtain ⟨l, t⟩ := h.tip_tail hr
    filter_upwards [l, t.eventually (eventually_ge_atTop a.c.T)] with s ls ts
    refine ⟨h.first_dawn ls, fun x hx => ?_⟩
    obtain ⟨B, k, c⟩ := h.send (h.eq_edge.le hx.1)
    have g := c _ (h.i_portal.back ls) ((k hx.2).trans_le ts)
    rw [u.seat.panel.right_inv (h.i_portal.target ls)] at g
    exact g.mono inter_subset_left
  curvature := by
    refine ⟨_, h.launch_dawn, h.launch_compact, max a.Kmax b.Kmax, fun x hx hi => ?_⟩
    have ch : x ∈ u.chamber :=
      union_subset u.first_sub u.second_sub
        ((h.bound_high (le_max_left ..) (le_max_right ..) hx).resolve_right hi.not_ge)
    obtain ⟨_, m, c, _⟩ := h.launch_send (h.chamber_dawn ch hx.1) ch
    exact ⟨_, m, c.mono (fun _ d => d.1.1)⟩
  bound := h.bound
  tip_steep _ := h.tip_steep
  tip_escape _ := h.tip_escape

end

end Input

/-!
## Early provider
-/

public theorem provider [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
    [Finale.API] [AddressAPI] [Graph.BarrierAPI] [KAPI] [KBoundAPI] [EmissionAPI] : API where
  ready h :=
    { toInput := h
      deck := h.deck
      morning := h.morning
      sourced := h.sourced
      vacuum := h.vacuum
      incidence := h.incidence
      isoI := h.isoI
      isoE := h.isoE
      emission := h.emission
      record := fun _ => h.record }

end Physical.Setup
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Setup.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
