module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Tiles
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeWeak

/-!
# Past prefixes and geometry
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Filter Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology ContDiff Matrix
variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

/-!
## To the affine cut

Flags intrinsic to each old tile. Gluing the old tiles and verifying
pastness in the whole working arena.
-/

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

lemma arena_regular : u.X.h.Regular 1 u.arena :=
  h.reg.mono h.open_arena (subset_univ _)

lemma quiet_flags (ha : x ∈ u.arena) (hx : x ∈ u.quiet) :
    u.X.h.Flags x u.quiet False ((x ∈ u.chamber ∨ x ∈ u.stairs) ∨ x ∈ u.foot.S) := by
  have pos := h.quiet_arena hx ha
  obtain ⟨p, hp, rfl⟩ := hx
  rw [← h.quiet_roof hp, h.past_S hp]
  exact h.quiet_portal.flags hp (h.hearth.past_flags hp ((h.past_sides hp).1.mp pos))

lemma stairs_flags (hx : x ∈ u.stairs) :
    u.X.h.Flags x u.stairs (x ∈ u.low) (x ∈ u.edge ∨ x ∈ u.foot.S) := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [h.future_edge hp, h.future_S hp]
  exact (h.stairs_portal.flags hp (h.hearth.later_flags hp)).relabel
    (h.seat.future_below hp).symm Iff.rfl

lemma quiet_back (ha : x ∈ u.arena) (hx : x ∈ u.quiet) :
    u.quiet ∈ u.X.h.reverse.probe x :=
  (h.quiet_flags ha hx).back.mono fun _ hy => hy.mpr not_false

variable [Lor.PathTheory]

lemma first_flags (hp : p ∈ iCoords) :
    u.X.h.Flags (u.seat.panel p) u.first (tau p = 0) (radius p = 0) :=
  (h.room_portal.mono (i_core _)).flags hp (h.traffic.i_flags hp)

lemma second_flags (hp : switch p ∈ a.trim.ann) :
    u.X.h.Flags (u.seat.panel p) u.second (radius p = 0)
      (time p = 0 ∨ a.c.h.gap (switch p) = 0) := by
  rw [second_eq]
  exact (h.room_portal.mono (fun _ => core_of_switch)).flags hp (h.traffic.e_flags hp)

lemma chamber_flags (hx : x ∈ u.chamber) :
    u.X.h.Flags x u.chamber (x ∈ u.quiet) (x ∈ u.stairs ∨ x ∈ u.edge) := by
  obtain ⟨p, hp, rfl⟩ := hx
  change Lor.Flags _ _ _ (_ ∈ u.seat.dawn a) (_ ∈ u.seat.upstairs a ∨ _)
  rw [h.attached.panel_dawn hp, h.seat.panel_upstairs h.hearth hp, h.panel_edge hp]
  exact h.room_portal.flags hp (h.traffic.core_flags hp)

lemma low_flags (ha : x ∈ u.arena) (hx : x ∈ u.low) :
    u.X.h.Flags x u.low False ((x ∈ u.edge ∨ x ∈ u.foot.S) ∨ x ∈ u.stairs) := by
  refine Lor.flags_union h.closed_quiet h.closed_chamber hx ?_ ?_
  · intro q
    refine (h.quiet_flags ha q).relabel Iff.rfl ?_
    rw [or_iff_right (h.quiet_no_edge q), or_assoc, @or_comm _ (x ∈ u.chamber),
      @or_comm _ (x ∈ u.stairs)]
  · intro c
    rw [false_or, or_iff_left (h.chamber_no_S c), or_comm]
    exact h.chamber_flags c

lemma old_flags (ha : x ∈ u.arena) (hx : x ∈ u.old) :
    u.X.h.Flags x u.old False (x ∈ u.edge ∨ x ∈ u.foot.S) := by
  refine Lor.flags_union h.closed_low h.closed_stairs hx (h.low_flags ha) ?_
  rw [false_or]
  exact h.stairs_flags

variable [Lor.PushAPI]

lemma past_quiet : u.X.h.PastSet u.arena u.quiet :=
  Lor.pastSet_of_probe h.arena_regular h.closed_quiet fun _ => h.quiet_back

lemma past_first : u.X.h.PastSet u.arena (u.quiet ∪ u.first) := by
  refine Lor.pastSet_of_probe h.arena_regular (h.closed_quiet.union h.closed_first)
    (fun x ha hx => ?_)
  by_cases q : x ∈ u.quiet
  · exact mem_of_superset (h.quiet_back ha q) subset_union_left
  · obtain ⟨p, hp, rfl⟩ := hx.resolve_left q
    have e : tau p ≠ 0 := fun e => q ((h.attached.panel_dawn (i_core _ hp)).mpr e)
    exact (h.first_flags hp).back.mono fun _ hy => .inr (hy.mpr e)

lemma past_second : u.X.h.PastSet u.arena ((u.quiet ∪ u.first) ∪ u.second) := by
  rw [union_assoc]
  refine Lor.pastSet_of_probe h.arena_regular
    (h.closed_quiet.union (h.closed_first.union h.closed_second)) (fun x ha hx => ?_)
  by_cases q : x ∈ u.quiet
  · exact mem_of_superset (h.quiet_back ha q) subset_union_left
  · rw [u.sharp_eq] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx.resolve_left q
    have e : tau p ≠ 0 := fun e => q ((h.attached.panel_dawn (sharp_sub hp)).mpr e)
    exact ((h.room_portal.mono sharp_sub).flags hp (h.traffic.ie_flags hp)).back.mono
      fun _ hy => .inr (hy.mpr e)

lemma past_low : u.X.h.PastSet u.arena u.low :=
  Lor.pastSet_of_probe h.arena_regular h.closed_low fun _ ha hx =>
    (h.low_flags ha hx).back.mono fun _ hy => hy.mpr not_false

lemma past_old : u.X.h.PastSet u.arena u.old :=
  Lor.pastSet_of_probe h.arena_regular h.closed_old fun _ ha hx =>
    (h.old_flags ha hx).back.mono fun _ hy => hy.mpr not_false

end Input

/-!
## Completing the early tile

Probe through the pulse part and pastness for the union in the working
arena. Also identify the outer boundary of the stitched union.
-/

section
variable {M : Mfd 4} {g : Lor M} {x : M} {f : M → ℝ} {c : ℝ} {P : Prop}

private lemma conditional_ge (h : P → f x = c ∧ g.Switches x f) :
    g.Flags x {y | P → c ≤ f y} P False := by
  by_cases p : P
  · obtain ⟨rfl, k⟩ := h p
    exact ⟨k.1.mono (fun _ hy => iff_of_false (fun le => hy.not_ge (le p)) (not_not.mpr p)),
      k.2.mono (fun _ hy => iff_of_true (fun _ => hy.le) not_false)⟩
  · simp only [p, IsEmpty.forall_iff]
    exact Lor.flags_nhds univ_mem

private lemma conditional_le (h : P → f x = c ∧ g.Switches x f) :
    g.Flags x {y | P → f y ≤ c} False P := by
  by_cases p : P
  · obtain ⟨rfl, k⟩ := h p
    exact ⟨k.1.mono (fun _ hy => iff_of_true (fun _ => hy.le) not_false),
      k.2.mono (fun _ hy => iff_of_false (fun le => hy.not_ge (le p)) (not_not.mpr p))⟩
  · simp only [p, IsEmpty.forall_iff]
    exact Lor.flags_nhds univ_mem

private lemma reverse_flags {K i o} (h : g.reverse.Flags x K o i) :
    g.Flags x K i o :=
  ⟨h.forward, g.reverse_reverse ▸ h.back⟩

private lemma weak_switch {g : Lor M} (hg : (g.cone x).Good)
    (h : Ferry.WeakAt g f x) : g.Switches x f :=
  Lor.switches_of_pos h.1.cdAt (fun _ hv => h.pos_time hg hv)

end

namespace Input
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

lemma cone_good (x) : (u.X.h.cone x).Good := h.tab.good.good _ (mem_univ x)

lemma src_face : Ferry.face ⊆ u.foot.ff.source := by
  intro p hp
  apply h.foot.srcF
  change Kerr.x p = 0 at hp
  rcases le_total (p 0) 0 with k | k
  · exact .inl ⟨k, .inl hp⟩
  · exact .inr ⟨k, hp.ge, hp.le.trans wallX_pos.le⟩

lemma src_deck : Ferry.deck ⊆ u.foot.ff.source :=
  fun _ hp => h.foot.srcF (.inr hp)

lemma ff_metric (hp : p ∈ u.foot.ff.source) :
    (u.X.h.inChart u.foot.ff.symm).cone =ᶠ[𝓝 p] b.hF.cone :=
  h.foot.metricF.eventuallyEq_of_mem (u.foot.ff.open_source.mem_nhds hp)

lemma ff_omega (hp : p ∈ u.foot.ff.source) :
    u.X.Ω ∘ u.foot.ff =ᶠ[𝓝 p] (fun q => Kerr.x q / b.R) := by
  filter_upwards [u.foot.ff.open_source.mem_nhds hp] with q hq
  exact h.foot.omegaF hq

lemma has_face : Finale.Face u.scene b.R b.hF u.foot.ff.symm :=
  ⟨h.foot.chartF, fun _ hz => h.src_face hz, fun _ hz => h.ff_metric (h.src_face hz),
    fun _ hz => h.ff_omega (h.src_face hz)⟩

variable [Finale.API]

lemma light_face (hx : x ∈ u.face) :
    u.X.h.causal x (u.scene.normal x) ∧
    bil (u.X.h.mat x) (u.scene.normal x) (u.scene.normal x) = 0 ∧ u.scene.normal x ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact Finale.API.light h.finale h.has_face p hp (h.cone_good _)

lemma omega_switch (hx : x ∈ u.face) :
    u.X.h.reverse.Switches x u.X.Ω := by
  refine Lor.switches_of_pos ((h.tab.cd _ (mem_univ x)).of_le (by decide)) ?_
  intro v hv
  have hg := h.cone_good x
  have l := h.light_face hx
  have lt := hg.bil_causal_time l.1 (show u.X.h.time x (-v) from hv) l.2.2
  change bil _ ((u.X.h.cone x).g⁻¹ *ᵥ jac u.X.N line u.X.Ω x 0) (-v) < 0 at lt
  rw [bil_neg_right, neg_lt_zero, hg.bil_raise_left] at lt
  exact lt

lemma S_flags (ha : x ∈ u.arena) (hx : x ∈ u.foot.S) :
    u.X.h.Flags x u.foot.S (x ∈ u.foot.B)
      (u.X.Ω x = 0 ∨ x ∈ u.foot.T ∨ x ∈ u.foot.CH) := by
  have hg := h.cone_good x
  have e := h.foot.sides hx
  have i := e.self_of_nhds
  have v (b : x ∈ u.foot.B) := And.intro ((i.bottom b hx).mp b)
    (weak_switch hg (h.foot.clockB b))
  have t (b : x ∈ u.foot.T) := And.intro ((i.top b hx).mp b)
    ((h.foot.clockT b).switches hg)
  have c (b : x ∈ u.foot.CH) := And.intro ((i.ch b hx).mp b)
    (weak_switch hg.reverse (h.foot.clockCH b))
  have o : u.X.h.Flags x {y | 0 ≤ u.X.Ω y} False (u.X.Ω x = 0) := by
    apply reverse_flags
    apply Lor.flags_ge (h.foot.omegaS hx) h.omega_cont.continuousAt
    intro z
    apply h.omega_switch
    rw [face, ← h.foot.scri]
    exact ⟨⟨.inl hx, fun m => ha ((h.S_minus hx).mpr m)⟩, z⟩
  have k := o.inter ((conditional_ge v).inter
    ((conditional_le t).inter (reverse_flags (conditional_ge c))))
  simp only [false_or, or_false] at k
  exact k.congr (e.mono fun _ i => propext i.mem.symm)

variable [Lor.PathTheory]

lemma early_flags (ha : x ∈ u.arena) (hx : x ∈ u.early) :
    u.X.h.Flags x u.early False
      (u.X.Ω x = 0 ∨ x ∈ u.foot.T ∨ x ∈ u.edge) := by
  refine Lor.flags_union h.closed_old h.foot.closedS hx ?_ ?_
  · intro k
    have nt : x ∉ u.foot.T := by
      rw [← h.foot.interD]
      exact fun t => disjoint_left.mp h.old_disjoint_D k t.2
    rw [or_iff_right (ne_of_gt (h.old_arena k ha)), or_iff_right nt]
    exact h.old_flags ha k
  · intro s
    rw [false_or, h.S_edge s]
    exact (h.S_flags ha s).relabel (by rw [← h.old_inter_S, mem_inter_iff, and_iff_left s]) Iff.rfl

variable [Lor.PushAPI]

lemma past_early : u.X.h.PastSet u.arena u.early :=
  Lor.pastSet_of_probe h.arena_regular h.closed_early fun _ ha hx =>
    (h.early_flags ha hx).back.mono fun _ hy => hy.mpr not_false

lemma interior_early (ha : x ∈ u.arena) (hx : x ∈ u.early) :
    x ∈ interior u.early ↔ ¬ (u.X.Ω x = 0 ∨ x ∈ u.foot.T ∨ x ∈ u.edge) :=
  (h.early_flags ha hx).interior_iff h.past_early h.arena_regular.toGoodOn h.open_arena ha

end Input

/-!
## The ambient scene

The wall stays physical all the way up, and is removed in defining
the scene. The past missing set is also away from the future infinity
to be attached.
-/

section
variable (u : Setup a beacon b) {x : u.X.N}

lemma A_iff : x ∈ u.scene.A ↔ x ∈ u.kept := by
  refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
  by_cases d : x ∈ u.foot.D
  · exact .inr ⟨h, d⟩
  · exact .inl ⟨h, fun k => d k.1⟩

lemma A_arena : u.scene.A ⊆ u.arena :=
  fun _ h m => (u.A_iff.mp h).2 (.inr m)

lemma wall_sub : u.wall ⊆ u.foot.D :=
  image_mono fun _ h => h.1

end

namespace Input
open VacuumCollapse.Extensions
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

lemma omega_face (hx : x ∈ u.face) : u.X.Ω x = 0 := by
  rw [face, ← h.foot.scri] at hx
  exact hx.2

lemma wall_pos : u.wall ⊆ u.physical := by
  rintro _ ⟨p, hp, rfl⟩
  change 0 < u.X.Ω _
  rw [h.foot.omegaF (h.src_deck hp.1), hp.2]
  exact div_pos wallX_pos h.foot.shape.Rpos

lemma closed_wall : IsClosed u.wall := by
  have c : IsClosed Ferry.deck :=
    (isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_Icc.preimage Kerr.continuous_x)
  refine u.foot.ff.closed_image_in
    (c.inter (isClosed_eq Kerr.continuous_x continuous_const))
    (fun _ h' => h.src_deck h'.1) h.foot.closedD ?_ u.wall_sub
  rintro _ ⟨p, hp, rfl⟩
  exact u.foot.ff.mapsTo (h.src_deck hp)

lemma omega_kept (hx : x ∈ u.kept) : 0 ≤ u.X.Ω x :=
  hx.1.elim (fun k => le_of_lt k) (fun k => (h.omega_face k).ge)

lemma scri_eq : u.scene.scri = u.face := by
  ext x
  refine ⟨fun hx => (u.A_iff.mp hx.1).1.resolve_left hx.2, fun hx => ?_⟩
  have z := h.omega_face hx
  refine ⟨u.A_iff.mpr ⟨.inr hx, ?_⟩, fun w => (ne_of_gt w) z⟩
  rintro (w | m)
  · exact (ne_of_gt (h.wall_pos w)) z
  · rw [face, ← h.foot.scri] at hx
    exact hx.1.2 ((h.K_minus hx.1.1).mp m)

lemma side (hx : x ∈ u.kept) :
    ∀ᶠ y in 𝓝 x, y ∈ u.scene.A ↔ 0 ≤ u.X.Ω y := by
  have k : ∀ᶠ y in 𝓝 x, u.X.Ω y = 0 → y ∈ u.face := by
    rcases hx.1 with phys | ⟨p, hp, rfl⟩
    · filter_upwards [h.open_physical.mem_nhds phys]
        with _ w z using ((ne_of_gt w) z).elim
    · filter_upwards [u.foot.ff.open_target.mem_nhds (u.foot.ff.mapsTo (h.src_face hp))]
        with y hy z
      refine ⟨_, ?_, u.foot.ff.right_inv hy⟩
      have eq := h.foot.omegaF (u.foot.ff.symm.mapsTo hy)
      rw [u.foot.ff.right_inv hy, z] at eq
      exact (div_eq_zero_iff.mp eq.symm).resolve_right h.foot.shape.Rpos.ne'
  filter_upwards [k, (h.closed_wall.union h.closed_minus).isOpen_compl.mem_nhds hx.2]
    with y k n
  refine u.A_iff.trans ?_
  refine ⟨fun hy => h.omega_kept hy, fun z => ⟨?_, n⟩⟩
  exact z.lt_or_eq.imp (fun hz => hz) (fun hz => k hz.symm)

lemma openAW : IsOpen (u.scene.A ∩ u.scene.W) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  filter_upwards [h.side (u.A_iff.mp hx.1), h.open_physical.mem_nhds hx.2]
    with _ s w using ⟨s.mpr (le_of_lt w), w⟩

lemma vacuum : u.X.g.RicciFlat 40 u.physical := by
  have g := h.tab.einstein.ricciFlat
  rwa [u.X.region_univ] at g

lemma regAW : u.X.g.Regular 40 (u.scene.A ∩ u.scene.W) :=
  h.vacuum.toRegular.mono h.openAW inter_subset_right

open scoped Matrix.Norms.Elementwise in
-- Conformal multiplication.
lemma regHAW : u.X.h.Regular 2 (u.scene.A ∩ u.scene.W) := by
  have r := h.regAW.of_le (show (2 : ℕ∞ω) ≤ 40 by decide)
  refine ⟨h.tab.good.mono (subset_univ _), r.isOpen, r.reg₂, r.reg, ?_⟩
  intro x hx z hz
  have cd := (h.tab.cd x (mem_univ x)).linear_target z hz
  apply ((cd.pow 2).smul (r.smooth x hx z hz)).congr_of_eventuallyEq
  let e := u.X.N.chart z
  filter_upwards [(e.tendsto_symm hz).eventually (r.isOpen.mem_nhds hx)] with y hy
  change u.X.N.inChart u.X.h.mat e y =
    u.X.Ω (e.symm y) ^ 2 • u.X.N.inChart u.X.g.mat e y
  unfold Mfd.inChart Mfd.pullback pull
  rw [u.X.conformal hy.2, Matrix.mul_smul, Matrix.smul_mul]

lemma geometry [Finale.API] : u.scene.Geometry where
  atlas := h.tab.reg.of_le (by decide)
  nbd := ⟨univ, subset_univ _, h.reg⟩
  cd x _ := h.tab.cd _ (mem_univ x)
  side _ hx := h.side (u.A_iff.mp hx)
  conformal _ hx := u.X.conformal hx.2
  same := u.X.same.symm
  regular := h.regAW
  regular_h := h.regHAW
  light _ hx := h.light_face (h.scri_eq ▸ hx)

end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup
