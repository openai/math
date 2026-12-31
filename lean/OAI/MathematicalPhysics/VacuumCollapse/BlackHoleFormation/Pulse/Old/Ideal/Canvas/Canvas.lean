module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryUnbend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap

/-!
# Future canvas with unbent base (VI §JC2)

This gives a single, not-yet-cut solution through Scri. It will
serve two purposes. After horizontalizing the bottom:

* use its positive-Ω region for the old part of the slab,
* get a limiting horizon address map in the unphysical metric.

To cut it we will graft AP coordinates, starting with the static
ones on the apron, and continuing by an ODE into the future box.
For calculations it helps to keep the original coordinates of
the box, which is what we do here.

* `Canvas` bundles our standing assumptions and `q` is usually
  a point in its coordinates.
* `u.K` is the unbent future, with `u.base` its bottom graph.
* `local_iff`: local description by inequalities.
* `regular`: field equations (unphysical regularity and physical
  vacuum) through neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## The unbent future

Start with the folded leg of a row. The boxed region uses the original
coordinates. We will add on the static region to recover the original
isotropic bottom marking all the way to spatial infinity. The bottom
will be a graph, later to be horizontalized.
-/

section
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-- Standing inputs on the future side. -/
structure Canvas where
  k : ℕ
  h8 : 8 ≤ k
  j : ℕ
  high : k + 1000 ≤ j
  row : Row
  leg : row.leg.Valid j
  mark : row.leg.Match row.sample row.mass
  l : ℕ
  clean : Clean l row.sample

namespace Canvas
variable (a : Canvas) {p q : V 4} {x : V 3}

abbrev box := a.row.leg.box
abbrev R := a.box.R
abbrev c := a.box.c
abbrev sec := a.row.sample.sec

lemma fold : a.box.Fold a.j a.row.leg.d a.row.leg.sec := a.leg.box

lemma large : a.R ∈ largeR := a.fold.leg.radius

lemma R_pos : 0 < a.R := large_pos a.large

lemma outer (hx : a.R ≤ rad x) : Static.Outer 1 x :=
  Ideal.outer.mpr (lt_of_lt_of_le a.large hx)

/-- Regularity carried through coordinate maps. -/
abbrev n : ℕ∞ω := (a.k : ℕ∞ω) + 1

lemma ktwo : 2 ≤ (a.k : ℕ∞ω) := by exact_mod_cast (show 2 ≤ a.k from (by decide : 2 ≤ 8).trans a.h8)

lemma kn : a.k ≤ a.n := le_self_add

lemma n_one : 1 ≤ a.n := ((by decide : (1 : ℕ∞ω) ≤ 2).trans a.ktwo).trans a.kn

lemma nz : a.n ≠ 0 := (zero_lt_one.trans_le a.n_one).ne'

lemma n_ne : a.n ≠ ∞ := by simp [n]

lemma n_news : a.n + 100 ≤ a.j := by
  have h := a.high
  exact_mod_cast (show a.k + 1 + 100 ≤ a.j by omega)

lemma n_plus : a.n + 2 ≤ a.j := (add_le_add_right (by decide) _).trans a.n_news

lemma n_succ : a.n + 1 ≤ a.j := (add_le_add_right (by decide) _).trans a.n_plus

lemma three : 3 ≤ (a.j : ℕ∞ω) := (add_le_add_left a.n_one 2).trans a.n_plus

lemma nj : a.n ≤ a.j := le_self_add.trans a.n_succ

lemma kj : (a.k : ℕ∞ω) ≤ a.j := a.kn.trans a.nj

lemma j_top : a.j ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma n_top : a.n ≤ ∞ := a.nj.trans a.j_top

lemma k_top : a.k ≤ ∞ := a.kj.trans a.j_top

/-! ### The boxed region -/

/-- The wall convention here: kept side ≤ 0, CH at 0. -/
def wall (q : V 4) := a.box.a - a.box.w q

def boxed : Set (V 4) := {q ∈ a.box.K | a.wall q ≤ 0}

lemma boxed_iff : q ∈ a.boxed ↔ q ∈ a.box.K ∧ a.box.a ≤ a.box.w q :=
  and_congr_right fun _ => sub_nonpos

lemma boxed_local (hq : q ∈ a.boxed) :
    ∀ᶠ p in 𝓝 q, p ∈ a.boxed ↔ 0 ≤ p 0 ∧ 0 ≤ a.c.Ω p ∧ a.wall p ≤ 0 := by
  filter_upwards [a.fold.shape.local_iff hq.1] with p h
  exact ⟨fun hp => ⟨(h.mp hp.1).1, (h.mp hp.1).2.1, hp.2⟩,
    fun ⟨ht, ho, hw⟩ => ⟨h.mpr ⟨ht, ho, a.fold.a_pos.le.trans (sub_nonpos.mp hw)⟩, hw⟩⟩

lemma boxed_nonneg (hq : q ∈ a.boxed) : 0 ≤ q 0 ∧ 0 ≤ a.c.Ω q :=
  let h := (a.boxed_local hq).self_of_nhds.mp hq
  ⟨h.1, h.2.1⟩

lemma boxed_compact : IsCompact a.boxed := by
  refine a.fold.shape.compact.of_isClosed_subset (isOpen_compl_iff.mp ?_) (fun _ h => h.1)
  refine isOpen_iff_mem_nhds.mpr fun q h => ?_
  by_cases hq : q ∈ a.box.K
  · have hw : a.box.w q < a.box.a := lt_of_not_ge fun hw => h (a.boxed_iff.mpr ⟨hq, hw⟩)
    have hc := (a.fold.shape.optical hq hw.le).self_of_nhds.1.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds hw)]
    exact fun _ hp hb => hp.not_ge (a.boxed_iff.mp hb).2
  · filter_upwards [a.fold.shape.compact.isClosed.isOpen_compl.eventually_mem hq]
    exact fun _ hp hb => hp hb.1

lemma wall_neg (hq : q ∈ a.boxed) (hw : a.wall q < 0) : ∀ᶠ p in 𝓝 q, a.wall p < 0 :=
  (a.fold.shape.outside hq.1 (sub_neg.mp hw)).mono fun _ => sub_neg.mpr

lemma optical (hq : q ∈ a.boxed) (hw : a.wall q = 0) : a.box.w q ≤ a.box.a ∧
    ∀ᶠ p in 𝓝 q, ContDiffAt ℝ a.j a.box.w p ∧ Quiet.Outflow a.c a.box.w p :=
  have h := (sub_eq_zero.mp hw).ge
  ⟨h, a.fold.shape.optical hq.1 h⟩

def bearing (x : V 3) : sph 2 := ⟨SmoothBranching.angle x, by rw [← rad_sq, rad_angle, one_pow]⟩

lemma bearing_sec (x) : a.row.leg.sec (bearing x) = a.sec x :=
  (a.mark.sec _).trans (a.row.sample.sec_angle x)

lemma sec_range (x) : a.sec x ∈ Ioo 0 a.R := a.bearing_sec x ▸ a.fold.sec_size _

lemma boxed_bottom : tx 0 x ∈ a.boxed ↔ rad x ∈ Icc (a.sec x) (10 * a.R) := by
  have h := a.fold.bottom (bearing x) (rad_nonneg x)
  rw [a.bearing_sec, show rad x • (bearing x).1 = x from rad_smul_angle x] at h
  exact a.boxed_iff.trans h

lemma wall_bottom (hx : tx 0 x ∈ a.boxed) : a.wall (tx 0 x) = 0 ↔ a.sec x = rad x := by
  have h := a.fold.sec_mark (bearing x) (rad_nonneg x)
  rw [a.bearing_sec, show rad x • (bearing x).1 = x from rad_smul_angle x,
    and_iff_right hx.1] at h
  rw [wall, sub_eq_zero, eq_comm, h, eq_comm]

end Canvas

end

/-! ### Attaching the static apron -/

namespace Canvas
open scoped SmoothBranching.RealArith
variable (a : Canvas) {p q : V 4} {x : V 3}

def u : NP.Leg :=
  NP.Leg.attach 1 a.R a.row.leg.d.flipK a.c a.boxed 0 id 0

lemma read_data : a.u.d.flipK.pullback a.u.σ = a.row.leg.d := by
  change a.row.leg.d.flipK.flipK.pullback id = _
  rw [Data.pullback_id, Data.flipK_flipK]

lemma span : a.u.Span a.c a.boxed a.j := by
  apply NP.Leg.attach_span _ a.fold.aligned
  rw [Data.pullback_id, Data.flipK_flipK]
  refine {
    mass := a.fold.leg.mass
    radius := a.fold.leg.radius
    vacuum := fun h => a.fold.leg.vacuum h.1
    inner := fun h => a.fold.leg.inner h.1
    outer := fun h => a.fold.leg.outer h.1
    compact := a.boxed_compact
    nonneg := a.boxed_nonneg
    bottom := fun hx => a.boxed_bottom.trans (and_iff_right ((a.sec_range _).2.le.trans hx))
    static := ?_ }
  intro x hx
  have hl : 0.126 ≤ rad x :=
    (show (0.126 : ℝ) ≤ 20000 * 1 by norm_num).trans
      ((show 20000 * 1 ≤ a.R from le_of_lt a.large).trans hx)
  rw [a.leg.outer hl, a.leg.seed.1.tail _ (a.leg.radius.trans hx)]

open Classical in
def guardWall (q : V 4) := if a.wall q < 0 then a.wall q else -1

/-- Extend the horizon defining function by strictly negative values. -/
def h := NP.Leg.mend a.boxed a.R a.u.r a.wall a.guardWall

lemma h_eq :
    (∀ q ∈ a.boxed, a.h =ᶠ[𝓝 q] a.wall) ∧
    ∀ q ∈ NP.Leg.strip a.R a.u.r, a.h =ᶠ[𝓝 q] a.guardWall := by
  apply a.span.toBox.mend a.span.bound
  intro x hx hx'
  have hr := (a.sec_range x).2.trans_le hx
  have hb := a.boxed_bottom.mpr ⟨hr.le, hx'⟩
  have hw := hb.2.lt_of_ne (fun e => hr.ne ((a.wall_bottom hb).mp e))
  exact (a.wall_neg hb hw).mono fun _ hn => (ite_eq_left hn).symm

lemma h_box (hq : q ∈ a.boxed) : a.h =ᶠ[𝓝 q] a.wall := a.h_eq.1 _ hq

lemma h_add_near (h : a.u.Added q) : ∀ᶠ p in 𝓝 q, a.h p < 0 := by
  filter_upwards [a.h_eq.2 q (.inl ⟨h.rad, h.time⟩)] with p he
  rw [he, guardWall]; split
  · assumption
  · exact neg_one_lt_zero

lemma h_add (h : a.u.Added q) : a.h q < 0 :=
  (a.h_add_near h).self_of_nhds

/-- From static DN `p` to canvas `q`, or vice versa. -/
def bent := Static.bend 1 a.R

@[simp] lemma sp_bent : sp (a.bent q) = sp q := Static.sp_bend ..
@[simp] lemma bent_bent (q) : a.bent (a.bent q) = q := Static.bend_bend ..

open SmoothBranching.Static

lemma bent_zero : a.bent q 0 = B 1 a.R (sp q) - q 0 := rfl

lemma depth_bent (hx : Outer 1 (sp (a.bent q))) :
    a.u.depth q = F 1 (sp (a.bent q)) - a.bent q 0 := by
  rw [sp_bent] at hx ⊢
  exact a.span.depth_edge hx

lemma bent_depth (hx : Outer 1 (sp p)) :
    a.u.depth (a.bent p) = F 1 (sp p) - p 0 := by
  rw [a.depth_bent (by rwa [bent_bent]), bent_bent]

lemma atbase (hx : Outer 1 (sp p)) : a.u.depth (a.bent p) = 0 ↔ AtBase p := by
  rw [a.bent_depth hx, sub_eq_zero, eq_comm]; rfl

lemma bent_base (hx : Outer 1 x) : a.bent (a.u.base x) = bottom 1 x := by
  have hb : a.u.b x = B 1 a.R x - F 1 x := a.span.b_edge hx
  rw [bent, bend, NP.Leg.sp_base, NP.Leg.base_zero, hb, sub_sub_cancel]; rfl

lemma bent_add : a.u.Added q ↔ Apron a.R (a.bent q) := by
  have hl : B 1 a.R (sp (a.bent q)) ≤ a.bent q 0 ↔ q 0 ≤ 0 := by
    rw [sp_bent, bent_zero]; constructor <;> intro h <;> rarith [h]
  constructor
  · intro h
    have hx : a.R ≤ rad (sp (a.bent q)) := by rw [sp_bent]; exact h.rad
    exact ⟨hx, h.y, hl.mpr h.time,
      sub_nonneg.mp ((a.depth_bent (a.outer hx)) ▸ h.depth)⟩
  · intro h
    exact ⟨by rw [← a.sp_bent]; exact h.wide, hl.mp h.lo,
      (a.depth_bent (a.outer h.wide)).symm ▸ sub_nonneg.mpr h.hi, h.sign⟩

lemma add_bent : a.u.Added (a.bent p) ↔ Apron a.R p := by rw [a.bent_add, bent_bent]

lemma boxed_zero (hq : q ∈ a.u.K) (hz : a.h q = 0) : q ∈ a.boxed :=
  hq.resolve_right fun h => (a.h_add h).ne hz

lemma label : Label a.j a.u.K a.h := by
  rintro q (h | h)
  · have e := a.h_box h
    rw [e.eq_of_nhds]
    refine ⟨h.2, fun hw => ?_, fun hz => ?_⟩
    · filter_upwards [e, a.wall_neg h hw] with _ e hw using e.trans_lt hw
    · exact (contDiffAt_const.sub (a.optical h hz).2.self_of_nhds.1).congr_of_eventuallyEq e
  · exact ⟨(a.h_add h).le, fun _ => a.h_add_near h, fun he => ((a.h_add h).ne he).elim⟩

lemma G_add [Quiet.EdgeAPI] (hq : a.u.Added q) :
    a.u.physical =ᶠ[𝓝 q] Coord.pullback a.bent (Far.phys (Static.h 1)) := by
  rw [bent, ← Quiet.EdgeAPI.physical _ a.R_pos]
  exact (a.span.edge hq).phys

variable [Static.API]

lemma bent_chart (hx : Outer 1 (sp p)) : Chart ∞ a.bent p :=
  ⟨by simp, (continuous_sp.continuousAt.eventually hx.eventually).mono fun _ h =>
    Static.API.bend_cd _ h, Static.API.bend_det _ hx⟩

lemma base_mem : a.u.base x ∈ a.u.K ↔ a.sec x ≤ rad x := by
  rcases le_total (rad x) a.R with hx | hx
  · rw [a.span.inner_base hx]
    exact ⟨fun h => (a.boxed_bottom.mp (a.span.decompose h le_rfl)).1,
      fun h => Or.inl (a.boxed_bottom.mpr ⟨h, by rarith [hx, a.R_pos]⟩)⟩
  · exact iff_of_true (Or.inr (a.span.edge_base hx)) ((a.sec_range _).2.le.trans hx)

lemma base_mark (h : a.u.base x ∈ a.u.K) : a.h (a.u.base x) = 0 ↔ a.sec x = rad x := by
  rcases le_total (rad x) a.R with hx | hx
  · rw [a.span.inner_base hx] at h ⊢
    have hb := a.span.decompose h le_rfl
    rw [(a.h_box hb).eq_of_nhds, a.wall_bottom hb]
  · exact iff_of_false (a.h_add (a.span.edge_base hx)).ne ((a.sec_range _).2.trans_le hx).ne

variable [Quiet.EdgeAPI]

lemma local_iff (hq : q ∈ a.u.K) :
    ∀ᶠ p in 𝓝 q, p ∈ a.u.K ↔ 0 ≤ a.u.depth p ∧ 0 ≤ a.u.Ω p ∧ a.h p ≤ 0 := by
  refine a.span.local_iff hq (fun _ h => (a.label h).1) fun h => ?_
  filter_upwards [a.boxed_local h, a.h_box h] with p hp he
  rw [hp, he]; exact fun x y z => ⟨x, y, z⟩

lemma off_base (hq : q ∈ a.u.K) (ho : a.u.Ω q = 0) : 0 < a.u.depth q := by
  refine (a.span.depth_nonneg hq).lt_of_ne' fun he => ?_
  rw [a.u.depth_eq_zero.mp he] at ho hq
  exact (a.span.base_band hq).1.ne' ho

end Canvas

/-!
## Field equations through the apron
-/

namespace Canvas
variable (a : Canvas) {p q : V 4} {x : V 3}

open SmoothBranching.Coord

structure Reg (q : V 4) : Prop extends NP.RegVac a.u.g a.u.Ω q a.j where
  sliced : Sliced (a.u.g q)

lemma Reg.flat {a : Canvas} (h : a.Reg p) (ho : 0 < a.u.Ω p) :
    RicFlat a.k a.u.physical p :=
  ⟨(h.phys ho.ne').of_le a.kj, h.ricci ho.ne'⟩

variable [Static.API] [Quiet.EdgeAPI]

lemma regular (hq : q ∈ a.u.K) : ∀ᶠ p in 𝓝 q, a.Reg p := by
  have h := a.span.vac hq
  rw [min_eq_left a.j_top] at h
  exact h.mono fun _ e => ⟨e.1, e.2⟩

lemma reg (hq : q ∈ a.u.K) : a.Reg q := (a.regular hq).self_of_nhds

lemma Ω_pos (hq : q ∈ a.u.K) (ho : 0 < a.u.Ω q) : ∀ᶠ p in 𝓝 q, 0 < a.u.Ω p :=
  (a.reg hq).cd.continuousAt.eventually (lt_mem_nhds ho)

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
