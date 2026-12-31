module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Gauges
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Report
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Radio

/-!
# Cones of visibility; privacy (Hj)

We use the safety rails to access each spacetime point of interest
by an open family of directions. There are two cones: send (looking
from the past) and receive (looking from the future). In either cone
the look is along a strict nontrivial leg from an eligible vertex.

We also track rank for angular labels, and exclude multiple intersections.
Emission times are games in the **fake** metric, but the rays agree
and the exclusion applies to the real propagation.

Privacy for probes is tested via joint meetings and label grazes modulo
repetition. We ensure it in two ways:

* Within a configuration we'll use sufficiently long repetitions.
  All nonidentity joint meetings fall out; distinct labels give
  nongrazing even at identity, and to control the remaining meetings
  use ray separation.
* Across configurations, a finite-vs-many argument. Failure of
  privacy with an already chosen configuration can be covered by a
  codimension-two blacklist of rays. We can thus draw configurations
  from a large set (avoiding such a blacklist) so that in direct
  competition they're private from one another.

The uniform version, `shield`, lets us separate entire probe tubes from
the testing arc off a neighborhood of interaction. This includes even
the unbounded tail.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Beat

open _root_.Set _root_.Filter Topology SmoothBranching.Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

-- Internal to recovery: carry common geometric contracts throughout.

set_option linter.unusedSectionVars false

variable [Cal.SiteCore]
variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
variable {v w z : Sky} {x : V 4} {s t : ℝ} {d : Side}

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet

/-! ## The reached phase point -/

section
variable {g : Met} {U W : Set (V 4)}

/-- Arrival with actual momentum (not renormalized). -/
structure Arr (g : Met) (U : Set (V 4)) (v z : Sky) : Prop where
  path : v.ThroughTo g U z.t
  eq : v.atTime g z.t = z

lemma arr (p : v.ThroughTo g U t) : Arr g U v (v.atTime g t) :=
  ⟨by rw [Sky.t_atTime]; exact p, by rw [Sky.t_atTime]⟩

namespace Arr

variable (h : Arr g U v z)
include h

lemma lives : v.LivesTo g z.t := h.path.livesTo
lemma mem : z.1 ∈ U := h.eq ▸ h.path.finish

lemma symm : Arr g U z v :=
  ⟨by have := h.path.rev; rwa [h.eq] at this,
    by have := h.lives.back; rwa [h.eq] at this⟩

lemma regular : Regular g z.1 := h.symm.lives.start.1
lemma ne : z.2 ≠ 0 := h.symm.lives.start.2

lemma mono (hU : U ⊆ W) : Arr g W v z := ⟨h.path.mono hU, h.eq⟩

lemma trans (h' : Arr g U z w) : Arr g U v w := by
  have k := h.path.trans (r := w.t) (by rw [h.eq]; exact h'.path)
  refine ⟨k, ?_⟩
  rw [← h.lives.comp k.livesTo, h.eq, h'.eq]

lemma unique (h' : Arr g U v w) (ht : z.t = w.t) : z = w :=
  h.eq.symm.trans ((congrArg _ ht).trans h'.eq)

lemma phase : ray g v.t v.phase z.t = z.phase :=
  (v.phase_atTime ..).symm.trans (congrArg Sky.phase h.eq)

lemma reaches : Cal.RayOn g U v.1 v.2 z.1 :=
  ⟨h.path, congrArg Prod.fst h.phase⟩

lemma near (ho : IsOpen U) {p : Sky → Prop} (hp : ∀ᶠ a in 𝓝 v, p a) :
    ∀ᶠ b in 𝓝 z, ∃ a, a.t = v.t ∧ Arr g U a b ∧ p a := by
  have ha := continuousAt_id (x := z) |>.prodMk_nhds (tendsto_const_nhds (x := v.t))
  have hb : Tendsto (fun b : Sky => b.atTime g v.t) (𝓝 z) (𝓝 v) := by
    have := h.symm.lives.continuousAt.tendsto.comp ha
    rwa [h.symm.eq] at this
  filter_upwards [ha.eventually (h.symm.path.eventually ho), hb.eventually hp] with b h1 h2
  exact ⟨_, Sky.t_atTime .., (arr h1).symm, h2⟩

lemma causal [Lor.PathTheory] (ht : v.t ≤ z.t) : (Lor.ofSlice g).Causal U v.1 z.1 := by
  have sub (t) (ht' : t ∈ Icc v.t z.t) : Arr g U v (v.atTime g t) :=
    arr (h.path.sub (by rwa [uIcc_of_le ht]))
  have hd (t) (ht' : t ∈ Icc v.t z.t) :
      HasDerivAt (fun r => (v.atTime g r).1) ((v.atTime g t).rayGen g).1 t :=
    (h.lives.sub (by rwa [uIcc_of_le ht])).deriv.fst
  suffices (Lor.ofSlice g).Causal U (v.atTime g v.t).1 (v.atTime g z.t).1 by
    rwa [Sky.atTime_self, h.eq] at this
  refine Lor.Causal.of_deriv ht (fun t ht' => (hd t ht').differentiableAt)
    (fun t ht' => (sub t ht').mem) ?_
  intro t ht'
  rw [(hd t ht').deriv, Sky.fst_rayGen]
  exact tang_causal (sub t ht').regular.sliced (sub t ht').ne

end Arr

lemma reached (p : Cal.RayOn g U v.1 v.2 x) : ∃ z : Sky, z.1 = x ∧ Arr g U v z :=
  ⟨_, (arr (v := v) p.through).reaches.unique p (Sky.t_atTime ..), arr p.through⟩

end

/-! ## Trail from an eligible vertex -/

def lane : Set (V 4) := {x | rad (sp x) < 0.12}
abbrev wall := Geometry.shell 0 Sector.R

lemma radius_strict (hx : x ∈ lane) : rad (sp x) < Sector.R :=
  lt_trans hx (by unfold Sector.R; norm_num)

lemma widen : lane ⊆ wall := fun _ hx => ⟨rad_nonneg _, (radius_strict hx).le⟩
lemma lane_open : IsOpen lane :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

structure Deck (b : Scope e n) : Prop extends Scope.Hut b where
  zone : b.Zones

structure Start (b : Scope e n) (v : Sky) : Prop extends Deck b where
  eligible : v ∈ b.eligible

def cut (b : Scope e n) (v : Sky) : ℝ :=
  b.sheet.hit b.shell.fi Sector.R v.t v.phase

variable [Lor.PathTheory] [Cal.HeaderFace] [Cal.BeamAPI]
  [Geometry.Sheet.ArenaAPI] [Geometry.Sheet.LabelAPI] [Geometry.Sheet.BasinAPI]

lemma Deck.labels (h : Deck b) : b.sheet.Labeling b.g b.shell.P b.shell.κ :=
  h.header.setting.labeling h.header.gentle

namespace Start

variable (h : Start b v)
include h

lemma sight : Cal.Sight e.farm b.shell v.1 v.2 := h.eligible.2

lemma ne : v.2 ≠ 0 := h.sight.ne
lemma inside : v.1 ∈ b.inside := h.zone.patch_inside h.eligible.1

lemma vision : Cal.VisionI e.farm b.shell v.1 v.2 := h.header.beams.visionI h.sight

lemma rail : b.sheet.Rail b.shell.fi Sector.R (sp v.1) :=
  h.header.front.sectors.rail _ h.sight.tube

lemma near : ∀ᶠ w in 𝓝 v, Start b w := by
  filter_upwards [h.zone.eligible.isOpen.mem_nhds h.eligible] with w hw using ⟨h.toDeck, hw⟩

lemma fake : Arr b.g wall v z ↔ Arr b.shell.fi wall v z := by
  have h1 := h.zone.patch_through h.eligible.1 h.ne z.t
  constructor
  · intro p
    have hp := h1.mp p.path
    exact ⟨hp, (h.zone.patch_agree h.eligible.1 h.ne hp).1.symm.trans p.eq⟩
  · intro p
    exact ⟨h1.mpr p.path, (h.zone.patch_agree h.eligible.1 h.ne p.path).1.trans p.eq⟩

private lemma hit_spec :
    v.t < cut b v ∧
    v.ThroughTo b.g wall (cut b v) ∧
    ∀ t, v.ThroughTo b.g wall t →
      (b.sheet.gap (v.atTime b.g t).1 < 0 ↔ t < cut b v) ∧
      (0 < b.sheet.gap (v.atTime b.g t).1 ↔ cut b v < t) := by
  obtain ⟨h1,h2,h3,_,h5⟩ := h.header.arena_f.hit_spec (s := v.t) (e := v.phase)
    (by rw [Sky.tx_phase]; exact h.inside) h.ne
  refine ⟨h1, (h.zone.patch_through h.eligible.1 h.ne _).mpr h2, ?_⟩
  intro t ht
  have ht' := (h.zone.patch_through h.eligible.1 h.ne _).mp ht
  rw [(h.zone.patch_agree h.eligible.1 h.ne ht').1]
  obtain ⟨ha,hb⟩ : (t < cut b v → b.sheet.gap (v.atTime b.shell.fi t).1 < 0) ∧
      (cut b v < t → 0 < b.sheet.gap (v.atTime b.shell.fi t).1) := h5 t ht'
  have he : b.sheet.gap (v.atTime b.shell.fi (cut b v)).1 = 0 := h3
  grind

lemma before : v.t < cut b v := h.hit_spec.1

lemma inside_iff (p : Arr b.g wall v z) : z.1 ∈ b.inside ↔ z.t < cut b v := by
  have := (h.hit_spec.2.2 _ p.path).1
  rwa [p.eq] at this

lemma closed_iff (p : Arr b.g wall v z) : z.1 ∈ b.closedInside ↔ z.t ≤ cut b v := by
  have := not_congr (h.hit_spec.2.2 _ p.path).2
  rwa [p.eq, not_lt, not_lt] at this

lemma path (ht : t ≤ cut b v) : v.ThroughTo b.g lane t := by
  have hm : v.ThroughTo b.g wall t := by
    rcases le_total t v.t with le|le
    · exact h.vision.past le
    · exact h.hit_spec.2.1.sub (by rw [uIcc_of_le h.before.le]; exact ⟨le,ht⟩)
  refine Sky.throughTo_iff.mpr ⟨hm.livesTo, ?_⟩
  intro r hr
  exact h.radius ((h.closed_iff (arr (hm.sub hr))).mpr (by
    rw [Sky.t_atTime]
    exact hr.2.trans (max_le h.before.le ht)))

lemma path_mem (ht : t ≤ cut b v) : (v.atTime b.g t).1 ∈ b.closedInside :=
  (h.closed_iff ((arr (h.path ht)).mono widen)).mpr (by rwa [Sky.t_atTime])

lemma path_inside (ht : t < cut b v) : (v.atTime b.g t).1 ∈ b.inside :=
  (h.inside_iff ((arr (h.path ht.le)).mono widen)).mpr (by rwa [Sky.t_atTime])

lemma narrow (p : Arr b.g wall v z) (hz : z.1 ∈ b.closedInside) : Arr b.g lane v z :=
  ⟨h.path ((h.closed_iff p).mp hz), p.eq⟩

lemma gap_cut : b.sheet.gap (v.atTime b.g (cut b v)).1 = 0 :=
  le_antisymm (h.path_mem le_rfl) (le_of_not_gt fun hh => by
    have := (h.inside_iff ((arr (h.path le_rfl)).mono widen)).mp hh
    rw [Sky.t_atTime] at this
    exact lt_irrefl _ this)

lemma heart_cut (ho : v ∈ b.O) : (v.atTime b.g (cut b v)).1 ∈ b.heart :=
  ⟨h.path_mem le_rfl,
    h.vision.misses ((arr (h.path le_rfl)).mono widen).reaches ho.2.outgoing⟩

lemma heart (hc : (v.atTime b.g (cut b v)).1 ∈ b.heart) (ht : t ≤ cut b v) :
    (v.atTime b.g t).1 ∈ b.heart := by
  rcases ht.lt_or_eq with lt|rfl
  · exact h.zone.inside_heart (h.path_inside lt)
  · exact hc

lemma to_heart (hc : (v.atTime b.g (cut b v)).1 ∈ b.heart) (ht : t ≤ cut b v) :
    v.ThroughTo b.g (b.punctured ∩ lane) t :=
  Sky.throughTo_iff.mpr ⟨(h.path ht).livesTo,
    fun _ hr => ⟨(h.heart hc (hr.2.trans (max_le h.before.le ht))).2,
      ((h.path ht).sub hr).finish⟩⟩

lemma escapes (hc : (v.atTime b.g (cut b v)).1 ∈ b.heart) :
    ∀ᶠ r in 𝓝[>] (cut b v), v.ThroughTo b.g (b.punctured ∩ lane) r ∧
      0 < b.sheet.gap (v.atTime b.g r).1 := by
  have ht : Tendsto (fun t => (v,t)) (𝓝[>] cut b v) (𝓝 (v, cut b v)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually ((h.to_heart hc le_rfl).eventually
    (h.zone.punctured_open.inter lane_open)), self_mem_nhdsWithin] with r hr lt
  exact ⟨hr,(h.hit_spec.2.2 r (hr.mono fun _ hx => widen hx.2)).2.mpr lt⟩

lemma send (hc : (v.atTime b.g (cut b v)).1 ∈ b.heart) (ht : t ≤ cut b v) :
    v.atTime b.g t ∈ b.send := by
  obtain ⟨r,⟨hr,hg⟩,lt⟩ := ((h.escapes hc).and self_mem_nhdsWithin).exists
  have p := h.to_heart hc ht
  exact ⟨p.livesTo.finish.2,r,by rw [Sky.t_atTime]; exact ht.trans (le_of_lt lt),
    p.changeStart hr, by rwa [p.livesTo.comp hr.livesTo]⟩

end Start

/-! ## Access -/

def orient : Side → ℝ
  | .receive => -1
  | .send => 1

lemma orient_sign (d : Side) : orient d = 1 ∨ orient d = -1 := by
  cases d; exact Or.inr rfl; exact Or.inl rfl

structure Look (b : Scope e n) (d : Side) (v z : Sky) : Prop extends Start b v where
  arrives : Arr b.g lane v z
  forward : 0 < orient d * (z.t - v.t)

namespace Look

variable (h : Look b d v z)
include h

lemma distinct : z.t ≠ v.t := by
  intro he
  have := h.forward
  rw [he, sub_self, mul_zero] at this
  exact lt_irrefl _ this

lemma wide : Arr b.g wall v z := h.arrives.mono widen

lemma recv (hd : d = .receive) : z.t < v.t := by
  subst d
  simpa [orient] using h.forward

lemma send (hd : d = .send) : v.t < z.t := by
  subst d
  simpa [orient] using h.forward

lemma near : ∀ᶠ z' in 𝓝 z, ∃ v', Look b d v' z' := by
  have h1 := h.arrives.near lane_open h.toStart.near
  have h2 : Continuous fun z : Sky => orient d * (z.t - v.t) :=
    continuous_const.mul (Sky.continuous_t.sub continuous_const)
  filter_upwards [h1, (isOpen_lt continuous_const h2).mem_nhds h.forward]
    with z' ⟨v',ht,hz,hv⟩ hd
  exact ⟨v', hv,hz, by rw [ht]; exact hd⟩

end Look

lemma Start.look_past (h : Start b v) (ht : t < v.t) :
    Look b .receive v (v.atTime b.g t) :=
  ⟨h,arr (h.path (ht.trans h.before).le), by simpa [Sky.t_atTime, orient]⟩

lemma Deck.cover (h : Deck b) (hx : x ∈ b.closedInside)
    (ht : x ∉ e.safety.tent) (hr : d = .receive → x ∈ b.inside) :
    ∃ v p, Look b d v (x,p) := by
  have reg : x ∈ b.sheet.recvRegion Sector.R (orient d) := by
    refine ⟨widen (h.radius hx), fun hd => hr ?_⟩
    cases d; rfl
    norm_num [orient] at hd
  have unit : |orient d| = 1 := by cases d <;> simp [orient]
  obtain ⟨y,hy,ry,p,hi,ne,hs⟩ := h.safety.cover_sight _ unit _ reg hx ht
  let v : Sky := (y,p)
  have j : Start b v := ⟨h, ⟨hy,fun hm => h.hem.laid.rails rfl _ hm ry⟩, hs⟩
  obtain ⟨⟨_,q⟩,rfl,p⟩ := reached (v := v) (Cal.RayOn.of_incidence hi)
  refine ⟨v,q,j,j.narrow (j.fake.mpr p) hx, lt_of_le_of_ne hi.sign (Ne.symm ?_)⟩
  exact mul_ne_zero (abs_pos.mp (unit.symm ▸ zero_lt_one)) (sub_ne_zero.mpr (Ne.symm ne))

/-! ## Other rays cannot meet again -/

def level (b : Scope e n) (d : Side) (v : Sky) (x : V 4) : Prop :=
  x ∈ b.sheet.recvRegion Sector.R (orient d) ∧
    emit b.shell.fi Sector.R (orient d) (sp v.1) x = v.t

namespace Start

variable (h : Start b v) {y : Sky}
include h

lemma incidence (p : Arr b.g wall v z) (hd : 0 ≤ orient d * (z.t - v.t)) :
    Incidence b.shell.fi Sector.R (orient d) v.1 (dir v.2) z.1 :=
  Cal.RayOn.incidence_iff.mpr
    ⟨rad_dir h.ne, hd, Cal.BeamAPI.rayOn_dir.mpr (h.fake.mp p).reaches⟩

lemma level_of (p : Arr b.g wall v z) (hd : 0 ≤ orient d * (z.t - v.t)) :
    level b d v z.1 :=
  ⟨h.header.arena_f.recv (orient_sign d) h.rail (h.incidence p hd),
   h.header.arena_f.emit_eq (orient_sign d) h.rail (h.incidence p hd)⟩

lemma sandwich (p : Arr b.shell.fi wall w z) (q : Arr b.shell.fi wall z y)
    (hw : level b d v w.1) (hy : level b d v y.1) (ht : w.t ≤ z.t) (hs : z.t ≤ y.t) :
    level b d v z.1 := by
  have hp := p.causal ht
  have hq := q.causal hs
  have a := h.header.arena_f
  have gap := BasinAPI.gap_causal a.setting.valid a.setting.facing hq
  have hz : z.1 ∈ b.sheet.recvRegion Sector.R (orient d) :=
    ⟨p.mem, fun hd => gap.1 (hy.1.2 hd)⟩
  exact ⟨hz, le_antisymm ((a.emit_causal (orient_sign d) h.rail hy.1 hq).trans hy.2.le)
    (hw.2.ge.trans (a.emit_causal (orient_sign d) h.rail hz hp))⟩

lemma between (p : Arr b.shell.fi wall w y)
    (hw : level b d v w.1) (hy : level b d v y.1) (ht : t ∈ uIcc w.t y.t) :
    level b d v (w.atTime b.shell.fi t).1 := by
  have q := arr (p.path.sub ht)
  have r := q.symm.trans p
  rw [← w.t_atTime b.shell.fi t, mem_uIcc] at ht
  rcases ht with l|l
  · exact h.sandwich q r hw hy l.1 l.2
  · exact h.sandwich r.symm q.symm hy hw l.1 l.2

lemma flat (p : Arr b.shell.fi wall w y)
    (hw : level b d v w.1) (hy : level b d v y.1) (ht : w.t ≠ y.t) :
    fderiv ℝ (fun a : V 3 × V 4 => emit b.shell.fi Sector.R (orient d) a.1 a.2)
      (sp v.1,w.1) (0, tang (b.shell.fi w.1) w.2) = 0 := by
  let f := fun a : V 3 × V 4 => emit b.shell.fi Sector.R (orient d) a.1 a.2
  by_cases hd : DifferentiableAt ℝ f (sp v.1, w.1)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  have hd1 := hd.hasFDerivAt
  let c := fun t => (sp v.1,(w.atTime b.shell.fi t).1)
  have hc : HasDerivAt c (0,tang (b.shell.fi w.1) w.2) w.t := by
    have hg := (p.lives.sub left_mem_uIcc).deriv
    rw [Sky.atTime_self] at hg
    rw [← Sky.fst_rayGen]
    exact (hasDerivAt_const _ _).prodMk hg.fst
  have h0 := hd1.comp_hasDerivAt_of_eq _ hc (by unfold c; rw [Sky.atTime_self])
  exact (uniqueDiffOn_uIcc ht _ left_mem_uIcc).eq_deriv _ h0.hasDerivWithinAt
    ((hasDerivWithinAt_const _ _ v.t).congr (fun _ hr => (h.between p hw hy hr).2)
      (h.between p hw hy left_mem_uIcc).2)
end Start

namespace Look

variable (h : Look b d v z) {y : Sky}
include h

lemma here : level b d v z.1 := h.level_of h.wide h.forward.le

lemma force (p : Arr b.shell.fi wall w y) (hw : z.1 = w.1) (hy : level b d v y.1)
    (ht : w.t ≠ y.t) : dir z.2 = dir w.2 := by
  have hf := h.flat p (hw ▸ h.here) hy ht
  rw [← hw] at hf
  have hd := h.header.arena_f.emit_deriv (orient_sign d) h.rail
    (h.incidence h.wide h.forward.le) (fun he => h.distinct (congrFun he 0))
    (radius_strict h.arrives.mem) (0,tang (b.shell.fi z.1) w.2)
  dsimp only at hd
  rw [hf] at hd
  let r := (rad v.2)⁻¹
  have hr : 0 < r := inv_pos.mpr (rad_pos_iff.mpr h.ne)
  have q := h.fake.mp h.wide
  have he : (ray b.shell.fi (v.1 0) (sp v.1,dir v.2) (z.1 0)).2 = r • z.2 := by
    change (ray b.shell.fi v.t (rescale r v.phase) z.t).2 = _
    rw [ray_rescale hr, q.phase]
    rfl
  rw [tx_zero_zero, dotProduct_zero, he] at hd
  rw [← dir_smul hr z.2]
  exact (wav_tang_zero_iff q.regular.sliced (smul_ne_zero hr.ne' q.ne)
    p.symm.ne).mp hd.symm

/-- Reached also by a different direction? On this half of the ray,
only at the original Look. -/
lemma unique {z' : Sky} {d' : Side} (k : Look b d' w z') (hw : z.1 = z'.1)
    (hn : dir z.2 ≠ dir z'.2) (p : Cal.ReachI b.shell v.1 v.2 x)
    (q : Cal.ReachI b.shell w.1 w.2 x) (hd : 0 ≤ orient d * (x 0 - v.t)) : x = z.1 := by
  obtain ⟨_,hx,pp⟩ := reached (v := v) p
  obtain ⟨y,rfl,qq⟩ := reached (v := w) q
  have hy := hx ▸ h.level_of pp (hx.symm ▸ hd)
  have r := (k.fake.mp k.wide).symm.trans (k.fake.mp qq)
  rw [hw]
  exact q.unique k.wide.reaches (not_ne_iff.mp (fun ht =>
    hn (h.force r hw hy (Ne.symm ht))))

end Look

/-! ## Looking from the past: can continue without hitting red -/

abbrev endPt (b : Scope e n) (v : Sky) : Sky := v.atTime b.g (cut b v)

lemma end_t : (endPt b v).t = cut b v := Sky.t_atTime ..

lemma Start.arr_end (h : Start b v) : Arr b.g wall v (endPt b v) :=
  (arr (h.path le_rfl)).mono widen

lemma Start.end_level (h : Start b v) : level b .send v (endPt b v).1 :=
  h.level_of h.arr_end (by simpa [end_t, orient] using h.before.le)

lemma Start.end_red (h : Start b v) (hn : (endPt b v).1 ∉ b.heart) :
    (endPt b v).1 = b.sheet.pt (cut b v) (b.shell.src (cut b v)) := by
  have he : sp (endPt b v).1 = (b.shell.red (endPt b v).t).1 :=
    not_ne_iff.mp fun he => hn ⟨h.path_mem le_rfl,he⟩
  rw [← end_t]
  exact (endPt b v).tx_phase.symm.trans (congrArg _ he)

namespace Look

variable {z' : Sky}

lemma red_first (h : Look b .send v z) (k : Look b .send w z') (hw : z.1 = z'.1)
    (hx : z'.1 ∈ b.heart) (hp : (endPt b v).1 ∉ b.heart) (hq : (endPt b w).1 ∉ b.heart) :
    cut b v ≤ cut b w := by
  have p := (k.fake.mp k.wide).symm.trans (k.fake.mp k.arr_end)
  have hb := h.header.arena_f.emit_causal (orient_sign .send) h.rail k.end_level.1
    (p.causal (by rw [end_t]; exact (k.closed_iff k.wide).mp hx.1))
  rw [← hw, h.here.2, ← h.end_level.2, h.end_red hp, k.end_red hq] at hb
  exact (h.header.arena_f.emit_orbit h.rail
    h.header.front.pole_f.ns.sourcePole.orbit).le_iff_le.mp hb

lemma red_unique (h : Look b .send v z) (k : Look b .send w z') (hw : z.1 = z'.1)
    (hx : z.1 ∈ b.heart) (hn : dir z.2 ≠ dir z'.2) :
    (endPt b v).1 ∈ b.heart ∨ (endPt b w).1 ∈ b.heart := by
  by_contra! hh
  obtain ⟨hp,hq⟩ := hh
  have he := le_antisymm (h.red_first k hw (hw ▸ hx) hp hq) (k.red_first h hw.symm hx hq hp)
  have eq : (endPt b v).1 = (endPt b w).1 := by rw [h.end_red hp, k.end_red hq, he]
  have hz := h.unique k hw hn h.arr_end.reaches (eq.symm ▸ k.arr_end.reaches)
    (show 0 ≤ orient .send * ((endPt b v).t - v.t) from by
      simpa [end_t, orient] using h.before.le)
  exact hp (hz.symm ▸ hx)

end Look

lemma perp (p : V 3) : ∃ q : V 3, p ⬝ᵥ q = 0 ∧ q ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := dotProductBilin ℝ ℝ p)
      (by rw [Module.finrank_fin_fun, Module.finrank_self]; decide))

lemma dir_ne (p : V 3) : ∃ᶠ q in 𝓝 p, dir p ≠ dir q := by
  by_contra! hf
  obtain ⟨a,ha,hn⟩ := perp (dir p)
  let L := (dotProductBilin ℝ ℝ a).toContinuousLinearMap
  have he : L =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hf] with q hq
    change a ⬝ᵥ q = 0
    rw [dotProduct_comm, ← rad_smul_dir q, smul_dotProduct, ← hq, ha, smul_zero]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [L.fderiv, fderiv_fun_const] at hd
  exact hn (dotProduct_self_eq_zero.mp (show L a = 0 by rw [hd]; rfl))

lemma Deck.cover_send (h : Deck b) (hx : x ∈ b.heart) (ht : x ∉ e.safety.tent) :
    ∃ v p, Look b .send v (x,p) ∧ (x,p) ∈ b.send := by
  obtain ⟨v,p,j⟩ := h.cover (d := .send) hx.1 ht (by simp)
  obtain ⟨q,ne,w,k⟩ := ((dir_ne p).and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually j.near)).exists
  rcases j.red_unique k rfl hx ne with h1|h2
  · have := j.toStart.send h1 ((j.closed_iff j.wide).mp hx.1)
    rw [j.wide.eq] at this
    exact ⟨_,_,j,this⟩
  · have := k.toStart.send h2 ((k.closed_iff k.wide).mp hx.1)
    rw [k.wide.eq] at this
    exact ⟨_,_,k,this⟩

/-! ## Label mobility -/

variable [RayAPI]

abbrev Coming (b : Scope e n) (z : Sky) := b.sheet.Approaches b.g z.t z.phase
abbrev Rank (b : Scope e n) (z : Sky) := b.sheet.SkyRank b.g z.t z.phase

def tint (b : Scope e n) (z : Sky) := b.sheet.label b.g z.t z.phase
def hue (b : Scope e n) (z : Sky) := b.sheet.labelAt b.g z.t z.phase 0

namespace Deck

variable (h : Deck b)
include h

lemma raw : b.sheet.Raw b.g := h.labels.valid.raw

lemma tint_eq (hz : Coming b z) : b.sheet.step b.g 0 (hue b z) z.t = tint b z :=
  h.raw.step_inv _ (h.labels.label_unit hz) 0

end Deck

namespace Start

variable (h : Start b v)
include h

lemma coming : Coming b v := h.vision.approaches

lemma coming_of (p : Arr b.g wall v z) : Coming b z := by
  unfold Coming
  rw [← p.phase]
  exact LabelAPI.approaches_ray h.coming p.lives.raw

lemma hue_eq (p : Arr b.g wall v z) : hue b z = hue b v := by
  unfold hue labelAt
  rw [← p.phase, h.labels.label_ray h.coming p.lives.raw, labelAt, h.raw.step_comp]

lemma rank (p : Arr b.g wall v z)
    (hor : z.t ≤ v.t ∨ b.sheet.gap z.1 = 0) : Rank b z := by
  have hk : b.sheet.SkyRank b.g z.t (pRay b.g v.t v.phase z.t) := by
    rcases hor with le|he
    · exact h.labels.rank_past h.coming h.vision.rank
        (fun _ lt => h.vision.lens (h.vision.past lt.le) lt.ne) _ le
    · exact h.vision.hit_rank p.reaches he
  rw [pRay,p.phase] at hk
  exact (h.labels.rank_rescale (h.coming_of p)
    (inv_pos.mpr (rad_pos_iff.mpr p.ne))).mp hk

end Start

namespace Deck

variable {p : V 3} (h : Deck b)
include h

lemma tint_diff (hz : Coming b (x,p)) :
    DifferentiableAt ℝ (b.sheet.label b.g (x 0)) (sp x,p) :=
  ((h.labels.label_cd hz).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

lemma tint_cont (hz : Coming b (x,p)) :
    ContinuousAt (fun q => tint b (x,q)) p :=
  (h.tint_diff hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

/-- Can perturb the direction so that label avoids any prescribed finite set. -/
lemma vary (hz : Coming b (x,p)) (hr : Rank b (x,p)) {S : Set (V 3)} (hs : S.Finite) :
    ∃ᶠ q in 𝓝 p, tint b (x,q) ∉ S := by
  by_contra! hh
  have he : (fun q => tint b (x,q)) =ᶠ[𝓝 p] fun _ => tint b (x,p) := by
    have h1 := (hs.sdiff (t := {tint b (x,p)})).isClosed
    have h2 := (h.tint_cont hz).eventually (h1.isOpen_compl.mem_nhds (by simp))
    filter_upwards [hh,h2] with q hq he using by_contra fun ne => he ⟨hq,ne⟩
  obtain ⟨q,hq,hn⟩ := perp p
  apply hn
  apply hr q hq
  have hd := (h.tint_diff hz).hasFDerivAt.comp p
    ((hasFDerivAt_const (sp x) p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_const _ _)) q

lemma cover_recv (hx : x ∈ b.inside) (ht : x ∉ e.safety.tent) :
    ∃ v p, Look b .receive v (x,p) ∧ (x,p) ∈ b.recv := by
  obtain ⟨v,p,j⟩ := h.cover (d := .receive) (h.zone.inside_heart hx).1 ht (fun _ => hx)
  have hr := j.rank j.wide (.inl (j.recv rfl).le)
  have hf := h.vary (j.coming_of j.wide) hr
    (finite_singleton (b.shell.sink (x 0)) |>.insert (b.shell.src (x 0)))
  obtain ⟨q,ne,w,k⟩ := (hf.and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually j.near)).exists
  exact ⟨_,_,k,hx,k.arrives.ne,k.coming_of k.wide,
    fun he => ne (.inl he), fun he => ne (.inr he)⟩

end Deck

/-! ## Codimension-two blacklist

We can discard rays with a prescribed hue, or meeting a prescribed
curve. Not just for countably many vertices: all tests can quantify over
**arbitrary** eligible vertices by which the rays were accessed. -/

def Thin (B : Set Sky) : Prop := dimH B ≤ 5

lemma Thin.union {A B} (ha : Thin A) (hb : Thin B) : Thin (A ∪ B) := by
  unfold Thin; rw [dimH_union]; exact max_le ha hb

lemma thin_iUnion {ι : Sort*} [Countable ι] {A : ι → Set Sky} (ha : ∀ i, Thin (A i)) :
    Thin (⋃ i, A i) := by
  unfold Thin; rw [dimH_iUnion]; exact iSup_le ha

abbrev Five := ℝ × V 3 × ℝ

def screen (f : Five → Sky) : Set Sky := f '' {x | ContDiffAt ℝ 1 f x}

lemma thin_screen (f : Five → Sky) : Thin (screen f) := by
  suffices h : dimH (screen f) ≤ dimH (univ : Set Five) by
    rw [Real.dimH_univ_eq_finrank] at h
    simpa [Thin, Five, Module.finrank_prod, Module.finrank_fin_fun] using h
  refine (dimH_image_le_of_locally_lipschitzOn ?_).trans (dimH_mono (subset_univ _))
  intro x hx
  obtain ⟨K,t,ht,hk⟩ := ContDiffAt.exists_lipschitzOnWith hx
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht, hk⟩

def trail (b : Scope e n) (f : ℝ → V 4) : Set Sky :=
  screen (fun u => (Sky.atTime b.g (f u.1,u.2.1) u.2.2))

lemma thin_trail (b : Scope e n) (f : ℝ → V 4) : Thin (trail b f) := thin_screen _

lemma mem_trail {f : ℝ → V 4} (hf : ContDiffAt ℝ 1 f t)
    (p : Arr b.g wall v z) (q : Cal.ReachI b.shell v.1 v.2 (f t)) :
    z ∈ trail b f := by
  obtain ⟨y,hy,ry⟩ := reached (v := v) q
  have r : Arr b.g wall (f t,y.2) z := by rw [← hy]; exact ry.symm.trans p
  exact ⟨(t,y.2,z.t),r.lives.cd1.comp_of_eq _
    (((hf.comp (t,y.2,z.t) contDiffAt_fst).prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
    (mapsTo_univ _ _) rfl, r.eq⟩

def plate (b : Scope e n) (t : ℝ) (l : V 3) (u : Five) : Sky :=
  let p := b.sheet.step b.g 0 l t
  let ray := b.sheet.skyInv b.shell.fi t u.2.1 p
  Sky.atTime b.g (Sky.ofPhase t (u.2.1,u.1 • ray)) u.2.2

def wash (b : Scope e n) (l : V 3) : Set Sky :=
  ⋃ t : ℚ, screen (plate b t l)

lemma thin_wash (b : Scope e n) (l : V 3) : Thin (wash b l) :=
  thin_iUnion fun _ => thin_screen _

namespace Start

variable (h : Start b v)
include h

lemma full_sky (p) (hp : rad p = 1) :
    b.sheet.Approaches b.shell.fi v.t (sp v.1,p) ∧
      b.sheet.SkyRank b.shell.fi v.t (sp v.1,p) :=
  ⟨h.header.arena_f.approaches _ (widen (h.radius (h.zone.inside_heart h.inside).1)).2
    (rad_pos_iff.mp (hp.symm ▸ zero_lt_one)), h.vision.vertex.rank p hp⟩

omit h in
private lemma via_velocity (p : Arr b.g wall v z) (q : Five → V 3)
    (he : dir v.2 = q (rad v.2,sp v.1,z.t))
    (hc : ContDiffAt ℝ 1 q (rad v.2,sp v.1,z.t)) :
    z ∈ screen (fun r => Sky.atTime b.g (Sky.ofPhase v.t (r.2.1,r.1 • q r)) r.2.2) := by
  let u : Five := (rad v.2,sp v.1,z.t)
  let k (r : Five) := Sky.ofPhase v.t (r.2.1,r.1 • q r)
  have he : dir v.2 = q u := he
  have kd : ContDiffAt ℝ 1 k u :=
    Sky.cd_ofPhase.contDiffAt.comp u (contDiffAt_const.prodMk
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.smul hc)))
  have ke : k u = v := by
    unfold k; rw [← he]
    change Sky.ofPhase _ (_,rad v.2 • _) = v
    rw [rad_smul_dir]
    exact Sky.ofPhase_phase _
  exact ⟨u,p.lives.cd1.comp_of_eq u (kd.prodMk contDiffAt_snd.snd)
    (mapsTo_univ _ _) (Prod.ext ke rfl),
    show Sky.atTime b.g (k u) z.t = z by rw [ke,p.eq]⟩

omit h in
lemma set_sky {q : ℝ → V 3 → V 3 → V 3} (t : ℝ) (l : V 3) (u : Five)
    (hq : ContDiffAt ℝ 1 (fun r : ℝ × V 3 × V 3 => q r.1 r.2.1 r.2.2) (t,u.2.1,l)) :
    ContDiffAt ℝ 1 (fun r : Five => q t r.2.1 l) u :=
  hq.comp_of_eq u (contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
    (mapsTo_univ _ _) rfl

lemma plate_mem (p : Arr b.g wall v z) :
    z ∈ screen (plate b v.t (hue b v)) := by
  unfold plate
  simp only [h.tint_eq h.coming]
  let u : Five := (rad v.2,sp v.1,z.t)
  let q (r : Five) := b.sheet.skyInv b.shell.fi v.t r.2.1 (tint b v)
  have hf := h.header.arena_f.labeling
  have hu : rad (tint b v) = 1 := h.labels.label_unit h.coming
  have hn : tint b v ≠ 0 := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have hc : ContDiffAt ℝ 1 q u :=
    set_sky v.t (tint b v) u (hf.sky_cd h.full_sky hn)
  have he : dir v.2 = q u :=
    (hf.sky h.full_sky _).2.2 _ (rad_dir h.ne)
      (h.vision.label.symm.trans (angle_eq hu).symm)
  exact via_velocity p q he hc

lemma wash_mem (p : Arr b.g wall v z) : z ∈ wash b (hue b v) := by
  have ht := h.path h.before.le
  have hn : Tendsto (v.atTime b.g) (𝓝 v.t) (𝓝 v) := by
    have := ht.livesTo.deriv.continuousAt.tendsto
    rwa [Sky.atTime_self] at this
  obtain ⟨r,hr,hv⟩ := Rat.denseRange_cast.mem_nhds
    ((gt_mem_nhds h.before).and (hn.eventually h.near))
  have q := (arr (h.path hr.le)).mono widen
  have := hv.plate_mem (q.symm.trans p)
  rw [Sky.t_atTime,h.hue_eq q] at this
  exact mem_iUnion.mpr ⟨r,this⟩

end Start

/-! ## Poles -/

def pole (b : Scope e n) (q : ℝ → V 3) : Set Sky :=
  wash b (q 0) ∪ trail b (fun t => b.sheet.pt t (q t))

def poles (b : Scope e n) : Set Sky :=
  pole b b.shell.src ∪ pole b b.shell.sink

lemma thin_poles (b : Scope e n) : Thin (poles b) :=
  let h (q) : Thin (pole b q) := (thin_wash ..).union (thin_trail ..)
  (h _).union (h _)

lemma Start.off_pole {q} (h : Start b v) (p : Arr b.g wall v z)
    (hq : b.sheet.Orbit b.g q) (hn : z ∉ pole b q) :
    b.sheet.label b.shell.fi (v.1 0) (sp v.1,dir v.2) ≠ q v.t ∧
      ∀ x, Incidence b.shell.fi Sector.R 1 v.1 (dir v.2) x → b.sheet.gap x = 0 →
        angle (sp x) ≠ q (x 0) := by
  constructor
  · intro he
    have he' : tint b v = q v.t := h.vision.label.trans he
    have ht : hue b v = q 0 := by
      change b.sheet.step b.g _ (tint b v) 0 = _
      rw [he', hq.step]
    exact hn (.inl (ht ▸ h.wash_mem p))
  intro x hx hg he
  have hm := h.vision.fake.mpr
    (Cal.BeamAPI.rayOn_dir.mp (Cal.RayOn.of_incidence hx))
  have hx' : b.sheet.pt (x 0) (q (x 0)) = x := by
    rw [b.sheet.pt_eq _ (hq.rad _), ← he]
    exact b.sheet.radGraph.proj_eq hg
  have hphi : ContDiffAt ℝ 1 (fun a : ℝ × V 3 => b.sheet.phase a.1 a.2) (x 0,q (x 0)) :=
    (h.labels.valid.reg.phase _ (hq.rad _)).of_le (by norm_num)
  have hcd : ContDiffAt ℝ 1 (fun t => b.sheet.pt t (q t)) (x 0) :=
    contDiffAt_id.tx (hphi.comp_of_eq (x 0)
      (contDiffAt_id.prodMk (hq.cd h.raw).contDiffAt) (mapsTo_univ _ _) rfl).fst
  exact hn (.inr (mem_trail hcd p (by rwa [hx'])))

lemma Start.ordinary (h : Start b v) (p : Arr b.g wall v z)
    (hn : z ∉ poles b) : v ∈ b.O := by
  have ns := h.header.pole.ns
  have a := h.off_pole p ns.sourcePole.orbit (fun hm => hn (.inl hm))
  have c := h.off_pole p ns.sinkPole.orbit (fun hm => hn (.inr hm))
  exact ⟨h.eligible.1,h.sight,⟨a.1,c.1⟩, fun _ j hg => ⟨a.2 _ j hg,c.2 _ j hg⟩⟩

/-! ## Legs for packet propagation

A stroke is a Look that's ordinary and inside the heart. We also
ensure `region`: in the receive case use only negative looks.
The point of interaction sits in a stroke. Propagate along this
stroke (between interior central test and point of interaction,
and also onwards if this is the testing ray as opposed to the probes).
-/

lemma Look.lens (j : Look b d v z) (k : Look b d v w) (hne : z.t ≠ w.t) :
    Lens b.g z.t z.phase w.t := by
  obtain ⟨r,p,hz,hw⟩ : ∃ r, v.ThroughTo b.g wall r ∧ z.t ∈ uIcc v.t r ∧ w.t ∈ uIcc v.t r := by
    cases d
    · rcases le_total z.t w.t with h|h
      · exact ⟨_,j.wide.path,right_mem_uIcc,mem_uIcc.mpr (.inr ⟨h,(k.recv rfl).le⟩)⟩
      · exact ⟨_,k.wide.path,mem_uIcc.mpr (.inr ⟨h,(j.recv rfl).le⟩),right_mem_uIcc⟩
    · rcases le_total w.t z.t with h|h
      · exact ⟨_,j.wide.path,right_mem_uIcc,mem_uIcc.mpr (.inl ⟨(k.send rfl).le,h⟩)⟩
      · exact ⟨_,k.wide.path,mem_uIcc.mpr (.inl ⟨(j.send rfl).le,h⟩),right_mem_uIcc⟩
  rw [← j.wide.phase]
  exact p.livesTo.raw.lens_sub (fun _ ht ne => j.vision.lens (p.sub ht) (Ne.symm ne)) hz hw hne

variable {side : Side}

structure Stroke (b : Scope e n) (side d : Side) (v z : Sky) : Prop extends Look b d v z where
  ok : v ∈ b.O
  closed : z.1 ∈ b.closedInside
  back : side = .receive → d = .receive

namespace Stroke

variable (h : Stroke b side d v z)
include h

lemma le : z.t ≤ cut b v := (h.closed_iff h.wide).mp h.closed

lemma heart : z.1 ∈ b.heart := by
  have := h.toStart.heart (h.heart_cut h.ok) h.le
  rwa [h.wide.eq] at this

lemma region : z ∈ b.region side := by
  cases side with
  | receive =>
    have := h.zone.recv_past (h.zone.O_recv h.ok) (h.recv (h.back rfl)).le
    rwa [h.wide.eq] at this
  | send =>
    have := h.toStart.send (h.heart_cut h.ok) h.le
    rw [h.wide.eq] at this
    exact ⟨this,h.heart⟩

lemma move (hd : 0 < orient d * (z.t + s - v.t)) (hl : z.t + s ≤ cut b v) :
    Stroke b side d v (z.advance b.g s) := by
  have p := arr (h.path hl)
  have he := (h.arrives.symm.trans p).eq
  rw [Sky.t_atTime] at he
  rw [Sky.advance, he]
  exact ⟨⟨h.toStart, p, by rwa [Sky.t_atTime]⟩, h.ok, h.path_mem hl, h.back⟩

lemma during (hs : Stroke b side d v (z.advance b.g s))
    (ht : Stroke b side d v (z.advance b.g t)) (u) (hu : u ∈ uIcc s t) :
    Stroke b side d v (z.advance b.g u) := by
  have f := hs.forward
  have g := ht.forward
  have m := hs.le
  have n := ht.le
  rw [Sky.t_advance] at f g m n
  rw [mem_uIcc] at hu
  apply h.move
  · rcases orient_sign d with e|e <;> rw [e] at f g ⊢ <;> grind
  · grind

lemma zero : Stroke b side d v (z.advance b.g 0) :=
  (Sky.advance_zero ..).symm ▸ h

/-- A short-of-vertex central test. -/
lemma central : ∃ c, Stroke b side d v (z.advance b.g c) ∧ orient d * c < 0 ∧
    z.advance b.g c ∈ b.eligible := by
  have hy : Tendsto (z.atTime b.g) (𝓝 v.t) (𝓝 v) := by
    have := h.arrives.symm.lives.deriv.continuousAt.tendsto
    rwa [h.arrives.symm.eq] at this
  have freq : ∃ᶠ t in 𝓝 v.t, t ∈ uIoo v.t z.t :=
    mem_closure_iff_frequently.mp (by rw [closure_uIoo h.distinct.symm]; exact left_mem_uIcc)
  obtain ⟨t,hne,ht⟩ := (freq.and_eventually (hy.eventually h.toStart.near)).exists
  have add : z.t + (t-z.t) = t := by abel
  change min v.t z.t < t ∧ t < max v.t z.t at hne
  have hf := h.forward
  refine ⟨t-z.t, h.move ?_ ?_, ?_, by rw [Sky.advance,add]; exact ht.eligible⟩
  · rcases orient_sign d with e|e <;> rw [e] at hf ⊢ <;> grind
  · have := h.le; have := h.before; grind
  · rcases orient_sign d with e|e <;> rw [e] at hf ⊢ <;> grind

lemma past (hd : d = .receive) (hs : s ≤ 0) : Stroke b side d v (z.advance b.g s) := by
  have ht := add_le_of_nonpos_right (a := z.t) hs
  exact h.move (by simpa [hd, orient] using ht.trans_lt (h.recv hd)) (ht.trans h.le)

lemma finish (hd : d = .send) :
    ∃ u ≥ (0 : ℝ), Stroke b side d v (z.advance b.g u) ∧
      ∀ᶠ s in 𝓝[>] u, Look b d v (z.advance b.g s) ∧
        z.advance b.g s ∈ b.send ∧ (z.advance b.g s).1 ∉ b.closedInside := by
  have he : z.t + (cut b v - z.t) = cut b v := by abel
  refine ⟨_, sub_nonneg.mpr h.le, h.move (by simpa [he,hd,orient] using h.before) he.le, ?_⟩
  have hv : Tendsto (fun r => z.t + r) (𝓝[>] (cut b v - z.t)) (𝓝[>] cut b v) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · nth_rw 3 [← he]
      exact tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs using he.ge.trans_lt (by gcongr; exact hs)
  filter_upwards [hv.eventually (h.escapes (h.heart_cut h.ok)),
    hv.eventually self_mem_nhdsWithin] with s ⟨hp,hg⟩ lt
  have q := arr (hp.mono inter_subset_right)
  have he' := (h.arrives.symm.trans q).eq
  rw [Sky.t_atTime] at he'
  have hp' := arr hp
  rw [Sky.advance, he']
  exact ⟨⟨h.toStart, q, by simpa [hd,orient,Sky.t_atTime] using h.before.trans lt⟩,
    ⟨q.ne,_,le_rfl,(hp'.symm.trans hp').path, by rw [Sky.atTime_self]; exact hg⟩, not_le.mpr hg⟩

end Stroke

lemma Look.lives (h : Look b d v z) (k : Look b d v (z.advance b.g s)) :
    z.LivesFor b.g s := by
  have := (h.arrives.symm.trans k.arrives).lives
  rwa [Sky.t_advance] at this

lemma region_dilate (h : Deck b) (hz : z ∈ b.region side) (hs : 0 < s) :
    z.dilate s ∈ b.region side := by
  cases side with
  | receive => exact h.zone.recv.dilate hz hs
  | send => exact ⟨h.zone.send.dilate hz.1 hs,hz.2⟩

/-! ## Privacy -/

variable [Cal.HeaderWeak] [Cal.PortAPI]

variable {m : ℕ}

open Cal
open Generic.Waves

abbrev house (b : Scope e n) (m : ℕ) := b.shell.rep m

structure Showplace (b : Scope e n) (m : ℕ) : Prop extends Deck b where
  many : Header e.farm (cap false) (house b m)

lemma house_beam (m : ℕ) (hv : v ∈ b.O) : Beam e.farm (house b m) v.1 v.2 := by
  simpa only [house,beam_rep] using hv.2

lemma Deck.launch (h : Deck b) (hv : v ∈ b.O) : Start b v := ⟨h,h.zone.O_eligible hv⟩

lemma Start.self_reach (h : Start b v) (m) : ReachI (house b m) v.1 v.2 v.1 :=
  h.vision.start

/-! ## Internal privacy -/

def Clear (b : Scope e n) (m : ℕ) (v : Sky) := ClearX (cap false) (house b m) v.1 v.2

/-- No grazing or ghost meetings on the given half. -/
structure Safe (b : Scope e n) (m : ℕ) (d : Side) (v z w : Sky) : Prop where
  grazing (k : ℤ) : ¬ Grazes (house b m) v w k
  only {k x} : x ∈ jointI (house b m) v w k →
    0 ≤ orient d * (x 0 - v.t) → x = z.1

private structure Alone (b : Scope e n) (m : ℕ) (v w : Sky) : Prop where
  g {k} : Grazes (house b m) v w k → k = 0
  i {k y} : y ∈ jointI (house b m) v w k → k = 0
  x {k y} : y ∈ jointX (cap false) (house b m) v w k → k = 0

private lemma eventually_alone (h : Deck b) (hv : v ∈ b.O) (hw : w ∈ b.O) :
    ∀ᶠ m in atTop, Alone b m v w := by
  obtain ⟨N,A,ha,B,hb,hj⟩ := h.header.joints (a₀ := v) (b₀ := w)
    (I := fun _ => univ) (U := fun _ => univ) hv.2 hw.2 (by simp) (by simp)
  have c := hj v (mem_of_mem_nhds ha) w (mem_of_mem_nhds hb) hv.2.sight hw.2.sight
  filter_upwards [eventually_gt_atTop N] with m hm
  have zero (k : ℤ) (he : (k * m).natAbs ≤ N) : k = 0 := by
    by_contra ne
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    exact hm.not_ge ((Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ne)).trans he)
  have echo (k : ℤ) : ((k * (m : ℤ) : ℤ) : ℝ) * b.shell.P = k * (house b m).P := by
    rw [house, Shell.rep_P, Int.cast_mul, Int.cast_natCast, mul_assoc]
  constructor
  · intro k hg
    exact zero k (c.grazes (by unfold Grazes; rw [echo]; exact hg)).1
  · intro k y hy
    have hy' : y ∈ jointI b.shell v w (k * m) :=
      ⟨hy.1, by rw [echo]; exact hy.2⟩
    exact zero k (c.i hy').1
  · intro k y hy
    have hy' : y ∈ jointX (cap false) b.shell v w (k * m) :=
      ⟨hy.1, by rw [echo]; exact hy.2⟩
    exact zero k (c.x hy').1

lemma Deck.eventually_clear (h : Deck b) (hv : v ∈ b.O) :
    ∀ᶠ m in atTop, Clear b m v := by
  filter_upwards [eventually_alone h hv hv] with m hm using
    fun _ y a b => hm.x (y := y) ⟨a,b⟩

lemma tint_dir (he : z.1 = w.1)
    (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) (ht : tint b z ≠ tint b w) :
    dir z.2 ≠ dir w.2 := by
  intro hd
  apply ht
  have label (a : Sky) (hn : a.2 ≠ 0) :
      b.sheet.label b.g (a.1 0) (sp a.1, dir a.2) = tint b a :=
    Geometry.Sheet.LabelAPI.label_rescale b.sheet b.g a.t a.phase
      (inv_pos.mpr (rad_pos_iff.mpr hn))
  rw [← label z hz, ← label w hw, he, hd]

variable {z' : Sky} {d' : Side}

lemma Stroke.eventually_safe (j : Stroke b side d v z) (l : Stroke b side d' w z')
    (he : z.1 = z'.1) (ht : tint b z ≠ tint b z') :
    ∀ᶠ m in atTop, Safe b m d v z w := by
  filter_upwards [eventually_alone j.toDeck j.ok l.ok] with m h
  constructor
  · intro k hk
    obtain rfl := h.g hk
    rw [Grazes, Int.cast_zero, zero_mul] at hk
    have hh : hue b z = hue b z' := by
      rw [j.hue_eq j.wide, l.hue_eq l.wide]; exact hk
    have time : z.t = z'.t := congrFun he 0
    apply ht
    rw [← j.tint_eq (j.coming_of j.wide), ← l.tint_eq (l.coming_of l.wide), hh, time]
  · intro k x hx
    obtain rfl := h.i hx
    have q := hx.2
    rw [Int.cast_zero,zero_mul,tx_zero_zero,add_zero] at q
    exact j.unique l.toLook he (tint_dir he j.wide.ne l.wide.ne ht) hx.1 q

lemma Safe.avoid (h : Safe b m d v z w) (j : Look b d v z) (k : ℤ) :
    ¬ ReachI (house b m) w.1 w.2 (v.1 + tx (k * (house b m).P) 0) := by
  intro hr
  have hx : v.1 ∈ jointI (house b m) v w k := ⟨j.self_reach _, hr⟩
  have he := h.only hx (show 0 ≤ _ * (v.t - v.t) by simp)
  exact j.distinct (congrFun he.symm 0)

lemma Safe.pair {a c : Pose} (j : Look b d a.source z) (l : Look b d' c.source z')
    (h : Safe b m d a.source z c.source) (h' : Safe b m d' c.source z' a.source) :
    Pose.Pair (house b m) a c :=
  ⟨h.grazing, h'.avoid l, h.avoid j⟩

/-! ## Across configurations -/

/-- External privacy, also excluding unshifted meeting. -/
structure Far (b : Scope e n) (m : ℕ) (v w : Sky) : Prop where
  grazing (k : ℤ) : ¬ Grazes (house b m) v w k
  away {k x} : x ∉ jointI (house b m) v w k

lemma Far.symm (p : Showplace b m) (h : Far b m v w) : Far b m w v := by
  refine ⟨fun _ hk => h.grazing _ (p.many.grazing.symm hk), ?_⟩
  intro k x hx
  exact h.away (k := -k) ⟨hx.2, by
    rw [Int.cast_neg, neg_mul, add_assoc, ← tx_add, add_neg_cancel,
      add_zero,tx_zero_zero,add_zero]
    exact hx.1⟩

lemma Far.safe (h : Far b m v w) : Safe b m d v z w :=
  ⟨h.grazing, fun hx => (h.away hx).elim⟩

lemma Far.privacy (p : Showplace b m) {a c : Pose} (j : Look b d a.source z)
    (l : Look b d' c.source z') (h : Far b m a.source c.source) :
    Pose.Pair (house b m) a c ∧ Pose.Apart (house b m) a c :=
  ⟨Safe.pair j l h.safe (h.symm p).safe, fun _ _ hx hy => h.away ⟨hx,hy⟩⟩

def veil (b : Scope e n) (m : ℕ) (w : Sky) : Set Sky :=
  ⋃ k : ℤ,
    wash b (b.sheet.labelAt b.g w.t w.phase (k * (house b m).P)) ∪
    trail b (fun t => (w.atTime b.g t).1 - tx (k * (house b m).P) 0)

lemma thin_veil (b : Scope e n) (m : ℕ) (w : Sky) : Thin (veil b m w) :=
  thin_iUnion fun _ => (thin_wash ..).union (thin_trail ..)

lemma Look.far (j : Look b d v z) (hn : z ∉ veil b m w) : Far b m v w := by
  constructor
  · intro k he
    change hue b v = b.sheet.labelAt b.g w.t w.phase (k * (house b m).P) at he
    exact hn (mem_iUnion.mpr ⟨k,.inl (he ▸ j.wash_mem j.wide)⟩)
  intro k x hx
  obtain ⟨y,he,q⟩ : ∃ y : Sky, y.1 = x + tx (k * (house b m).P) 0 ∧ Arr b.g wall w y :=
    reached hx.2
  refine hn (mem_iUnion.mpr ⟨k,.inr (mem_trail (t := y.t) ?_ j.wide ?_)⟩)
  · exact (q.lives.cd1.comp_of_eq _ (contDiffAt_const.prodMk contDiffAt_id)
      (mapsTo_univ _ _) rfl).fst.sub contDiffAt_const
  · rw [q.eq,he,add_sub_cancel_right]
    exact hx.1

/-! ## Narrowing

The halo and a time cutoff can be fixed in advance. Off these sets on
the strict half-arc we avoid even the closure. We thicken at a point
on the arc by varying its own launch; work with strict half-arcs
(black tests can be taken there). Thus the closure argument needs no
margin on reaching the closed outer edge by the probe ray. -/

structure Shield (b : Scope e n) (d : Side) (v z : Sky) (U R : Set (V 4)) : Prop where
  shadow {y} : Look b d v y → y.1 ∈ closure R → y.1 ∈ U ∧ z.t - 1 ≤ y.t
  tail : d = .receive → ∀ᶠ y in 𝓝 z, ∀ s ≤ -2,
    (y.advance b.g s).1 ∈ b.closedInside ∧ (y.advance b.g s).1 ∉ R

variable {U : Set (V 4)}

private lemma Safe.narrow (p : Showplace b m) {a : Pose}
    (h : Safe b m d v z a.source) (hv : v ∈ b.O) (ha : a.source ∈ b.O)
    (hu : U ∈ 𝓝 z.1) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ᶠ v' in 𝓝 v, v'.t = v.t →
      ∀ y, Look b d v' y → y.1 ∈ a.tube (house b m) ε → y.1 ∈ U := by
  let G : Set (V 4) := {x | orient d * (x 0 - v.t) < 0}
  have go : IsOpen G :=
    isOpen_lt (continuous_const.mul ((continuous_apply _).sub continuous_const)) continuous_const
  have hi (k) : jointI (house b m) v a.source k ⊆ interior (G ∪ U) := by
    intro x hx
    by_cases hx' : x ∈ G
    · exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (go.mem_nhds hx') subset_union_left)
    · rw [h.only hx (le_of_not_gt hx')]
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hu subset_union_right)
  obtain ⟨N,A,hA,B,hB,hj⟩ := p.many.joints (I := fun _ => G ∪ U) (U := fun _ => univ)
    (house_beam m hv) (house_beam m ha) hi (by simp)
  obtain ⟨δ,hδ,bδ⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (p.zone.O.isOpen.mem_nhds ha))
  filter_upwards [gt_mem_nhds hδ] with ε he
  filter_upwards [hA,p.zone.O.isOpen.mem_nhds hv] with v' hv' o'
  intro eq y l hy
  obtain ⟨k,w,hw,hx⟩ := hy
  have joint : y.1 ∈ jointI (house b m) v' w k := ⟨l.wide.reaches,hx⟩
  obtain ⟨wb,wo⟩ := bδ (show w ∈ Metric.ball a.source δ from hw.trans he)
  have j := hj _ hv' _ wb (house_beam m o').sight (house_beam m wo).sight
  have hd := l.forward
  rw [eq] at hd
  exact ((j.i joint).2 (h.grazing _)).1.resolve_left hd.not_gt

lemma Look.thicken (j : Look b d v z) {P : Sky → Prop} (hp : ∀ᶠ w in 𝓝 v, P w) :
    ∀ᶠ y in 𝓝 z, ∃ w, Look b d w y ∧ w.t = v.t ∧ P w := by
  have hf : Continuous fun y : Sky => orient d * (y.t - v.t) :=
    continuous_const.mul (Sky.continuous_t.sub continuous_const)
  filter_upwards [j.arrives.near lane_open (j.toStart.near.and hp),
    (isOpen_lt continuous_const hf).mem_nhds j.forward]
    with y ⟨w,e,h,hv,p⟩ hd using ⟨w,⟨hv,h,by rw [e]; exact hd⟩,e,p⟩

lemma Look.tail (j : Look b .receive v z) (hs : s ≤ 0) :
    Look b .receive v (z.advance b.g s) ∧ (z.advance b.g s).1 ∈ b.closedInside := by
  have ht := (add_le_of_nonpos_right hs).trans_lt (j.recv rfl)
  have k := j.look_past ht
  have he := (j.arrives.symm.trans k.arrives).eq
  rw [Sky.t_atTime] at he
  rw [Sky.advance,he]
  exact ⟨k,j.path_mem (ht.trans j.before).le⟩

lemma shield (p : Showplace b m) (l : Look b d v z)
    {N : ℕ} {a : Stack N}
    (h : ∀ i c, Safe b m d v z (a.pose i c).source)
    (hv : v ∈ b.O) (ha : ∀ i c, (a.pose i c).source ∈ b.O) (hu : U ∈ 𝓝 z.1) :
    ∀ᶠ ε : ℝ in 𝓝 0, Shield b d v z U (a.region (house b m) ε) := by
  have ht : {x : V 4 | z.t - 1 ≤ x 0} ∈ 𝓝 z.1 :=
    (continuous_apply 0).continuousAt (le_mem_nhds (sub_one_lt z.t))
  obtain ⟨K,hk,kc,ks⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu ht)
  have hn := eventually_all.mpr fun i => eventually_all.mpr fun c =>
    (h i c).narrow p hv (ha i c) hk
  filter_upwards [hn] with ε he
  have hn' : ∀ᶠ w in 𝓝 v, w.t = v.t → ∀ y, Look b d w y →
      y.1 ∈ a.region (house b m) ε → y.1 ∈ K := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with w hw
    rintro eq y j ⟨i,c,hy⟩
    exact hw i c eq y j hy
  constructor
  · intro y j hy
    apply ks
    by_contra hnk
    have f := tendsto_id.prodMk_nhds (tendsto_const_nhds (x := y.2)) |>.eventually (j.thicken hn')
    have n : ∀ᶠ x in 𝓝 y.1, x ∉ K := kc.isOpen_compl.mem_nhds hnk
    obtain ⟨x,hx,ne,w,hw,eq,hm⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      (n.and f)).exists
    exact ne (hm eq _ hw hx)
  · rintro rfl
    filter_upwards [l.thicken hn',
      Sky.continuous_t.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one z.t))]
      with y ⟨w,j,eq,hj⟩ hy
    intro s hs
    obtain ⟨k,hk⟩ := j.tail (show s ≤ 0 by grind)
    refine ⟨hk, fun hr => ?_⟩
    have no : z.t - 1 ≤ (y.advance b.g s).t := (ks (hj eq _ k hr)).2
    rw [Sky.t_advance] at no
    grind

/-! ## Shortlist principle -/

/-- A vertex is public (w.r.t. a blacklist) if one of its looks avoids
the blacklist. -/
def Public (b : Scope e n) (B : Set Sky) (v : Sky) : Prop :=
  ∃ d z, Look b d v z ∧ z ∉ B

lemma Public.mono {B B' : Set Sky} (h : Public b B v) (sub : B' ⊆ B) : Public b B' v := by
  obtain ⟨d,z,j,hz⟩ := h
  exact ⟨d,z,j,fun hm => hz (sub hm)⟩

/-- Given a cap on private sample size, there's a thin blacklist such
that no failure uses only public vertices. -/
lemma shortlist {C I : Type*} [Countable I] (p : Showplace b m)
    (V : C → I → Sky) (fail : C → Prop)
    {N : ℕ} (cap : ∀ a : Fin N → C, (∀ i, fail (a i)) →
      (∀ i k, i ≠ k → ∀ r s, Far b m (V (a i) r) (V (a k) s)) → False) :
    ∃ B, Thin B ∧ ∀ c, (∀ r, Public b B (V c r)) → ¬ fail c := by
  by_contra! h
  have draw (n) : ∃ a : Fin n → C, (∀ i, fail (a i)) ∧
      ∀ i k, i ≠ k → ∀ r s, Far b m (V (a i) r) (V (a k) s) := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨a,ha,hp⟩ := ih
      let B := ⋃ i, ⋃ s, veil b m (V (a i) s)
      obtain ⟨c,hc,fc⟩ := h B (thin_iUnion fun _ => thin_iUnion fun _ => thin_veil ..)
      have pr (i r s) : Far b m (V c r) (V (a i) s) := by
        obtain ⟨d,z,j,hz⟩ := hc r
        exact j.far (fun hv => hz (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,hv⟩⟩))
      refine ⟨Fin.cons c a, ?_, ?_⟩
      · intro i
        cases i using Fin.cases <;> simp [fc,ha]
      · intro i k
        cases i using Fin.cases <;> cases k using Fin.cases <;>
          simp only [Fin.cons_zero, Fin.cons_succ]
        · exact fun ne => (ne rfl).elim
        · exact fun _ => pr _
        · exact fun _ r s => (pr _ s r).symm p
        · exact fun ne => hp _ _ (fun he => ne (congrArg _ he))
  obtain ⟨a,f,g⟩ := draw N
  exact cap a f g

/-! ## Choosing a basis of probes

Given finitely many arc tests over a basepoint and density of nonblacklisted
directions there, we can choose four simultaneous public probes with

* labels all different (including distinct from those arc labels),
* momenta giving a basis of spacetime null covectors.

Indeed strict interior or boundary gives a cone in which there's freedom
to vary the angular label throughout. -/

private lemma choose_distinct {X Y : Type*} {n : ℕ} (P : Fin n → X → Prop) (c : X → Y)
    (h : ∀ i, ∀ S : Set Y, S.Finite → ∃ x, P i x ∧ c x ∉ S) :
    ∃ a : Fin n → X, (∀ i, P i (a i)) ∧ ∀ i j, i ≠ j → c (a i) ≠ c (a j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha,hd⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    obtain ⟨b,hb,ne⟩ := h 0 _ (finite_range fun i => c (a i))
    have ne' (i) : c (a i) ≠ c b := fun he => ne ⟨i,he⟩
    refine ⟨Fin.cons b a, ?_, ?_⟩
    · intro i; cases i using Fin.cases <;> simp [hb,ha]
    · intro i k
      cases i using Fin.cases <;> cases k using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact fun e => (e rfl).elim
      · exact fun _ => (ne' _).symm
      · exact fun _ => ne' _
      · exact fun e => hd _ _ (fun he => e (congrArg _ he))

namespace Deck

variable (h : Deck b)
include h

lemma area_heart (hx : x ∈ b.area side) : x ∈ b.heart := by
  cases side
  · exact h.zone.inside_heart hx
  · exact hx

lemma cone (hx : x ∈ b.area side) (ht : x ∉ e.safety.tent) :
    ∃ d, (∃ v p, Look b d v (x,p)) ∧
      (side = .receive → d = .receive) ∧
      ∀ v p, Look b d v (x,p) → Rank b (x,p) := by
  have hc := (h.area_heart hx).1
  by_cases hi : x ∈ b.inside
  · exact ⟨.receive,h.cover hc ht (fun _ => hi), fun _ => rfl,
      fun _ _ j => j.rank j.wide (.inl (j.recv rfl).le)⟩
  · refine ⟨.send,h.cover hc ht (by simp), ?_,
      fun _ _ j => j.rank j.wide (.inr (le_antisymm hc (le_of_not_gt hi)))⟩
    rintro rfl
    exact (hi hx).elim

lemma basis (hx : x ∈ b.area side) (ht : x ∉ e.safety.tent)
    {S : Set (V 3)} (hs : S.Finite) {B : Set Sky} (hb : poles b ⊆ B)
    (hd : Dense {p | (x,p) ∉ B}) :
    ∃ d, ∃ v : Fin 4 → Sky, ∃ p : Fin 4 → V 3,
      (∀ i, Stroke b side d (v i) (x,p i) ∧ Public b B (v i) ∧ tint b (x,p i) ∉ S) ∧
      (∀ i j, i ≠ j → tint b (x,p i) ≠ tint b (x,p j)) ∧
      (Matrix.of fun i => Sky.cov b.g (x,p i)).det ≠ 0 := by
  obtain ⟨d,⟨v₀,p₀,j₀⟩,hd',hr⟩ := h.cone hx ht
  let U := {p | ∃ v, Look b d v (x,p)}
  have ho : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun p ⟨_,j⟩ =>
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually j.near
  have ha := h.area_heart hx
  have sl := h.sliced _ ha.1
  let M := fun p : Fin 4 → V 3 => Matrix.of fun i => Sky.cov b.g (x,p i)
  obtain ⟨p,hp,hdet⟩ : ∃ p : Fin 4 → V 3, (∀ i, p i ∈ U) ∧ (M p).det ≠ 0 :=
    wav_basis sl.self_of_nhds ho ⟨p₀,v₀,j₀⟩
  have cm : ContinuousAt M p := by
    apply continuousAt_pi.mpr
    intro i
    obtain ⟨_,j⟩ := hp i
    have cs := Sky.sm_cov (h.sm x ha) sl j.arrives.ne
    exact cs.self_of_nhds.continuousAt.comp
      (f := fun q : Fin 4 → V 3 => (x,q i)) (x := p)
      (continuousAt_const.prodMk (continuous_apply _).continuousAt)
  have hdets := cm.matrix_det.eventually_ne hdet
  rw [nhds_pi] at hdets
  obtain ⟨I,_,T,hT,sub⟩ := Filter.mem_pi.mp hdets
  let P := fun i q => q ∈ U ∧ q ∈ T i ∧ (x,q) ∉ B ∧ tint b (x,q) ∉ S
  have pick (i) (S' : Set (V 3)) (hs' : S'.Finite) : ∃ q, P i q ∧ tint b (x,q) ∉ S' := by
    obtain ⟨_,j⟩ := hp i
    have hf := h.vary (j.coming_of j.wide) (hr _ _ j) (hs.union hs')
    obtain ⟨q,hq,hq'⟩ := (hf.and_eventually (eventually_eventually_nhds.mpr
      (show ∀ᶠ q in 𝓝 (p i), q ∈ U ∧ q ∈ T i from inter_mem (ho.mem_nhds (hp i)) (hT i)))).exists
    obtain ⟨_,k⟩ := hq'.self_of_nhds.1
    have hm := (h.tint_cont (k.coming_of k.wide)).eventually
      ((hs.union hs').isClosed.isOpen_compl.mem_nhds hq)
    obtain ⟨q',hg,⟨hu,ht⟩,hne⟩ := ((mem_closure_iff_frequently.mp (hd q)).and_eventually
      (hq'.and hm)).exists
    exact ⟨q', ⟨hu,ht,hg,fun e => hne (.inl e)⟩, fun e => hne (.inr e)⟩
  obtain ⟨q,hq,ne⟩ := choose_distinct P (fun r => tint b (x,r)) pick
  choose v hv using show ∀ i, ∃ v, Look b d v (x,q i) from fun i => (hq i).1
  refine ⟨d,v,q,fun i => ?_,ne,sub (fun i _ => (hq i).2.1)⟩
  obtain ⟨_,_,hn,hne⟩ := hq i
  exact ⟨⟨hv i, (hv i).ordinary (hv i).wide (fun e => hn (hb e)),ha.1,hd'⟩,
    ⟨_,_,hv i,hn⟩,hne⟩

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Radio
