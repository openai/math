module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.PatrolCitadel
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Boardwalk
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Editing: correction by the continuity method

Finish the proof of EditAPI, using low stability (PortalAPI), our
quantitative estimates (`Score`) and the qualitative wave tools
(`Citadel`).

## Continuity methods

Qualitative part of correction of a WKB approximation. See Edit
and Citadel for context / toolkit. Here we can use ordinary frequency
and all constants/costs can vary with the problem. (We still use
ultrapowers for the proofs.)

* Strict derivative estimate in our gauges (with derivative loss).
* Compactness with periodicity in all directions: high-norm bounded
  implies pointwise ultralimit; even convergence in lower norms,
  retention of bounds and extension condition.
* `Press.prints`: from an approximation (a solution if we allow its
  own error), produce an exact solution by homotopy in the error term.
  Use compactness under the bootstrap condition 'Inside', and the
  ability to recover high regularity and solve locally for a small
  change in the equation, under wave stability conditions. The one
  outstanding task: show that any intermediate solution indeed has
  that stability and lies strictly within the bootstrap threshold.
* `BoundCopy`: stable solution with high regularity. Its linearized
  problem with data variations is solvable.
* `path`: on a parameter domain, under a local uniqueness condition,
  those linearized solutions give actual first variations. First
  construct nearby solutions for continuity (restart with updated
  data); then apply local estimates to trial secants (which needn't
  a priori be periodic).
* `isolate` is how we'll get that local uniqueness. If solutions are
  unique in the bootstrap range, actually much further inside, then
  coherence of approximations for negligible changes in parameters
  suffices.

## Laser scale estimates

* `ProofCopy`: any solution in bootstrap range at some homotopy time.
  Lemmas here are about the hyper-solution (homotopy time also hyper).
  The hypotheses for low stability apply; get qualitative higher
  regularity also.
* Compare with approximation. Error small gives low energy difference
  small (use also a priori bootstrap gap), hence also a high-order
  gap estimate by prolonged propagation. Enough both to beat the
  bootstrap and to retain high frequencies with the right bounds.
* Compare with another solution to deduce uniqueness. Existence follows
  by our ordinary continuity argument above.
* Linear analogue (`flow_bound`). Use for WKB trial variations on top
  of the approximation, applying Taylor on the hyper-small steps to
  extract the linearized error (including trace contribution), then
  comparing to linearization on the actual solution.
* Much higher orders, with less stringent bounds: polynomial dependence
  for the solution via repeated nonlinear propagation, comparing to
  trace. At each stage we already have polynomial estimates somewhat
  lower, so tune to an appropriate polynomial frequency. For flow
  use linear propagation against a diagonal (trace) trial.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Pen
open SmoothBranching.Extensions

variable {d : Deck} {q b j m : ℕ} {t a : Hy ℝ}

lemma Tone.veil {P : Hy ℝ} {A : Set Sp} {f : Hy (Sp → G)}
    (h : Tone P A j a f) (hd : d.Firm q b) (hP : Ev (1 ≤ P)) :
    Tone P A j a (d.veil • f) := by
  intro x hx
  have g := Tone.of_jb ((veil_high hd _).jb j.lt_succ_self) hP x (.of_forall trivial)
  simpa only [one_mul] using! Wig.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) g (h x hx)

lemma two_costs {x y : Hy ℝ} (h : x ≺₀ a) (g : y ≺₀ a) :
    ∃ r : Hy ℝ, r ≺₀ a ∧ x ≲ r ∧ y ≲ r :=
  (bound_total x y).elim (fun k => ⟨_, g, k, .rfl⟩) (fun k => ⟨_, h, .rfl, k⟩)

/-- Strict derivative test (and continuity if t=0 and a=1). -/
lemma Book.strict {X T : Request} {x y : Hy Request}
    (S : Book d b) (le : j ≤ b - 1)
    (hX : Size (j + 4) X) (hT : Size (j + 4) T)
    (hx : x - X ≺₀g[reqGauge (j + 4)] 1)
    (hy : y - x - t • T ≺₀g[reqGauge (j + 4)] a)
    (ht : t ≺ 1) (ht' : t ≲ a) (ha : a ≲ 1) :
    ∃ e : Hy ℝ, e ≺₀ a ∧ Tone 1 univ j e (task d y - task d x - t • dot d X T) := by
  have s := S.all_setting le
  obtain ⟨c, c', cz⟩ := hx
  obtain ⟨r, r', rz⟩ := hy
  have f := hX.tune (m := j + 1) le_rfl
  have g := hT.tune (m := j + 1) le_rfl
  have dx : Tune 1 univ (j + 1) c (x - X) := .of_req (.of_ball c') le_rfl s.freq
  have xok : Tune 1 univ (j + 1) 1 x :=
    by simpa only [sub_add_cancel] using (dx.mono (by ugrow [cz])).add f
  have st : Tune _ _ _ t _ := (g.scale t).mono (by ugrow [])
  have up := xok.add (st.mono ht.bound)
  have dy : Tune 1 univ (j + 1) r (y - (x + t • T)) := by
    simp only [← sub_sub]
    exact .of_req (.of_ball r') le_rfl s.freq
  have yok : Tune 1 univ (j + 1) 1 y :=
    by simpa only [sub_add_cancel] using (dy.mono (by ugrow [rz, ha])).add up
  have h₁ := s.task_lip up yok dy
  have h₂ := s.increment xok st ht.bound
  have h₃ := s.dot_lip f xok dx st
  obtain ⟨_, k, b₂, b₃⟩ := two_costs (show 1 * t * t ≺₀ a by ugrow [ht, ht'])
    (show 1 * c * t ≺₀ a by ugrow [cz, ht'])
  obtain ⟨_, l, b₁, s⟩ := two_costs (show 1 * r ≺₀ a by ugrow [rz]) k
  refine ⟨_, l, (((h₁.mono b₁).add (h₂.mono (b₂.trans s))).add (h₃.mono (b₃.trans s))).congr (.of_forall ?_)⟩
  intro
  rw [dot_scale', dot_scale']
  abel

abbrev Tiny (j : ℕ) (x : Hy Spread) (a : Hy ℝ) :=
  x.1 ≺₀g[reqGauge j] a ∧ x.2 ≺₀g[Iso j univ] a

lemma r_iff {x : Hy Request} :
    x ≺₀g[reqGauge j] a ↔ x.1 ≺₀g[slotsGauge] a ∧ x.2 ≺₀g[Iso j univ] a :=
  bank.evValid.prod_iff Iso_valid.evValid

lemma r_lower {x : Hy Request} (h : x ≺₀g[reqGauge j] a) (le : m ≤ j) :
    x ≺₀g[reqGauge m] a :=
  r_iff.mpr ⟨(r_iff.mp h).1, (r_iff.mp h).2.iso_of_le le⟩

namespace Tiny

variable {x : Hy Spread}

lemma front (h : Tiny j x a) : face x ≺₀g[reqGauge j] a :=
  r_iff.mpr ⟨(r_iff.mp h.1).1, h.2⟩

lemma zero : Tiny j 0 a :=
  ⟨purse.evValid.zero, Iso_valid.evValid.zero⟩

lemma lower (h : Tiny j x a) (le : m ≤ j) : Tiny m x a :=
  ⟨r_lower h.1 le, h.2.iso_of_le le⟩

end Tiny

namespace Station

variable {X T : Spread} {x y : Hy Spread}
variable (S : Station d q b) (le : j ≤ b - 1) (hX : Trial d (j + 4) X)
include S le hX

lemma strict_error (hT : Trial d (j + 4) T)
    (hx : Tiny (j + 4) (x - X) 1) (hy : Tiny (j + 4) (y - x - t • T) a)
    (ht : t ≺ 1) (ht' : t ≲ a) (ha : a ≲ 1) :
    err d y - err d x - t • lin d X T ≺₀g[Iso j univ] a := by
  obtain ⟨_, e, h⟩ := S.strict le hX.front.pen_size hT.front.pen_size
    (x := face x) (y := face y) hx.front hy.front ht ht' ha
  obtain ⟨_, r, k⟩ := S.strict le hX.ready.pen_size hT.ready.pen_size
    (x := x.1) (y := y.1) hx.1 hy.1 ht ht' ha
  obtain ⟨z, c, le, le'⟩ := two_costs e r
  have net := (h.mono le).sub ((k.mono le').veil S.firm (.of_forall le_rfl))
  refine GBound.trans_rel (r := z) (net.wrap.congr (.of_forall ?_)) (by ugrow [c])
  intro
  apply uncurry_injective
  rw [uncurry_curry]
  change _ = (err d y).uncurry - (err d x).uncurry - t • (lin d X T).uncurry
  rw [err_uncurry, err_uncurry, lin_uncurry, smul_sub, smul_sub, smul_sub, smul_comm t d.veil]
  abel

lemma error_cont (h : Tiny (j + 4) (y - X) 1) :
    err d y - err d X ≺₀g[Iso j univ] 1 := by
  simpa only [zero_smul, sub_zero] using S.strict_error le hX Trial.zero
    (x := X) (y := y) (t := 0) (a := 1)
    (by simpa only [sub_self] using Tiny.zero) (by simpa)
    (by ugrow []) .zero .rfl

end Station

open Branching.Micro SmoothBranching.Micro

/-! ## Compactness -/

abbrev Twice (d : Deck) (u : State) := u.Per univ ∧ Function.Periodic u d.P

lemma repeats (p : 0 < d.P) (x : Sp) {u : State} (h : Twice d u) :
    ∃ y ∈ (fun z => tx z.1 z.2) '' (Icc 0 d.P ×ˢ cube), u.uncurry y = u.uncurry x := by
  obtain ⟨m, a, -⟩ := existsUnique_add_zsmul_mem_Ico p (x 0) 0
  rw [zero_add] at a
  obtain ⟨k, c⟩ := exists_grid_cube (sp x)
  refine ⟨_, ⟨(_, _), ⟨Ico_subset_Icc_self a, c⟩, rfl⟩, ?_⟩
  rw [uncurry_tx, h.2.zsmul m _, h.1 _ trivial]
  rfl

abbrev Limits (v : State) (u : Hy State) :=
  ∀ t x, Tendsto (fun i => @u i t x) uf (𝓝 (v t x))

variable {u : Hy State} {v : State}

lemma Limits.iso (h : Limits v u) {R : ℝ} (k : Ev (Iso j univ u R)) :
    Iso j univ v R :=
  Gauge.ofNorm_valid.cube_of_tendsto (g := fun i => (@u i).uncurry)
    (fun _ _ => tendsto_ofNorm.mpr (h ..)) k

lemma Limits.twice (h : Limits v u) (k : Ev (Twice d u)) : Twice d v :=
  ⟨fun t ht x n => tendsto_nhds_unique_of_eventuallyEq (h ..) (h ..)
    (k.mono fun k => k.1 t ht x n),
    fun t => funext fun x => tendsto_nhds_unique_of_eventuallyEq (h ..) (h ..)
      (k.mono fun k => congrFun (k.2 t) x)⟩

lemma has_limits (h : u ≲g[Iso j univ] 1) :
    ∃ v : State, Limits v u ∧ (Iso j univ).mem v := by
  obtain ⟨C, _, c⟩ := Iso_valid.evValid.bound_one.mp h
  have all (t x) := near_of_isCompact (isCompact_closedBall _ C) (x := u t x)
    (c.mono fun h => mem_closedBall_zero_iff.mpr (Iso_eval h trivial _))
  choose v _ g using all
  exact ⟨v, g, C, Limits.iso g c⟩

lemma limits_zero (h : u ≺₀g[Iso j univ] 1) : Limits 0 u := by
  intro t x
  refine tendsto_ofNorm.mp (fun e he => (Iso_valid.evValid.little_one.mp h e he).mono fun k => ?_)
  change ‖u t x - 0‖ ≤ _
  rw [sub_zero]
  exact Iso_eval k trivial x

lemma vanishing (h : Limits 0 u) (k : u ≲g[Iso 12 univ] 1)
    (p : 0 < d.P) (r : Ev (Twice d u)) :
    u ≺₀g[Iso 6 univ] 1 := by
  have loc := k.iso_tendsCOn (v := 0) (j := 0) (by decide) (fun _ => h ..)
  have point (x : Hy Sp) : Gauge.ofNorm.Tendsto (fun i => (@u i).uncurry (@x i)) uf 0 := by
    obtain ⟨y, g⟩ := ev_exists.mp (r.mono fun t => repeats p x t)
    obtain ⟨z, _, m⟩ := near_of_isCompact ((isCompact_Icc.prod isCompact_cube).image
      (continuous_fst.tx continuous_snd)) ((ev_and.mp g).1)
    have l := (loc z trivial).tendsto.comp (tendsto_id.prodMk m.tendsto)
    have f : Tendsto (fun i => (@u i).uncurry (@x i)) uf (𝓝 0) :=
      l.congr' ((ev_and.mp g).2)
    exact tendsto_ofNorm.mpr f
  have low : u ≺₀g[Iso 0 univ] 1 := by
    refine Iso_valid.evValid.little_one.mpr fun e he => ?_
    have all : Ev (∀ x, Gauge.ofNorm (u.uncurry x - 0) e) :=
      ev_forall.mpr fun x => point x e he
    simp only [sub_zero] at all
    exact all.mono fun g => Gauge.cube_zero_iff.mpr ⟨he.le, fun x _ => g x⟩
  obtain ⟨_, c, b⟩ := low
  exact (GBound.iso_interp (.of_ball c) k (θ := 1 / 2) (by constructor <;> norm_num)
    (k := 12) (j := 6) (by norm_num)).trans_rel (by ugrow [b])

lemma Limits.shift (h : Limits v u) (w : State) : Limits (v - w) (u - w) :=
  fun t x => (h t x).sub tendsto_const_nhds

lemma Limits.canon [ParaPhysAPI] [RegAPI] (h : Limits v u)
    (k : u - v ≺₀g[Iso 6 univ] 1)
    (per : Ev ((u - v).Per univ)) (c : Ev (∀ t, d.vault.Canon (u t))) (s : ℝ) :
    d.vault.Canon (v s) := by
  have o : IsOpen d.vault.out := (Ha.tor_ball _).isOpen
  have r := limits_zero (k.iso_extendPhys (k := 0) per d.vault.st (.of_forall o))
  funext x
  symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((h s x).sub tendsto_const_nhds)
    (r s x) (c.mono fun t => ?_)
  change _ = d.vault.cut (u s - v s) x
  rw [map_sub, t s]
  rfl

/-! ## Homotopy -/

open Deck

variable {n : ℕ}

structure Press (d : Deck) (q b n : ℕ) : Prop extends Station d q b where
  large : 1000 * W ≤ n
  room : 20 * n ≤ b

lemma Press.range (S : Press d q b n) :
    1000000000000 ≤ n ∧ 20 * n ≤ b := ⟨S.large, S.room⟩

/-- Regularity, support and periodicity of an approximation.
No estimate yet. -/
structure Edition (d : Deck) (b n : ℕ) (p : Request) (A : State) : Prop where
  input : d.Ready b p
  echo : Echo d p
  trial : Trial d (10 * n) (p, A)
  per : Function.Periodic A d.P

/-- Homotopy from the approximation (with its own equation
error) to an exact solution (zero equation error). -/
structure Proofread (d : Deck) (n : ℕ) (K : ℝ) (p : Request) (A : State)
    (τ : ℝ) (v : State) : Prop where
  inside : Inside n K A v
  trial : Trial d (4 * n) (p, v)
  per : Function.Periodic v d.P
  eq : EqOn (err d (p, v)).uncurry (τ • err d (p, A)).uncurry d.field

abbrev gap (K : ℝ) := (K ^ 200)⁻¹

lemma gap_pos {K : ℝ} (pos : 0 < K) : 0 < gap K :=
  inv_pos.mpr (pow_pos pos _)

variable {K τ : ℝ} {p : Request} {A : State}

lemma Edition.start (e : Edition d b n p A) (pos : 0 < K) :
    Proofread d n K p A 1 A :=
  ⟨by rw [Inside, sub_self]; exact Iso_valid.mono Iso_valid.zero (gap_pos pos).le,
    e.trial.lower (by omega), e.per, by rw [one_smul]; exact fun _ _ => rfl⟩

lemma Edition.zero_iff (e : Edition d b n p A) :
    Proofread d n K p A 0 v ↔ Inside n K A v ∧ d.Exact (4 * n) p v := by
  constructor
  · rintro ⟨i, h, g, a⟩
    rw [zero_smul] at a
    exact ⟨i, h.patch, g, a⟩
  · rintro ⟨i, h, g, a⟩
    exact ⟨i, ⟨(e.trial.lower (by omega)).ready, h⟩, g, by rw [zero_smul]; exact a⟩

def success (d : Deck) (n : ℕ) (K : ℝ) (p : Request) (A : State) : Set ℝ :=
  {τ | ∃ v, Proofread d n K p A τ v}

lemma limit_eq {u : Hy State} {v g : State} (h : u - v ≺₀g[Iso j univ] 1)
    (k : Near (𝓝 τ) t) (r : Ev (EqOn u.uncurry (t • g).uncurry d.field)) :
    EqOn v.uncurry (τ • g).uncurry d.field := by
  intro x hx
  have f : Tendsto (fun i => (@u i).uncurry x - v.uncurry x) uf (𝓝 0) :=
    limits_zero h _ _
  symm
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique_of_eventuallyEq
    ((k.tendsto.smul (tendsto_const_nhds (x := g.uncurry x))).sub tendsto_const_nhds)
    f
  exact r.mono fun r => congrArg (· - _) (r hx).symm

namespace Press

variable (S : Press d q b n) (e : Edition d b n p A)
include S e

lemma limit_success [ParaPhysAPI] [RegAPI]
    (k : Near (𝓝 τ) t) (r : Ev (t ∈ success d n K p A)) :
    τ ∈ success d n K p A := by
  have := S.range
  obtain ⟨u, h⟩ := ev_exists.mp r
  have gap := h.mono Proofread.inside
  have cost : u - A ≲g[Iso (4 * n) univ] 1 :=
    ⟨_, gap, Budget.Bound.const _⟩
  have t := e.trial.lower (m := 4 * n) (by omega)
  have net := Iso_valid.evValid.add cost (Iso_valid.bound_const t.patch.ext.iso)
  simp only [sub_add_cancel] at net
  obtain ⟨v, a, i⟩ := has_limits net
  have both : Ev (Twice d u) := h.mono fun h => ⟨h.trial.patch.ext.per, h.per⟩
  have w := a.twice both
  have diff : Ev (Twice d (u - v)) :=
    both.mono fun g => ⟨fun t ht x n => congrArg₂ (· - ·) (g.1 t ht x n) (w.1 t ht x n), g.2.sub w.2⟩
  have tiny := vanishing (by simpa using a.shift v)
    ((Iso_valid.evValid.sub net (Iso_valid.bound_const i)).iso_of_le (by omega))
    (one_pos.trans_le S.firm.period) diff
  have c := a.canon tiny (diff.mono fun g => g.1)
    (h.mono fun h => h.trial.patch.ext.canon)
  have trial : Trial d (4 * n) (p, v) :=
    ⟨t.ready, ⟨i, w.1, c⟩, fun s x hx => tendsto_nhds_unique_of_eventuallyEq (a.shift p.2 s x)
      tendsto_const_nhds (h.mono fun h => h.trial.patch.vanishes s x hx)⟩
  have sep : Tiny 6 ((p, u) - (p, v)) 1 :=
    ⟨by change p - p ≺₀g[reqGauge 6] 1; rw [show p - p = 0 by simp]; exact purse.evValid.zero,
    tiny⟩
  exact ⟨v, (a.shift A).iso gap, trial, w.2, limit_eq
    (S.error_cont (j := 2) (by omega) (trial.lower (by omega)) sep) k (h.mono Proofread.eq)⟩

theorem closed [ParaPhysAPI] [RegAPI] : IsClosed (success d n K p A) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun τ h => eventually_iff_near.mpr fun _ k => ?_
  exact ev_not.mpr (fun f => h (S.limit_success e k f))

open Patrol

lemma cost (le : j + 4 ≤ 10 * n) : Wide j (err d (p, A)) :=
  S.error_wide (by have := S.range; omega) (e.trial.lower le)

variable [RegAPI] [PanelAPI] [Reactor.API] [ParaPhysAPI]
    (r : Proofread d n K p A τ v)
    (yard : Yard d q b (4 * n) (face (p, v)))
include r yard

lemma persist_aux (lo : 4 * n ≤ j) (hi : j + 54 ≤ b)
    (f : Wide (j + 50) (τ • err d (p, A))) :
    Trial d j (p, v) := by
  have hw : W ≤ 4 * n := by have := S.range; unfold W; omega
  have s := yard.persist r.trial hw (m := j + 50) (by omega) (by omega)
    (e.input.pen_lower (by omega)) f
    ((S.error_inner e.trial.patch.vanishes
      (S.cost e (j := 0) (by have := S.range; omega)).1).pen_scale τ) r.eq
  exact s.lower (by omega)

lemma persist : Trial d (9 * n) (p, v) := by
  have := S.range
  exact S.persist_aux e r yard (by omega) (by omega)
    (High.raw.mp ((S.cost e (by omega)).high.scale τ))

lemma persist_zero (z : τ = 0) : Trial d (b - W) (p, v) := by
  have := S.range
  refine S.persist_aux e r yard (by unfold W; omega) (by unfold W; omega) ?_
  rw [z, zero_smul]
  exact (Ext.pen_zero (d := d)).pen_wide

lemma interior_point [PaladinAPI] (pos : 0 < K)
    (strict : Iso (4 * n) univ (v - A) (gap K / 2)) :
    τ ∈ interior (success d n K p A) := by
  refine mem_interior_iff_mem_nhds.mpr (eventually_iff_near.mpr fun t k => ?_)
  have := S.range
  have h := S.persist e r yard
  have y := yard.renew h (by unfold W; omega) (by omega)
  have c := S.cost e (j := 9 * n) (by omega)
  have f := S.error_inner e.trial.patch.vanishes c.1
  have g := err_per (x := (p, A)) S.firm e.echo e.per
  have tiny : (t - τ) • err d (p, A) ≺₀g[Iso (9 * n) univ] 1 := by
    have l := near_nhds_iff.mp k
    change |t - τ| ≺ 1 at l
    simpa only [one_mul] using Iso_valid.evValid.smul_left
      (show t - τ ≺₀[Budget.base] 1 by ugrow [l]) (Iso_valid.bound_const c.2)
  obtain ⟨w, s, a⟩ := y.nudge (p := p) (u := v) (f := (t - τ) • err d (p, A))
    y.own (.of_forall y.echo) (.of_forall h)
    (.of_forall ⟨(fun s ht => (c.1 s ht).map ((t - τ) • ·)), f.pen_scale _,
      fun z => congrArg ((t - τ) • ·) (g z)⟩) tiny
  have z := Iso_valid.evValid.little_one.mp (s.iso_of_le (by omega : 4 * n ≤ _)) _
    (half_pos (gap_pos pos))
  filter_upwards [a, z] with _ a z
  refine ⟨v + w, ?_, a.1.lower (by omega), a.2.1, ?_⟩
  · simpa only [add_halves, sub_add_eq_add_sub] using! Iso_valid.add strict z
  · intro x hx
    have e : (err d (p, v + w)).uncurry x - (err d (p, v)).uncurry x =
        (t - τ) • (err d (p, A)).uncurry x := a.2.2 hx
    rw [r.eq hx, sub_smul] at e
    exact sub_left_inj.mp e

omit r yard in
theorem prints [PaladinAPI] (pos : 0 < K)
    (good : ∀ τ ∈ Icc 0 1, ∀ v, Proofread d n K p A τ v →
      Yard d q b (4 * n) (face (p, v)) ∧ Iso (4 * n) univ (v - A) (gap K / 2)) :
    Proofread d n K p A 0 (d.edit n K p A) := by
  have step {τ} (k : τ ∈ Icc 0 1) (r : τ ∈ success d n K p A) :
      τ ∈ interior (success d n K p A) :=
    let ⟨_, r⟩ := r
    let ⟨y, i⟩ := good τ k _ r
    S.interior_point e r y pos i
  have one : 1 ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h := isPreconnected_Icc.subset_of_closure_inter_subset isOpen_interior
    ⟨1, one, step one ⟨_, e.start pos⟩⟩ (fun _ t => step t.2
      (closure_minimal interior_subset (S.closed e) t.1))
  obtain ⟨_, r⟩ := interior_subset (h (left_mem_Icc.mpr zero_le_one))
  have ex : ∃ v, Inside n K A v ∧ d.Exact (4 * n) p v := ⟨_, e.zero_iff.mp r⟩
  exact e.zero_iff.mpr (Classical.epsilon_spec ex)

end Press

/-! ## Exact solutions and their path regularity -/

/-- Exact solution with the reserves for flow and path arguments. -/
structure BoundCopy (d : Deck) (q b n : ℕ) (X : Spread) : Prop extends Press d q b n where
  yard : Yard d q b (b - W) (face X)
  echo : Echo d X.1
  trial : Trial d (b - W) X
  eq : EqOn (err d X).uncurry 0 d.field

namespace BoundCopy

variable {X : Spread} (C : BoundCopy d q b n X)
include C

lemma per : Function.Periodic X.2 d.P :=
  C.yard.echo.2

lemma exact (le : m ≤ b - W) : d.Exact m X.1 X.2 :=
  ⟨(C.trial.lower le).patch, C.per, C.eq⟩

lemma lower (lo : W ≤ j) (le : j ≤ b - W) :
    Yard d q b j (face X) :=
  C.yard.renew (C.trial.lower le) lo (le.trans (Nat.sub_le ..))

lemma light [PaladinAPI] {x : Hy Spread} (lo : W ≤ j) (le : j ≤ b - W)
    (h : Ev (Trial d j x)) (k : Tiny j (x - X) 1) :
    glow d j (face X) (face x) :=
  PaladinAPI.lit C.firm (C.lower lo le).charge
    (r_iff.mp k.1).1 k.2 (h.mono fun h => h.patch.ext.per)

variable [RegAPI] [PanelAPI] [PaladinAPI] [Reactor.API] [ParaPhysAPI]

lemma flow (h : d.Ready b p) : Level d X (b - 3 * W) p (d.flow X.1 X.2 p) := by
  have := C.range
  have le : b - 2 * W + 4 ≤ b - W := by unfold W; omega
  have hi := le.trans (Nat.sub_le ..)
  exact (C.lower (j := b - 2 * W) (by unfold W; omega) (by omega)).flow
    (by unfold W; omega) (by unfold W; omega) hi (C.trial.lower le) (h.pen_lower hi)

lemma shift (h : d.Ready b p) :
    d.flow X.1 X.2 (d.shift p) = advance d.P (d.flow X.1 X.2 p) := by
  have := C.range
  exact C.yard.flow_move (C.trial.lower (by unfold W; omega)) C.echo.2
    ((C.flow h).lower (by unfold W; omega))

omit [RegAPI] in
/-- Local solvability with continuity. No continuity claim about the
particular choice by 'edit' yet! -/
lemma restart {y : Hy Request} (e : Ev (Echo d y))
    (r : Ev (d.Ready (b - W) y)) (h : y - X.1 ≺₀g[reqGauge (b - W)] 1) :
    ∃ w : Hy State, w - X.2 ≺₀g[Iso (b - 3 * W) univ] 1 ∧ Ev (d.Exact (b - 3 * W) y w) := by
  have := C.range
  let j := b - 2 * W
  have lo : W ≤ j := by unfold j W; omega
  have high : j + 4 ≤ b - W := by unfold j W; omega
  have hi : j ≤ b - W := by omega
  let x : Hy Spread := (y, y.2 - X.1.2 + X.2)
  have near : Tiny (b - W) (x - X) 1 :=
    ⟨h, by simpa only [x, Prod.snd_sub, add_sub_cancel_right] using (r_iff.mp h).2⟩
  have a : Ev (Trial d (b - W) x) := r.mono fun r => by
    have t := ((Trial.diagonal r).sub (Trial.diagonal C.trial.ready)).add C.trial
    change Trial _ _ (y - X.1 + X.1, y.2 - X.1.2 + X.2) at t
    rw [sub_add_cancel] at t
    exact t
  have t := a.mono fun a => a.lower hi
  have k : Ev (Echo d (face x)) :=
    e.mono fun e => ⟨e.1, (e.2.sub C.echo.2).add C.per⟩
  have tiny : err d X - err d x ≺₀g[Iso j univ] 1 := by
    simpa using Iso_valid.evValid.neg
      (C.error_cont (by omega) (C.trial.lower high) (near.lower high))
  obtain ⟨w, f, g⟩ := (C.lower lo hi).nudge (C.light lo hi t (near.lower hi)) k t (by
    filter_upwards [a, e, k] with _ a e k
    have room := high.trans (Nat.sub_le ..)
    have l := C.error_wide room (C.trial.lower high)
    have u := C.error_wide room (a.lower high)
    exact ⟨(l.sub u).1, (C.error_inner C.trial.patch.vanishes l.1).pen_sub
      (C.error_inner a.patch.vanishes u.1),
      (err_per C.firm C.echo C.per).sub (err_per (x := x) C.firm e k.2)⟩) tiny
  have le : b - 3 * W ≤ j - 100 := by unfold j W; omega
  refine ⟨x.2 + w, ?_, g.mono fun g => ⟨(g.1.lower le).patch, g.2.1, fun z hz => ?_⟩⟩
  · exact (Iso_valid.evValid.add (near.2.iso_of_le (by omega))
      (f.iso_of_le le)).congr (.of_forall (sub_add_eq_add_sub ..))
  exact (sub_left_inj.mp (g.2.2 hz)).trans (C.eq hz)

/-- Two solutions are close to the copy. Given secant data, make the
corresponding trial secant (using flow at the copy and a trace
adjustment). This trial is good to first order, so compare it with
the actual solution by a local correction estimate. -/
lemma secant {x y : Hy Spread}
    (dx : Ev (BoundCopy d q b n x)) (dy : Ev (BoundCopy d q b n y))
    (hx : Tiny (b - 3 * W) (x - X) 1) (hy : Tiny (b - 3 * W) (y - X) 1)
    (hp : d.Ready b p) (ht : t ≺ 1)
    (data : y.1 - x.1 - t • p ≺₀g[reqGauge b] t) :
    y.2 - x.2 - t • d.flow X.1 X.2 p ≺₀g[Iso (keepLevel b) univ] t := by
  have := C.range
  let j := b - 4 * W
  let k := b - 3 * W
  let T : Spread := (p, d.flow X.1 X.2 p)
  have lo : W ≤ j := by unfold j W; omega
  have jk : j + 4 ≤ k := by unfold j k W; omega
  have kb : k ≤ b - W := by unfold k W; omega
  have hi : j ≤ b - W := by omega
  have L := C.flow hp
  let r : Hy Request := y.1 - x.1 - t • p
  let v : Hy State := r.2 + t • T.2 + x.2
  let z : Hy Spread := (y.1, v)
  have hz : Tiny k (z - x - t • T) t :=
    let e := r_lower data (show k ≤ b by omega)
    ⟨e, (r_iff.mp e).2.congr (.of_forall (by simp [z, v, r]))⟩
  have vz : Tiny k (z - X) 1 := by
    have a : t • T.2 ≺₀g[Iso k univ] 1 := by
      simpa only [one_mul] using Iso_valid.evValid.smul_left (show t ≺₀[Budget.base] 1 by ugrow [ht])
        (Iso_valid.bound_const L.trial.patch.ext.iso)
    exact ⟨hy.1, (Iso_valid.evValid.add (Iso_valid.evValid.add (hz.2.trans_base ht.bound) a) hx.2).congr
      (.of_forall (by simp))⟩
  have trial : Ev (Trial d k z) := by
    filter_upwards [dx, dy] with _ dx dy
    have u := dx.trial.lower kb
    have w := dy.trial.lower kb
    have g : Trial d k (t • T) := L.trial.scale t
    have rr : d.Ready k r := ((w.sub u).sub g).ready
    have h := ((Trial.diagonal rr).add g).add u
    change Trial d k (y.1 - x.1 - t • p + t • p + x.1, v) at h
    rw [sub_add_cancel, sub_add_cancel] at h
    exact h
  let f : Hy State := -(err d z - err d x - t • lin d X T)
  have cost : f ≺₀g[Iso j univ] t :=
    Iso_valid.evValid.neg (C.strict_error (by omega) (C.trial.lower (jk.trans kb))
      (L.trial.lower jk) (hx.lower jk) (hz.lower jk) ht .rfl ht.bound)
  have per : Ev (f.Per univ ∧ d.Vanishes f) := by
    filter_upwards [dx, trial] with _ dx tz
    have room : j + 4 ≤ b := by omega
    have u := C.error_wide room (tz.lower jk)
    have w := C.error_wide room (dx.trial.lower (jk.trans kb))
    have l := C.lin_wide room (C.trial.lower (jk.trans kb)) (L.trial.lower jk)
    have a := (u.sub w).sub ((High.raw (u := t • lin d X T)).mp (l.high.scale t))
    refine ⟨fun s h => (a.1 s h).map (-·), ?_⟩
    have vanish₁ := C.error_inner (x := z) tz.patch.vanishes u.1
    have vanish₂ := C.error_inner (x := x) dx.trial.patch.vanishes w.1
    have vanish₃ := C.lin_inner (x := X) (y := T) C.trial.patch.vanishes L.trial.patch.vanishes l.1
    exact fun s y hy => neg_eq_zero.mpr
      (((vanish₁.pen_sub vanish₂).pen_sub (vanish₃.pen_scale t)) s y hy)
  have eq : Ev (EqOn (err d y - err d z).uncurry f.uncurry d.field) := by
    filter_upwards [dx, dy] with _ dx dy s hs
    change (err d y).uncurry s - (err d z).uncurry s =
      -((err d z).uncurry s - (err d x).uncurry s - t • (lin d X (p, d.flow _ _ p)).uncurry s)
    rw [dx.eq hs, dy.eq hs, L.eq hs, Pi.zero_apply, smul_zero, sub_zero, sub_zero, zero_sub]
  have le : j ≤ k := by omega
  have tz := trial.mono fun h => h.lower le
  have near : y.2 - v ≺₀g[Iso j univ] 1 := by
    simpa only [Prod.snd_sub, sub_sub_sub_cancel_right] using
      (Iso_valid.evValid.sub hy.2 vz.2).iso_of_le le
  have sharp := (C.lower lo hi).control (C.light lo hi tz (vz.lower le))
    (p := y.1) (u := y.2) (v := v) (dy.mono fun c => c.trial.lower hi)
    tz eq near (per.mono (·.1)) (per.mono (·.2)) cost
  exact ((Iso_valid.evValid.add sharp (hz.2.iso_of_le (by omega))).iso_of_le
    (show keepLevel b ≤ j - 100 by unfold keepLevel j W; omega)).congr
      (.of_forall (by intro; change y.2 - v + (v - x.2 - t • T.2) = y.2 - x.2 - t • T.2; abel))

end BoundCopy

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}

section Secants

variable {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
  {f : P → E} {df : P → P → E} {r : Hy (Seg P)}

lemma to_little {Z : Type} {l : Filter Z} {h : Z → E} {x : Hy Z} {z : E}
    (ok : g.Valid) (c : g.Tendsto h l z) (k : Near l x) :
    h x - z ≺₀g[g] 1 :=
  ok.evValid.little_one.mpr (fun _ e => k.tendsto.eventually (c _ e))

lemma rise_cost (ok : g.Valid) (nz : Ev (r.2.2 ≠ 0)) (z : E) :
    rise f df r - z ≺₀g[g] 1 ↔ f (tip r) - f r.1 - r.2.2 • z ≺₀g[g] r.2.2 := by
  constructor
  · intro h
    refine ((ok.evValid.smul (.refl (r.2.2)) h).trans_base (by ugrow [])).congr ?_
    filter_upwards [nz] with _ n
    rw [smul_sub, rise, ite_eq_right n, smul_inv_smul₀ n]
  · intro h
    refine ((ok.evValid.smul (.refl (r.2.2⁻¹)) h).trans_base (by ugrow [])).congr ?_
    filter_upwards [nz] with _ n
    rw [smul_sub, rise, ite_eq_right n, inv_smul_smul₀ n]

lemma all_slopes (ok : g.Valid) (o : IsOpen D)
    (test : ∀ x ∈ D, ∀ a (r : Hy (Seg P)), Near (𝓝 (x, a, 0)) r → Ev (r.2.2 ≠ 0) →
      f (tip r) - f r.1 - r.2.2 • df x a ≺₀g[g] r.2.2)
    (x) (hx : x ∈ D) (a) :
    g.Tendsto (rise f df) (𝓝 (x, a, 0)) (df x a) := by
  intro ε e
  have h y hy z : ∀ᶠ s in 𝓝 (y, z, 0), s.2.2 ≠ 0 → g (rise f df s - df y z) (ε / 2) :=
    eventually_iff_near.mpr fun _ k => ev_imp.mpr fun nz =>
      ok.evValid.little_one.mp ((rise_cost ok nz _).mpr (test y hy z _ k nz)) _ (half_pos e)
  filter_upwards [eventually_eventually_nhds.mpr (h x hx a),
    (continuous_fst.tendsto (x, a, (0 : ℝ))).eventually (o.eventually_mem hx)]
  rintro ⟨y, z, s⟩ H hy
  by_cases n : s = 0
  · subst s
    have lim : Tendsto (fun t : ℝ => (y, z, t)) (𝓝[≠] 0) (𝓝 (y, z, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds))
    obtain ⟨t, ⟨i, j⟩, m⟩ := ((lim.eventually (H.and (h y hy z))).and self_mem_nhdsWithin).exists
    simpa [rise_zero] using ok.sub (i m) (j m)
  · exact ok.mono (H.self_of_nhds n) (half_lt_self e).le

end Secants

/-- Nearby uniqueness in a neighborhood of the solution. -/
def Isolated (d : Deck) (n : ℕ) (X : P → Spread) (D : Set P) (x : P) :=
  ∃ r > 0, ∀ᶠ y in 𝓝 x, y ∈ D → ∀ w, Iso (4 * n) univ (w - (X x).2) r →
    d.Exact (4 * n) (X y).1 w → w = (X y).2

section Paths

variable {X : P → Spread} {s : P → P → Request} [PaladinAPI] [Reactor.API]
  [PanelAPI] [ParaPhysAPI] (o : IsOpen D)
  (data : Jets (reqGauge b) D (fun x => (X x).1) s)
  (copies : ∀ x ∈ D, BoundCopy d q b n (X x))
  (isolated : ∀ x ∈ D, Isolated d n X D x)
include o data copies isolated

lemma path_local {x} (hx : x ∈ D) {y : Hy P} (k : Near (𝓝 x) y) :
    Ev (BoundCopy d q b n (X y)) ∧ Tiny (b - 3 * W) (X y - X x) 1 := by
  have c := copies x hx
  have v := to_little purse (data.cont x hx) k
  have m : Ev (y ∈ D) := k.tendsto.eventually (o.eventually_mem hx)
  have g := m.mono (copies _)
  refine ⟨g, r_lower v (Nat.sub_le ..), ?_⟩
  obtain ⟨w, h, a⟩ := c.restart (g.mono fun t => t.echo) (g.mono fun t => t.trial.ready)
    (r_lower v (Nat.sub_le ..))
  obtain ⟨_, p, i⟩ := isolated x hx
  have le : 4 * n ≤ b - 3 * W := by have := c.range; unfold W; omega
  have t := Iso_valid.evValid.little_one.mp (h.iso_of_le le) _ p
  refine h.congr ?_
  filter_upwards [m, a, t, k.tendsto.eventually i] with _ m a t i
  rw [i m w t ⟨a.patch.pen_lower le, a.per, a.equation⟩]
  rfl

theorem path [RegAPI]
    (ready : ∀ x ∈ D, ∀ a, d.Ready b (s x a)) :
    Jets (Iso (keepLevel b) univ) D (fun x => (X x).2)
      (fun x a => d.flow (X x).1 (X x).2 (s x a)) := by
  have le : keepLevel b ≤ b - 3 * W := Nat.sub_le_sub_left (by decide) _
  refine ⟨fun x hx => ((copies x hx).trial.lower (le.trans (by omega))).patch.ext.iso,
    fun x hx a => (((copies x hx).flow (ready x hx a)).trial.lower le).patch.ext.iso,
    fun x hx _ p => eventually_iff_near.mpr fun _ k => Iso_valid.evValid.little_one.mp
      ((path_local o data copies isolated hx k).2.2.iso_of_le le) _ p,
    all_slopes Iso_valid o ?_⟩
  intro x hx a r k nz
  obtain ⟨h, c⟩ := path_local o data copies isolated hx
    (y := r.1) ((continuous_fst.tendsto _).comp k.tendsto)
  obtain ⟨g, f⟩ := path_local o data copies isolated hx
    (y := tip r) ((tip_tendsto x a).comp k.tendsto)
  have hl := near_nhds_iff.mp (show Near (𝓝 0) r.2.2 from (continuous_snd.snd.tendsto _).comp k.tendsto)
  simp only [Real.dist_eq, sub_zero] at hl
  exact (copies x hx).secant h g c f (ready x hx a) (by ugrow [hl])
    ((rise_cost (f := fun x => (X x).1) (df := s) purse nz _).mp (to_little purse (data.slope x hx a) k))

end Paths

def Alone (d : Deck) (n : ℕ) (K : ℝ) (p : Request) (A v : State) :=
  ∀ w, Inside n K A w → d.Exact (4 * n) p w → w = v

omit [NormedSpace ℝ P] in
lemma isolate {σ : Scale} {X : Hy (P → Spread)} {A : Hy (P → State)}
    (coherence : ∀ x y : Hy P, Ev (x ∈ D) → Ev (y ∈ D) → ‖y - x‖ ≺[σ.poly] 1 →
      A y - A x ≺₀g[σ.poly, Iso (4 * n) univ] 1)
    (close : ∀ x : Hy P, Ev (x ∈ D) → (X x).2 - A x ≺₀g[Iso (4 * n) univ] gap σ.K)
    (unique : ∀ x : Hy P, Ev (x ∈ D) → Ev (Alone d n σ.K (X x).1 (A x) (X x).2)) :
    Ev (∀ x ∈ D, Isolated d n X D x) := by
  obtain ⟨M, pos, h⟩ := σ.poly.proper'
  have huge : 1 ≺[σ.poly] M := fun k => h (σ.poly.bound_one.mp k)
  have g := σ.K_pos.mono gap_pos
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have small : Ev (∀ y, dist y x < M⁻¹ → y ∈ D → ∀ w,
      Iso (4 * n) univ (w - (X x).2) (gap σ.K / 2) → d.Exact (4 * n) (X y).1 w → w = (X y).2) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun k => ev_imp.mpr fun hy => ?_
    simp only [dist_eq_norm] at k
    obtain ⟨r, c, a⟩ := coherence x y hx hy (by ugrow [k, huge])
    have gc : A y - A x ≺₀g[Iso (4 * n) univ] gap σ.K :=
      ⟨_, c, by unfold gap; ugrow [a, σ.K_poly]⟩
    have f := Iso_valid.evValid.little_iff.mp
      (Iso_valid.evValid.sub (close x hx) gc) _ (half_pos one_pos)
    filter_upwards [f, g, unique y hy] with _ f g u w i
    rw [abs_of_pos g, one_div_mul_eq_div, sub_sub_sub_cancel_right] at f
    exact u w (by simpa only [add_halves, sub_add_sub_cancel] using! Iso_valid.add i f)
  filter_upwards [small, pos, g] with _ s p g
  exact ⟨_, half_pos g, (Metric.eventually_nhds_iff.mpr ⟨_, inv_pos.mpr p, fun y => s y⟩)⟩

end Pen

/-! ## Laser scale estimates -/

open Deck Pen Branching.Micro SmoothBranching.Micro

namespace Pen

variable {d : Deck} {q b j k n : ℕ} {κ : Scale} {p s : Hy Request} {A u v : Hy State}
  {r t a : Hy ℝ}

lemma hugeK (κ : Scale) : 1 ≺ κ.K := by ugrow [κ.K_sub]

lemma gap_tiny (κ : Scale) : gap κ.K ≺ 1 := by
  unfold gap; ugrow [hugeK κ]

lemma powers (κ : Scale) (le : j ≤ k) : κ.K ^ j ≲ κ.K ^ k :=
  .of_le (κ.K_pos.mono fun h => pow_nonneg h.le j) ((one_le_K κ).mono fun h =>
    pow_le_pow_right₀ h le)

abbrev ink (x : ℝ) (n : ℕ) := ((x ^ n) ^ 100)⁻¹

/-- Packet kept fixed during correction. -/
structure Issue (d : Deck) (q b n : ℕ) (κ : Scale) (p : Hy Request) (A : Hy State) :
    Prop extends Press d q b n where
  draft : d.Draft κ b n p A

/-- A candidate solution at some homotopy time. -/
structure ProofCopy (d : Deck) (q b n : ℕ) (κ : Scale) (p : Hy Request) (A : Hy State)
    (t : Hy ℝ) (u : Hy State) : Prop extends Issue d q b n κ p A where
  time : t ≲ 1
  ok : Ev (Proofread d n κ.K p A t u)

namespace Issue

variable (I : Issue d q b n κ p A)
include I

lemma resident : Resident d q b (p.1, A) :=
  ⟨I.toStation, I.draft.forecast.close, I.draft.forecast.ext.mono fun h =>
    (h.pen_lower (by have := I.range; unfold W; omega)).pen_high⟩

lemma edition : Ev (Edition d b n p A) := by
  have h := I.draft.forecast
  have := I.range
  have m := I.resident.dial.mem
  filter_upwards [h.ext, h.per, h.valid, m, I.draft.high, I.draft.vanishes]
    with _ e r a m g v
  have i : d.Ready b p := ⟨m, g.1⟩
  exact ⟨i, ⟨a, g.2⟩, ⟨i.pen_lower (by omega), e, v⟩, r⟩

lemma start : ProofCopy d q b n κ p A 1 A :=
  ⟨I, .rfl, (I.edition.and κ.K_pos).mono fun h => h.1.start h.2⟩

lemma sharp : Tune κ.K d.active (9 * n) 1 (p.1, A) :=
  ⟨I.resident.low.cd, I.resident.dial, Tone.sharp1.mpr I.draft.sharp⟩

lemma deep : κ.K ^ 500 ≲ κ.K ^ n :=
  powers κ (by have := I.range; omega)

lemma room4 : W ≤ 4 * n := by have := I.range; unfold W; omega

end Issue

namespace ProofCopy

variable (C : ProofCopy d q b n κ p A t u)
include C

lemma trial : Ev (Trial d (4 * n) (p, u)) :=
  C.ok.mono Proofread.trial

lemma inside : u - A ≲g[Iso (4 * n) univ] gap κ.K :=
  .of_ball (C.ok.mono Proofread.inside)

lemma forecast (le : j ≤ 4 * n) : d.Forecast j p.1 u := by
  have h := C.draft.forecast
  refine ⟨⟨h.close.dial, ?_⟩, h.valid, C.trial.mono (fun t => t.patch.ext.pen_lower le),
    C.ok.mono Proofread.per⟩
  simpa only [sub_add_sub_cancel] using Iso_valid.evValid.add
    ((C.inside.iso_of_le (le_trans (by decide) C.room4)).trans_rel (by ugrow [gap_tiny κ]))
    h.close.state

lemma current : Resident d q b (p.1, u) :=
  let h := C.forecast C.room4
  ⟨C.toStation, h.close, h.ext.mono Ext.pen_high⟩

lemma coarse_gap : Tune κ.K d.active (3 * n) (gap κ.K) ((p.1, u) - (p.1, A)) :=
  Tune.of_req (req_iff.mpr
    ⟨by simp only [Prod.fst_sub, sub_self]; exact bank.evValid.zero, C.inside⟩)
    (by have := C.range; omega) (one_le_K κ)

lemma coarse : Tune κ.K d.active (3 * n) 1 (p.1, u) := by
  simpa only [sub_add_cancel] using (C.coarse_gap.mono (gap_tiny κ).bound).add
    (C.sharp.lower (by omega))

variable [PortalAPI]

lemma low : d.Low κ p.1 u :=
  PortalAPI.low C.firm (C.forecast C.room4)
    (C.draft.portal _ (C.ok.mono Proofread.inside))

variable [PaladinAPI]

lemma yard4 : Ev (Yard d q b (4 * n) (p.1, u)) :=
  yard C.toStation C.room4 (by have := C.range; omega) (C.forecast le_rfl) C.low.stable

variable [RegAPI] [PanelAPI] [Reactor.API] [ParaPhysAPI]

lemma trial9 : Ev (Trial d (9 * n) (p, u)) := by
  filter_upwards [C.edition, C.ok, C.yard4] with _ e r y using C.persist e r y

lemma tall9 : Tall (9 * n) u :=
  C.trial9.mono fun h => h.patch.ext.pen_high

lemma final_copy (e : Ev (t = 0)) : Ev (BoundCopy d q b n (p, u)) := by
  have := C.range
  filter_upwards [C.edition, C.ok, C.yard4, e] with _ b r y z
  have h := C.persist_zero b r y z
  have k := r.eq
  rw [z, zero_smul] at k
  exact ⟨C.toPress, y.renew h (by unfold W; omega) (by omega), b.echo, h, k⟩

end ProofCopy

lemma layer : d.active ⊆ d.field := fun _ h => h.1

lemma Tone.global [PanelAPI] [RegAPI] [ParaPhysAPI] {P : Hy ℝ}
    (h : Tone P d.field (j + 10) a (notes u)) (hd : d.Firm q b) (hp : Ev (1 ≤ P))
    (e : Ev (d.Ext W u)) :
    u ≲g[Iso j univ] P ^ (j + 10) * a :=
  (h.fst.jb hp).iso_canon hd.radius e (by decide)

namespace ProofCopy

variable (C : ProofCopy d q b n κ p A t u)
include C

section Compare

variable (D : ProofCopy d q b n κ p A r v)
include D

lemma vanish : Ev (d.Vanishes (u - v)) :=
  (C.trial.and D.trial).mono fun h =>
    h.1.patch.vanishes.pen_trans h.2.patch.vanishes.pen_symm

lemma ext : Ev (d.Ext W (u - v)) :=
  (C.trial.and D.trial).mono fun h => (h.1.patch.ext.pen_sub h.2.patch.ext).pen_lower C.room4

lemma source : Tone κ.K d.active (9 * n) ((t - r) * ink κ.K n)
    (task d (p.1, u) - task d (p.1, v)) := by
  have h := Tone.sharp.mpr C.draft.error
  simp only [pow_mul'] at h
  refine (h.scale (t - r)).agree C.firm.open_active ?_
  filter_upwards [C.ok, D.ok] with _ c e x hx
  have k : err d (p, u) - err d (p, v) = d.F p.1 u - d.F p.1 v := error_gap ..
  change (t - r) • _ = (d.F p.1 u - d.F p.1 v).uncurry x
  rw [← k, sub_smul]
  exact congrArg₂ (· - ·) (c.eq (layer hx)).symm (e.eq (layer hx)).symm

lemma cost [PortalAPI] : Energy d (κ.K ^10 * ((t - r) * ink κ.K n)) (notes (u - v)) := by
  have le : 1 ≤ 3 * n := by have := C.range; omega
  have h := C.coarse_gap.sub D.coarse_gap
  simp only [sub_sub_sub_cancel_right] at h
  exact low_gap C.firm (C.setting (Nat.zero_le _) (one_le_K κ))
    (D.coarse.lower le) (C.coarse.lower le) (h.lower le) (C.vanish D) (.of_forall rfl)
    (gap_tiny κ).bound (by unfold gap; ugrow [hugeK κ])
    (C.ext D) D.low (fun _ k => (C.source D _ k).val)

lemma lift [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
    [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI]
    (le : j ≤ 5 * n) (h : Tune κ.K d.active (j + 5) 1 (p.1, v)) :
    Tone κ.K d.field j ((t - r) * ((κ.K ^ n) ^ 99)⁻¹) (notes (u - v)) := by
  have := C.range
  have lvl : W + (j + 4) ≤ 9 * n := by unfold W; omega
  have B := C.current.build (one_le_K κ) (by omega) (by omega) (tall_lower C.tall9 lvl)
  exact (top C.firm B h C.coarse (by omega) (tall_lower D.tall9 lvl) (C.vanish D)
    (C.cost D) (by simp only [sub_self]; exact bank.evValid.zero)
    (((C.source D).lower (by omega)).mono (by ugrow [hugeK κ])) le_rfl).mono
      (by unfold ink; ugrow [C.deep, hugeK κ])

end Compare

variable [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
  [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI]

theorem improves : Tone κ.K d.field (5 * n) (((κ.K ^ n) ^ 99)⁻¹) (notes (u - A)) :=
  (C.lift C.start le_rfl (C.sharp.lower (by have := C.range; omega))).mono
    (by ugrow [C.time])

lemma accurate : Tune κ.K d.active (5 * n) (((κ.K ^ n) ^ 99)⁻¹) ((p.1, u) - (p.1, A)) :=
  ⟨C.coarse_gap.cd, by simp only [Prod.fst_sub, sub_self]; exact bank.evValid.zero,
    C.improves.restrict layer⟩

lemma smooth : Tune κ.K d.active (5 * n) 1 (p.1, u) := by
  simpa only [sub_add_cancel] using (C.accurate.mono (by ugrow [hugeK κ, C.deep])).add
    (C.sharp.lower (by omega))

theorem tiny : u - A ≺₀g[Iso (4 * n) univ] (κ.K ^ n)⁻¹ :=
  ((C.improves.lower (by have := C.range; omega)).global C.firm (one_le_K κ)
    (C.ext C.start)).trans_rel (by simp only [pow_add, pow_mul']; ugrow [hugeK κ, C.deep])

lemma strict : u - A ≺₀g[Iso (4 * n) univ] gap κ.K :=
  C.tiny.trans_base (by unfold gap; ugrow [hugeK κ, C.deep])

lemma strict_half : Ev (Iso (4 * n) univ (u - A) (gap κ.K / 2)) := by
  filter_upwards [Iso_valid.evValid.little_iff.mp C.strict _ (half_pos one_pos), κ.K_pos] with _ i h
  rwa [abs_of_pos (gap_pos h), one_div_mul_eq_div] at i

lemma unique (D : ProofCopy d q b n κ p A t v) : Ev (u = v) := by
  have := C.range
  have g := (C.lift D (j := 0 + 10) (by omega) (D.smooth.lower (by omega))).global
    C.firm (one_le_K κ) (C.ext D)
  simp only [sub_self, zero_mul, mul_zero] at g
  exact (Iso_valid.evValid.zero_iff.mp g).mono fun i => sub_eq_zero.mp (funext fun _ => funext fun _ =>
    norm_le_zero_iff.mp (Iso_eval i trivial _))

end ProofCopy

abbrev FinalCopy (d : Deck) (q b n : ℕ) (κ : Scale) (p : Hy Request) (A u : Hy State) :=
  ProofCopy d q b n κ p A 0 u

theorem Issue.printed [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
  [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI]
    (I : Issue d q b n κ p A) :
    FinalCopy d q b n κ p A (d.edit n κ.K p A) := by
  refine ⟨I, .zero, ?_⟩
  have good : Ev (∀ τ ∈ Icc 0 1, ∀ v, Proofread d n κ.K p A τ v →
      Yard d q b (4 * n) (face (p, v)) ∧ Iso (4 * n) univ (v - A) (gap κ.K / 2)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun h => ev_forall.mpr fun v => ev_imp.mpr fun r => ?_
    have c : ProofCopy d q b n κ p A t v :=
      ⟨I, .of_le (h.mono fun t => t.1) (h.mono fun t => t.2), r⟩
    exact c.yard4.and c.strict_half
  filter_upwards [I.edition, κ.K_pos, good] with _ h p g using I.prints h p g

/-! ## Final solution, linear estimate -/

namespace FinalCopy

variable (C : FinalCopy d q b n κ p A u)
include C

variable [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI] [ParaPhysAPI]

lemma finished : Ev (BoundCopy d q b n (p, u)) :=
  C.final_copy (.of_forall rfl)

lemma high : Tall (b - W) u :=
  C.finished.mono fun h => h.trial.patch.ext.pen_high

variable [BulwarkAPI] [Gear.ZephyrAPI]

lemma alone : Ev (Alone d n κ.K p A u) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun i => ev_imp.mpr fun h => ?_
  have D : FinalCopy d q b n κ p A w :=
    ⟨C.toIssue, .zero, by
      filter_upwards [C.edition, i, h] with _ e k a using e.zero_iff.mpr ⟨k, a⟩⟩
  exact D.unique C

variable {P : Hy ℝ}

/-- Test another trial field 'v' as slope. Estimate difference from
actual slope in terms of linearized error. Allows for a new
(polynomially worse than laser frequency) zoom P. -/
lemma flow_bound (le : W + k + 14 ≤ b - 3 * W) (hp : Ev (1 ≤ P))
    (h : Tune P d.active (k + 15) 1 (p.1, u)) (hs : Ev (d.Ready b s))
    (tr : Ev (Trial d (W + k + 14) (s, v))) (pos : Ev (0 < a))
    (src : Tone P d.active (k + 14) a (lin d (p, u) (s, v)).uncurry) :
    d.flow p u s - v ≲g[Iso k univ] P ^ (k + 10) * (P ^ 5 * κ.K ^ 10 * a) := by
  let w : Hy State := d.flow p u s - v
  have sol := (C.finished.and hs).mono fun t => (t.1.flow t.2).lower le
  have free : Ev (Trial d (W + k + 14) (0, w)) :=
    (sol.and tr).mono fun t => by simpa using t.1.trial.sub t.2
  have rhs : Tone P d.active (k + 14) a (dot d (p.1, u) (0, w)) := by
    refine (Tone.zero.sub src).agree C.firm.open_active ?_
    filter_upwards [C.finished, sol, tr] with _ f l t x hx
    have g := C.back (f.trial.lower (by omega)) (l.trial.lower (by omega)) (t.lower (by omega))
    rw [Prod.mk_sub_mk, sub_self] at g
    change _ = dot d (face (p, u)) (0, d.flow p u s - v) x
    rw [← lin_free, g]
    exact congrArg₂ (· - ·) (l.eq (layer hx)).symm rfl
  have B := C.current.build hp (n := k + 14) (by omega) (by unfold W at le; omega)
    (tall_lower C.high (by omega))
  have e := free.mono fun t => t.patch.ext.pen_lower (by omega : W ≤ W + k + 14)
  obtain ⟨_, t⟩ := Size.finite (A := d.active) (m := k + 15) (free.mono fun f => f.front.pen_size)
    (by unfold W; omega) hp
  exact (linear_top C.firm B h C.low (u := w) t
    (free.mono fun f => f.patch.ext.pen_high) e
    (free.mono fun f => by simpa using f.patch.vanishes) pos rhs le_rfl).global C.firm hp e

end FinalCopy

lemma lin_change {d : Deck} (p s : Request) (A u v : State) (δ : ℝ) :
    let w := face (δ • s, v)
    (lin d (p, u) (δ • s, v)).uncurry =
      (d.error (p + δ • s) (A + v) - d.error p A).uncurry
      - (task d ((p.1, A) + w) - task d (p.1, A) - dot d (p.1, A) w)
      + d.veil • (task d (p + δ • s) - task d p - δ • dot d p s)
      + (dot d (p.1, u) w - dot d (p.1, A) w) := by
  intro w
  change dot d (p.1, u) w - d.veil • dot d p (δ • s) =
    (task d ((p.1, A) + w) - d.veil • task d (p + δ • s) - (task d (p.1, A) - d.veil • task d p)) -
    _ + _ + _
  rw [dot_scale', smul_sub, smul_sub]
  abel

theorem FinalCopy.close_flow [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
  [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI]
    (C : FinalCopy d q b n κ p A u)
    (hs : Ev (d.Ready b s)) (dial : s.1 ≲g[slotsGauge] 1) :
    ∃ tol : Hy ℝ, Ev (0 < tol) ∧
      ∀ δ : Hy ℝ, Ev (δ ∈ Ioo 0 tol) → ∀ v : Hy State, d.Addendum κ n p A s δ v →
        δ • d.flow p u s - v ≲g[Iso n univ] δ * (κ.K ^ n)⁻¹ := by
  have := C.range
  have le : n + 14 + 5 ≤ b := by omega
  have f := one_le_K κ
  have pos : Ev (0 < ink κ.K n) := κ.K_pos.mono fun h => by unfold ink; positivity
  obtain ⟨r, g, h⟩ := C.tiny_step (A := d.active) (n := n + 14) (by omega)
    (C.edition.mono fun t => t.input.pen_size.lower le)
    (hs.mono fun t => t.pen_size.lower le) pos f
  refine ⟨min r (ink κ.K n), (g.and pos).mono fun h => lt_min h.1 h.2, ?_⟩
  intro δ k v L
  have z := k.mono fun t => t.1
  have small : δ ≲ ((κ.K ^ n) ^ 100)⁻¹ :=
    .of_le (z.mono fun t => t.le) (k.mono fun t => t.2.le.trans (min_le_right ..))
  let e : Hy ℝ := δ * ((κ.K ^ n) ^ 90)⁻¹
  have ready := hs.mono fun t => t.pen_scale δ
  have tr : Ev (Trial d (W + n + 14) (δ • s, v)) :=
    (ready.and L.patch).mono fun t =>
      ⟨t.1.pen_lower (by unfold W; omega), t.2.pen_lower (by unfold W; omega)⟩
  have hu := C.smooth.lower (by omega : n + 15 ≤ _)
  suffices src : Tone κ.K d.active (n + 14) e (lin d (p, u) (δ • s, v)).uncurry by
    have b := C.flow_bound (by unfold W; omega) f hu ready tr
      ((κ.K_pos.and z).mono fun t => by unfold e; have := t.1; have := t.2; positivity) src
    simp only [map_smul, pow_add] at b
    exact b.trans_base (by unfold e; ugrow [C.deep, hugeK κ])
  have S := C.setting (n := n + 14) (by omega) f
  have w : Tune κ.K d.active (n + 15) (δ * κ.K) (face (δ • s, v)) :=
    ⟨tr.mono (fun t => t.patch.ext.pen_cd (by omega)),
     (bank.evValid.smul (.refl δ) dial).trans_base (by ugrow [f]),
     (Tone.sharp1.mpr L.sharp).lower (by omega)⟩
  have hx := C.sharp.lower (by omega : n + 15 ≤ _)
  have tile := S.increment hx w (by ugrow [small, C.deep, hugeK κ])
  have tilt := S.dot_lip hx hu (C.accurate.lower (by omega)) w
  have payment := (h δ (k.mono fun t => ⟨t.1, t.2.trans_le (min_le_left ..)⟩)).veil C.firm f
  have err := (Tone.sharp.mpr L.error).lower (by omega : n + 14 ≤ _)
  simp only [pow_mul'] at err
  refine ((((err.mono ?_).sub (tile.mono ?_)).add (payment.mono ?_)).add
    (tilt.mono ?_)).congr (.of_forall (lin_change ..).symm)
  all_goals
    unfold e
    try unfold ink
    ugrow [small, C.deep, hugeK κ]

/-! ## Raising to high order -/

variable {P Q : Hy ℝ}

structure Volume (κ : Scale) (P : Hy ℝ) : Prop where
  one : Ev (1 ≤ P)
  poly : P ≲[κ.poly] 1

namespace Volume

lemma pos (h : Volume κ P) : Ev (0 < P) :=
  h.one.mono fun p => one_pos.trans_le p

lemma pow (h : Volume κ P) (j : ℕ) : P ^ j ≲[κ.poly] 1 :=
  by simpa only [one_pow] using h.poly.pow j

lemma stock {E : Type} {g : Gauge E} {x : Hy E} (h : x ≲g[κ.poly, g] 1) :
    ∃ Q : Hy ℝ, Volume κ Q ∧ x ≲g[g] Q := by
  obtain ⟨R, k, c⟩ := h
  obtain ⟨j, w⟩ := κ.poly_iff.mp c
  have one := (one_le_K κ).mono fun p => one_le_pow₀ (n := j) p
  exact ⟨κ.K ^ j, ⟨one, (κ.Kpow_poly j).1⟩, R, k, by ugrow [w]⟩

lemma larger (h : Volume κ P) (k : Volume κ Q) :
    ∃ R : Hy ℝ, Volume κ R ∧ P ≲ R ∧ Q ≲ R :=
  (bound_total P Q).elim (fun g => ⟨_, k, g, .rfl⟩) fun g => ⟨_, h, .rfl, g⟩

end Volume

abbrev Loaded (d : Deck) (κ : Scale) (k : ℕ) (x : Hy Request) :=
  ∃ P : Hy ℝ, Volume κ P ∧ Tune P d.active k 1 x

lemma Tune.widen (h : Tune P d.active k 1 p) (hp : Ev (1 ≤ P)) (le : P ≲ Q) :
    Tune Q d.active k 1 p :=
  ⟨h.cd, h.dial, fun _ i => (h.tone _ i).widen hp le⟩

lemma load_pair (h : Loaded d κ j p) (g : Loaded d κ k s) :
    ∃ P : Hy ℝ, Volume κ P ∧ Tune P d.active j 1 p ∧ Tune P d.active k 1 s :=
  let ⟨_, f, u⟩ := h
  let ⟨_, l, v⟩ := g
  let ⟨_, e, l₁, l₂⟩ := f.larger l
  ⟨_, e, u.widen f.one l₁, v.widen l.one l₂⟩

lemma loaded (dial : p.1 ≲g[slotsGauge] 1)
    (poly : p.2 ≲g[κ.poly, Iso j univ] 1) (low : JB d.active 1 1 p.2.uncurry)
    (le : k + 3 ≤ j) :
    Loaded d κ k p := by
  obtain ⟨P, f, h⟩ := Volume.stock poly
  have req := (req_iff (x := p)).mpr ⟨dial.trans_base (by ugrow [f.one]), h⟩
  have t : Tune 1 d.active k P p := Tune.of_req req le (.of_forall le_rfl)
  exact ⟨_, f, t.cd, dial, Tone.boost f.one t.tone.jb_one
    (fun _ i => (Tone.j1 (n := 0) low f.one _ i).val)⟩

namespace FinalCopy

variable [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
  [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI]
  (C : FinalCopy d q b n κ p A u)
  (poly : p.2 ≲g[κ.poly, Iso b univ] 1)
  (low : JB d.active 1 1 p.2.uncurry)

include C poly low

lemma raise (lo : 30 ≤ j) (hi : j ≤ b - 4 * W) (h : Loaded d κ j (p.1, u)) :
    u ≲g[κ.poly, Iso (j + 4) univ] 1 := by
  have := C.range
  have le : W + (j + 18) ≤ b - W := by unfold W at *; omega
  have room : j + 19 + 3 ≤ b := by unfold W at le; omega
  obtain ⟨P, f, hx, hy⟩ := load_pair (loaded (p := p) C.current.dial poly low room) h
  have B := C.current.build f.one (by omega) (by omega) (tall_lower C.high le)
  have tx := (B.setting.lower (m := j + 18) (by omega)).task_size hx
  have src : Tone P d.active (j + 18) P (task d (p.1, u) - task d p) := by
    refine ((tx.veil C.firm f.one).sub tx).agree C.firm.open_active ?_
    filter_upwards [C.finished] with _ c x i
    exact congrArg₂ (· - ·) (sub_eq_zero.mp (c.eq (layer i))).symm rfl
  have van := C.finished.mono fun c => c.trial.patch.vanishes
  have energy : Energy d P (notes (u - p.2)) := by
    have g := hy.sub (hx.lower (by omega))
    refine Energy.uniform (fun _ i => ((g.mono (by ugrow [f.one])).tone _ i).val)
      (van.mono fun h x i k => ?_)
    exact ((shaded C.firm h).notes x (.inl ⟨i, k⟩)).self_of_nhds
  have g := top C.firm B hx hy (by omega)
    (C.finished.mono fun c => (c.trial.lower le).ready.2.pen_high)
    van energy (by simp only [sub_self]; exact bank.evValid.zero)
    src (k := j + 4 + 10) le_rfl
  have e := g.global C.firm f.one (C.finished.mono fun c =>
    let t := c.trial.lower (show W ≤ b - W by omega); t.patch.ext.pen_sub t.ready.2)
  simpa only [sub_add_cancel] using Iso_valid.evValid.add
    ((e.mono (Budget.base_le _)).trans (by ugrow [f.poly, f.pow (j + 4 + 10)]))
    (poly.iso_of_le (by omega))

lemma all_loaded (lo : 30 ≤ j) (hi : j ≤ b - 4 * W) : Loaded d κ j (p.1, u) := by
  induction j, lo using Nat.le_induction with
  | base =>
    exact ⟨_, ⟨one_le_K κ, κ.K_poly.1⟩, C.smooth.lower (by have := C.range; omega)⟩
  | succ j lo ih =>
    have hi' := Nat.le_of_succ_le hi
    exact loaded C.current.dial (C.raise poly low lo hi' (ih hi')) C.smooth.low le_rfl

theorem poly_estimate :
    (u ≲g[κ.poly, Iso (keepLevel b) univ] 1) ∧
      (∀ s : Hy Request, Ev (d.Ready b s) → s ≲g[κ.poly, reqGauge b] 1 →
        d.flow p u s ≲g[κ.poly, Iso (keepLevel b) univ] 1) := by
  let k := keepLevel b
  have := C.range
  have lo : 30 ≤ k + 15 := by unfold k keepLevel W; omega
  have hi : k + 15 ≤ b - 4 * W := by unfold k keepLevel W; omega
  have room : k + 15 + 3 ≤ b := by unfold W at hi; omega
  have y := C.all_loaded poly low lo hi
  refine ⟨(C.raise poly low lo hi y).iso_of_le (show k ≤ _ by omega), ?_⟩
  intro s hs cost
  obtain ⟨P, f, hx, hy⟩ := load_pair (loaded (p := p) C.current.dial poly low room) y
  obtain ⟨Q, g, hq⟩ := Volume.stock cost
  have ht : Tune P d.active (k + 15) Q s := Tune.of_req hq room f.one
  have S := C.setting (n := k + 14) (by omega) f.one
  have src : Tone P d.active (k + 14) (P * Q) (lin d (p, u) (s, s.2)).uncurry :=
    (S.dot_size hy ht).sub ((S.dot_size hx ht).veil C.firm f.one)
  have le : W + k + 14 ≤ b - 3 * W := by unfold k keepLevel W; omega
  have gain := C.flow_bound le f.one hy hs
    (hs.mono fun t => (Trial.diagonal t).lower (by omega))
    ((f.pos.and g.pos).mono fun t => mul_pos t.1 t.2) src
  have trace := ((bank.evValid.prod_iff Iso_valid.evValid).mp cost).2
  simpa only [sub_add_cancel] using Iso_valid.evValid.add
    ((gain.mono (Budget.base_le _)).trans (by ugrow [κ.K_poly, f.poly, f.pow (k + 10), g.poly]))
    (trace.iso_of_le (by omega))

omit poly low in
theorem deliver : d.Copy κ b n p A u where
  solves := C.finished.mono fun c => c.exact (Nat.sub_le_sub_left (by decide) _)
  close := C.tiny.bound.iso_of_le (by omega)
  uniq := C.alone
  stable := C.low.stable
  solves_flow := C.finished.mono fun c _ h =>
    ((c.flow h).lower (Nat.sub_le_sub_left (by decide) _)).2
  shift_flow := C.finished.mono fun c _ => c.shift
  close_flow _ := C.close_flow
  poly := C.poly_estimate

end FinalCopy

end Pen

theorem makeEdit [RegAPI] [PanelAPI] [Reactor.API] [PaladinAPI] [PortalAPI]
  [BulwarkAPI] [Gear.ZephyrAPI] [ParaPhysAPI] [CableAPI] [ClipAPI] : EditAPI where
  correct firm large room draft :=
    FinalCopy.deliver (Issue.printed ⟨⟨station firm, large, room.trans firm.levels⟩, draft⟩)
  path {P} _ _ _ {d q b n κ p dp A D} firm large room o draft coherence data ready := by
    let X : Hy (P → Spread) := fun x => (p x, d.edit n κ.K (p x) (A x))
    have print (x : Hy P) (h : Ev (x ∈ D)) : FinalCopy d q b n κ (p x) (A x) (X x).2 :=
      Issue.printed ⟨⟨station firm, large, room.trans firm.levels⟩, draft _ h⟩
    have copies : Ev (∀ x ∈ D, BoundCopy d q b n (X x)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun h => (print _ h).finished
    have isolated := isolate (X := X) coherence
      (fun _ h => (print _ h).strict) (fun _ h => (print _ h).alone)
    filter_upwards [data, copies, isolated, ready] with _ a b c r
    exact Pen.path (X := X) o a b c r

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.makeEdit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
