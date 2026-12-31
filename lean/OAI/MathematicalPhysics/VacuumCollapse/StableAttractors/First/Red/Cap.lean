module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Cap projection and stability

[V] C1. Defs in `Defs`, hypotheses in `Config` and `Port`.
The cap projection will make stresses conserved. We also use the
shift inverse explicitly (e.g. to correct a stress in a cap);
`Tide` proves the safety tests needed for invertibility.

We track high finite regularity of the actual fields, and estimates
including lower norms (uniformly in period). We use the `Gear.Pace`
notation throughout. For instance `O k s f r`: estimate order-`s`
norm on full period by O(`r`).

Public API at end.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

open scoped Accelerate FastGear
set_option autoImplicit false
set_option synthInstance.maxSize 512
attribute [local instance 2100] Module.Finite.self Module.Finite.pi -- faster synthesis

open Gear hiding norm C

-- begin internal

open Filter Topology MeasureTheory Tide

section
/-! ## Shift inversion

The brake is the linear operator inverted by `shift`.
Low-order estimates use safety. Higher ones use the gain of one order. -/

section Inverse
variable {s : ℝ} {k : ℋ ℕ} {g : ℋ Met} {r : ℋ ℝ} {b : Bool} {n : ℕ} {a : ℋ Anchor}
namespace Port

theorem high (h : Port n k a g) : (20:ℝ) ≤ n := by exact_mod_cast h.order

theorem hold (h : Port n k a g) : Hold k n g :=
  ⟨le_trans (by norm_num) h.high, h.base⟩

theorem anchor (h : Port n k a g) : Hold k n a.g :=
  anchor_hold h.dock h.high

theorem lock (h : Port n k a g) : Ev (Site n k a g) := by
  obtain ⟨_, w⟩ := h.safe
  obtain ⟨_, b⟩ := h.base
  obtain ⟨_, d⟩ := h.dock
  evt [b, d, w]
  exact ⟨h.order, ⟨_, b⟩, ⟨_, d⟩, _, w⟩

end Port

def step (k : ℕ) (a : Anchor) (g : Met) : Met →ₗ[ℝ] Met :=
  -(LB k a ∘ₗ kick (Γ g-Γ a.g))

def brake (k : ℕ) (a : Anchor) (g : Met) : Met →ₗ[ℝ] Met :=
  LinearMap.id - step k a g

section

variable {k : ℕ} {a : Anchor} {g f : Met}

theorem step_eq : step k a g f = -LB k a (subD g a.g f) := by
  rw [kickD]; rfl

theorem brake_eq : brake k a g f = f - step k a g f := rfl

namespace Site

theorem basin (h : Site n k a g) : Port n k a g := by
  obtain ⟨o, ⟨_, b⟩, ⟨_, d⟩, ⟨_, s⟩⟩ := h
  exact ⟨o, ⟨_, Ev.all b⟩, d.moored, ⟨_, Ev.all s⟩⟩

theorem high (h : Site n k a g) : (20:ℝ) ≤ n := h.basin.high
theorem sta (h : Site n k a g) : Station k a := Ev.const_iff.mp (station h.basin.dock)
theorem haven (h : Site n k a g) : Haven k g := Ev.const_iff.mp h.basin.hold.haven
theorem anchor (h : Site n k a g) : Haven k a.g := Ev.const_iff.mp h.basin.anchor.haven

theorem sub9 (h : Site n k a g) (hf : Has k 10 f) :
    Has k 9 (subD g a.g f) :=
  h.haven.kick h.anchor (hf.lower (by norm_num))

theorem step_test (h : Site n k a g) (hf : Has k 10 f) :
    step k a g f = -test a g f := by
  rw [step_eq, h.sta.lb_eq (h.sub9 hf)]
  rfl

theorem step10 (h : Site n k a g) (hf : Has k 10 f) :
    Has k 10 (step k a g f) := by
  rw [step_eq]
  exact (h.sta.raise (h.sub9 hf)).neg

theorem brake10 (h : Site n k a g) (hf : Has k 10 f) :
    Has k 10 (brake k a g f) :=
  hf.sub (h.step10 hf)

theorem contract (h : Site n k a g) {K} (hk : Safe k a.ref g K) (hf : Has k 10 f) :
    Gear.norm k 0.505 (step k a g f) ≤ (1-1/K) * Gear.norm k 0.505 f := by
  have l : Has k 0.505 (step k a g f) := (h.step10 hf).lower (by norm_num)
  rw [← l.norm_neg, h.step_test hf, neg_neg]
  exact hk.cap_bound f hf

theorem arrest (h : Site n k a g) {K} (hk : Safe k a.ref g K) (hf : Has k 10 f) :
    Gear.norm k 0.505 f ≤ K * Gear.norm k 0.505 (brake k a g f) := by
  have lo : (0.505:ℝ) ≤ 10 := by norm_num
  have u := (((h.brake10 hf).lower lo).norm_add ((h.step10 hf).lower lo)).trans
    (add_le_add_right (h.contract hk hf) _)
  rw [brake_eq, sub_add_cancel] at u
  rw [← div_le_iff₀' (lt_of_lt_of_le zero_lt_one hk.one_le), brake_eq]
  linear_combination u

theorem unique (h : Site n k a g) {f' : Met} (hf : Has k 10 f) (hf' : Has k 10 f')
    (e : brake k a g f = brake k a g f') : f = f' := by
  obtain ⟨_, hk⟩ := h.safe
  have l := h.arrest hk (hf.sub hf')
  rw [map_sub, e, sub_self, Gear.norm_zero, mul_zero] at l
  exact sub_eq_zero.mp (Bd.eq_zero ⟨(hf.sub hf').lower (by norm_num), l⟩ h.haven.pos)

end Site
end

namespace Port

variable {f : ℋ Met}

theorem sub9 (h : Port n k a g) (hf : HasE k 10 f) : HasE k 9 (subD g a.g f) :=
  (h.lock.and hf).mono fun i => i.1.sub9 i.2

theorem gain (h : Port n k a g) (hs : 0 ≤ s) (hs' : s ≤ n)
    (hf : HasE k 10 f) (hr : Pace true b k s f r) :
    Pace true b k (s+1) (step k a g f) r :=
  (lb_pace h.dock (by rw [abs_of_nonneg hs]; linarith only [hs']) (h.sub9 hf)
    (h.hold.kick h.anchor (h.hold.band hs hs') hr)).neg.congr (Ev.all step_eq.symm)

theorem arrest (h : Port n k a g)
    (hf : HasE k 10 f) (hr : Pace true b k 0.505 (brake k a g f) r) :
    Pace true b k 0.505 f r := by
  obtain ⟨K, hk⟩ := h.safe
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one
    (Ev.const_iff.mp (hk.mono fun i => i.one_le))
  refine hr.transfer hp ?_
  intro C _ hc
  evt [h.lock, hf, hk, hc] with h hf hk hc
  rw [mul_assoc]
  exact ⟨hf.lower (by norm_num),
    (h.arrest hk hf).trans (mul_le_mul_of_nonneg_left hc.2 hp.le)⟩

/-- Uniform resolvent estimate (also implies regularity). -/
theorem resolve (h : Port n k a g) (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hf : HasE k 10 f) (hr : Pace true b k s (brake k a g f) r) :
    Pace true b k s f r := by
  have st := (h.lock.and hf).mono fun w => w.1.step10 w.2
  have br := (h.lock.and hf).mono fun w => w.1.brake10 w.2
  have lo : Pace true b k 0 (step k a g f) r := by
    -- Apply low estimate **to step f**: its brake is step (brake f), controlled
    -- by gain even when s < 0.505. Then use f = brake f + step f to bootstrap.
    refine (h.arrest st ?_).lower (by norm_num)
    refine ((h.gain le_rfl (by positivity) br (hr.lower hs)).lower (by norm_num)).congr ?_
    evt []
    rw [brake_eq, brake_eq, map_sub]
  have boot (t : ℝ) (ht : t ≤ s) (ht' : Pace true b k t (step k a g f) r) :
      Pace true b k t f r :=
    ((hr.lower ht).add ht').congr (Ev.all (sub_add_cancel _ _))
  suffices ∀ j : ℕ, j ≤ n+1 → Pace true b k (min s j) f r by
    simpa only [Nat.cast_add, Nat.cast_one, min_eq_left hs'] using this (n+1) le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Nat.cast_zero, min_eq_right hs] using boot 0 hs lo
  | succ j ih =>
    intro hj
    have hn : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hj
    have v := h.gain (le_min hs (Nat.cast_nonneg j)) ((min_le_right ..).trans hn) hf
      (ih (Nat.le_of_succ_le hj))
    refine boot _ (min_le_left ..) (v.lower ?_)
    rw [← min_add_add_right, Nat.cast_succ]
    exact min_le_min (le_add_of_nonneg_right zero_le_one) le_rfl

end Port

namespace Site

variable {k : ℕ} {a : Anchor} {g f : Met}

/-- Step estimate in fixed configuration. -/
theorem gain (h : Site n k a g) (hs : 0 ≤ s) (hs' : s ≤ 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Met, Has k 10 f →
      Bd k (s+1) (step k a g f) (C*Gear.norm k s f) := by
  obtain ⟨C, hc, m⟩ := pace_uniform (step k a g) (Gear.norm k s) (Has k 10)
    (fun _ hf => h.basin.gain hs (by linarith only [hs', h.high]) hf
      (big_norm (low hf hs')))
  exact ⟨C, hc, Ev.const_iff.mp m⟩

theorem series (h : Site n k a g) (u : ℕ → Met)
    (hu : ∀ i, Has k 10 (u i)) (e : ∀ i, u (i+1) = step k a g (u i)) :
    Summable (fun i => Gear.norm k 10 (u i)) := by
  obtain ⟨K, m⟩ := h.safe
  have hk := m.one_le
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have r : 0 ≤ 1-1/K := sub_nonneg.mpr ((div_le_one hp).mpr hk)
  have lo : Summable (fun i => Gear.norm k 0 (u i)) := by
    refine ((summable_geometric_of_lt_one r
      (sub_lt_self _ (by positivity))).mul_right (Gear.norm k 0.505 (u 0))).of_nonneg_of_le
        (fun i => Gear.norm_nonneg ..) fun i => ?_
    refine (((hu i).lower (show (0.505:ℝ) ≤ 10 by norm_num)).norm_lower
      (by norm_num)).trans ?_
    induction i with
    | zero => simp
    | succ i ih =>
      rw [e, pow_succ', mul_assoc]
      exact (h.contract m (hu i)).trans (mul_le_mul_of_nonneg_left ih r)
  suffices ∀ j : ℕ, j ≤ 10 → Summable (fun i => Gear.norm k j (u i)) from
    by simpa using this 10 le_rfl
  intro j hj
  induction j with
  | zero => simpa using lo
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨C, -, w⟩ := h.gain (Nat.cast_nonneg j) (by exact_mod_cast hj')
    rw [Nat.cast_succ]
    refine (summable_nat_add_iff 1).mp (((ih hj').mul_left C).of_nonneg_of_le
      (fun i => Gear.norm_nonneg ..) fun i => ?_)
    rw [e]
    exact (w _ (hu i)).2

theorem sum_solve (h : Site n k a g) (u : ℕ → Met)
    (hu : ∀ i, Has k 10 (u i)) (e : ∀ i, u (i+1) = step k a g (u i)) :
    let f := fun x => ∑' i, u i x
    Has k 10 f ∧ brake k a g f = u 0 := by
  intro f
  let S := DSS.raw 4 (Mat 4) k 10
  have : S.Complete := DSS.raw_complete h.haven.pos (by norm_num)
  let v : ℕ → S.El := fun i => ⟨u i, hu i⟩
  have sv : Summable v := .of_norm (h.series u hu e)
  let y := ∑' i, v i
  obtain ⟨C, hC, w⟩ := DSS.ub_eval 4 (Mat 4) 10 (by norm_num)
  have eval (x) {f : Met} {r} (hf : Bd k 10 f r) : ‖f x‖ ≤ C*r := by
    by_cases hx : x = 0
    · rw [hx, Level.atZero (T := true) hf, _root_.norm_zero]
      exact mul_nonneg hC.le hf.nonneg
    · exact w (hf.ub h.haven.pos).2 hx
  have pass (x) (L : Met →ₗ[ℝ] Met) (K : ℝ)
      (m : ∀ f, Has k 10 f → Bd k 10 (L f) (K*Gear.norm k 10 f)) :
      HasSum (fun i => L (u i) x) (L y.val x) := by
    let P : S.El →ₗ[ℝ] Mat 4 := LinearMap.proj x ∘ₗ L ∘ₗ S.valLinear
    have b : ∀ z, ‖P z‖ ≤ C*K*‖z‖ := by
      intro z
      rw [mul_assoc]
      exact eval x (m z.val z.has)
    -- Synthesize before unification (performance)
    have t := (P.mkContinuous _ b).hasSum sv.hasSum
    exact t
  have p (x) : HasSum (fun i => u i x) (y.val x) :=
    pass x LinearMap.id 1 (fun f hf => by rw [one_mul]; exact hf.bd)
  obtain ⟨L, -, d⟩ := h.gain (by norm_num) le_rfl
  have eq : f = y.val := funext fun x => (p x).tsum_eq
  rw [eq]
  refine ⟨y.has, ?_⟩
  rw [brake_eq]
  funext x
  have t := pass x (step k a g) L (fun _ hf => (d _ hf).lower (by norm_num))
  rw [Pi.sub_apply, ← (p x).tsum_eq, ← t.tsum_eq, (p x).summable.tsum_eq_zero_add]
  simp_rw [e]
  abel

theorem shift10 (h : Site n k a g) (hf : Has k 10 f) :
    Has k 10 (shift a.ref g f) ∧ brake k a g (shift a.ref g f) = f := by
  let u := fun i => (fun y => -test a g y)^[i] f
  have e (i) : u (i+1) = -test a g (u i) := Function.iterate_succ_apply' _ i _
  have hu (i) : Has k 10 (u i) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [e, ← h.step_test ih]
      exact h.step10 ih
  exact h.sum_solve u hu (fun i => (e i).trans (h.step_test (hu i)).symm)

theorem brake_test (h : Site n k a g) (hf : Has k 10 f) :
    brake k a g f = f + a.B (subD g a.g f) := by
  rw [brake_eq, h.step_test hf, sub_neg_eq_add]
  rfl

end Site

/-! Support and scaling follow directly from the series; no safety needed at
a rescaled configuration. -/

section Scale

variable {a : Anchor} {t : ℝ}

theorem b_scale (ha : CSS a.g) (ht : 0 < t) (f : Vec) :
    a.B (scale t f) = scale t (a.B f) := by
  have := a.B_scale f ht
  rw [ha t ht] at this
  exact this

theorem test_scale (ha : CSS a.g) (ht : 0 < t) (g f : Met) :
    test a (scale t g) (scale t f) = scale t (test a g f) := by
  have m : subD (scale t g) a.g (scale t f) = scale t (subD g a.g f) := by
    rw [← D_sub, ← D_sub, D_scale ht]
    have i := D_scale (g := a.g) (f := f) ht
    rw [ha t ht] at i
    rw [i]
    rfl
  rw [test, test, m, b_scale ha ht]

theorem project_scale (ha : CSS a.g) (ht : 0 < t) (f : Met) :
    project a.ref (scale t f) = scale t (project a.ref f) := by
  change _ - a.B (D a.g _) = _
  have i := D_scale (g := a.g) (f := f) ht
  rw [ha t ht] at i
  rw [i, b_scale ha ht]
  rfl

theorem shift_scale (ha : CSS a.g) (ht : 0 < t) (g f : Met) :
    shift a.ref (scale t g) (scale t f) = scale t (shift a.ref g f) := by
  let F := fun g u => -test a g u
  have e : Function.Semiconj (scale t) (F g) (F (scale t g)) := by
    intro u
    dsimp only [F]
    rw [test_scale ha ht]
    rfl
  funext x
  exact tsum_congr (fun i => congrFun (e.iterate_right i f).symm x)

theorem cap_scale (ha : CSS a.g) (ht : 0 < t) (c : Cell) :
    cap a.ref (scale t c) = scale t (cap a.ref c) := by
  change shift _ (scale t c.g) (project _ (scale t c.S)) = _
  rw [project_scale ha ht, shift_scale ha ht]
  rfl

theorem dcap_scale (ha : CSS a.g) (ht : 0 < t) (c h : Cell) :
    dcap a.ref (scale t c) (scale t h) = scale t (dcap a.ref c h) := by
  unfold dcap
  rw [cap_scale ha ht, ← shift_scale ha ht]
  change shift _ (scale t c.g)
    (project _ (scale t h.S) - a.B (dD (scale t c.g) (scale t h.g) _)) = _
  rw [project_scale ha ht, dD_scale ht, b_scale ha ht]
  rfl

end Scale

def Inside {F : Type} [Zero F] (e : ℝ) (f : X 4 → F) :=
  Function.support f ⊆ cone e

namespace Inside

variable {e : ℝ}

section
variable {F : Type} [AddCommGroup F] {f f' : X 4 → F}

theorem out (hf : Inside e f) {x} (hx : x ∉ cone e) : f x = 0 :=
  not_ne_iff.mp (fun h => hx (hf h))

theorem of (h : ∀ x, x ∉ cone e → f x = 0) : Inside e f :=
  fun x hx => of_not_not (fun i => hx (h x i))

theorem neg (hf : Inside e f) : Inside e (-f) :=
  of (fun _ hx => by rw [Pi.neg_apply, hf.out hx, neg_zero])

theorem sub (hf : Inside e f) (hf' : Inside e f') : Inside e (f-f') :=
  of (fun _ hx => by rw [Pi.sub_apply, hf.out hx, hf'.out hx, sub_self])

end

variable {f : Met}

theorem kick (hf : Inside e f) (A : AF) : Inside e (kick A f) := by
  apply of
  intro x hx
  change pushD _ (f x) = _
  rw [hf.out hx, map_zero]

theorem cone_closed : IsClosed (cone e) :=
  isClosed_le (continuous_const.mul continuous_len) (by fun_prop)

theorem dive (hf : Inside e f) (g : Met) : Inside e (D g f) := by
  apply of
  intro x hx
  have z : (fun y => (len y)⁻¹ ^ 2 • f y) =ᶠ[𝓝 x] fun _ => 0 :=
    (cone_closed.isOpen_compl.eventually_mem hx).mono
      (fun y hy => by dsimp only; rw [hf.out hy, smul_zero])
  funext i
  simp [-inv_pow, D, Red.div, pd, z.fderiv_eq, hf.out hx]

end Inside

def Berth (a : Anchor) (e : ℝ) : Prop :=
  ∀ u, Inside e u → Inside e (a.B u)

section

variable {k : ℕ} {a : Anchor} {e : ℝ}

theorem Tide.Station.berth (h : Station k a) (he : 0 < e) (he' : e ≤ a.e) : Berth a e :=
  let ⟨_, w⟩ := h
  fun _ => w.B_supported he.le he'

theorem Tide.Station.berth_full (h : Station k a) : Berth a a.e :=
  h.berth (let ⟨_, w⟩ := h; lt_of_lt_of_le
    (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one w.one_le)) w.outer) le_rfl

namespace Berth

theorem projected (h : Berth a e) {f : Met} (hf : Inside e f) :
    Inside e (project a.ref f) :=
  hf.sub (h _ (hf.dive _))

theorem shifted (h : Berth a e) {f : Met} (hf : Inside e f) (g : Met) :
    Inside e (shift a.ref g f) := by
  have lift (i : ℕ) : Inside e ((fun u => -test a g u)^[i] f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      apply Inside.neg
      apply h
      rw [kickD]
      exact ih.kick _
  exact Inside.of fun _ hx => (tsum_congr (fun i => (lift i).out hx)).trans tsum_zero

theorem capped (h : Berth a e) {c : Cell} (hc : Inside e c.S) :
    Inside e (cap a.ref c) :=
  h.shifted (h.projected hc) _

theorem dcapped (h : Berth a e) {c u : Cell} (hc : Inside e c.S) (hu : Inside e u.S) :
    Inside e (dcap a.ref c u) := by
  apply h.shifted
  apply (h.projected hu).sub
  apply h
  rw [kickd]
  exact (h.capped hc).kick _

end Berth
end
end Inverse

/-! ## Cap projection and estimates -/

/-! Write `shut` for the anchor projection, using our linear extensions.
A useful graph relating (S,v) and y is given by
`brake y = shut S - B v`.
Thus `D_g y = -v` and `shut y = shut S`.
-/

def shut (k : ℕ) (a : Anchor) : Met →ₗ[ℝ] Met :=
  LinearMap.id - LB k a ∘ₗ LD k a.g

structure Ticket (k : ℕ) (a : Anchor) (g S : Met) (v : Vec) (y : Met) : Prop where
  data : Has k 10 S
  source : Has k 9 v
  has : Has k 10 y
  eqn : brake k a g y = shut k a S - LB k a v

variable {n : ℕ} {s : ℝ}

section Fixed

variable {k : ℕ} {a : Anchor} {g S y : Met} {v : Vec}

theorem shut_eq : shut k a S = S - LB k a (LD k a.g S) := rfl

theorem brake_id : brake k a g y = shut k a y + LB k a (LD k g y) := by
  rw [shut_eq, brake_eq, step_eq, ← ld_sub (k := k), map_sub]
  abel

namespace Site

theorem shut10 (h : Site n k a g) (hS : Has k 10 S) : Has k 10 (shut k a S) :=
  hS.sub (h.sta.raise (h.anchor.ld hS))

theorem project_eq (h : Site n k a g) (hS : Has k 10 S) :
    project a.ref S = shut k a S := by
  rw [shut_eq, h.sta.lb_eq (h.anchor.ld hS), ld_eq hS]
  rfl

theorem ld_shut (h : Site n k a g) (hS : Has k 10 S) : LD k a.g (shut k a S) = 0 := by
  rw [shut_eq, map_sub, (h.sta.lift_spec (h.anchor.ld hS)).2, sub_self]

theorem ticket (h : Site n k a g) (hS : Has k 10 S) (hv : Has k 9 v) :
    Ticket k a g S v (shift a.ref g (shut k a S - LB k a v)) :=
  let ⟨p, q⟩ := h.shift10 ((h.shut10 hS).sub (h.sta.raise hv))
  ⟨hS, hv, p, q⟩

theorem cap_ticket {c : Cell} (h : Site n k a c.g) (hS : Has k 10 c.S) :
    Ticket k a c.g c.S 0 (cap a.ref c) := by
  rw [cap, h.project_eq hS]
  have m := h.ticket hS has_zero
  rwa [map_zero, sub_zero] at m

theorem d_ticket {c f : Cell} (h : Site n k a c.g) (hS : Has k 10 c.S)
    (hf : Has k 10 f.S) (hg : Has k 10 f.g) :
    Ticket k a c.g f.S (dD c.g f.g (cap a.ref c)) (dcap a.ref c f) := by
  have hv := h.haven.dkick hg (h.cap_ticket hS).has
  have m := h.ticket hf hv
  rw [h.sta.lb_eq hv, ← h.project_eq hf] at m
  exact m

end Site

namespace Ticket

theorem ld (t : Ticket k a g S v y) (h : Site n k a g) :
    LD k g y = -v := by
  have m := congrArg (LD k a.g) t.eqn
  rw [brake_id, map_add, map_sub,
    h.ld_shut t.has, h.ld_shut t.data,
    (h.sta.lift_spec (h.haven.ld t.has)).2,
    (h.sta.lift_spec t.source).2, zero_add, zero_sub] at m
  exact m

theorem dive (t : Ticket k a g S v y) (h : Site n k a g) : D g y = -v := by
  rw [← ld_eq t.has]
  exact t.ld h

theorem project (t : Ticket k a g S v y) (h : Site n k a g) :
    shut k a y = shut k a S := by
  have m := t.eqn
  rw [brake_id, t.ld h, map_neg, ← sub_eq_add_neg] at m
  exact sub_left_inj.mp m

theorem correction (t : Ticket k a g S v y) :
    brake k a g (S-y) = LB k a (D g S + v) := by
  rw [map_sub, t.eqn, brake_id, ld_eq t.data, map_add]
  abel

theorem natural (t : Ticket k a g S v y) (h : Site n k a g) (he : D g S + v = 0) :
    y = S := by
  have m := t.correction
  rw [he, map_zero, map_sub] at m
  exact (h.unique t.data t.has (sub_eq_zero.mp m)).symm

theorem support (t : Ticket k a g S v y) (h : Site n k a g)
    {e} (be : Berth a e) (hd : Inside e (D g S + v)) :
    Inside e (y-S) := by
  have hv := (h.haven.ld t.data).add t.source
  rw [ld_eq t.data] at hv
  obtain ⟨u, w⟩ := h.shift10 (h.sta.raise hv)
  have eq := h.unique (t.data.sub t.has) u (t.correction.trans w.symm)
  rw [← neg_sub, eq, h.sta.lb_eq hv]
  exact (be.shifted (be _ hd) g).neg

theorem sym (t : Ticket k a g S v y) (h : Site n k a g) (hs : S.Symm) : y.Symm := by
  have m := t.project h
  rw [shut_eq, shut_eq] at m
  rw [sub_eq_iff_eq_add.mp m]
  have s := (h.sta.lift_spec (h.anchor.ld t.data)).1
  have u := (h.sta.lift_spec (h.anchor.ld t.has)).1
  intro x i j
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hs x i j, s x i j, u x i j]

variable {S' y' : Met} {v' : Vec}

theorem sub (t : Ticket k a g S v y) (t' : Ticket k a g S' v' y') :
    Ticket k a g (S-S') (v-v') (y-y') := by
  refine ⟨t.data.sub t'.data, t.source.sub t'.source, t.has.sub t'.has, ?_⟩
  rw [map_sub, t.eqn, t'.eqn, map_sub, map_sub]
  abel

theorem lin (t : Ticket k a g S v y) (t' : Ticket k a g S' v' y') (p q : ℝ) :
    Ticket k a g (p•S + q•S') (p•v + q•v') (p•y + q•y') := by
  refine ⟨(t.data.smul p).add (t'.data.smul q), (t.source.smul p).add (t'.source.smul q),
    (t.has.smul p).add (t'.has.smul q), ?_⟩
  simp only [map_add, map_smul, t.eqn, t'.eqn, smul_sub]
  abel

theorem pivot (t : Ticket k a g S v y) {g' : Met} (h : Site n k a g)
    (h' : Site n k a g') :
    Ticket k a g' S (v - subD g' g y) y := by
  have m := h'.haven.kick h.haven (t.has.lower (by norm_num))
  refine ⟨t.data, t.source.sub m, t.has, ?_⟩
  rw [brake_id, t.project h, ← ld_sub (k := k), t.ld h, map_sub, map_sub, map_neg]
  abel

theorem unique (t : Ticket k a g S v y) (t' : Ticket k a g S v y') (h : Site n k a g) :
    y = y' :=
  h.unique t.has t'.has (t.eqn.trans t'.eqn.symm)

end Ticket

namespace Site

theorem d_lin {c u w : Cell} (h : Site n k a c.g) (hS : Has k 10 c.S)
    (hu : Has k 10 u.S) (hu' : Has k 10 u.g)
    (hw : Has k 10 w.S) (hw' : Has k 10 w.g) (p q : ℝ) :
    dcap a.ref c (p•u + q•w) = p•dcap a.ref c u + q•dcap a.ref c w := by
  have t := (h.d_ticket hS hu hu').lin (h.d_ticket hS hw hw') p q
  have eq : dD c.g (p•u + q•w : Cell).g (cap a.ref c) =
      p•dD c.g u.g (cap a.ref c) + q•dD c.g w.g (cap a.ref c) :=
    funext fun x => dD_lin p q h.haven.metric (reg hu' (by norm_num) x)
      (reg hw' (by norm_num) x)
  rw [← eq] at t
  exact (h.d_ticket (f := p•u + q•w) hS
    ((hu.smul p).add (hw.smul q)) ((hu'.smul p).add (hw'.smul q))).unique t h

end Site
end Fixed

/-! ## Estimates -/

section Estimates
variable {k : ℋ ℕ} {a : ℋ Anchor} {g S y : ℋ Met} {v : ℋ Vec}
    {c f : ℋ Cell} {b : Bool} {r : ℋ ℝ}

theorem shift_abs (hs : 0 ≤ s) (hs' : s ≤ n+1) :
    |s-1| ≤ n+20 :=
  abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Port.ten (h : Port n k a g) : (10:ℝ) ≤ n :=
  le_trans (by norm_num) h.high

theorem rise (ha : Moored n k a) (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hv : HasE k 9 v) (hr : Pace true b k (s-1) v r) :
    Pace true b k s (LB k a v) r :=
  (lb_pace ha (shift_abs hs hs') hv hr).lower (by rw [sub_add_cancel])

theorem ld9 {q : ℝ} (h : Hold k q g) (hS : HasE k 10 S) :
    HasE k 9 (LD k g S) := by
  evt [h.haven, hS] with m hS
  exact m.ld hS

theorem shut_bound (ha : Moored n k a) (hn : (20:ℝ) ≤ n) (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hS : HasE k 10 S) (hr : Pace true b k s S r) :
    Pace true b k s (shut k a S) r :=
  let h := anchor_hold ha hn
  hr.sub (rise ha hs hs' (ld9 h hS) (h.ld hs hs' (low hS (by norm_num)) hr))

abbrev RunTicket (k : ℋ ℕ) (a : ℋ Anchor) (g S : ℋ Met) (v : ℋ Vec) (y : ℋ Met) :=
  Ev (Ticket k a g S v y)

namespace RunTicket

theorem data (t : RunTicket k a g S v y) : HasE k 10 S :=
  t.mono fun i => i.data

theorem source (t : RunTicket k a g S v y) : HasE k 9 v :=
  t.mono fun i => i.source

theorem has (t : RunTicket k a g S v y) : HasE k 10 y :=
  t.mono fun i => i.has

theorem sub {S' y' : ℋ Met} {v' : ℋ Vec} (t : RunTicket k a g S v y)
    (t' : RunTicket k a g S' v' y') :
    RunTicket k a g (S-S') (v-v') (y-y') :=
  (t.and t').mono fun w => w.1.sub w.2

theorem pivot {g' : ℋ Met} (t : RunTicket k a g S v y)
    (h : Port n k a g) (h' : Port n k a g') :
    RunTicket k a g' S (v - subD g' g y) y := by
  evt [t, h.lock, h'.lock] with t h h'
  exact t.pivot h h'

theorem bound (t : RunTicket k a g S v y) (h : Port n k a g)
    (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hS : Pace true b k s S r) (hv : Pace true b k (s-1) v r) :
    Pace true b k s y r :=
  h.resolve hs hs' t.has
    (((shut_bound h.dock h.high hs hs' t.data hS).sub
      (rise h.dock hs hs' t.source hv)).congr
        (t.mono fun i => i.eqn.symm))

theorem gap (t : RunTicket k a g S v y) (h : Port n k a g)
    (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hd : Pace true b k (s-1) (D g S + v) r) :
    Pace true b k s (y-S) r := by
  refine Tide.flip (h.resolve hs hs' (t.mono fun i => i.data.sub i.has)
    ((rise h.dock hs hs' ?_ hd).congr (t.mono fun i => i.correction.symm)))
  evt [t, h.lock] with t h
  rw [← ld_eq t.data]
  exact (h.haven.ld t.data).add t.source

end RunTicket

namespace Port

theorem cap_ticket (h : Port n k a c.g) (hS : HasE k 10 c.S) :
    RunTicket k a c.g c.S 0 (cap a.ref c) :=
  (h.lock.and hS).mono fun w => w.1.cap_ticket w.2

theorem d_ticket (h : Port n k a c.g) (hS : HasE k 10 c.S)
    (hf : HasE k 10 f.S) (hg : HasE k 10 f.g) :
    RunTicket k a c.g f.S (dD c.g f.g (cap a.ref c)) (dcap a.ref c f) := by
  evt [h.lock, hS, hf, hg] with h hS hf hg
  exact h.d_ticket hS hf hg

theorem cap_pace (h : Port n k a c.g) (hs : 10 ≤ s) (hs' : s ≤ n+1)
    (hS : Pace true b k s c.S r) :
    Pace true b k s (cap a.ref c) r :=
  (h.cap_ticket (low hS.has hs)).bound h (le_trans (by norm_num) hs) hs' hS
    (pace_zero hS.nn)

theorem dcap_bound (h : Port n k a c.g) (hS : HasE k 10 c.S)
    (hc : Bounded k n (cap a.ref c)) (hf : HasE k 10 f.S) (hg : HasE k 10 f.g)
    (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hr : Pace true b k s f.S r) (hr' : Pace true b k s f.g r) :
    Pace true b k s (dcap a.ref c f) r := by
  have bs : Band 4 n (s-1) :=
    ⟨h.hold.high', by linarith only [h.ten, hs], by linarith only [hs']⟩
  exact (h.d_ticket hS hf hg).bound h hs hs' hr
    (h.hold.dkick bs hg hc (hr'.lower (by rw [sub_add_cancel])))

end Port
end Estimates

namespace Site

variable {k : ℕ} {a : Anchor} {c f : Cell}

theorem ten {g : Met} (h : Site n k a g) : (10:ℝ) ≤ n := h.basin.ten

theorem cap_has (h : Site n k a c.g) (hs : 10 ≤ s) (hs' : s ≤ n+1)
    (hf : Has k s c.S) :
    Has k s (cap a.ref c) :=
  lot (h.basin.cap_pace (c := c) hs hs' (const_O hf))

end Site

section Secant
variable {k : ℋ ℕ} {a : ℋ Anchor} {c c' : ℋ Cell} {r : ℋ ℝ}

namespace Port

theorem delta (h : Port n k a c.g) (h' : Port n k a c'.g)
    (hS : HasE k 10 c.S) (hS' : HasE k 10 c'.S) :
    RunTicket k a c'.g (c'.S-c.S) (subD c'.g c.g (cap a.ref c))
      (cap a.ref c'-cap a.ref c) := by
  have t := (h'.cap_ticket hS').sub ((h.cap_ticket hS).pivot h h')
  evt [t]
  rwa [sub_sub_cancel] at t

theorem increment (h : Port n k a c.g) (h' : Port n k a c'.g)
    (hS : HasE k 10 c.S) (hS' : HasE k 10 c'.S)
    (hc : Bounded k n (cap a.ref c))
    (hd : O k n (c'.S-c.S) r) (hg : O k (n+1) (c'.g-c.g) r) :
    O k n (cap a.ref c'-cap a.ref c) r :=
  let bs := band h.hold.high'
  (h.delta h' hS hS').bound h' (by positivity) (lt_add_one _).le hd
    (((kick_left bs (h'.hold.gamma_diff h.hold bs hg) hc).lower
      (sub_le_self _ zero_le_one)).congr (Ev.all kickD.symm))

theorem secant {c₀ : ℋ Cell} (h₀ : Port n k a c₀.g)
    (h : Port n k a c.g) (h' : Port n k a c'.g)
    (hS₀ : HasE k 10 c₀.S) (hS : HasE k 10 c.S) (hS' : HasE k 10 c'.S)
    (hc₀ : Bounded k n (cap a.ref c₀))
    (hc : Uo k n (cap a.ref c-cap a.ref c₀) 1)
    (hu : Uo k (n+1) (c.g-c₀.g) 1) (hv : Uo k (n+1) (c'.g-c₀.g) 1)
    (hd : O k n (c'.S-c.S) r) (hg : O k (n+1) (c'.g-c.g) r) :
    o k n (cap a.ref c'-cap a.ref c-dcap a.ref c₀ (c'-c)) r := by
  have hh := h.increment h' hS hS' ((hc.big.add hc₀).congr
    (Ev.all (sub_add_cancel ..))) hd hg
  have t := ((h.delta h' hS hS').pivot h' h₀).sub (h₀.d_ticket (f := c'-c)
    hS₀ (low hd.has h.ten) (low hg.has (h.ten.trans (lt_add_one _).le)))
  refine t.bound h₀ (by positivity) (lt_add_one _).le ?_ ?_
  · exact (pace_zero hd.nn).congr (Ev.all (sub_self _).symm)
  · have bs := band h.hold.high'
    have x := kick_tiny_left bs (h'.hold.gamma_diff h.hold bs hg) hc
    have y := kick_left bs (h'.hold.secant h.hold h₀.hold bs hv hu hg) hc₀
    have z := kick_tiny_right bs (h₀.hold.gamma_diff h'.hold bs (Tide.flip hv)) hh
    refine (((x.add y).sub z).lower (sub_le_self _ zero_le_one)).congr ?_
    evt []
    rw [kickD, kickD, kickd, show Cell.g (c'-c) = c'.g-c.g from rfl]
    rw [map_sub kick (_-_) (dΓ _ _), LinearMap.sub_apply,
        map_sub _ (cap _ c)]
    abel

end Port
end Secant

theorem Ticket.change {k : ℕ} {a b : Anchor} {g S y z : Met} {v : Vec}
    (t : Ticket k a g S v y) (t' : Ticket k b g S v z)
    (ha : Site n k a g) (hb : Site n k b g) :
    brake k b g (y-z) = shut k a (S-y) - shut k b (S-y) := by
  rw [brake_id, map_sub (LD k g), t.ld ha, t'.ld hb, sub_self, map_zero, add_zero,
    map_sub, map_sub, map_sub, t.project ha, t'.project hb]
  abel

namespace Port

variable {k : ℋ ℕ} {a b : ℋ Anchor} {r d : ℋ ℝ} {m : Bool}

theorem shut_diff {g : ℋ Met} (ha : Port n k a g) (hb : Port n k b g)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d)) (hab : UO k (fuel n) (a.g-b.g) d)
    {f : ℋ Met} (hf : Pace true m k n f r) :
    Pace true m k n (shut k a f - shut k b f) (d*r) := by
  have hs : (n:ℝ) ≤ n+1 := (lt_add_one _).le
  have hf10 := low hf.has ha.ten
  have a9 := ld9 ha.anchor hf10
  have b9 := ld9 hb.anchor hf10
  have u := lb_diff ha.dock hb.dock he hd hab (shift_abs (by positivity) hs) a9
    (ha.anchor.ld (by positivity) hs (low hf10 (by norm_num)) hf)
  have bs := band ha.anchor.high'
  have v := kick_cost bs (ha.anchor.gamma_diff hb.anchor bs (hab.lower fuel_ok)) hf
  have w := rise hb.dock (by positivity) hs
    ((a9.and b9).mono fun j => j.1.sub j.2)
    ((v.lower (sub_le_self _ zero_le_one)).congr (Ev.all (by intro; rw [ld_sub, kickD])))
  refine (((u.lower (by rw [sub_add_cancel])).add w).neg).congr ?_
  evt []
  rw [shut_eq, shut_eq, map_sub]
  abel

end Port

end

-- end internal

public section

/-! ## Public API -/

namespace Site

variable {n k : ℕ} {a : Anchor} {g f : Met}

/-- Resolvent relation. -/
theorem shift_spec (h : Site n k a g) {s : ℝ} (hs : 10 ≤ s) (hs' : s ≤ n+1)
    (hf : Gear.Has k s f) :
    Gear.Has k s (shift a.ref g f) ∧
    shift a.ref g f = f - a.B (subD g a.g (shift a.ref g f)) := /-impl-/
  let z := h.shift10 (hf.lower hs)
  ⟨lot (h.basin.resolve (by linarith only [hs]) hs' (Ev.all z.1)
    ((const_O hf).congr (Ev.all z.2.symm))),
    eq_sub_of_add_eq ((h.brake_test z.1).symm.trans z.2)⟩

theorem shift_unique (h : Site n k a g) (hf : Gear.Has k 10 f)
    {y : Met} (hy : Gear.Has k 10 y) (he : y = f - a.B (subD g a.g y)) :
    shift a.ref g f = y := /-impl-/ by
  obtain ⟨v, w⟩ := h.shift10 hf
  apply h.unique v hy
  rw [w, h.brake_test hy]
  exact (eq_sub_iff_add_eq.mp he).symm

variable {c h : Cell}

/-- Cap solver. The output is symmetric whenever S is symmetric. -/
theorem cap_spec (hp : Site n k a c.g) {s : ℝ} (hs : 10 ≤ s) (hs' : s ≤ n+1)
    (hf : Gear.Has k s c.S) :
    Gear.Has k s (cap a.ref c) ∧ D c.g (cap a.ref c) = 0 ∧
    (c.S.Symm → (cap a.ref c).Symm) ∧
    cap a.ref c = project a.ref c.S - a.B (subD c.g a.g (cap a.ref c)) := /-impl-/ by
  have t := hp.cap_ticket (hf.lower hs)
  refine ⟨hp.cap_has hs hs' hf, (t.dive hp).trans (neg_zero), t.sym hp, ?_⟩
  rw [hp.project_eq t.data, eq_sub_iff_add_eq, ← hp.brake_test t.has, t.eqn, map_zero, sub_zero]

/-- The cap replacement only changes S inside any admissible support cone
containing its divergence. Useful for extending conserved stress. -/
theorem cap_sub_supported (hp : Site n k a c.g)
    (hf : Gear.Has k 10 c.S)
    {e : ℝ} (he : 0 < e) (he' : e ≤ a.e)
    (hd : Function.support (D c.g c.S) ⊆ cone e) :
    Function.support (cap a.ref c - c.S) ⊆ cone e := /-impl-/
  (hp.cap_ticket hf).support hp (hp.sta.berth he he') (by rwa [add_zero])

theorem cap_natural (hp : Site n k a c.g)
    (hf : Gear.Has k 10 c.S) (hd : D c.g c.S = 0) :
    cap a.ref c = c.S := /-impl-/
  (hp.cap_ticket hf).natural hp (by rw [hd, add_zero])

theorem dcap_spec (hp : Site n k a c.g)
    (hf : Gear.Has k n c.S)
    (hh : Gear.Has k n h.S) (hg : Gear.Has k (n+1) h.g) :
    Gear.Has k n (dcap a.ref c h) ∧
    D c.g (dcap a.ref c h) = -dD c.g h.g (cap a.ref c) := /-impl-/ by
  have hn : (n:ℝ) ≤ n+1 := (lt_add_one _).le
  have t := hp.d_ticket (hf.lower hp.ten) (hh.lower hp.ten) (hg.lower (hp.ten.trans hn))
  refine ⟨lot (T := true) (b := true) (r := 1) ?_, t.dive hp⟩
  exact hp.basin.dcap_bound (Ev.const_iff.mpr (hf.lower hp.ten))
    ((const_O (hp.cap_has hp.ten hn hf)).uloc hp.basin.hold.pos) (Ev.const_iff.mpr t.data)
    (Ev.const_iff.mpr (hg.lower (hp.ten.trans hn))) (by positivity) hn
    (const_O hh) ((const_O hg).lower hn)

end Site

variable {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} {g : ℋ Met}

theorem Moored.secure (ha : Moored n k a) : Secure k a.ref a.g := /-impl-/
  Tide.secure ha

/-- Stability of Safe. Only low order needed. -/
theorem Secure.persist {b : ℋ Anchor} {g' : ℋ Met}
    (h : Secure k a.ref g)
    (hg : Based k 20 g) (hg' : Based k 20 g')
    (ha : Moored 0 k a) (hb : Moored 0 k b)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d))
    (hab : Gear.Uo k (fuel 0) (a.g-b.g) 1)
    (hgg : Gear.Uo k 20 (g-g') 1) :
    Secure k b.ref g' := /-impl-/
  Tide.persist h hg hg' ha hb he hd hab hgg

namespace Port

variable {d : ℋ ℝ}

theorem shift_bound (hp : Port n k a g)
    {f : ℋ Met} (hf : Ev (Gear.Has k 10 f))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ n+1)
    (hd : Gear.O k s f d) :
    Gear.O k s (shift a.ref g f) d := /-impl-/
  let z := (hp.lock.and hf).mono fun w => w.1.shift10 w.2
  hp.resolve hs hs' (z.mono fun i => i.1) (hd.congr (z.mono fun i => i.2.symm))

variable {c h : ℋ Cell}

theorem cap_bound (hp : Port n k a c.g)
    {s : ℝ} (hs : 10 ≤ s) (hs' : s ≤ n+1)
    (hd : Gear.O k s c.S d) :
    Gear.O k s (cap a.ref c) d := /-impl-/
  hp.cap_pace hs hs' hd

/-- One derivative gain relative to the equation forcing space from metric
variation. Also allows cap variations with one extra derivative. -/
theorem dcap_gain (hp : Port n k a c.g)
    (hf : Ev (Gear.Has k n c.S))
    (hc : Gear.Bounded k n (cap a.ref c))
    (hg : Ev (Gear.Has k 10 h.g))
    (hh : Ev (Gear.Has k 10 h.S))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ n)
    (hd : Gear.O k (s+1) h.S d) (hdg : Gear.O k (s+1) h.g d) :
    Gear.O k (s+1) (dcap a.ref c h) d := /-impl-/
  hp.dcap_bound (low hf hp.ten) hc hh hg
    (by linarith only [hs]) (by gcongr) hd hdg

/-- Lipschitz dependence in the anchor; cost proportional to the input residual. -/
theorem anchor_change {b : ℋ Anchor} {r : ℋ ℝ} {m : Bool}
    (ha : Port n k a c.g) (hb : Port n k b c.g)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d))
    (hab : Gear.UO k (fuel n) (a.g-b.g) d)
    (hf : Ev (Gear.Has k n c.S))
    (hs : Gear.Pace true m k n (c.S - cap a.ref c) r) :
    Gear.Pace true m k n (cap a.ref c - cap b.ref c) (d*r) := /-impl-/ by
  have u := ha.cap_ticket (low hf ha.ten)
  have v := hb.cap_ticket (low hf ha.ten)
  refine hb.resolve (by positivity) (lt_add_one _).le
    ((u.has.and v.has).mono fun w => w.1.sub w.2)
    ((ha.shut_diff hb he hd hab hs).congr ?_)
  evt [u, v, ha.lock, hb.lock] with u v x y
  exact (u.change v x y).symm

/-- At fixed period, blowing up only the high norm of the metric, cap term
is little-oh by the gain in its high dependence. -/
theorem tame {k : ℕ} (hn : 20 ≤ n)
    (hp : Port 20 k a c.g) (ha : Moored n k a)
    (hf : Gear.O k n c.S 1) (hg : Gear.O k (n+1) c.g d)
    (hd : ∀ R : ℝ, Ev (R ≤ d)) :
    Gear.o k n (cap a.ref c) d := /-impl-/ by
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have t := hp.cap_ticket (low hf.has (by linarith only [hn']))
  have hA := anchor_hold ha hn'
  have lo := hp.cap_pace (s := 20) (by norm_num) (by norm_num) (hf.lower hn')
  have dec := deck (by norm_num) (lo.uloc hp.hold.pos)
  have coef := hp.hold.gamma_bd.sub hp.anchor.gamma_bd
  have data := shut_bound ha hn' (by positivity) (lt_add_one _).le t.data (faster hd hf)
  suffices ∀ j : ℕ, 20 ≤ j → j ≤ n → o k j (cap a.ref c) d from this n hn le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simpa using faster hd lo
  | succ j hj ih =>
    intro hle
    have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have jn : (j:ℝ)+1 ≤ n := by exact_mod_cast hle
    -- For target order j+1 we need `kick` at j. Both its factors
    -- are now little-o at j and we can use a tame estimate.
    have hic := (hp.hold.tame hd j0
      (hg.squeeze (faster hd (total hp.hold.bd)) (by linarith only [jn]))).sub
        ((faster hd (total hA.gamma_bd)).lower (by linarith only [jn]))
    have m := tame_pair hd j0 pushD (deck hp.hold.high' coef) dec hic (ih (by omega))
    have sub : o k j (subD c.g a.g (cap a.ref c)) d :=
      m.congr (Ev.all kickD.symm)
    have v := lb_pace ha (by rw [abs_of_pos j0]; linarith only [jn]) (hp.sub9 t.has) sub
    rw [Nat.cast_succ]
    refine ((data.lower jn).sub v).congr ?_
    evt [t]
    have e := t.eqn
    rw [map_zero, sub_zero, brake_eq, step_eq, sub_neg_eq_add] at e
    exact (eq_sub_of_add_eq e).symm

end Port

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
