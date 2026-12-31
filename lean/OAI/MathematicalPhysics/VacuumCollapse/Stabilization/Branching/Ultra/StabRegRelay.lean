module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra

open scoped Names

open_stabilization_methods

/-!
# Relaying cube bounds to convergence

Cube compactness (including one lost order for uniform convergence
of cube differences), exploiting periodicity for global conclusions.
All in ultrafilter form, to flexibly combine with varying parameters.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Branching.Ultra SmoothBranching.Ultra Set SmoothBranching.Gauge Filter
open scoped Topology
open scoped SmoothBranching.FastInstances

/-! ## Relaying -/

section
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {j k : ℕ} {S T : Set E}

section
variable [AddCommGroup F] [Module ℝ F]
variable {p : Gauge F} {f : Hy (E → F)}

theorem GBound.relay {m : ℕ} (hp : p.Valid)
    (lo : f ≺₀g[p.cube m S] 1)
    (hi : f ≲g[p.cube (m + k) S] 1) (hj : j < k)
    (hs : Convex ℝ S) (ht : Convex ℝ T)
    (room : ∀ x ∈ T, Metric.closedBall x 1 ⊆ S) :
    f ≺₀g[p.cube (m + j) T] 1 := by
  let θ : ℝ := j / (k : ℝ)
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  have th : θ < 1 := (div_lt_one hk).mpr (by exact_mod_cast hj)
  have fee : (j : ℝ) ≤ k * θ := by rw [mul_comm, div_mul_cancel₀ _ hk.ne']
  obtain ⟨C, _, high⟩ := (hp.cube _ _).evValid.bound_one.mp hi
  refine (hp.cube _ _).evValid.little_one.mpr fun ε hε => ?_
  have lim : Tendsto (fun x : ℝ => (interpC k + 1) * (x^(1-θ) * C^θ))
      (𝓝[>] 0) (𝓝 0) := by
    have e : 0 < 1 - θ := sub_pos.mpr th
    have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa [Real.zero_rpow e.ne'] using
      ((i.rpow_const (Or.inr e.le)).mul_const (C^θ)).const_mul (interpC k + 1)
  obtain ⟨δ, pos, lt⟩ :=
    ((eventually_mem_nhdsWithin.and (lim.eventually (gt_mem_nhds hε)))).exists
  filter_upwards [(hp.cube _ _).evValid.little_one.mp lo _ pos, high] with _ h g
  refine (hp.cube _ _).mono
    (hp.cube_interpolate_on h g hs ht ?_ ⟨by unfold θ; positivity, th.le⟩ fee)
    (le_of_lt lt)
  refine fun x hx => (Metric.closedBall_subset_closedBall ?_).trans (room x hx)
  rw [mul_one_div, div_le_one (by positivity)]
  exact le_add_of_nonneg_right zero_le_one

theorem GBound.relay_zero (hp : p.Valid)
    (lo : f ≺₀g[p.cube 0 S] 1)
    (hi : f ≲g[p.cube k S] 1) (hj : j < k)
    (hs : Convex ℝ S) (ht : Convex ℝ T)
    (room : ∀ x ∈ T, Metric.closedBall x 1 ⊆ S) :
    f ≺₀g[p.cube j T] 1 := by
  simpa using lo.relay hp (by simpa using hi) hj hs ht room

end

end

/-! ## Taking limits -/

namespace GBound
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.FilterAll
open SmoothBranching.Ultra.GBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {j k : ℕ} {S T : Set E} {f : Hy (E → F)} {g : E → F}

theorem relay_limit [ProperSpace F] (h : f ≲g[ofNorm.cube k univ] 1) :
    ∃ g, Near (𝓝 g) f ∧ (ofNorm.cube k univ).mem g := by
  obtain ⟨C, _, high⟩ := (ofNorm_valid.cube _ _).evValid.bound_one.mp h
  have base (r : ℝ) : IsCompact {x : F | ofNorm x r} := by
    convert isCompact_closedBall (0 : F) r using 1
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    rfl
  obtain ⟨g, mem, near⟩ := (isCompact_cube base).exists_near high
  exact ⟨_,near,C,mem⟩

theorem relay_mem [ProperSpace F] (h : f ≲g[ofNorm.cube k univ] 1)
    (near : Near (𝓝 g) f) : (ofNorm.cube k univ).mem g :=
  let ⟨_,n,m⟩ := h.relay_limit
  near.unique n ▸ m

theorem relay_diff (h : f ≲g[ofNorm.cube k univ] 1)
    (hg : (ofNorm.cube k univ).mem g) :
    f - g ≲g[ofNorm.cube k univ] 1 :=
  (ofNorm_valid.cube _ _).evValid.sub h ((ofNorm_valid.cube _ _).bound_const hg)

variable [NormedSpace ℝ E]

theorem relay_point (h : f ≲g[ofNorm.cube k univ] 1)
    (near : Near (𝓝 g) f) (hk : 0 < k)
    {x : E} {y : Hy E} (ny : Near (𝓝 x) y) :
    Near (𝓝 (g x)) (f y) := by
  obtain ⟨C, _, high⟩ := (ofNorm_valid.cube _ _).evValid.bound_one.mp h
  have d : Near (𝓝 0) (C / 1 * dist x y) := by
    have z := ((Near.const x).tendsto.dist ny.tendsto).const_mul (C / 1)
    rwa [dist_self, mul_zero] at z
  refine (near_pi.mp near x).trans_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d.tendsto
      (.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [high] with _ hf
  simp only [dist_eq_norm_sub]
  exact (cube_ofNorm_iff.mp hf).2.norm_sub_le_convex zero_lt_one zero_lt_one
    (convex_univ) hk trivial trivial

theorem relay_negligible (h : f ≲g[ofNorm.cube k univ] 1) (hj : j < k)
    (hs : Convex ℝ S) (ht : Convex ℝ T)
    (room : ∀ x ∈ T, Metric.closedBall x 1 ⊆ S)
    (small : ∀ x : Hy E, Ev (x ∈ S) → Near (𝓝 0) (f x)) :
    f ≺₀g[ofNorm.cube j T] 1 := by
  refine relay_zero ofNorm_valid (cube_zero_of_apply ofNorm_valid.evValid ?_)
    (h.map (.of_forall fun _ hg => cube_mono hg (subset_univ _))) hj hs ht room
  refine fun x hx => ofNorm_valid.evValid.little_one.mpr fun ε hε => ?_
  filter_upwards [(small x hx).mem (Metric.closedBall_mem_nhds _ hε)] with _ hz
  rwa [Metric.mem_closedBall,dist_zero_right] at hz

theorem relay_compact (h : f ≲g[ofNorm.cube k univ] 1) (n : Near (𝓝 0) f)
    (hj : j < k) (hs : Convex ℝ S) (ht : Convex ℝ T)
    (room : ∀ x ∈ T, Metric.closedBall x 1 ⊆ S)
    {K : Set E} (hc : IsCompact K)
    (rep : Ev (∀ x ∈ S, ∃ y ∈ K, f y = f x)) :
    f ≺₀g[ofNorm.cube j T] 1 := by
  refine h.relay_negligible hj hs ht room fun x hx => ?_
  obtain ⟨y, hy⟩ := ev_exists.mp (filter_all _i => (¡rep) _ (¡hx))
  obtain ⟨_,_,near⟩ := hc.exists_near (hy.mono fun e => e.1)
  exact (h.relay_point n ((Nat.zero_le _).trans_lt hj) near).congr (hy.mono fun e => e.2)

end GBound

theorem relay_sub_near {A : Type*} [AddCommGroup A] [TopologicalSpace A] [ContinuousSub A]
    {x : Hy A} {y : A} (h : Near (𝓝 y) x) : Near (𝓝 0) (x - y) :=
  sub_self y ▸ h.tendsto.sub (Near.const y).tendsto

/-! ## Time periods -/

variable {P : ℝ} {j k : ℕ}

theorem relay_fold {A : Type*} {f : ℝ → A} (hp : 0 < P) (per : Function.Periodic f P)
    (t : ℝ) : ∃ s ∈ Icc 0 P, f s = f t := by
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
  rw [zero_add] at hm
  exact ⟨_, Ico_subset_Icc_self hm, per.zsmul m t⟩

theorem relay_period {F : Type*} [TopologicalSpace F] [T2Space F]
    {f : Hy (ℝ → F)} {g : ℝ → F} (near : Near (𝓝 g) f)
    (per : Ev (Function.Periodic f P)) : Function.Periodic g P :=
  fun t => (near_pi.mp near _).eq_of_eq (near_pi.mp near _) (per.mono fun e => e t)

theorem GBound.relay_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {f : Hy (ℝ → F)} {g : ℝ → F}
    (h : f ≲g[ofNorm.cube k univ] 1) (near : Near (𝓝 g) f)
    (hj : j < k) (hp : 0 < P) (per : Ev (Function.Periodic f P)) :
    f - g ≺₀g[ofNorm.cube j univ] 1 :=
  (h.relay_diff (h.relay_mem near)).relay_compact (relay_sub_near near)
    hj convex_univ convex_univ (fun _ _ => subset_univ _) isCompact_Icc
      (per.mono fun a x _ => relay_fold hp (a.sub (relay_period near per)) x)

open Branching.Ground SmoothBranching.Ground
open scoped FastGround

/-! ## Spacetime limits -/

variable {F : Type*} {f : Hy (Ground F)} {g : Ground F}

theorem relay_near_field [TopologicalSpace F] :
    Near (𝓝 g) f ↔ Near (𝓝 g.uncurry) f.uncurry := by
  constructor
  · exact fun h => near_pi.mpr fun _ => near_pi.mp (near_pi.mp h _) _
  · exact fun h => near_pi.mpr fun t => near_pi.mpr fun x => by
      simpa only [uncurry_tx] using near_pi.mp h (tx t x)

theorem relay_per [TopologicalSpace F] [T2Space F] {T : Set ℝ}
    (near : Near (𝓝 g) f) (per : Ev (f.Per T)) : g.Per T :=
  fun t ht x i =>
    let n := near_pi.mp (near_pi.mp near t)
    (n _).eq_of_eq (n _) (per.mono fun a => a t ht x i)

namespace GBound
open SmoothBranching.Ultra.GBound

section
open SmoothBranching.Extensions
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (h : f ≲g[Iso k univ] 1)
include h

theorem relay_field [ProperSpace F] :
    ∃ g, Near (𝓝 g) f ∧ (Iso k univ).mem g := by
  obtain ⟨w,n,m⟩ := relay_limit (f := f.uncurry) (k := k) h
  refine ⟨Ground.curry w, relay_near_field.mpr (by rwa [uncurry_curry]), ?_⟩
  change (ofNorm.cube k univ).mem (Ground.curry w).uncurry
  rwa [uncurry_curry]

theorem relay_field_mem [ProperSpace F] (near : Near (𝓝 g) f) :
    (Iso k univ).mem g :=
  let ⟨_,n,m⟩ := h.relay_field
  near.unique n ▸ m

theorem relay_slab_core (near : Near (𝓝 0) f) (hj : j < k)
    (per : Ev (f.Per univ)) {S T : Set ℝ} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (room : ∀ t ∈ T, Metric.closedBall t 1 ⊆ S) {K : Set ℝ} (hc : IsCompact K)
    (rep : Ev (∀ t ∈ S, ∃ u ∈ K, f u = f t)) :
    f ≺₀g[Iso j T] 1 := by
  refine relay_compact (f := f.uncurry) h (relay_near_field.mp near) hj
    (convex_slab hs) (convex_slab ht) ?_
    ((hc.prod (isCompact_closedBall (0 : V 3) (1 / 2))).image
      (continuous_fst.tx continuous_snd)) ?_
  · refine fun z hz y hy => room (z 0) hz ?_
    exact (dist_le_pi_dist y z 0).trans hy
  · filter_upwards [per,rep] with _ space time z hz
    obtain ⟨u,hu,e⟩ := time (z 0) hz
    obtain ⟨i,hi⟩ := Micro.exists_norm_add_grid_le (sp z)
    refine ⟨_, ⟨(u,_), ⟨hu, Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hi)⟩, rfl⟩, ?_⟩
    dsimp only
    rw [uncurry_tx, e]
    exact space _ trivial _ _

variable [ProperSpace F] (near : Near (𝓝 g) f) (hj : j < k) (per : Ev (f.Per univ))
include near hj per

theorem relay_slab (a b : ℝ) :
    f - g ≺₀g[Iso j (Icc a b)] 1 := by
  have d : f - g ≲g[Iso k univ] 1 :=
    Iso_valid.evValid.sub h (Iso_valid.bound_const (h.relay_field_mem near))
  refine d.relay_slab_core (relay_sub_near near) hj
    (per.mono fun a t ht => (a t ht).sub (relay_per near per t ht))
    (convex_Icc (a - 1) (b + 1)) (convex_Icc a b) ?_ isCompact_Icc
    (.of_forall (by intro _ t ht; exact ⟨_,ht,rfl⟩))
  intro t ht
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Icc (sub_le_sub_right ht.1 _) (add_le_add_left ht.2 _)

theorem relay_spacetime (hp : 0 < P) (time : Ev (Function.Periodic f P)) :
    f - g ≺₀g[Iso j univ] 1 := by
  have d : f - g ≲g[Iso k univ] 1 :=
    Iso_valid.evValid.sub h (Iso_valid.bound_const (h.relay_field_mem near))
  exact d.relay_slab_core (relay_sub_near near) hj
    (per.mono fun a t ht => (a t ht).sub (relay_per near per t ht))
    convex_univ convex_univ (fun _ _ => subset_univ _) isCompact_Icc
    (time.mono fun a t _ => relay_fold hp (a.sub (relay_period near time)) t)

end
end GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra
