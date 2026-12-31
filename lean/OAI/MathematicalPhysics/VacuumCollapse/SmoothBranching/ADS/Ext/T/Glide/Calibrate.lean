module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Hatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor.Power
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Choosing a neighborhood of the standard orbit

Preliminaries in the ordinary reals:

* `get`: for each lane we have a suitable harbor (potential and
  Newton orbits). In particular we make the choice of a compact
  reflection-invariant set in the meridian, and a slightly larger one.
* Estimates at the central model, e.g. for the normal vector.

# Fixed parameters and the low tests for the glider construction

* `Route`: fixed parameters on one lane, including the harbor
  (Newton problem on the lane), cruiser (continuation), a width,
  anchor net data (for the plane tests), standard bound.
* `calibrate`: we can choose these to our requirements, using the
  recovered Newton solution.
* `Calibrated.lit`: low tests hold on ghost rolls. (The boost tests
  are separate.)
* Also here, recovery formulas such as `Nominal.pitch` in the
  standard family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Loop

open Stage

variable [Ridge] [Loop] [Layout]

variable {l : Lane} {z : Fin 2 → ℝ}

theorem horizontal_clearance (hz : z ∈ box l) (i : Center) (hi : i ≠ l.center) :
    loc l z 0 < left i ∨ right i < loc l z 0 := by
  have h := Layout.L_pos l
  change r l + L l * z 0 < left i ∨ right i < r l + L l * z 0
  cases l with
  | main =>
    obtain ⟨a,b⟩ := hz.2.2 rfl
    rcases satellite hi with v|v
    · exact .inr ((v.trans_lt Layout.satellite_L).trans
        (add_lt_add_right (mul_lt_mul_of_pos_left a h) _))
    · exact .inl ((add_lt_add_right (mul_lt_mul_of_pos_left b h) _).trans
        (Layout.satellite_R.trans_le v))
  | disk j =>
    have bz : |z 0| < 10 := (norm_le_pi_norm z 0).trans_lt (hz.2.1.trans (by norm_num))
    obtain ⟨a,b⟩ := abs_lt.mp bz
    rcases disks_apart hi with v|v
    · right
      refine v.trans ?_
      change Ridge.offset j - 10 * L (.disk j) < Ridge.offset j + _
      rw [mul_comm 10, sub_eq_add_neg, ← mul_neg]
      exact add_lt_add_right (mul_lt_mul_of_pos_left a h) _
    · left
      refine lt_trans ?_ v
      change Ridge.offset j + _ < Ridge.offset j + 10 * L (.disk j)
      rw [mul_comm 10]
      exact add_lt_add_right (mul_lt_mul_of_pos_left b h) _

theorem clearance (hz : z ∈ box l) (i : Center) :
    loc l z 0 - Ridge.offset i ≠ 0 ∨ loc l z 1 ≠ 0 := by
  by_cases hi : i = l.center
  · subst i
    by_contra! n
    have h := (Layout.L_pos l).ne'
    have z₀ : z = 0 := by
      change r l + L l * z 0 - r l = 0 ∧ L l * z 1 = 0 at n
      rw [add_sub_cancel_left] at n
      funext j
      fin_cases j
      · exact (mul_eq_zero.mp n.1).resolve_left h
      · exact (mul_eq_zero.mp n.2).resolve_left h
    have := hz.1
    rw [z₀,norm_zero] at this
    norm_num at this
  · left
    apply sub_ne_zero.mpr
    have h := mul_pos (by norm_num : (0:ℝ)<10) (Layout.L_pos (.disk i))
    rcases horizontal_clearance hz i hi with b|b
    · exact (b.trans (sub_lt_self _ h)).ne
    · exact ((lt_add_of_pos_right _ h).trans b).ne'

end Loop
end

section
namespace Entrance

open Stage Sailor Test Filter Set Topology
open scoped ContDiff

variable [Ridge] [Loop]

open Loop

theorem potential_reflect (l : Lane) (θ z) :
    potential l θ (reflect z) = potential l θ z := by
  simp only [potential, ambient, loc, reflect, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, neg_sq]

theorem potential_smooth [Layout] [Ridge.Valid] (l : Lane) :
    ∀ᶠ θ in 𝓝 0, ∀ z ∈ box l,
      ContDiffAt ℝ ∞ (Function.uncurry (potential l)) (θ,z) := by
  filter_upwards [Ridge.Valid.regular.eventually_analyticAt] with θ h
  intro z hz
  have p : ContDiffAt ℝ ∞ (fun x : XY × XY =>
      Ridge.power (if l = .main then x.1 else 0)) (θ,z) := by
    split
    · exact h.contDiffAt.comp (θ,z) contDiffAt_id.fst
    · exact contDiffAt_const
  have zsm i : ContDiffAt ℝ ∞ (fun x : XY × XY => loc l x.2 i) (θ,z) := by
    have v : ContDiffAt ℝ ∞ (fun x : XY × XY => x.2 i) (θ,z) :=
      contDiffAt_pi.mp contDiffAt_id.snd _
    fin_cases i
    · exact contDiffAt_const.add (contDiffAt_const.mul v)
    · exact contDiffAt_const.mul v
  unfold Function.uncurry potential ambient
  refine (.div_const (.add (contDiffAt_const.mul (zsm 0)) ?_) _)
  apply ContDiffAt.sum
  intro i _
  have u : 0 < (loc l z 0 - Ridge.offset i)^2 + (loc l z 1)^2 := by
    rcases clearance hz i with h|h <;> positivity
  refine .mul (contDiffAt_pi.mp (contDiffAt_pi.mp p i) 0) ?_
  exact (((((zsm 0).sub contDiffAt_const).pow 2).add ((zsm 1).pow 2)).sqrt u.ne').log
    (Real.sqrt_pos_of_pos u).ne'

omit [Ridge] in
theorem box_open (l : Lane) : IsOpen (box l) := by
  have hc : Continuous (fun z : XY => z 0) := continuous_apply _
  refine (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter ?_)
  by_cases h : l = .main
  · simp only [h, forall_const]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · simp [h]
    exact isOpen_univ

section
omit [Ridge] [Loop]

theorem reflect_cts : Continuous reflect := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).neg

theorem reflect_twice (x : XY) : reflect (reflect x) = x := by
  funext i
  fin_cases i
  · rfl
  · exact neg_neg _

/-- A compact symmetric neighborhood inside a given open set. -/
theorem cushion {s u : Set XY} (k : IsCompact s) (m : MapsTo reflect s s)
    (hu : IsOpen u) (hs : s ⊆ u) :
    ∃ v, IsCompact v ∧ MapsTo reflect v v ∧ s ⊆ interior v ∧ v ⊆ u := by
  obtain ⟨v,k',hs',hv⟩ := exists_compact_between k hu hs
  refine ⟨v ∩ reflect ⁻¹' v,
    k'.inter_right (k'.isClosed.preimage reflect_cts), ?_, ?_, inter_subset_left.trans hv⟩
  · intro x hx
    exact ⟨hx.2, show reflect (reflect x) ∈ v by rw [reflect_twice]; exact hx.1⟩
  · rw [interior_inter]
    exact fun _ hx => ⟨hs' hx, preimage_interior_subset_interior_preimage reflect_cts
      (hs' (m hx))⟩

end

/-- Data from a lane to begin the construction on that lane. -/
structure Opened (l : Lane) (h : Harbor) (pad : Set XY) : Prop where
  safe : h.Safe
  orient : h.ε = if l = .main then -1 else 1
  potential : h.V = Loop.potential l
  room : h.box ⊆ interior pad
  compact : IsCompact pad
  mirror : MapsTo reflect pad pad
  extent : pad ⊆ Loop.box l
  smooth (θ z) : ‖θ‖ ≤ h.b → z ∈ pad →
    ContDiffAt ℝ ∞ (Function.uncurry h.V) (θ,z)
  main : l = .main → h.f.Main h.V Loop.order
  disk : l ≠ .main → h.f.Private h.V

theorem get [Layout] [Ridge.Valid] [Loop.Valid] (l : Lane) :
    ∃ h pad, Opened l h pad := by
  let v := potential l
  obtain ⟨f,runs,main,disk⟩ : ∃ f : Family, f.Runs v (box l) ∧
      (l = .main → f.Main v order) ∧ (l ≠ .main → f.Private v) := by
    cases l with
    | main =>
      obtain ⟨f,r,m⟩ := Loop.Valid.main_loop
      exact ⟨f,r,fun _ => m,fun h => (h rfl).elim⟩
    | disk i =>
      obtain ⟨f,r,d⟩ := Loop.Valid.private_loop i
      exact ⟨f,r,(by intro e; cases e),fun _ => d⟩

  have orb : (f.mid 0).Solves (v 0) (f.E 0) := runs.runs.self_of_nhds.1
  have k : IsCompact (range (f.mid 0).z) :=
    orb.z_periodic.compact_of_continuous (by positivity)
      (continuous_iff_continuousAt.mpr fun s => (orb.z_eq s).continuousAt)
  have r : MapsTo reflect (range (f.mid 0).z) (range (f.mid 0).z) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,orb.z_rev s⟩
  obtain ⟨u,ku,ru,su,ub⟩ := cushion k r (box_open l) (range_subset_iff.mpr runs.inside)
  obtain ⟨pad,kp,rp,up,pb⟩ := cushion ku ru (box_open l) ub
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (potential_smooth l)
  have ball {θ : XY} (he : ‖θ‖ ≤ b/2) : θ ∈ Metric.ball 0 b := by
    rw [Metric.mem_ball,dist_zero_right]
    exact he.trans_lt (half_lt_self hb)
  refine ⟨⟨if l = .main then -1 else 1,v,f,u,b/2⟩, pad,
    ⟨⟨?_,?_,ku,fun _ => @ru _,half_pos hb,
      fun _ z he hz => h (ball he) z (ub hz),potential_reflect l⟩, rfl,rfl,
      up,kp,rp,pb,fun _ z he hz => h (ball he) z (pb hz),main,disk⟩⟩
  · dsimp
    split
    · right; rfl
    · left; rfl
  · exact {runs with inside := fun s => su (mem_range_self s)}

/-! ## Elementary estimates on the central orbit -/

omit [Ridge] [Loop]

variable {h : Harbor}

def model (h : Harbor) : J.Model :=
  h.f.model h.V 0 (h.f.E 0)

theorem solves (a : h.Safe) :
    (h.f.mid 0).Solves (h.V 0) (h.f.E 0) :=
  a.runs.runs.self_of_nhds.1

theorem deriv_z {o : Test.Orbit} {v e} (h : o.Solves v e) :
    deriv o.z = fun s => o.ℓ • o.w s :=
  funext fun s => (h.z_eq s).deriv

theorem second_z {o : Test.Orbit} {v e} (h : o.Solves v e) (s) :
    deriv (deriv o.z) s = -(o.ℓ ^ 2) • grad v (o.z s) := by
  rw [deriv_z h]
  refine ((h.w_eq s).const_smul o.ℓ).deriv.trans ?_
  rw [smul_smul, mul_neg, sq]

theorem ell (a : h.Safe) : |(h.f.mid 0).ℓ - 1| < 0.01 :=
  a.runs.ell_close.trans (by norm_num [tol])

private theorem circle_bound (s : ℝ) : ‖Test.circle s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i; fin_cases i
  · exact Real.abs_cos_le_one s
  · exact Real.abs_sin_le_one s

private theorem tangent_bound (s : ℝ) : ‖Test.tangent s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i; fin_cases i
  · change |-Real.sin s| ≤ 1; rw [abs_neg]; exact Real.abs_sin_le_one s
  · exact Real.abs_cos_le_one s

private theorem two {x v : XY} (hv : ‖v‖ ≤ 1) (hx : ‖x-v‖ ≤ 1) : ‖x‖ ≤ 2 :=
  calc ‖x‖ ≤ ‖x-v‖ + ‖v‖ := norm_le_norm_sub_add _ _
       _ ≤ 2 := (add_le_add hx hv).trans_eq (by norm_num)

private theorem scale {x v : XY} {l ε : ℝ}
    (hv : ‖v‖ ≤ 1) (hx : ‖x-v‖ ≤ tol) (hl : |l-1| ≤ ε) :
    ‖l • x - v‖ ≤ ε*2 + tol := by
  rw [show l • x - v = (l-1) • x + (x-v) by rw [sub_smul, one_smul, sub_add_sub_cancel]]
  refine (norm_add_le ..).trans (add_le_add ?_ hx)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hl (two hv (hx.trans (by norm_num [tol]))) (norm_nonneg _)
    ((abs_nonneg _).trans hl)

private theorem adot {x y : XY} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |x ⬝ᵥ y| ≤ a*b + a*b := by
  have t (i) : |x i * y i| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)
      (abs_nonneg _) ((norm_nonneg _).trans hx)
  rw [dotProduct, Fin.sum_univ_two]
  exact (abs_add_le ..).trans (add_le_add (t 0) (t 1))

private theorem near_dot {x y v : XY} {b : ℝ} (hv : ‖v‖ ≤ 1) (hq : v ⬝ᵥ v = 1)
    (hx : ‖x-v‖ ≤ tol) (hy : ‖y-v‖ ≤ b) :
    |x ⬝ᵥ y - 1| ≤ 4*b + 2*tol := by
  rw [show x ⬝ᵥ y - 1 = x ⬝ᵥ (y-v) + (x-v) ⬝ᵥ v by
    rw [dotProduct_sub,sub_dotProduct,sub_add_sub_cancel,hq]]
  refine (abs_add_le ..).trans ?_
  refine (add_le_add (adot (two hv (hx.trans (by norm_num [tol]))) hy)
    (adot hx hv)).trans_eq ?_
  ring

private theorem mag_bound (a : h.Safe) (s : ℝ) : |mag ((h.f.mid 0).w s) - 1| ≤ 6*tol := by
  let w := (h.f.mid 0).w s
  have q : Test.tangent s ⬝ᵥ Test.tangent s = 1 := by
    simp [Test.tangent, dotProduct,Fin.sum_univ_two, ← sq]
  have c := (a.runs.w_close s).le
  have d : |w ⬝ᵥ w - 1| ≤ 6*tol := (near_dot (tangent_bound s) q c c).trans_eq (by ring)
  let m := mag w
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  change |m-1| ≤ _
  calc |m-1| ≤ |m-1| * |m+1| :=
         le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left m0).trans (le_abs_self _))
       _ = |w ⬝ᵥ w - 1| := by
         dsimp only [m,mag]
         rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt, one_pow]
         exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
       _ ≤ _ := d

theorem normal_bound (a : h.Safe) (s : ℝ) :
    ‖(h.f.mid 0).normal s - Test.circle s‖ ≤ 25 * tol := by
  let w := (h.f.mid 0).w s
  let m := mag w
  have mb : |m-1| ≤ 6*tol := mag_bound a s
  have ml : 1/2 < m :=
    lt_of_lt_of_le (by norm_num [tol] : 1/2 < -(6*tol) + 1)
      (le_sub_iff_add_le.mp (abs_le.mp mb).1)
  have mp : 0 < m := lt_trans (by norm_num) ml
  have mi : |m⁻¹-1| ≤ 12*tol := by
    rw [← one_div, div_sub_one mp.ne', abs_div, abs_of_pos mp, abs_sub_comm 1]
    calc _ ≤ (6*tol)/(1/2) := by gcongr; norm_num [tol]
         _ = _ := by ring
  let x : XY := ![w 1, -w 0]
  have c : ‖x - Test.circle s‖ ≤ tol := by
    apply (pi_norm_le_iff_of_nonneg (by unfold tol; positivity)).mpr
    intro i
    fin_cases i
    · exact (norm_le_pi_norm (w-Test.tangent s) 1).trans (a.runs.w_close s).le
    · change ‖-w 0 - Real.sin s‖ ≤ _
      rw [show -w 0 - Real.sin s = -(w 0 - -Real.sin s) by abel, norm_neg]
      exact (norm_le_pi_norm (w-Test.tangent s) 0).trans (a.runs.w_close s).le
  rw [show (h.f.mid 0).normal s = m⁻¹ • x by
    funext i
    fin_cases i <;> exact div_eq_inv_mul ..]
  exact (scale (circle_bound s) c mi).trans_eq (by ring)

theorem model_A (a : h.Safe) (s : ℝ) :
    1/2 < (model h).A s := by
  apply (lt_div_iff₀ (solves a).ell_pos).mpr
  have h₁ := (abs_lt.mp (ell a)).2
  have h₂ := (abs_le.mp (mag_bound a s)).1
  unfold tol at h₂
  unfold Test.Family.mid at *
  linarith only [h₁,h₂]

theorem model_ξ (a : h.Safe) (s : ℝ) :
    1/2 < (model h).ξ s := by
  have q : Test.circle s ⬝ᵥ Test.circle s = 1 := by
    simp [Test.circle, dotProduct, Fin.sum_univ_two, ← sq]
  have d := near_dot (circle_bound s) q (a.runs.dz_close s).le (normal_bound a s)
  exact (show 1/2 < -(4*(25*tol)+2*tol) + 1 by norm_num [tol]).trans_le
    (le_sub_iff_add_le.mp (abs_le.mp d).1)

theorem angle_close (a : h.Safe) (s : ℝ) :
    ‖deriv (h.f.mid 0).z s - Test.tangent s‖ < 1 / 10^7 := by
  rw [deriv_z (solves a)]
  exact (scale (tangent_bound s) (a.runs.w_close s).le a.runs.ell_close.le).trans_lt
    (by norm_num [tol])

theorem private_close (a : h.Safe) (b : h.f.Private h.V) (s : ℝ) :
    ‖deriv (deriv (h.f.mid 0).z) s + Test.circle s‖ < 1 / 10^7 := by
  have q : |(h.f.mid 0).ℓ ^ 2 - 1| ≤ 3*tol := by
    have u : |(h.f.mid 0).ℓ + 1| ≤ 3 := by
      rw [abs_of_pos (add_pos (solves a).ell_pos zero_lt_one)]
      linarith only [(abs_lt.mp (ell a)).2]
    rw [show (h.f.mid 0).ℓ ^ 2 - 1 = ((h.f.mid 0).ℓ + 1) * ((h.f.mid 0).ℓ - 1) by ring, abs_mul]
    exact mul_le_mul u a.runs.ell_close.le (abs_nonneg _) (by norm_num)
  rw [second_z (solves a),neg_smul, neg_add_eq_sub, norm_sub_rev]
  exact (scale (circle_bound s) (b.convex s).le q).trans_lt (by norm_num [tol])

end Entrance
end

namespace Skiff

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Filter Set Topology

variable {c : Cruiser} {h : Harbor}

/-! ## Formulas in the standard family -/

/-- Change between pitch and Newton energy. -/
def swap (h : Harbor) (e : ℝ) := -h.ε * e

/-- Pitch to track during tuning. -/
def keel (h : Harbor) (θ : KnobR) := swap h (h.f.E θ)

theorem swap_twice (a : h.Safe) (e) : -h.ε * swap h e = e := by
  rcases a.sign with h'|h' <;> simp [swap,h']

structure Nominal (c : Cruiser) (h : Harbor) (θ : KnobR) (e : ℝ) : Prop where
  safe : h.Safe
  solves : (h.f.path θ e).Solves (h.V θ) e
  nearby : ∀ᶠ p in 𝓝 (swap h e), Cruiser.Recall h θ p (star c h θ)

theorem Sound.nominal (a : Sound c h) :
    ∀ᶠ x in 𝓝 ((0 : KnobR), h.f.E 0), Nominal c h x.1 x.2 := by
  have t : Tendsto (fun x : KnobR × ℝ => (x.1, swap h x.2)) (𝓝 (0,h.f.E 0)) (𝓝 (0,h.p)) :=
    continuousAt_fst.prodMk_nhds (tendsto_const_nhds.mul continuousAt_snd)
  filter_upwards [a.safe.runs.runs, t.eventually a.service.recall.eventually_nhds] with x hx hn
  exact ⟨a.safe,hx.1,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hn⟩

theorem Sound.mid (a : Sound c h) : Nominal c h 0 (h.f.E 0) :=
  a.nominal.self_of_nhds

namespace Nominal

variable {θ : KnobR} {e : ℝ}

theorem recall (a : Nominal c h θ e) :
    Cruiser.Recall h θ (swap h e) (star c h θ) :=
  a.nearby.self_of_nhds

theorem z (a : Nominal c h θ e) : (star c h θ).z (swap h e) 0 = (h.f.path θ e).z := by
  funext s
  rw [a.recall.z, swap_twice a.safe]

theorem pitch (a : Nominal c h θ e) (s) :
    zp (star c h θ) (swap h e) s = -h.ε • h.f.dz θ e s := by
  let f t := (h.f.path θ t).z s
  have eq : ((star c h θ).z · 0 s) =ᶠ[𝓝 (swap h e)] (f <| -h.ε * ·) :=
    a.nearby.mono fun _ h => h.z s
  rw [zp,eq.deriv_eq,deriv_comp_mul_left,swap_twice a.safe]
  rfl

theorem ell (a : Nominal c h θ e) : (star c h θ).ℓ (swap h e) = (h.f.path θ e).ℓ := by
  rw [a.recall.ℓ,swap_twice a.safe]

end Nominal

theorem Sound.z (a : Sound c h) : (center c h).z h.p 0 = (h.f.mid 0).z :=
  a.mid.z

/-! ## The reference model -/

open Entrance

structure Large (c : Cruiser) (h : Harbor) (M : ℝ) : Prop where
  one_le : 1 ≤ M
  covers : c.C ≤ M
  A (s) : 1 < M * (model h).A s
  ξ (s) : 1 < M * (model h).ξ s
  ρ (s) : 1 < M * (model h).ρ s

theorem large (a : h.Safe) (c : Cruiser) : ∃ M, Large c h M := by
  let v := (model h).ρ
  have k : IsCompact (range v) := (solves a).ρ_periodic.compact_of_continuous
    (by positivity) (continuous_iff_continuousAt.mpr fun s =>
      (a.runs.runs.self_of_nhds.2.2 s).2.2.continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id))
  obtain ⟨_,⟨s,rfl⟩,le⟩ := k.exists_isLeast (range_nonempty _)
  obtain ⟨M,hM⟩ := exists_gt (max 2 (max c.C (1 / v s)))
  obtain ⟨h2,h'⟩ := max_lt_iff.mp hM
  obtain ⟨hc,hv⟩ := max_lt_iff.mp h'
  have h1 : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 2).trans h2.le
  have hp := zero_lt_one.trans_le h1
  have good {x : ℝ} (hx : 1/2 < x) : 1 < M*x :=
    lt_of_eq_of_lt (by norm_num : (1:ℝ) = 2*(1/2)) (mul_lt_mul h2 hx.le (by norm_num) hp.le)
  have low := (div_lt_iff₀ ((solves a).ρ_pos s)).mp hv
  exact ⟨M, h1, hc.le, fun t => good (model_A a t), fun t => good (model_ξ a t),
    fun t => low.trans_le (mul_le_mul_of_nonneg_left (le (mem_range_self t)) hp.le)⟩

theorem good [Ridge] [Loop] {l pad} (a : Opened l h pad) :
    Anchor.Good (model h) (l = .main) where
  jcond := a.safe.runs.jcond
  half := a.safe.runs.half
  half' := a.safe.runs.half'
  localTest e s hs := by
    refine ⟨model_A a.safe s,model_ξ a.safe s,?_⟩
    rcases hs with rfl|rfl
    · exact congrFun (a.main e).equator 0
    · exact congrFun (a.main e).equator 1

/-! ## Transferring strict inequalities -/

section
variable {X : Type} {l : Filter X}

/-- A function taking values in a zoom space shadows a converging function. -/
def Seen {A R : Type} [Reps A R] [TopologicalSpace R] (l : Filter X) (f : X → A) (a : R) :
    Prop :=
  ∃ g : X → R, Tendsto g l (𝓝 a) ∧ ∀ x, Shadows (f x) (g x)

namespace Seen

theorem const {A R : Type} [Reps A R] [TopologicalSpace R] {x : A} {a}
    (s : Shadows x a) : Seen l (fun _ => x) a :=
  ⟨_,tendsto_const_nhds,fun _ => s⟩

variable [Zoom]
variable {p : X → K} {f g : X → KV 2} {r : ℝ} {a b : V 2}

theorem ell (h : Seen l p r) (e : |r - 1| < 0.01) :
    ∀ᶠ x in l, |p x - 1| < 0.01 := by
  obtain ⟨_,t,s⟩ := h
  filter_upwards [(t.sub tendsto_const_nhds).abs.eventually (gt_mem_nhds e)] with x hx
  have w : Shadows (0.01 : K) (0.01 : ℝ) := by
    rw [show (0.01 : K) = 1/100 by norm_num, show (0.01 : ℝ) = 1/100 by norm_num]
    exact Shadows.one.div (.ofNat _) (by norm_num)
  exact ((s x).sub .one).abs.lt w hx

theorem pos {M} (h : Seen l p r) (e : 1 < M * r) :
    ∀ᶠ x in l, 1 < K.real M * p x := by
  obtain ⟨_,t,s⟩ := h
  filter_upwards [(tendsto_const_nhds.mul t).eventually (lt_mem_nhds e)] with x hx
  exact Shadows.one.lt ((Shadows.real M).mul (s x)) hx

theorem approx {δ} (h : Seen l p r) (hδ : 0 < δ) :
    ∀ᶠ x in l, |p x - K.real r| < K.real δ := by
  obtain ⟨_,t,s⟩ := h
  have e : |r - r| < δ := by simpa
  filter_upwards [(t.sub tendsto_const_nhds).abs.eventually (gt_mem_nhds e)] with x hx
  exact ((s x).sub (.real _)).abs.lt (.real _) hx

theorem add (h : Seen l f a) (k : Seen l g b) : Seen l (fun x => f x + g x) (a+b) :=
  let ⟨_,t,s⟩ := h
  let ⟨_,u,v⟩ := k
  ⟨_,t.add u, fun x => (s x).add (v x)⟩

theorem sub (h : Seen l f a) (k : Seen l g b) : Seen l (fun x => f x - g x) (a-b) :=
  let ⟨_,t,s⟩ := h
  let ⟨_,u,v⟩ := k
  ⟨_,t.sub u, fun x => (s x).sub (v x)⟩

theorem scale (h : Seen l f a) (ε : ℝ) :
    Seen l (fun x => K.real ε • f x) (ε • a) :=
  let ⟨_,t,s⟩ := h
  ⟨_,tendsto_const_nhds.smul t, fun x => (Shadows.real ε).smul (s x)⟩

theorem small (h : Seen l f a) (e : ‖a‖ < 1 / 10^7) :
    ∀ᶠ x in l, size (f x) < 1 / 10^7 := by
  obtain ⟨f',t,s⟩ := h
  have w : Shadows (1/10^7 : K) (1/10^7 : ℝ) := by
    exact Shadows.one.div ((Shadows.ofNat _).pow _) (by norm_num)
  filter_upwards [t.norm.eventually (gt_mem_nhds e)] with x hx
  have q : Shadows (size (f x)) ‖f' x‖ :=
    (Reads.rep _).size.shadows ((s x).tendsto (.rep _)).norm
  exact q.lt w hx

theorem circ (h : Seen l p r) : Seen l (fun x => circle (p x)) (Test.circle r) := by
  obtain ⟨q,t,s⟩ := h
  refine ⟨fun x => Test.circle (q x),tendsto_pi_nhds.mpr ?_,fun x => .pi ?_⟩
  · intro i
    fin_cases i
    exact Real.continuous_cos.continuousAt.tendsto.comp t
    exact (Real.continuous_sin.continuousAt.tendsto.comp t)
  · intro i
    fin_cases i
    exact (s x).cos
    exact (s x).sin

theorem tan (h : Seen l p r) : Seen l (fun x => tangent (p x)) (Test.tangent r) := by
  obtain ⟨q,t,s⟩ := h
  refine ⟨fun x => Test.tangent (q x),tendsto_pi_nhds.mpr ?_,fun x => .pi ?_⟩
  · intro i
    fin_cases i
    exact (Real.continuous_sin.continuousAt.tendsto.comp t).neg
    exact Real.continuous_cos.continuousAt.tendsto.comp t
  · intro i
    fin_cases i
    exact (s x).sin.neg
    exact (s x).cos

end Seen
end

/-! ## Near the center -/

section
variable [Zoom]

structure View (c : Cruiser) (h : Harbor) where
  w : ℝ
  r : Roll K
  ghost : Ghost c h w r
  p : K
  n : K
  s : K
  deck : OnDeck c h p n
  y : (ℝ × ℝ) × ℝ
  sh : Shadows ((p,n),s) y

def heat (c : Cruiser) (h : Harbor) (s : ℝ) : Filter (View c h) :=
  comap View.y (𝓝 ((h.p,0),s))

theorem heating {s} : Tendsto View.y (heat c h s) (𝓝 ((h.p,0),s)) :=
  tendsto_comap

theorem seen_s {s} : Seen (heat c h s) View.s s :=
  ⟨_,continuousAt_snd.tendsto.comp heating,fun x => x.sh.snd⟩

theorem Sound.onDeck (a : Sound c h) {p : K} (s : Shadows p h.p) :
    OnDeck c h p 0 := by
  constructor
  · rw [tight_iff (s.sub (.real _)),sub_self,abs_zero]
    exact a.service.r_pos
  · rw [tight_iff Shadows.zero,abs_zero]
    exact a.service.r_pos

def View.reading (x : View c h) (f : Roll.Flag) :=
  x.r.val f (vec3 x.p x.n x.s)

section
variable [GenericTheory] [TransferTheory]

theorem seen_ray {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    (a : Sound c h) (s : ℝ) {d : ℕ} {f : View c h → (K × K) × K → A}
    {g : (ℝ × ℝ) × ℝ → R}
    (ray : ∀ x : View c h, Ray x.w d (rect c h) (f x) g) :
    Seen (heat c h s) (fun x => f x ((x.p,x.n),x.s)) (g ((h.p,0),s)) := by
  let x₀ : View c h := ⟨_, _, ghost_ideal a,K.real h.p,0,K.real s,a.onDeck (.real _),
    ((h.p,0),s), ((Shadows.real _).pair .zero).pair (.real s)⟩
  have b (x : View c h) : ((x.p,x.n),x.s) ∈ rect c h := ⟨x.deck,x.sh.snd.limited⟩
  have d : ContinuousAt g ((h.p,0),s) :=
    ((ray x₀).smooth (b x₀) x₀.sh).continuousAt
  exact ⟨_,d.tendsto.comp heating, fun x => (ray x).shadow (b x) x.sh⟩

variable [ArcTheory]

theorem reading {s b} (a : Sound c h) (f) (e : (center c h).val f (vec3 h.p 0 s) = b) :
    Seen (heat c h s) (fun x => x.reading f) b :=
  e ▸ seen_ray a s fun x => x.ghost.values f

theorem seen_A (a : Sound c h) (s) :
    Seen (heat c h s) (fun x => x.reading .A) ((model h).A s) := by
  have t := a.mid.recall.A
  rw [swap_twice a.safe] at t
  exact reading a .A (congrFun t s)

theorem seen_B (a : Sound c h) (s) :
    Seen (heat c h s) (fun x => x.reading .B) ((model h).B s) := by
  have t := a.mid.recall.B
  rw [swap_twice a.safe] at t
  exact reading a .B (congrFun t s)

theorem seen_ρ (a : Sound c h) (s) :
    Seen (heat c h s) (fun x => x.reading .ρ) ((model h).ρ s) := by
  have t := a.mid.recall.ρ
  rw [swap_twice a.safe] at t
  exact reading a .ρ (congrFun t s)

theorem seen_ξ (a : Sound c h) (s) :
    Seen (heat c h s) (fun x => x.reading .ξ) ((model h).ξ s) := by
  have t := a.mid.recall.ξ
  rw [swap_twice a.safe] at t
  exact reading a .ξ (congrFun t s)

namespace View

def Short (x : View c h) :=
  |x.reading .ℓ - 1| < 0.01 ∧ |x.reading (.mean 0) - 1| < 0.01

def Long (M : ℝ) (x : View c h) :=
  |x.reading (.vel 0) - 1| < 0.01 ∧
  1 < K.real M * x.reading .A ∧ 1 < K.real M * x.reading .ρ ∧ 1 < K.real M * x.reading .ξ

def Sample (δ s : ℝ) (x : View c h) :=
  |x.reading .A - K.real ((model h).A s)| < K.real δ ∧
  |x.reading .B - K.real ((model h).B s)| < K.real δ ∧
  |x.reading .ρ - K.real ((model h).ρ s)| < K.real δ ∧
  |x.reading .ξ - K.real ((model h).ξ s)| < K.real δ

theorem short (a : Sound c h) : ∀ᶠ x in heat c h 0, x.Short :=
  let e := ell a.safe
  ((Skiff.reading a .ℓ a.mid.ell).ell e).and
    ((Skiff.reading a (.mean 0) (a.mid.recall.mean.trans a.mid.ell)).ell e)

theorem long {M} (a : Sound c h) (b : Large c h M) (s) : ∀ᶠ x in heat c h s, Long M x :=
  ((Skiff.reading a (.vel 0) ((a.mid.recall.vel s).trans a.mid.ell)).ell (ell a.safe)).and
    (((seen_A a s).pos (b.A s)).and
      (((seen_ρ a s).pos (b.ρ s)).and ((seen_ξ a s).pos (b.ξ s))))

theorem sample (a : Sound c h) {δ} (d : 0 < δ) (s) : ∀ᶠ x in heat c h s, Sample δ s x :=
  ((seen_A a s).approx d).and (((seen_B a s).approx d).and
    (((seen_ρ a s).approx d).and ((seen_ξ a s).approx d)))

def Pose (x : View c h) :=
  size (x.r.z x.p x.n x.s - circle x.s) < 1 / 10^7 ∧
  size (difZ (x.r.z · x.n x.s) x.p 1 + K.real h.ε • circle x.s) < 1 / 10^7 ∧
  size (difZ (x.r.z x.p · x.s) x.n 1 - K.real h.ε • circle x.s) < 1 / 10^7 ∧
  size (difZ (x.r.z x.p x.n) x.s 1 - tangent x.s) < 1 / 10^7

def Disk (x : View c h) :=
  h.f.Private h.V →
    size (difZ (fun t => difZ (x.r.z x.p x.n) t 1) x.s 1 + circle x.s) < 1 / 10^7

variable [FilterTheory]

theorem pose (a : Sound c h) (s) : ∀ᶠ x in heat c h s, x.Pose := by
  have C := (seen_s (c := c) (h := h) (s := s)).circ
  have e : ‖h.ε‖ = 1 := by rcases a.safe.sign with e|e <;> simp [e]
  have t : Test.tol < 1 / 10^7 := by norm_num [Test.tol]
  apply Eventually.and
  · refine ((seen_ray a s fun x => x.ghost.z).sub C).small ?_
    dsimp only
    rw [a.z]
    exact (a.safe.runs.z_close s).trans t
  apply Eventually.and
  · refine ((seen_ray a s fun x => x.ghost.pitch).add (C.scale h.ε)).small ?_
    change ‖zp (star c h 0) (swap h (h.f.E 0)) s + _‖ < _
    rw [a.mid.pitch, neg_smul, neg_add_eq_sub, ← smul_sub, norm_smul, e, one_mul, norm_sub_rev]
    exact (a.safe.runs.dz_close s).trans t
  apply Eventually.and
  · refine ((seen_ray a s fun x => x.ghost.normal).sub (C.scale h.ε)).small ?_
    dsimp only
    have d := center_normal a (a.onDeck (.real _)) (.real _) .zero (.real s)
    have n := a.mid.recall.N s
    rw [swap_twice a.safe] at n
    rw [d.trans n, ← smul_sub, norm_smul, e, one_mul]
    exact (normal_bound a.safe s).trans_lt (by norm_num [Test.tol])
  · refine ((seen_ray a s fun x => x.ghost.z.last).sub seen_s.tan).small ?_
    dsimp only
    rw [a.z]
    exact angle_close a.safe s

theorem disk (a : Sound c h) (s) : ∀ᶠ x in heat c h s, x.Disk := by
  by_cases e : h.f.Private h.V
  · have v := (seen_ray a s fun x => x.ghost.z.last.last).add seen_s.circ
    refine (v.small ?_).mono fun x hx _ => hx
    dsimp only
    rw [a.z]
    exact private_close a.safe e s
  · exact .of_forall fun _ p => (e p).elim

end View

end

theorem uniform_heat {P : View c h → Prop} {I : Set ℝ} (k : IsCompact I)
    (ev : ∀ s ∈ I, ∀ᶠ x in heat c h s, P x) :
    ∀ᶠ t in 𝓝 (h.p, (0:ℝ)), ∀ x : View c h, x.y.1 = t → x.y.2 ∈ I → P x := by
  let U := {y | ∀ x : View c h, x.y = y → P x}
  have hU : {(h.p,0)} ×ˢ I ⊆ interior U := by
    rintro ⟨t,s⟩ ⟨(rfl : t = _),ms⟩
    obtain ⟨v,m,f⟩ := ev s ms
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset m fun y hy x e => f (show x.y ∈ v from e.symm ▸ hy))
  obtain ⟨v,_,o,_,mi,mj,r⟩ :=
    generalized_tube_lemma isCompact_singleton k isOpen_interior hU
  filter_upwards [o.mem_nhds (mi (mem_singleton _))] with t ht
  rintro x rfl ms
  exact (interior_subset (r ⟨ht,mj ms⟩) : x.y ∈ U) x rfl

/-- Tests at the view, with the angular or sampling requirements. -/
structure Warm (M : ℝ) (n : Anchor.Net) (x : View c h) : Prop where
  short : x.y.2 = 0 → x.Short
  long : |x.y.2| ≤ 8 → x.Long M ∧ x.Pose ∧ x.Disk
  sample (s) : s ∈ n.points → x.y.2 = s → x.Sample n.δ s

theorem warm [GenericTheory] [TransferTheory] [ArcTheory] [FilterTheory]
    {M} {n : Anchor.Net} (a : Sound c h) (b : Large c h M) (d : 0 < n.δ) :
    ∃ r > 0, ∀ x : View c h, dist x.y.1 (h.p,0) < r → Warm M n x := by
  have short := uniform_heat (isCompact_singleton (x := 0)) (by rintro _ rfl; exact View.short a)
    (P := View.Short (c := c) (h := h))
  have long := uniform_heat (isCompact_Icc (a := -8) (b := 8)) (fun s _ =>
    (View.long a b s).and ((View.pose a s).and (View.disk a s)))
  have sample : ∀ᶠ t in 𝓝 (h.p,(0:ℝ)), ∀ s ∈ (n.points : Set ℝ), ∀ x : View c h,
      x.y.1 = t → x.y.2 ∈ ({s} : Set ℝ) → x.Sample n.δ s :=
    n.points.finite_toSet.eventually_all.mpr fun s _ =>
      uniform_heat isCompact_singleton (by rintro _ rfl; exact View.sample a d _)
  obtain ⟨r, hr, m⟩ := Metric.mem_nhds_iff.mp (short.and (long.and sample))
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨s,l,t⟩ := m (Metric.mem_ball.mpr hx)
  exact ⟨s x rfl, fun y => l x rfl (abs_le.mp y),fun v mv => t v mv x rfl⟩

end

/-! ## Calibration per lane -/

open Stage Motor

structure Route (l : Lane) where
  h : Harbor
  c : Cruiser
  pad : Set Test.XY
  W : ℝ
  M : ℝ
  net : Anchor.Net

variable {l : Lane} {u : Route l}

def Route.P (u : Route l) : Pattern :=
  ⟨l,⟨u.h.p,u.W⟩,u.M,model u.h,u.net⟩

variable [Request] [Design] [Block] [Ridge] [Loop]

structure Calibrated (u : Route l) : Prop where
  opened : Opened l u.h u.pad
  sound : Sound u.c u.h
  small : 200 * u.W < u.c.r
  valid : u.P.Valid
  covers : u.c.C ≤ u.M
  warm (x : View u.c u.h) : dist x.y.1 (u.h.p,0) ≤ 200 * u.W → Warm u.M u.net x

theorem calibrate [Loop.Layout] [Ridge.Valid] [Loop.Valid] [Sailor.Theory] [Anchor.Theory]
    [GenericTheory] [TransferTheory] [ArcTheory] [FilterTheory]
    (l : Lane) : ∃ u : Route l, Calibrated u := by
  obtain ⟨h,pad,a⟩ := Entrance.get l
  obtain ⟨c,v⟩ := Sailor.Theory.sail h 10 a.safe
  obtain ⟨M,b⟩ := large a.safe c
  obtain ⟨n,d⟩ := Anchor.Theory.net M _ _ b.one_le (good a)
  have t : Sound c h := ⟨a.safe,v⟩
  obtain ⟨r,hr,k⟩ := warm t b d.δ_pos
  have p := v.r_pos
  obtain ⟨W,hW,h'⟩ := exists_between (show 0 < min (1/10^10) (min r c.r / 200) by positivity)
  obtain ⟨w,z⟩ := lt_min_iff.mp h'
  obtain ⟨i,j⟩ := lt_min_iff.mp (show 200 * W < min r c.r by linarith only [z])
  exact ⟨⟨h,c,pad,W,M,n⟩,a,t,j,⟨b.one_le,⟨hW,w⟩,d⟩,b.covers,
    fun x hx => k x (hx.trans_lt i)⟩

namespace Calibrated

theorem orient (a : Calibrated u) : u.h.ε = u.P.orient :=
  a.opened.orient

theorem pos (a : Calibrated u) : 0 < u.W := a.valid.tiny.1

section
variable [Zoom]

theorem wide (a : Calibrated u) : 0 < u.P.u.wide :=
  (Shadows.real _).pos a.pos

theorem bigger (a : Calibrated u) : 100 * u.P.u.wide < 100 * u.P.more.wide :=
  mul_lt_mul_of_pos_left ((Shadows.real _).lt (.real _)
    (show u.W < 2*u.W by linarith only [a.pos])) (by norm_num)

variable {p n : K}

theorem box_more (a : Calibrated u) (b : Engine.Box u.P p n) :
    u.P.more.Room p n :=
  ⟨b.1.trans_lt a.bigger,b.2.trans_lt a.bigger⟩

theorem more (a : Calibrated u) (b : u.P.u.Room p n) :
    u.P.more.Room p n :=
  a.box_more ⟨b.1.le,b.2.le⟩

theorem deck (a : Calibrated u) (b : u.P.more.Room p n) : OnDeck u.c u.h p n := by
  obtain ⟨_,lo,hi⟩ := exists_between a.small
  have s : Shadows (100 * u.P.more.wide) (200 * u.W) := by
    rw [show 200 * u.W = 100 * (2 * u.W) by ring]
    exact (Shadows.ofNat _).mul (.real _)
  have t := s.lt (.real _) lo
  exact ⟨⟨_,hi,(b.1.trans t).le⟩,⟨_,hi,(b.2.trans t).le⟩⟩

theorem room (a : Calibrated u) (b : u.P.u.Room p n) : OnDeck u.c u.h p n :=
  a.deck (a.more b)

end

variable {w : ℝ} {r : Roll K} {p n s : K}

theorem view (a : Calibrated u) (g : Ghost u.c u.h w r)
    (b : Engine.Box u.P p n) {t} (hs : Shadows s t) :
    ∃ y : ℝ × ℝ, ∃ d sh, Warm u.M u.net
      (⟨w,r,g,p,n,s,d,(y,t),sh⟩ : View u.c u.h) := by
  have d := a.deck (a.box_more b)
  obtain ⟨_,sp⟩ := pitch_limited d.pitch
  obtain ⟨_,sn⟩ := d.2.limited
  refine ⟨_,d,(sp.pair sn).pair hs,a.warm _ ?_⟩
  have z : Shadows (100 * u.P.u.wide) (100 * u.W) := (Shadows.ofNat _).mul (.real _)
  refine le_trans ?_ (show 100 * u.W ≤ 200 * u.W by linarith only [a.pos])
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  dsimp only
  rw [sub_zero]
  exact ⟨(sp.sub (.real _)).abs.le z b.1,sn.abs.le z b.2⟩

theorem long (a : Calibrated u) (g : Ghost u.c u.h w r)
    (b : Engine.Box u.P p n) (hs : |s| ≤ 8) :
    ∃ d y sh, let x : View u.c u.h := ⟨w,r,g,p,n,s,d,y,sh⟩
              x.Long u.M ∧ x.Pose ∧ x.Disk := by
  have z := Shadows.ofNat (A := K) 8
  obtain ⟨t,st⟩ := z.limited.of_abs_le (hs.trans (le_abs_self _))
  obtain ⟨_,_,_,v⟩ := a.view g b st
  exact ⟨_,_,_,v.long (st.abs.le z hs)⟩

theorem lit (a : Calibrated u) {e : Engine} {H p₀ : K} (g : Ghost u.c u.h w e.roll)
    (hp : Shadows p₀ u.h.p)
    (ut : Engine.Interior H (e.boost.ut * e.mag.h / (e.belt u.P).len))
    (uz : Engine.Interior H (e.boost.uz * e.mag.h / (e.belt u.P).len))
    (vz : Engine.Interior H (e.boost.vz / e.mag.h / (e.belt u.P).len))
    (slope : |3 * K.real (√3) * e.boost.uz - e.boost.ut| < 0.001 * e.boost.ut) :
    e.Lit u.P H p₀ where
  ut := ut
  uz := uz
  vz := vz
  slope := slope
  center := by
    refine (hp.sub (.real u.h.p)).abs.lt
      ((Shadows.real u.W).div (.ofNat 200) (by norm_num)) ?_
    rw [sub_self,abs_zero]
    exact div_pos a.pos (by norm_num)
  ell b :=
    let ⟨_,_,_,x⟩ := a.view g b .zero
    (x.short rfl).1
  mean b :=
    let ⟨_,_,_,x⟩ := a.view g b .zero
    (x.short rfl).2
  vel b _ hs :=
    let ⟨_,_,_,x⟩ := a.long g b hs
    x.1.1
  pos b _ hs :=
    let ⟨_,_,_,x⟩ := a.long g b hs
    x.1.2
  sample b t ht :=
    let ⟨_,_,_,x⟩ := a.view g b (.real t)
    x.sample t ht rfl
  pose b _ hs := by
    obtain ⟨_,_,_,x⟩ := a.long g b hs
    rw [← a.orient]
    exact x.2.1
  disk h _ b _ hs :=
    let ⟨_,_,_,x⟩ := a.long g b hs
    x.2.2 (a.opened.disk h)

end Calibrated

end Skiff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
