module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- internal

/-!
# Cylinder ray segments and echoes

Along null rays, in the past direction (interior) or
future direction (exterior), one flows strictly inwards from
the rim toward lower radii (in that chart, in the overlap).
In particular the boundary can't impede continuation in that
direction (`GoodSide.segment`), by a compact continuation and
elementary maximum argument. And you leave the overlap quickly
(`Good.over_segment`).

Also basic consequences of periodicity, and of the orbit equations.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open Ray Set _root_.Filter Topology

variable {g : GField} {s : Side} {P : Pair} {k : ℕ∞}
    {a b u : ℝ} {z : Phase 3} {L : ℝ}

namespace Side

theorem sign_abs (s : Side) : |s.sign| = 1 := by
  cases s
  · rw [sign, abs_neg, abs_one]
  · rw [sign, abs_one]

theorem sign_ne (s : Side) : s.sign ≠ 0 :=
  abs_pos.mp (s.sign_abs.symm ▸ zero_lt_one)

theorem sign_mul_sign (s : Side) : s.sign * s.sign = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

theorem sign_cancel (s : Side) (t : ℝ) : s.sign * (s.sign * t) = t := by
  rw [← mul_assoc, sign_mul_sign, one_mul]

theorem sign_pair (s : Side) (a b : ℝ) : s.sign * a * (s.sign * b) = a * b := by
  rw [mul_mul_mul_comm, sign_mul_sign, one_mul]

theorem sign_uIcc (hab : 0 ≤ s.sign * (b-a)) :
    u ∈ uIcc a b ↔ 0 ≤ s.sign * (u-a) ∧ 0 ≤ s.sign * (b-u) := by
  cases s
  · simp only [sign, neg_mul, one_mul, neg_sub, sub_nonneg] at hab ⊢
    rw [uIcc_of_ge hab]
    exact and_comm
  · simp only [sign, one_mul, sub_nonneg] at hab ⊢
    rw [uIcc_of_le hab]
    exact Iff.rfl

theorem sign_mul_of_nonneg (h : 0 ≤ s.sign * a) : s.sign * a = |a| := by
  rw [← abs_of_nonneg h, abs_mul, sign_abs, one_mul]

end Side

/-! ## Inflow -/

-- begin internal

private theorem inflow_max {f : ℝ → ℝ} {d : ℝ}
    (hab : 0 ≤ s.sign * (b-a)) (hu : u ∈ uIcc a b)
    (hm : IsMaxOn f (uIcc a b) u) (hd : HasDerivAt f d u) (hn : s.sign*d < 0) :
    u = a := by
  by_contra hne
  have h₁ : (a-u) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_uIcc a b).segment_subset hu left_mem_uIcc))
  have h₂ := ((Side.sign_uIcc hab).mp hu).1.lt_of_ne
    (mul_ne_zero s.sign_ne (sub_ne_zero.mpr hne)).symm
  apply (mul_neg_of_pos_of_neg h₂ hn).not_ge
  rwa [Side.sign_pair, ← neg_sub a u, neg_mul, neg_nonneg]

private theorem inflow_near {f : ℝ → ℝ} {d : ℝ}
    (hab : 0 ≤ s.sign * (b-a)) (hd : HasDerivAt f d a) (hn : s.sign*d < 0) :
    ∀ᶠ v in 𝓝[uIcc a b] a, f v ≤ f a := by
  have h : ∀ᶠ v in 𝓝[≠] a, s.sign * slope f a v < 0 :=
    (hd.tendsto_slope.const_mul _).eventually (gt_mem_nhds hn)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (eventually_nhdsWithin_iff.mp h)] with v hv hv'
  rcases eq_or_ne v a with rfl | hne
  · exact le_rfl
  · have h' := mul_nonpos_of_nonpos_of_nonneg (hv' hne).le
      ((Side.sign_uIcc hab).mp hv).1
    rwa [Side.sign_pair, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hne),
      sub_nonpos] at h'

private def point (g : GField) (a : ℝ) (z : Phase 3) (t : ℝ) :=
  event t (flow g 0 a t z)

private theorem point_deriv (h : Flows g 0 a b z) :
    HasDerivAt (point g a z) (event 1 (rhs g 0 b (flow g 0 a b z))) b :=
  (hasDerivAt_id b).xcons h.hasDerivAt.fst_val

private theorem rad_deriv (h : Flows g 0 a b z) (hp : 0 < rad (point g a z b)) :
    ∃ v, HasDerivAt (fun t => rad (point g a z t)) (fderiv ℝ rad (point g a z b) v) b ∧
      Future (g (point g a z b)) dtCov v ∧ v 0 = 1 :=
  ⟨_, (rad_cAt hp).diff1.hasFDerivAt.comp_hasDerivAt _ (point_deriv h),
    h.good.future_base le_rfl, rfl⟩

private theorem rim_eq (h : GoodSide k s g) (hab : 0 ≤ s.sign * (b-a))
    (seg : Segment g a b z (tube 1)) (hr : rad (point g a z b) = 1) :
    b = a ∧ ∃ d, HasDerivAt (fun t => rad (point g a z t)) d b ∧ s.sign * d < 0 := by
  obtain ⟨v, hd, hv, ht⟩ := rad_deriv seg.flows (by rw [hr]; exact zero_lt_one)
  have hn := h.rim _ v hr hv ht
  have hm : IsMaxOn (fun t => rad (point g a z t)) (uIcc a b) b :=
    fun t ht => (tube_mem.mp (seg.stays t ht)).trans_eq hr.symm
  exact ⟨inflow_max hab right_mem_uIcc hm hd hn, _, hd, hn⟩

-- end internal

/-- Segments always exist into the past on interior, future on exterior. -/
theorem GoodSide.segment (h : GoodSide k s g) (hk : 2 ≤ k)
    (hz : z.2 ≠ 0) (hx : z.1 ∈ ball 1) (hf : 0 ≤ s.sign * (b-a)) :
    Segment g a b z (tube 1) := /-impl-/ by
  refine (continue_compact (slab_compact (I := uIcc a b) isCompact_uIcc)
    (fun x hx => (h.good x hx.1).of_le hk) hz ⟨hx, left_mem_uIcc⟩ ?_).subset fun _ hx => hx.1
  intro u hu seg
  suffices bd : ∀ᶠ v in 𝓝[uIcc a b] u, rad (point g a z v) ≤ 1 by
    exact bd.and self_mem_nhdsWithin
  have hr : rad (point g a z u) ≤ 1 := seg.mem.1
  rcases hr.lt_or_eq with lt | eq
  · have hc := continuous_rad.continuousAt.comp (point_deriv seg.flows).continuousAt
    exact (hc.continuousWithinAt.eventually (gt_mem_nhds lt)).mono
      fun _ hv => le_of_lt hv
  · obtain ⟨he, d, hd, hn⟩ := rim_eq h ((Side.sign_uIcc hf).mp hu).1
      (seg.subset fun _ hw => hw.1) eq
    subst u
    exact (inflow_near hf hd hn).mono fun _ hv => hv.trans_eq eq

theorem GoodSide.ends_inside (h : GoodSide k s g)
    (hf : 0 < s.sign * (b-a)) (seg : Segment g a b z (tube 1)) :
    len (dflow g a b z).1 < 1 := /-impl-/ by
  change rad (point g a z b) < 1
  apply lt_of_le_of_ne (tube_mem.mp seg.mem)
  intro he
  have eq := (rim_eq h hf.le seg he).1
  rw [eq, sub_self, mul_zero] at hf
  exact lt_irrefl _ hf

-- begin internal

private theorem speed_bound {f : ℝ → ℝ}
    (hf : 0 ≤ s.sign * (b-a)) (hc : ContinuousOn f (uIcc a b))
    (speed : ∀ t ∈ uIcc a b, f b ≤ f t → ∃ d, HasDerivAt f d t ∧ s.sign*d < -1)
    (u : ℝ) (hu : u ∈ uIcc a b) :
    f b + |b-u| ≤ f u := by
  let g t := f t + s.sign * t
  have cmp (t) : g b ≤ g t ↔ f b + s.sign * (b-t) ≤ f t := by
    rw [mul_sub, ← add_sub_assoc, sub_le_iff_le_add]
  have hg : ContinuousOn g (uIcc a b) :=
    hc.add (continuous_const.mul continuous_id).continuousOn
  have sub := uIcc_subset_uIcc hu right_mem_uIcc
  obtain ⟨t, ht, hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc (hg.mono sub)
  have high := (cmp t).mp (hm right_mem_uIcc)
  obtain ⟨d, hd, hn⟩ := speed t (sub ht) ((le_add_of_nonneg_right
    ((Side.sign_uIcc hf).mp (sub ht)).2).trans high)
  have hu' := ((Side.sign_uIcc hf).mp hu).2
  have eq : t = u := by
    apply inflow_max hu' ht hm (hd.add ((hasDerivAt_id t).const_mul s.sign))
    rwa [mul_one, mul_add, Side.sign_mul_sign, ← lt_sub_iff_add_lt, zero_sub]
  rwa [eq, Side.sign_mul_of_nonneg hu'] at high

-- end internal

/-- A segment in the inflow direction ending in the overlap is entirely in
the overlap, traversed at radial speed greater than one. -/
theorem Good.over_segment (h : Good k P)
    (hf : 0 ≤ s.sign * (b-a))
    (seg : Segment (P s) a b z (tube 1))
    (hr : 0.5 ≤ len (dflow (P s) a b z).1) :
    Segment (P s) a b z over ∧
    len (dflow (P s) a b z).1 + |b-a| ≤ len z.1 := /-impl-/ by
  let f t := rad (point (P s) a z t)
  change 0.5 ≤ f b at hr
  have bd : ∀ u ∈ uIcc a b, f b + |b-u| ≤ f u := by
    apply speed_bound hf
    · intro t ht
      exact (continuous_rad.continuousAt.comp
        (point_deriv (seg.flows.mono ht)).continuousAt).continuousWithinAt
    · intro t ht hight
      have hx : point (P s) a z t ∈ over := ⟨hr.trans hight, seg.stays t ht⟩
      have hp := (over_rad hx).1
      obtain ⟨v, hd, hv, ht'⟩ := rad_deriv (seg.flows.mono ht) hp
      exact ⟨_, hd, (h.switch s hx).rad_speed hp
        (h.good _ _ (over_subset hx)).temporal hv ht'⟩
  refine ⟨⟨seg.flows, fun t ht => ⟨?_, seg.stays t ht⟩⟩, ?_⟩
  · exact (hr.trans (le_add_of_nonneg_right (abs_nonneg _))).trans (bd t ht)
  · refine (bd a left_mem_uIcc).trans_eq ?_
    dsimp only [f, point]
    rw [flow_self]; rfl

/-! ## Periodicity -/

theorem Periodic.rhs (p : Periodic g L) (t : ℝ) :
    rhs g 0 (t+L) = rhs g 0 t := /-impl-/
  funext (rhs_periodic p t)

theorem Periodic.flow (p : Periodic g L) (a b : ℝ) :
    flow g 0 (a+L) (b+L) = flow g 0 a b := /-impl-/
  flow_periodic p a b

theorem Periodic.dflow (p : Periodic g L) (a b : ℝ) :
    dflow g (a+L) (b+L) = dflow g a b := /-impl-/
  dflow_periodic p a b

theorem Periodic.factor (p : Periodic g L) (a b : ℝ) :
    factor g (a+L) (b+L) = factor g a b := /-impl-/
  factor_periodic p a b

theorem Periodic.segment (p : Periodic g L) (R : ℝ) :
    Segment g (a+L) (b+L) z (tube R) ↔ Segment g a b z (tube R) := /-impl-/ by
  have map (d) : MapsTo (· + X.cons d 0) (tube R) (tube R) :=
    fun _ hx => (echo_tube (s := .inner) (L := d)).mpr hx
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using h.periodic p.neg (map _)
  · exact Segment.periodic p (map _)

variable {m : Orbit}

theorem IsOrbit.flows (h : IsOrbit g L m) (a b : ℝ) : Flows g 0 a b (m.p a) := /-impl-/
  (h.sol.mono (subset_univ _)).flows

theorem IsOrbit.freq_pos (h : IsOrbit g L m) (t : ℝ) :
    0 < freq (m.p t) := /-impl-/
  (h.flows t t).freq_start

theorem IsOrbit.flow (h : IsOrbit g L m) (a b : ℝ) :
    flow g 0 a b (m.p a) = m.p b := /-impl-/
  (h.sol.mono (subset_univ _)).flow_eq

theorem IsOrbit.dflow (h : IsOrbit g L m) (a b : ℝ) :
    dflow g a b (dir (m.p a)) = dir (m.p b) := /-impl-/ by
  rw [(h.flows a b).dflow_dir, Ray.dflow, h.flow]

theorem IsOrbit.periodic (h : IsOrbit g L m) :
    Function.Periodic (fun t => dir (m.p t)) L := /-impl-/ by
  intro t
  dsimp only
  rw [h.shift, dir_dil (Real.exp_pos _)]

theorem IsOrbit.tile (h : IsOrbit g L m) (n : ℕ) :
    IsOrbit g (n*L) m := /-impl-/ by
  refine ⟨h.sol, fun t => ?_⟩
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, Real.exp_zero, dil_one]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h.shift, ih, ← dil_mul,
      ← Real.exp_add, mul_add, add_comm (-m.κ * L)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
