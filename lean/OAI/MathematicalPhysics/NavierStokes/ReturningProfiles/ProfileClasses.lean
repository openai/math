module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ScaleEvolution

/-! # Returning profiles -/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology
open Real (exp log sqrt)

/-! ## Poses

Basic properties of a returning state and the O(3) × ℝ action.
-/

section

variable {v : ℝ → E} {y z : E} {D : ℝ} {g : O3}

theorem IsReturning.ancient (hy : IsReturning y) : IsAncient (past y) := by
  obtain ⟨_, hv, rfl⟩ := hy
  exact hv.past_spec.1

theorem IsReturning.state_zero (hy : IsReturning y) : state (past y) 0 = y := by
  obtain ⟨_, hv, rfl⟩ := hy
  exact hv.past_spec.2

variable [SpaceTheory]

theorem IsReturning.slice_zero (hy : IsReturning y) : past y (-(1/2)) = y := by
  rw [← ReturningProfiles.state_zero (past y), hy.state_zero]

variable [FlowTheory]

theorem IsReturning.F_eq (hy : IsReturning y) (s : ℝ) : F s y = state (past y) s := by
  simpa only [hy.state_zero] using hy.ancient.F_state_zero s

theorem IsReturning.goodRep (hy : IsReturning y) : GoodRep y :=
  hy.slice_zero ▸ hy.ancient.goodRep (by norm_num : -(1/2 : ℝ) < 0)

theorem IsReturning.ne_zero (hy : IsReturning y) : y ≠ 0 := by
  obtain ⟨v, hv, rfl⟩ := hy
  rw [ReturningProfiles.state_zero]
  intro h
  obtain ⟨t, ht, hne⟩ := hv.nonzero
  exact hne (hv.unique ancient_zero (by norm_num : -(1/2 : ℝ) < 0) h ht)

theorem IsReturning.exists_return (hy : IsReturning y) :
    ∃ D g, Returns y D g ∧ O3.det g = 1 := by
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨D, hD, g, hg, hr⟩ := hv.proper_return
  exact ⟨D, g, ⟨hD, by rw [hv.F_state, hr]⟩, hg⟩

theorem IsReturning.F_add (hy : IsReturning y) (s h : ℝ) :
    F (s+h) y = F h (F s y) := by
  obtain ⟨_, hv, rfl⟩ := hy
  simp_rw [hv.F_state, add_assoc]

theorem IsReturning.F_rotate (hy : IsReturning y) (s : ℝ) (g : O3) :
    F s (rotate g y) = rotate g (F s y) := by
  obtain ⟨_, hv, rfl⟩ := hy
  rw [hv.F_state_zero, ← state_rotate, (hv.rotated g).F_state_zero, state_rotate]

omit [FlowTheory] in
theorem IsReturning.regular (hy : IsReturning y) : ∀ s, 0 ≤ s → Regular s y :=
  all_regular_iff.mpr (by
    simpa only [hy.slice_zero, neg_neg] using hy.ancient.lives
      (by norm_num : -(1/2 : ℝ) < 0))

theorem IsReturning.continuous_F (hy : IsReturning y) : Continuous (F · y) := by
  simp_rw [hy.F_eq]
  exact hy.ancient.continuous_state

/-- Construct a returning profile from one coincidence in an ancient flow. -/
theorem IsAncient.returningProfile (hv : IsAncient v) (hne : state v 0 ≠ 0)
    (hr : Returns (state v 0) D g) : ReturningProfile v where
  toIsAncient := hv
  nonzero := ⟨-(1/2), by norm_num, (state_zero v) ▸ hne⟩
  proper_return := by
    have ret (s) : state v (s+D) = rotate g (state v s) := by
      rw [add_comm, ← hv.F_state, ← hv.F_state_zero D, hr.2,
        ← state_rotate, (hv.rotated g).F_state_zero, state_rotate]
    refine ⟨D+D, add_pos hr.1 hr.1, g*g, ?_, fun s ↦ ?_⟩
    · rw [map_mul]; rcases O3.det_sign g with h | h <;> simp [h]
    · rw [← add_assoc, ret, ret, rotate_rotate]

theorem IsReturning.past_returningProfile (hy : IsReturning y) :
    ReturningProfile (past y) := by
  obtain ⟨_, _, hr, _⟩ := hy.exists_return
  rw [← hy.state_zero] at hr
  exact hy.ancient.returningProfile (hy.state_zero.trans_ne hy.ne_zero) hr

theorem Returns.shift (hr : Returns y D g) (hy : IsReturning y) (s : ℝ) :
    Returns (F s y) D g := by
  refine ⟨hr.1, ?_⟩
  rw [← hy.F_add, add_comm, hy.F_add, hr.2, hy.F_rotate]

theorem Returns.rotated (hr : Returns y D g) (hy : IsReturning y) (Q : O3) :
    Returns (rotate Q y) D (Q*g*Q⁻¹) := by
  refine ⟨hr.1, ?_⟩
  rw [hy.F_rotate, hr.2, rotate_rotate, rotate_rotate, inv_mul_cancel_right]

theorem IsReturning.rotated (hy : IsReturning y) (Q : O3) :
    IsReturning (rotate Q y) := by
  obtain ⟨_, _, hr, _⟩ := hy.exists_return
  have he : state (fun t ↦ rotate Q (past y t)) 0 = rotate Q y := by
    rw [state_rotate, hy.state_zero]
  refine ⟨_, (hy.ancient.rotated Q).returningProfile ?_ (he.symm ▸ hr.rotated hy Q), he⟩
  rw [he, ← norm_ne_zero_iff, norm_rotate]
  exact norm_ne_zero_iff.mpr hy.ne_zero

theorem IsReturning.shift_past (hy : IsReturning y) (s : ℝ) :
    state (fun t ↦ dilate (exp (-s)) (past y (exp (-s)^2 * t))) 0 = F s y := by
  rw [state_shift, add_zero, hy.F_eq]

theorem IsReturning.shift (hy : IsReturning y) (s : ℝ) : IsReturning (F s y) := by
  obtain ⟨_, _, hr, _⟩ := hy.exists_return
  refine ⟨_, (hy.ancient.dilated (Real.exp_pos _)).returningProfile ?_
    ((hy.shift_past s).symm ▸ hr.shift hy s), hy.shift_past s⟩
  rw [hy.shift_past, hy.F_eq]
  intro he
  have h := hy.ancient.eq_of_state_eq ancient_zero
    (he.trans (by simp [state] : 0 = state (fun _ ↦ 0) s))
  exact hy.ne_zero (hy.slice_zero.symm.trans (h (by norm_num : -(1/2 : ℝ) < 0)))

end

/-! ## Classes and the compact set of poses -/

section

variable [SpaceTheory] [FlowTheory] {y : E} {D : ℝ} {g : O3}

theorem IsReturning.F_neg_F (hy : IsReturning y) (s) : F (-s) (F s y) = y := by
  rw [← hy.F_add, add_neg_cancel, F_zero]

theorem IsReturning.F_F_neg (hy : IsReturning y) (s) : F s (F (-s) y) = y := by
  rw [← hy.F_add, neg_add_cancel, F_zero]

theorem IsReturning.mem_profile (hy : IsReturning y) : y ∈ hy.profile.poses :=
  ⟨1, 0, by simp⟩

theorem Returns.int_mul (hr : Returns y D g) (hy : IsReturning y) (k : ℤ) :
    F (k * D) y = rotate (g ^ k) y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at *
    rw [add_mul, one_mul, hy.F_add, ih, hy.F_rotate, hr.2, rotate_rotate, zpow_add, zpow_one]
  | pred k ih =>
    have he : F (-D) y = rotate g⁻¹ y := by
      apply (rotate_bijective g).1
      rw [← hy.F_rotate, ← hr.2, hy.F_neg_F, rotate_rotate_inv]
    push_cast at *
    rw [sub_mul, one_mul, sub_eq_add_neg, hy.F_add, ih, hy.F_rotate, he, rotate_rotate,
      zpow_sub, zpow_one]

theorem Returns.periodicity (hr : Returns y D g) (hy : IsReturning y) (k : ℤ) (s) :
    F (s + k * D) y = rotate (g ^ k) (F s y) := by
  rw [add_comm, hy.F_add, hr.int_mul hy, hy.F_rotate]

namespace ProfileClass
variable (P : ProfileClass) {z : E}

theorem returning (hy : y ∈ P.poses) : IsReturning y := by
  obtain ⟨x, hx, he⟩ := P.isOrbit
  obtain ⟨Q, s, rfl⟩ := he ▸ hy
  exact (hx.shift s).rotated Q

theorem nonempty : P.poses.Nonempty := by
  obtain ⟨x, hx, he⟩ := P.isOrbit
  exact ⟨x, he.symm ▸ hx.mem_profile⟩

theorem F_mem (hy : y ∈ P.poses) (s : ℝ) : F s y ∈ P.poses := by
  obtain ⟨x, hx, he⟩ := P.isOrbit
  rw [he] at hy ⊢
  obtain ⟨Q, t, rfl⟩ := hy
  exact ⟨Q, t+s, by rw [(hx.shift t).F_rotate, hx.F_add]⟩

omit [FlowTheory] in
theorem rotate_mem (hy : y ∈ P.poses) (Q : O3) : rotate Q y ∈ P.poses := by
  obtain ⟨x, hx, he⟩ := P.isOrbit
  rw [he] at hy ⊢
  obtain ⟨R, t, rfl⟩ := hy
  exact ⟨Q * R, t, by rw [rotate_rotate]⟩

theorem relate (hy : y ∈ P.poses) (hz : z ∈ P.poses) :
    ∃ (Q : O3) (s : ℝ), rotate Q (F s y) = z := by
  obtain ⟨x, hx, he⟩ := P.isOrbit
  rw [he] at hy hz
  obtain ⟨Q, t, rfl⟩ := hy
  obtain ⟨R, u, rfl⟩ := hz
  refine ⟨R * Q⁻¹, u - t, ?_⟩
  rw [(hx.shift t).F_rotate, ← hx.F_add, add_sub_cancel, rotate_rotate, inv_mul_cancel_right]

theorem profile_eq (hy : y ∈ P.poses) : (P.returning hy).profile = P := by
  apply ProfileClass.ext
  exact Subset.antisymm (by
      rintro _ ⟨Q, s, rfl⟩
      exact P.rotate_mem (P.F_mem hy s) Q)
    (fun _ hz ↦ P.relate hy hz)

theorem eq_of_mem {P' : ProfileClass} (hy : y ∈ P.poses) (hy' : y ∈ P'.poses) :
    P = P' :=
  (P.profile_eq hy).symm.trans (P'.profile_eq hy')

theorem transfer_return (hy : y ∈ P.poses) (hr : Returns y D g) (hz : z ∈ P.poses) :
    ∃ R, Returns z D R := by
  obtain ⟨Q, s, rfl⟩ := P.relate hy hz
  have hy := P.returning hy
  exact ⟨_, (hr.shift hy s).rotated (hy.shift s) Q⟩

theorem relate_period (hy : y ∈ P.poses) (hr : Returns y D g) (hz : z ∈ P.poses) :
    ∃ (Q : O3), ∃ s ∈ Icc 0 D, rotate Q (F s y) = z := by
  obtain ⟨Q, t, rfl⟩ := P.relate hy hz
  let k := ⌊t / D⌋
  have hk := (le_div_iff₀ hr.1).mp (Int.floor_le (t/D))
  have hk' := (div_lt_iff₀ hr.1).mp (Int.lt_floor_add_one (t/D))
  refine ⟨Q * g^k, t-k*D, ⟨sub_nonneg.mpr hk, ?_⟩, ?_⟩
  · unfold k; linarith
  · rw [← rotate_rotate, ← hr.periodicity (P.returning hy), sub_add_cancel]

theorem uniform_period : ∃ D > (0 : ℝ), ∀ y ∈ P.poses, ∃ g, Returns y D g := by
  obtain ⟨y, hy⟩ := P.nonempty
  obtain ⟨D, _, hr, _⟩ := (P.returning hy).exists_return
  exact ⟨D, hr.1, fun _ ↦ P.transfer_return hy hr⟩

theorem compact : IsCompact P.poses := by
  obtain ⟨y, hy⟩ := P.nonempty
  obtain ⟨D, _, hr, _⟩ := (P.returning hy).exists_return
  have : P.poses = (fun p : O3 × ℝ ↦ rotate p.1 (F p.2 y)) '' (univ ×ˢ Icc 0 D) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨Q, s, hs, rfl⟩ := P.relate_period hy hr hz
      exact ⟨(Q,s), ⟨trivial, hs⟩, rfl⟩
    · rintro _ ⟨⟨Q,s⟩, _, rfl⟩
      exact P.rotate_mem (P.F_mem hy s) Q
  rw [this]
  apply (isCompact_univ.prod isCompact_Icc).image
  have := (P.returning hy).continuous_F
  fun_prop

theorem moving_iff (hy : y ∈ P.poses) :
    P.Moving ↔ ∃ s, ∀ g, F s y ≠ rotate g y := by
  refine ⟨?_, fun h ↦ ⟨y, hy, h⟩⟩
  rintro ⟨z, hz, s, h⟩
  obtain ⟨Q, t, rfl⟩ := P.relate hy hz
  refine ⟨s, fun g he ↦ h (Q*g*Q⁻¹) ?_⟩
  have hy := P.returning hy
  rw [(hy.shift t).F_rotate, ← hy.F_add, add_comm, hy.F_add, he, hy.F_rotate,
    rotate_rotate, rotate_rotate, inv_mul_cancel_right]

theorem moving_iff_proper (hy : y ∈ P.poses) :
    P.Moving ↔ ∃ s, ∀ g, O3.det g = 1 → F s y ≠ rotate g y := by
  rw [P.moving_iff hy]
  refine ⟨fun ⟨s,h⟩ ↦ ⟨s, fun g _ ↦ h g⟩, fun ⟨s,h⟩ ↦ ?_⟩
  refine ⟨s/2, fun g he ↦ h (g*g) ?_ ?_⟩
  · rw [map_mul]; rcases O3.det_sign g with h|h <;> simp [h]
  · have hy := P.returning hy
    rw [← add_halves s, hy.F_add, he, hy.F_rotate, he, rotate_rotate]

end ProfileClass

end

/-!
## Poses with uniform distance

Realize the pose distance (Paper V §7) isometrically by the trajectory
map into bounded continuous functions. Compactness, even with this metric.
-/

open scoped BoundedContinuousFunction

variable {x y z : E}

@[simp] theorem poseDist_self (x : E) : poseDist x x = 0 := by simp [poseDist]

theorem poseDist_comm (x y : E) : poseDist x y = poseDist y x := by
  unfold poseDist; exact iSup_congr fun _ ↦ dist_comm ..

theorem poseDist_le {C : ℝ} (h : ∀ s, dist (F s x) (F s y) ≤ C) : poseDist x y ≤ C :=
  ciSup_le h

variable [SpaceTheory] [FlowTheory]

/-- Trajectory through a pose as a bounded continuous function. -/
def IsReturning.trajectory (hx : IsReturning x) : ℝ →ᵇ E where
  toFun := (F · x)
  continuous_toFun := hx.continuous_F
  map_bounded' := by
    obtain ⟨C, h⟩ := Metric.isBounded_iff.mp hx.profile.compact.isBounded
    exact ⟨C, fun s t ↦ h (hx.profile.F_mem hx.mem_profile _) (hx.profile.F_mem hx.mem_profile _)⟩

theorem poseDist_eq (hx : IsReturning x) (hy : IsReturning y) :
    poseDist x y = dist hx.trajectory hy.trajectory :=
  (BoundedContinuousFunction.dist_eq_iSup (f := hx.trajectory) (g := hy.trajectory)).symm

theorem poseDist_triangle (hx : IsReturning x) (hy : IsReturning y) (hz : IsReturning z) :
    poseDist x z ≤ poseDist x y + poseDist y z := by
  rw [poseDist_eq hx hz, poseDist_eq hx hy, poseDist_eq hy hz]
  exact dist_triangle ..

theorem poseDist_F (hx : IsReturning x) (hy : IsReturning y) (s) :
    poseDist (F s x) (F s y) = poseDist x y := by
  simp only [poseDist, ← hx.F_add, ← hy.F_add]
  exact (Equiv.addLeft s).surjective.iSup_comp (fun h ↦ dist (F h x) (F h y))

theorem dist_F_le_poseDist (hx : IsReturning x) (hy : IsReturning y) (s) :
    dist (F s x) (F s y) ≤ poseDist x y := by
  rw [poseDist_eq hx hy]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := hx.trajectory) (g := hy.trajectory) s

theorem dist_le_poseDist (hx : IsReturning x) (hy : IsReturning y) :
    dist x y ≤ poseDist x y := by
  simpa using dist_F_le_poseDist hx hy 0

namespace ProfileClass
variable (P : ProfileClass)

theorem continuous_trajectory :
    Continuous (fun x : P.poses ↦ (P.returning x.2).trajectory) := by
  obtain ⟨x, hx⟩ := P.nonempty
  have hx' := P.returning hx
  obtain ⟨D, g, hr, _⟩ := hx'.exists_return
  let q (p : (O3 × ↥(Icc 0 D))) : P.poses :=
    ⟨rotate p.1 (F p.2 x), P.rotate_mem (P.F_mem hx _) _⟩
  have surj : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨Q, t, ht, rfl⟩ := P.relate_period hx hr hy
    exact ⟨(Q,⟨t,ht⟩), rfl⟩
  have cq : Continuous q := by
    have := hx'.continuous_F
    unfold q; fun_prop

  -- It suffices to prove continuity after pullback to the compact
  -- parameter set. There each shifted state is a continuous function
  -- of (parameters, shifted state of x), uniformly by compactness.
  have hq := cq.isClosedMap.isQuotientMap cq surj
  apply hq.continuous_iff.mpr
  have : CompactSpace P.poses := isCompact_iff_compactSpace.mp P.compact
  let G (p : (O3 × ↥(Icc 0 D)) × P.poses) := rotate p.1.1 (F p.1.2 p.2)
  have hc : Continuous G := by
    have : Continuous fun p : (O3 × ↥(Icc 0 D)) × P.poses ↦ F p.1.2 p.2 := by
      rw [continuous_iff_continuousAt]
      intro p
      exact ((P.returning p.2.2).regular _ p.1.2.2.1).tendsto_F
        (continuous_fst.snd.subtype_val.continuousAt)
        (Eventually.of_forall fun q ↦ q.1.2.2.1)
        continuous_snd.subtype_val.continuousAt
    unfold G
    fun_prop
  let z (s) : P.poses := ⟨F s x, P.F_mem hx s⟩
  have he (p : (O3 × ↥(Icc 0 D))) (s) : F s (q p) = G (p, z s) := by
    dsimp [G, z, q]
    rw [(hx'.shift _).F_rotate, ← hx'.F_add, add_comm, hx'.F_add]
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) _ (half_pos hε)
  refine ⟨δ, hδ, fun {p r} h ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro s
  change dist (F s (q p)) (F s (q r)) ≤ _
  rw [he, he]
  exact (H (by rw [Prod.dist_eq]; simpa using h)).le

/-- The sup distance induces the topology from E (uniform equivalence,
in view of `dist_le_poseDist`). -/
theorem small_poseDist {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ P.poses, ∀ y ∈ P.poses, dist x y < δ → poseDist x y < ε := by
  have : CompactSpace P.poses := isCompact_iff_compactSpace.mp P.compact
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous P.continuous_trajectory) _ hε
  refine ⟨δ, hd, fun x hx y hy he ↦ ?_⟩
  rw [poseDist_eq (P.returning hx) (P.returning hy)]
  exact h (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) he

theorem continuousOn_F :
    ContinuousOn (fun p ↦ F p.1 p.2) (univ ×ˢ P.poses) := by
  have hc : Continuous (fun p : ↥((univ : Set ℝ) ×ˢ P.poses) ↦ (⟨p.1.2, p.2.2⟩ : P.poses)) := by
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict]
  exact (P.continuous_trajectory.comp hc).eval continuous_subtype_val.fst

open scoped NNReal

/-- Lipschitz dependence, uniform on bounded forward intervals. -/
theorem uniform_F {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ≥0, ∀ h ∈ Icc 0 s, LipschitzOnWith K (F h) P.poses := by
  let f (x : P.poses) : C(↥(Icc 0 s), E) :=
    ⟨fun h ↦ F h x, (P.returning x.2).continuous_F.comp continuous_subtype_val⟩
  have : CompactSpace P.poses := isCompact_iff_compactSpace.mp P.compact
  have hl : LocallyLipschitzOn univ f := by
    intro x _
    obtain ⟨K,U,hU,hK⟩ := ((P.returning x.2).regular _ hs).lipschitz_F
    refine ⟨K, _, mem_nhdsWithin_of_mem_nhds (continuous_subtype_val.continuousAt hU),
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦
        (ContinuousMap.dist_le (by positivity)).mpr fun h ↦ ?_⟩
    exact (hK _ h.2).2.dist_le_mul y hy z hz
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_univ
  refine ⟨K, fun h hh ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hxy := hK.dist_le_mul ⟨x,hx⟩ trivial ⟨y,hy⟩ trivial
  exact (ContinuousMap.dist_le (by positivity)).mp hxy ⟨h,hh⟩

end ProfileClass

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
