module
public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import OAI.NumberTheory.BSD.C04.Herm.Schur
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The positive cone

Topology of the cone, order-unit property, and self-duality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.Herm
open scoped Matrix
open Filter Topology

variable {ι R : Type*}

section
variable [Ring R] [StarRing R] [PartialOrder R] [TopologicalSpace R] [IsTopologicalRing R]
  [OrderClosedTopology R]

omit [PartialOrder R] [OrderClosedTopology R] in
theorem continuous_quad_right [Finite ι] (v : ι → R) :
    Continuous (fun A : Herm ι R => A.quad v) := by
  let := Fintype.ofFinite ι
  simp_rw [quad_eq]
  exact continuous_const.dotProduct (continuous_mat.matrix_mulVec continuous_const)

variable [IsOrderedAddMonoid R]

instance : OrderClosedTopology (Herm ι R) := by
  constructor
  simp_rw [le_iff_res_finset (ι := ι), le_iff_quad, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_quad_right _).comp ((continuous_res _).comp continuous_fst))
      ((continuous_quad_right _).comp ((continuous_res _).comp continuous_snd))

end

section
variable [Field R] [StarRing R] [LinearOrder R] [StarOrderedRing R]
variable [Finite ι]
variable {A : Herm ι R}

section
variable [TopologicalSpace R] [OrderTopology R]

theorem isOpen_PD : IsOpen {A : Herm ι R | A.PD} := by
  let := Fintype.ofFinite ι
  simp_rw [pd_iff_principal, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_det.comp (continuous_res _))

theorem PD.eventually (h : A.PD) : ∀ᶠ B in 𝓝 A, B.PD := isOpen_PD.mem_nhds h

variable [TrivialStar R]

theorem mem_interior_nonneg : A ∈ interior (Set.Ici 0) ↔ A.PD := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have ht : Tendsto (fun t : R => A - t • (1 : Herm ι R)) (𝓝[>] 0) (𝓝 A) := by
      have hc : Continuous (fun t : R => A - t • (1 : Herm ι R)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨t,ht,hpos⟩ := ((ht.eventually (eventually_mem_set.mpr h)).and
      (eventually_mem_nhdsWithin)).exists
    exact (pd_one.smul (show 0 < t from hpos)).mono (sub_nonneg.mp ht)
  · exact fun hp => mem_of_superset (isOpen_PD.mem_nhds hp) (fun _ hb => PD.nonneg hb)

theorem interior_nonneg : interior (Set.Ici (0 : Herm ι R)) = {A | A.PD} :=
  Set.ext fun _ => mem_interior_nonneg

omit [Finite ι] in
theorem closure_PD : closure {A : Herm ι R | A.PD} = Set.Ici 0 := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => PD.nonneg h) isClosed_Ici) ?_
  intro A h
  have ht : Tendsto (fun t : R => t • (1 : Herm ι R) + A) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun t : R => t • (1 : Herm ι R) + A) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono (fun t hp =>
    (pd_one.smul (show 0 < t from hp)).add_nonneg h))

@[fun_prop] theorem continuous_delta : Continuous (delta : Herm ι R → R) := by
  classical
  unfold delta
  refine Continuous.if ?_ continuous_det continuous_const
  rw [frontier, closure_PD, isOpen_PD.interior_eq]
  exact fun A ⟨h,k⟩ => (delta_of_nonneg h).symm.trans (delta_of_not k)

end
variable [TrivialStar R]

theorem PD.eventually_smul_sub (h : A.PD) (B : Herm ι R) :
    ∀ᶠ t : R in atTop, (t • A - B).PD := by
  let := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  have ht : Tendsto (fun t : R => A - t⁻¹ • B) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).sub
      ((tendsto_inv_atTop_zero (𝕜 := R)).smul (tendsto_const_nhds (x := B)))
  filter_upwards [eventually_gt_atTop 0, ht.eventually h.eventually] with t hp k
  have := k.smul hp
  rwa [smul_sub, smul_inv_smul₀ hp.ne'] at this

theorem PD.eventually_le_smul (h : A.PD) (B : Herm ι R) :
    ∀ᶠ t : R in atTop, B ≤ t • A :=
  (h.eventually_smul_sub B).mono fun _ k => sub_nonneg.mp k.nonneg

theorem PD.exists_le_smul (h : A.PD) (B : Herm ι R) :
    ∃ t : R, 0 < t ∧ B ≤ t • A :=
  ((eventually_gt_atTop _).and (h.eventually_le_smul B)).exists

theorem PD.tendsto_smul (h : A.PD) :
    Tendsto (fun t : R => t • A) atTop atTop :=
  tendsto_atTop.mpr h.eventually_le_smul

theorem PD.tendsto_nsmul [Archimedean R] (h : A.PD) :
    Tendsto (fun t : ℕ => t • A) atTop atTop := by
  simpa [Function.comp_def, Nat.cast_smul_eq_nsmul] using h.tendsto_smul.comp tendsto_natCast_atTop_atTop

instance : IsDirectedOrder (Herm ι R) := by
  constructor
  intro A B
  obtain ⟨t, hA, hB⟩ := ((pd_one.eventually_le_smul A).and (pd_one.eventually_le_smul B)).exists
  exact ⟨_, hA, hB⟩

end

section Real
variable [Finite ι] {A B : Herm ι ℝ}

theorem inner_outer (A : Herm ι ℝ) (v : ι → ℝ) :
    inner ℝ A (outer v) = A.quad v := by
  let := Fintype.ofFinite ι
  rw [inner_eq_trace, trace_mul_outer]

theorem inner_nonneg (h : 0 ≤ A) (k : 0 ≤ B) : 0 ≤ inner ℝ A B := by
  let := Fintype.ofFinite ι
  rw [inner_eq_trace]
  exact trace_mul_nonneg h k

theorem inner_mono_left {C : Herm ι ℝ} (h : A ≤ B) (k : 0 ≤ C) :
    inner ℝ A C ≤ inner ℝ B C := by
  rw [← sub_nonneg, ← inner_sub_left]
  exact inner_nonneg (sub_nonneg.mpr h) k

theorem inner_mono_right {C : Herm ι ℝ} (h : A ≤ B) (k : 0 ≤ C) :
    inner ℝ C A ≤ inner ℝ C B := by
  rw [← sub_nonneg, ← inner_sub_right]
  exact inner_nonneg k (sub_nonneg.mpr h)

theorem PD.inner_pos (h : A.PD) (k : 0 < B) : 0 < inner ℝ A B := by
  let := Fintype.ofFinite ι
  obtain ⟨t, ht, hle⟩ := h.exists_le_smul 1
  have hp := inner_mono_left hle k.le
  rw [real_inner_comm B, inner_one, real_inner_smul_left A B t] at hp
  exact pos_of_mul_pos_right (((trace_pos_iff k.le).mpr k.ne').trans_le hp) ht.le

theorem nonneg_iff_inner : 0 ≤ A ↔ ∀ B : Herm ι ℝ, 0 ≤ B → 0 ≤ inner ℝ A B :=
  ⟨fun h _ k => inner_nonneg h k, fun h =>
    nonneg_iff_quad.mpr fun v => inner_outer A v ▸ h _ (outer_nonneg v)⟩

theorem pd_iff_inner : A.PD ↔ ∀ B : Herm ι ℝ, 0 < B → 0 < inner ℝ A B :=
  ⟨fun h _ k => h.inner_pos k, fun h =>
    pd_iff_quad.mpr fun v hv => inner_outer A v ▸ h _ (outer_pos_iff.mpr hv)⟩

theorem norm_le_of_neg_le (h : A ≤ B) (k : -A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg B)
  have hplus := sub_nonneg.mpr k
  rw [sub_neg_eq_add] at hplus
  have hp := inner_nonneg (sub_nonneg.mpr h) hplus
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm A B,
    sub_nonneg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hp
  exact (add_le_add_iff_right _).mp ((add_comm _ _).trans_le hp)

theorem norm_mono (h : 0 ≤ A) (k : A ≤ B) : ‖A‖ ≤ ‖B‖ :=
  norm_le_of_neg_le k ((neg_nonpos.mpr h).trans (h.trans k))

theorem norm_le_trace (h : 0 ≤ A) : ‖A‖ ≤ A.trace := by
  let := Fintype.ofFinite ι
  refine le_of_sq_le_sq ?_ (trace_nonneg h)
  have hp := inner_mono_right (le_trace_smul_one h) h
  rwa [real_inner_self_eq_norm_sq, real_inner_smul_right A 1 A.trace, inner_one, ← sq] at hp

theorem le_norm_smul_one (A : Herm ι ℝ) : A ≤ ‖A‖ • (1 : Herm ι ℝ) := by
  let := Fintype.ofFinite ι
  rw [← sub_nonneg, nonneg_iff_inner]
  intro B hB
  rw [inner_sub_left, sub_nonneg, real_inner_smul_left 1 B ‖A‖,
    real_inner_comm B 1, inner_one]
  exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) A B).trans
    (mul_le_mul_of_nonneg_left (norm_le_trace hB) (norm_nonneg A)))

instance : CompactIccSpace (Herm ι ℝ) := by
  constructor
  intro A B
  refine (isCompact_closedBall A ‖B-A‖).of_isClosed_subset isClosed_Icc ?_
  intro X h
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_mono (sub_nonneg.mpr h.1) (sub_le_sub_right h.2 _)

theorem isCompact_nonneg_trace (r : ℝ) :
    IsCompact {A : Herm ι ℝ | 0 ≤ A ∧ A.trace ≤ r} := by
  refine (isCompact_closedBall (0 : Herm ι ℝ) r).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le continuous_trace continuous_const)) ?_
  intro A h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_trace h.1).trans h.2

end Real

theorem exists_sum_outer [Fintype ι] {A : Herm ι ℝ} (h : 0 ≤ A) :
    ∃ v : ι → ι → ℝ, A = ∑ i, outer (v i) := by
  obtain ⟨d,v,hd,rfl⟩ := exists_eq_sum_outer h
  exact ⟨fun i => √(d i) • v i, Finset.sum_congr rfl fun i _ =>
    by rw [outer_smul, Real.sq_sqrt (hd i)]⟩

section
variable [Field R] [StarRing R] [LinearOrder R] [StarOrderedRing R] [TrivialStar R]
  [TopologicalSpace R] [OrderTopology R] [Finite ι]

theorem continuousAt_span {X : Type*} [TopologicalSpace X] {A : X → Herm ι R} {v : X → ι → R}
    {x : X} (ha : ContinuousAt A x) (hv : ContinuousAt v x) (hp : (A x).PD) (hne : v x ≠ 0) :
    ContinuousAt (fun y => (A y).span (v y)) x := by
  let : ContinuousStar R := ⟨by simpa [show (star : R → R) = id from funext star_trivial]
    using (@continuous_id R _)⟩
  have hi := (continuousAt_inv hp.det_ne_zero).comp ha
  have h1 : Continuous (fun z : Herm ι R × (ι → R) => z.1.quad z.2) :=
    continuous_quad continuous_fst continuous_snd
  have hq := h1.continuousAt.comp (hi.prodMk hv)
  simp only [Function.comp_def] at hq
  unfold span
  exact hq.inv₀ (hp.inv.quad_pos hne).ne'

theorem PD.continuousAt_span {A : Herm ι R} (h : A.PD) (v : ι → R) :
    ContinuousAt (fun B => span B v) A := by
  obtain rfl | hv := eq_or_ne v 0
  · simp only [span, quad_zero_vec]; exact continuousAt_const
  exact Herm.continuousAt_span continuousAt_id continuousAt_const h hv

end
end OAI.NumberTheory.BSD.Herm
