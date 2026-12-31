module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact.Secant

/-!
# Finite area on each middle-regime slice; divergence on late slices
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open Exact _root_.Set _root_.Filter MeasureTheory
open scoped Topology ENNReal _root_.Matrix

variable {M : Mfd 4}

variable {g : Lor M} {U : Set M} {n : ℕ}

private lemma norm_sq (v : V n) : ‖v‖^2 ≤ quad v := by
  have h : 0 ≤ quad v := by
    unfold quad dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) h).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (Real.le_sqrt (norm_nonneg _) h).mpr ?_
  rw [Real.norm_eq_abs, sq_abs, pow_two]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private lemma bil_bound (A : Mat n n) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : V n, bil A v v ≤ (c * ‖v‖)^2 := by
  obtain ⟨b, hb⟩ := (isCompact_sphere (0 : V n) 1).bddAbove_image
    (continuous_const.bil (g := fun _ => A) continuous_id continuous_id).continuousOn
  let c := max b 1
  have hc : 1 ≤ c := le_max_right _ _
  refine ⟨c, hc, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, bil_zero_left]; exact sq_nonneg _
  let w := ‖v‖⁻¹ • v
  have hn := norm_ne_zero_iff.mpr hv
  have hw : w ∈ Metric.sphere (0 : V n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    unfold w
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have he : ‖v‖ • w = v := smul_inv_smul₀ hn _
  have hbw : bil A w w ≤ c^2 :=
    (hb ⟨w, hw, rfl⟩).trans ((le_max_left b 1).trans (le_self_pow₀ hc (by decide)))
  calc
    _ = ‖v‖^2 * bil A w w := by rw [← bil_smul_smul, he]
    _ ≤ ‖v‖^2 * c^2 := mul_le_mul_of_nonneg_left hbw (sq_nonneg _)
    _ = _ := by rw [mul_comm, mul_pow]

/-- A bounded graph piece in local coordinates, with an upper bound on the Gram
matrices, costs finite area. Project and scale to get the dominating planar domain. -/
private lemma piece {D : Set (V n)} {f : V n → M} {A : Mat n n}
    (hd : Bornology.IsBounded D) (hf : ∀ x ∈ D, CdAt (flat n) M 1 f x)
    (ha : ∀ x ∈ D, Below (gram g f x) A)
    (L : V n →ₗ[ℝ] V 2) (hl : ∀ y ∈ D, ∀ z ∈ D, ‖y-z‖ ≤ ‖L (y-z)‖) :
    area g (f '' D) < ⊤ := by
  obtain ⟨c, hc, bnd⟩ := bil_bound A
  have h0 := zero_le_one.trans hc
  let p := c • L.toContinuousLinearMap
  have hp {y} (hy : y ∈ D) {z} (hz : z ∈ D) : c * ‖y-z‖ ≤ ‖p y - p z‖ := by
    rw [← map_sub]
    change _ ≤ ‖c • L _‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hl y hy z hz) h0
  have hdist {y} (hy : y ∈ D) {z} (hz : z ∈ D) : dist y z ≤ dist (p y) (p z) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans (hp hy hz)
  have inj : InjOn p D := by
    intro y hy z hz e
    exact dist_le_zero.mp ((hdist hy hz).trans (by rw [e, dist_self]))
  have hi := inj.leftInvOn_invFunOn
  have lip : LipschitzOnWith 1 (Function.invFunOn p D) (p '' D) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hi hy, hi hz, NNReal.coe_one, one_mul]
    exact hdist hy hz
  have fin : euclidean 2 (p '' D) < ⊤ := by
    rw [euclidean_two]
    exact (p.lipschitzWith.isBounded_image hd).measure_lt_top
  refine (image_le (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hi
    lip.continuousOn ?_).trans_lt fin
  intro x hx
  filter_upwards [chord_upper (hf x hx) (ha x hx)] with q h hy hz
  refine (h.trans (bnd _)).trans (le_trans ?_ (norm_sq _))
  exact pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _)) (hp hy hz) _

private lemma fin_cover {ι : Type} [Finite ι] {s : Set M} {t : ι → Set M}
    (h : s ⊆ ⋃ i, t i) (ht : ∀ i, area g (t i) < ⊤) : area g s < ⊤ := by
  let := Fintype.ofFinite ι
  refine ((measure_mono h).trans (measure_iUnion_le _)).trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => ht i

private lemma small_local (hg : g.Regular 0 U) {s : Set M} (hs : Small s)
    {x : M} (hx : x ∈ s) (hu : x ∈ U) :
    ∃ B ∈ 𝓝[s] x, area g B < ⊤ := by
  obtain ⟨I, hI, P, cov, hP⟩ := hs.2 x hx
  let e := M.chart x
  have ho := M.mem x
  let A := gram g e.symm (e x) + 1
  have ha : Below (gram g e.symm (e x)) A := by
    intro v hv
    rw [show A = _ from rfl, add_bil, bil_one]
    have h := norm_sq v
    rw [hv, one_pow] at h
    exact lt_add_of_pos_right _ (zero_lt_one.trans_le h)
  let D := {z ∈ Metric.ball (e x) 1 | z ∈ e.target ∧ Below (gram g e.symm z) A}
  have hD : D ∈ 𝓝 (e x) := by
    have hxt := e.map_source ho
    have c := gram_continuousAt hg ((M.isChart x).symm_cdAt hxt)
      (show e.symm (e x) ∈ U from (e.left_inv ho).symm ▸ hu)
    exact inter_mem (Metric.ball_mem_nhds _ zero_lt_one) (inter_mem (e.open_target.mem_nhds hxt)
      ((c.tendsto.prodMk_nhds tendsto_const_nhds).eventually ha.eventually))
  let B i := e.symm '' (D ∩ e.symm ⁻¹' P i)
  refine ⟨⋃ i, B i, ?_, fin_cover Subset.rfl ?_⟩
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [cov, e.eventually_left_inverse ho, (e.continuousAt ho).eventually hD]
      with y h eq hy hys
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h hys)
    exact mem_iUnion.mpr ⟨i, e y, ⟨hy, show e.symm (e y) ∈ P i by rwa [eq]⟩, eq⟩
  · intro i
    obtain ⟨L, hL⟩ := hP i
    refine piece (Metric.isBounded_ball.subset (fun z hz => hz.1.1))
      (fun z hz => (M.isChart x).symm_cdAt hz.1.2.1) (fun z hz => hz.1.2.2) L ?_
    intro y hy z hz
    have h := hL _ hy.2 _ hz.2
    rwa [e.right_inv hy.1.2.1, e.right_inv hz.1.2.1] at h

lemma Small.finite (hg : g.Regular 0 U) {s : Set M} (hs : Small s) (hu : s ⊆ U) :
    area g s < ⊤ := by
  choose! B hB fin using fun x (hx : x ∈ s) => small_local hg hs hx (hu hx)
  obtain ⟨t, ht, cov⟩ := hs.1.elim_nhdsWithin_subcover B hB
  have cov' : s ⊆ ⋃ x : t, B x := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (cov hy)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxy⟩
  exact fin_cover cov' (fun x => fin _ (ht _ x.property))

lemma Large.le {s : Set M} {N : ℝ} (hs : Large g N s) :
    ENNReal.ofReal N ≤ area g s := by
  obtain ⟨D, hD, q, hq, h⟩ := hs
  rw [← euclidean_two] at hq
  exact hq.trans ((Test.lower h).trans (measure_mono hD))

variable {E : Set M}

/-- Every section has finite area. -/
lemma MiddleUpper.finite (h : MiddleUpper g U E) (hg : g.Regular 0 U)
    {S : Set M} (hs : Slice g U S) : area g (S ∩ E) < ⊤ :=
  Small.finite hg (h _ hs) fun _ hx => hs.cauchy.subset hx.1

/-- Every section late enough has large area. -/
lemma MiddleLower.late (h : MiddleLower g U E) (N : ℝ) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ S, Slice g U S → K ⊆ g.chronPast U S →
      ENNReal.ofReal N ≤ area g (S ∩ E) := by
  obtain ⟨K, hK, hc, h⟩ := h N
  exact ⟨K, hK, hc, fun S hs hk => (h S hs hk).le⟩

/-- Thus divergence in particular along every Cauchy temporal foliation.
Here only the leaves, their chronological ordering and continuity of the time are used. -/
lemma Growth.diverges (h : Growth g U E)
    (S : ℝ → Set M) (hs : ∀ t, Slice g U (S t))
    (ord : ∀ a b, a < b → S a ⊆ g.chronPast U (S b))
    (τ : M → ℝ) (hτ : ContinuousOn τ U) (mem : ∀ x ∈ U, x ∈ S (τ x)) :
    Tendsto (fun t => area g (S t ∩ E)) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun a => ?_
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨K, hK, hc, h⟩ := h.late b
  obtain ⟨T, hT⟩ := hc.bddAbove_image (hτ.mono hK)
  rw [ENNReal.ofReal_coe_nnreal] at h
  filter_upwards [eventually_gt_atTop T] with t ht
  exact (ENNReal.coe_lt_coe.mpr hab).trans_le (h _ (hs t) fun x hx =>
    ord _ _ ((hT ⟨x, hx, rfl⟩).trans_lt ht) (mem _ (hK hx)))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
