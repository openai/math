module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Line-disc criterion

A uniform disc bound on lines controls all Fréchet derivatives. This
file contains the step: differentiability and the same bound on the
derivative, plus second derivative symmetry. The domain may be any
normed space, e.g. a space of histories.

For additivity and symmetry we restrict along pairs of directions,
appealing to separate disc calculus. The uniform quadratic remainder
on each line then suffices to upgrade line derivatives.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc

open Filter Asymptotics
open scoped Topology FastNormed

section
variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X] [NormedSpace K X] {r : ℝ}

theorem DiscRegion.univ_closedBall (hr : 0 < r) :
    DiscRegion K (Set.univ : Set X) (Metric.closedBall 0 r) where
  nhds := Metric.closedBall_mem_nhds 0 hr
  add_smul _ _ _ _ _ _ := trivial

theorem DiscRegion.univ_norm (hr : 0 < r) :
    DiscRegion K (Set.univ : Set X) {v | ‖v‖ ≤ r} := by
  simpa only [Metric.closedBall, dist_zero_right] using
    DiscRegion.univ_closedBall (K := K) (X := X) hr

end

section
variable {K X Y E : Type*} [NontriviallyNormedField K]
  [SeminormedAddCommGroup X] [NormedSpace K X]
  [SeminormedAddCommGroup Y] [NormedSpace K Y]
  {U P : Set X} {V Q : Set Y}

theorem DiscRegion.prod (h : DiscRegion K U P) (k : DiscRegion K V Q) :
    DiscRegion K (U ×ˢ V) (P ×ˢ Q) where
  nhds := prod_mem_nhds h.nhds k.nhds
  add_smul _ _ hx hv _ ht := ⟨h.add_smul hx.1 hv.1 ht, k.add_smul hx.2 hv.2 ht⟩

theorem DiscMap.of_separate [IsUltrametricDist K] [InfResidue K] [NormSurj K]
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {f : X × Y → E} {A : ℝ} (h : DiscRegion K U P) (k : DiscRegion K V Q)
    (left : ∀ y ∈ V, DiscMap K U P (fun x => f (x, y)) A)
    (right : ∀ x ∈ U, DiscMap K V Q (fun y => f (x, y)) A) :
    DiscMap K (U ×ˢ V) (P ×ˢ Q) f A :=
  fun p hp v hv => BDisc.diag (g := fun z w => f (p.1 + z • v.1, p.2 + w • v.2))
    (fun _ hw => left _ (k.add_smul hp.2 hv.2 hw) hp.1 hv.1)
    (fun _ hz => right _ (h.add_smul hp.1 hv.1 hz) hp.2 hv.2)

end

variable {K X E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup E] [NormedSpace K E]
  {A B : ℝ} {U P : Set X} {f g : X → E} {x v w : X}

theorem DiscRegion.isOpen (h : DiscRegion K U P) : IsOpen U := by
  obtain ⟨s, h0, hs⟩ := NormedField.exists_norm_lt K zero_lt_one
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ht : Tendsto (fun y => s⁻¹ • (y - x)) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).const_smul s⁻¹
  filter_upwards [ht.eventually h.nhds] with y hy
  simpa only [smul_inv_smul₀ (norm_pos_iff.mp h0), add_sub_cancel] using h.add_smul hx hy hs

namespace DiscMap

theorem rebind (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hb : ∀ x ∈ U, ‖f x‖ ≤ B) : DiscMap K U P f B :=
  fun _ hx _ hv => ⟨(hf hx hv).tate, fun ht => hb _ (h.add_smul hx hv ht)⟩

private theorem squeeze (h : DiscRegion K U P) (v w : X) :
    ∃ s : K, s ≠ 0 ∧ s • v ∈ P ∧ s • w ∈ P := by
  have ev := (absorbent_nhds_zero (𝕜 := K) h.nhds).eventually_nhdsNE_zero
  exact (eventually_mem_nhdsWithin.and ((ev v).and (ev w))).exists

theorem congr (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (he : Set.EqOn f g U) : DiscMap K U P g A :=
  fun _ hx _ hv => (hf hx hv).congr fun _ ht => he (h.add_smul hx hv ht)

theorem const_smul (hf : DiscMap K U P f A) (a : K) :
    DiscMap K U P (fun x => a • f x) (‖a‖ * A) :=
  fun _ hx _ hv => (hf hx hv).const_smul a

theorem sub [IsUltrametricDist E] (hf : DiscMap K U P f A) (hg : DiscMap K U P g B) :
    DiscMap K U P (fun x => f x - g x) (max A B) :=
  fun _ hx _ hv => (hf hx hv).sub (hg hx hv)

private theorem separate (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) (hv : v ∈ P) (hw : w ∈ P) :
    (∀ t : K, ‖t‖ < 1 → BDisc (fun s : K => f (x + s • v + t • w)) A) ∧
    (∀ s : K, ‖s‖ < 1 → BDisc (fun t : K => f (x + s • v + t • w)) A) :=
  ⟨fun _ ht => (hf (h.add_smul hx hw ht) hv).congr fun _ _ => congrArg f (add_right_comm ..),
    fun _ hs => hf (h.add_smul hx hv hs) hw⟩

variable [IsUltrametricDist K] [IsUltrametricDist E] [NormSurj K] [InfResidue K] [CompleteSpace E]

/-- Price of a displacement strictly within a priced disc. -/
theorem displacement (hf : DiscMap K U P f A) (hx : x ∈ U)
    (s : K) (hs : s ≠ 0) (lt : ‖s‖ < 1) {v} (hv : s⁻¹ • v ∈ P) :
    ‖f (x + v) - f x‖ ≤ ‖s‖ * A := by
  simpa [smul_inv_smul₀ hs] using (hf hx hv).norm_sub_le lt (y := 0) (by simp)

theorem norm_sub_le (hf : DiscMap K U P f A) (hx : x ∈ U)
    (s : K) (hs : s ≠ 0) (lt : ‖s‖ < 1) {y} (hv : s⁻¹ • (y - x) ∈ P) :
    ‖f y - f x‖ ≤ ‖s‖ * A := by
  simpa using hf.displacement hx s hs lt hv

/-! ## Derivatives -/

theorem lineDeriv_map (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hv : v ∈ P) : DiscMap K U P (fun x => lineDeriv K f x v) A := by
  intro x hx w hw
  obtain ⟨h₁, h₂⟩ := hf.separate h hx hw hv
  simpa only [lineDeriv, dcoeff_one] using BDisc.param_dcoeff h₁ h₂ 1

private theorem lineDeriv_add (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) (v w : X) :
    lineDeriv K f x (v + w) = lineDeriv K f x v + lineDeriv K f x w := by
  obtain ⟨s, hs, hv, hw⟩ := squeeze h v w
  rw [← smul_right_inj hs, ← lineDeriv_smul, smul_add, smul_add,
    ← lineDeriv_smul, ← lineDeriv_smul]
  obtain ⟨h₁, h₂⟩ := hf.separate h hx hv hw
  simpa only [lineDeriv, zero_add, dcoeff_one, one_mul, zero_smul, add_zero,
    dcoeff_zero, dslope_same, one_smul, smul_add, add_assoc] using
    BDisc.dcoeff_diag_succ h₁ h₂ (a := 1) (by simp) 0

theorem differentiableAt (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) : DifferentiableAt K f x := by
  obtain ⟨r, hr, hP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.nhds
  have hp {w : X} (hw : ‖w‖ ≤ r) : w ∈ P := hP (by simpa)
  let D : X →ₗ[K] E :=
    { toFun := lineDeriv K f x
      map_add' := hf.lineDeriv_add h hx
      map_smul' := fun _ _ => lineDeriv_smul }
  obtain ⟨C, db⟩ := D.bound_of_ball_bound hr A fun _ hw =>
    (hf.lineDeriv_map h (hP (Metric.ball_subset_closedBall hw))).norm_le h hx
  refine ⟨D.mkContinuous C db, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (.of_bound (A / r ^ 2) ?_) (isLittleO_norm_pow_id one_lt_two)
  filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with v hvp
  rw [Metric.mem_ball, dist_zero_right] at hvp
  obtain ⟨s, w, hs, hnorm, hw⟩ := NormSurj.normalize K hr v
  have lt : ‖s‖ < 1 := hnorm.trans_lt ((div_lt_one hr).mpr hvp)
  calc
    ‖f (x + v) - f x - D v‖ ≤ ‖s‖ ^ 2 * A := by
      rw [hs, map_smul]
      change ‖_ - s • lineDeriv K f x w‖ ≤ _
      simpa [lineDeriv] using
        (hf hx (hp hw)).norm_sub_sub_deriv_le lt (y := 0) (by simp)
    _ = A / r ^ 2 * ‖‖v‖ ^ 2‖ := by
      rw [hnorm, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
        norm_pow, norm_norm, mul_comm _ A]

theorem fderiv_apply (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hv : v ∈ P) : DiscMap K U P (fun x => fderiv K f x v) A :=
  (hf.lineDeriv_map h hv).congr h fun _ hx =>
    (hf.differentiableAt h hx).lineDeriv_eq_fderiv

theorem fderiv_map (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    {r : ℝ} (hr : 0 < r) (hP : Metric.closedBall (0 : X) r ⊆ P) :
    DiscMap K U P (fderiv K f) (A / r) := by
  intro x hx w hw
  exact BDisc.clm_of_ball hr fun _ hv => hf.fderiv_apply h (hP (by simpa)) hx hw

theorem differentiableAt_fderiv (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) : DifferentiableAt K (fderiv K f) x := by
  obtain ⟨r, hr, hP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.nhds
  exact (hf.fderiv_map h hr hP).differentiableAt h hx

private theorem second (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) (hv : v ∈ P) (w : X) :
    dcoeff (fun s : K => dcoeff (fun t : K => f (x + s • v + t • w)) 1) 1 =
      fderiv K (fderiv K f) x v w := by
  obtain ⟨r, hr, hp⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.nhds
  have e := (hf.fderiv_map h hr hp hx hv).dcoeff_map (ContinuousLinearMap.apply K E w) 1
  rw [← (hf.differentiableAt_fderiv h hx).lineDeriv_eq_fderiv, lineDeriv, ← dcoeff_one]
  refine Eq.trans (dcoeff_congr (fun s hs => ?_) _) e
  rw [dcoeff_one]
  exact (hf.differentiableAt h (h.add_smul hx hv hs)).lineDeriv_eq_fderiv

theorem isSymmSndFDerivAt (hf : DiscMap K U P f A) (h : DiscRegion K U P)
    (hx : x ∈ U) : IsSymmSndFDerivAt K f x := by
  have aux {v w} (hv : v ∈ P) (hw : w ∈ P) :
      fderiv K (fderiv K f) x v w = fderiv K (fderiv K f) x w v := by
    obtain ⟨h₁, h₂⟩ := hf.separate h hx hv hw
    rw [← hf.second h hx hv, ← hf.second h hx hw, BDisc.dcoeff_comm h₁ h₂]
    simp only [add_right_comm x (_ • v)]
  intro v w
  obtain ⟨s, hs, hv, hw⟩ := squeeze h v w
  rw [← smul_right_inj hs, ← smul_right_inj hs]
  simpa using aux hv hw

/-! ## Composition with a bounded disc

A map taking straight lines to uniformly bounded discs takes any
disc to such a bounded disc, given the same directional bound. Approximate
by Taylor polynomials and peel off one term at a time via the diagonal
lemma. No need for finite dimension.
-/

variable [IsUltrametricDist X] [CompleteSpace X] {r : ℝ} {g : K → X}

private def trunc (g : K → X) (n : ℕ) (z : K) :=
  ∑ i ∈ Finset.range (n + 1), z ^ i • dcoeff g i

private theorem bdisc_trunc (h : DiscMap K U {v | ‖v‖ ≤ r} f A)
    (hu : DiscRegion K U {v | ‖v‖ ≤ r}) (hg : BDisc g r)
    {a : K} (ha : ‖a‖ ≤ 1) (hx : x + a • g 0 ∈ U) (n : ℕ) :
    BDisc (fun z => f (x + a • trunc g n z)) A := by
  induction n generalizing x g a with
  | zero =>
    simp only [trunc, Finset.sum_range_one, zero_add, pow_zero, one_smul, dcoeff_zero]
    exact .const' (h.norm_le hu hx)
  | succ n ih =>
    have e z : x + a • trunc g (n + 1) z = x + a • g 0 + (z * a) • trunc (dslope g 0) n z := by
      rw [trunc, Finset.sum_range_succ', pow_zero, one_smul, dcoeff_zero, smul_add,
        add_comm _ (a • g 0), add_assoc, mul_comm z, mul_smul, trunc]
      simp only [pow_succ', mul_smul, dcoeff_succ, Finset.smul_sum]
    simp only [e]
    refine BDisc.diag (g := fun z w => f (_ + (w * a) • trunc (dslope g 0) n z)) ?_ ?_
    · intro w hw
      have hwa := BDisc.norm_rescale hw ha
      exact ih hg.dslope_zero hwa.le (hu.add_smul hx hg.dslope_zero.norm_zero_le hwa)
    · intro z hz
      simp only [mul_comm _ a]
      exact (h hx ((hg.dslope_zero.dtrunc _).norm_le hz)).scale ha

theorem bdisc_apply (h : DiscMap K U {v | ‖v‖ ≤ r} f A)
    (hu : DiscRegion K U {v | ‖v‖ ≤ r}) (hg : BDisc g r) (hx : x + g 0 ∈ U) :
    BDisc (fun z => f (x + g z)) A := by
  refine BDisc.of_pointwise_limit (l := atTop) (F := fun n z => f (x + trunc g n z))
    (.of_forall fun n => ?_) ?_
  · simpa only [one_smul] using
      h.bdisc_trunc hu hg (a := 1) (by simp) (x := x) (by rwa [one_smul]) n
  intro z hz
  have mem : x + g z ∈ U := by
    rw [← add_sub_cancel (g 0) (g z), ← smul_dslope_zero, ← add_assoc]
    exact hu.add_smul hx (hg.dslope_zero.norm_le hz) hz
  exact (h.differentiableAt hu mem).continuousAt.tendsto.comp
    (tendsto_const_nhds.add ((hg.tendsto_trunc hz).comp (tendsto_add_atTop_nat 1)))

theorem bdisc_comp (h : DiscMap K U {v | ‖v‖ ≤ r} f A)
    (hu : DiscRegion K U {v | ‖v‖ ≤ r})
    (hg : BDisc g r) (hx : g 0 ∈ U) :
    BDisc (fun z => f (g z)) A := by
  simpa only [zero_add] using h.bdisc_apply hu hg (x := 0) (by rwa [zero_add])

end DiscMap
end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
