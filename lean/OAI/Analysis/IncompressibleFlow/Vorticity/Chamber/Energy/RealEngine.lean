module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Fourier.RectangularTorus.Energy

/-! # Weighted energy engine on a periodic chamber

We estimate L² on each spatial derivative separately. A common comparison
principle lets us close on a whole family of such estimates in one shot.
See `budget_engine`; used for all the energy estimates here (high norms,
uniqueness, stability). Given a PDE, a spatial rate R to discount higher
derivatives, and a low norm price G for the exponential, you just have to
verify a static estimate on the forcing and some bilinear products (tame,
or elementary in the case that velocity bounds are given).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber.Energy

open scoped FastVorticity

variable {k : ℕ} {L R M : ℝ} {E : Type} [NormedAddCommGroup E]

/-- $L^2$-budget at derivative rate R. -/
def Budget [NormedSpace ℝ E] (k : ℕ) (L R : ℝ) (f : R3 → E) (M : ℝ) : Prop :=
  ∀ is : List (Fin 3), is.length ≤ k → perL2 L (iteratedPartialDeriv is f) ≤ R^is.length * M

section
variable [NormedSpace ℝ E] {f : R3 → E} {N : ℝ}

lemma Budget.nonneg (h : Budget k L R f M) : 0 ≤ M :=
  (perL2_nonneg L f).trans (by simpa using h [] (by simp))

lemma Budget.mono (h : Budget k L R f M) (hR : 0 ≤ R) (hm : M ≤ N) :
    Budget k L R f N := fun _ hi =>
  (h _ hi).trans (mul_le_mul_of_nonneg_left hm (pow_nonneg hR _))

end

/-! ## A calculus of L² costs -/

/-- There is a continuous majorant paid for at L²-price `M`. Lets us expand
products and commutators without reproving integrability on every branch. -/
def Paid (L : ℝ) (f : R3 → ℝ) (M : ℝ) : Prop :=
  ∃ g, Continuous g ∧ f ≤ g ∧ perL2 L g ≤ M

namespace Paid
variable {f g : R3 → ℝ} {N : ℝ}

lemma norm {f : R3 → E} (hf : Continuous f) (h : perL2 L f ≤ M) :
    Paid L (fun x => ‖f x‖) M :=
  ⟨_, hf.norm, le_rfl, (perL2_norm L f).trans_le h⟩

lemma le {f : R3 → E} (h : Paid L (fun x => ‖f x‖) M) : perL2 L f ≤ M :=
  let ⟨_, c, b, h⟩ := h
  (perL2_mono L c fun x _ => (b x).trans (le_abs_self _)).trans h

lemma mono (h : Paid L f M) (hle : ∀ x, g x ≤ f x) : Paid L g M :=
  let ⟨_, c, b, h⟩ := h
  ⟨_, c, fun x => (hle x).trans (b x), h⟩

lemma weaken (h : Paid L f M) (hle : M ≤ N) : Paid L f N :=
  let ⟨_, c, b, h⟩ := h
  ⟨_, c, b, h.trans hle⟩

lemma add (h : Paid L f M) (j : Paid L g N) : Paid L (fun x => f x + g x) (M + N) :=
  let ⟨_, c, b, h⟩ := h
  let ⟨_, d, e, j⟩ := j
  ⟨_, c.add d, add_le_add b e, (perL2_add_le L c d).trans (add_le_add h j)⟩

lemma scale (h : Paid L f M) (hn : 0 ≤ N) : Paid L (fun x => N * f x) (N * M) := by
  obtain ⟨g, c, b, h⟩ := h
  refine ⟨N • g, continuous_const.smul c,
    fun x => mul_le_mul_of_nonneg_left (b x) hn, ?_⟩
  rw [perL2_smul, Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left h hn

lemma sum {ι : Type} [Fintype ι] {f : ι → R3 → ℝ} (h : ∀ i, Paid L (f i) M) :
    Paid L (fun x => ∑ i, f i x) (Fintype.card ι * M) := by
  choose g c b h using h
  refine ⟨_, continuous_finsetSum _ fun i _ => c i,
    fun x => Finset.sum_le_sum fun i _ => b i x, ?_⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact (perL2_sum_le L (s := Finset.univ) fun i _ => c i).trans
    (Finset.sum_le_sum fun i _ => h i)

lemma nonneg (h : Paid L f M) : 0 ≤ M :=
  let ⟨_, _, _, h⟩ := h
  (perL2_nonneg ..).trans h

lemma subsets {j : ℕ} {f : (Fin j → Bool) → R3 → ℝ}
    (h : ∀ i, Paid L (f i) M) (hj : j ≤ k) :
    Paid L (fun x => ∑ i, f i x) (2^k * M) :=
  (sum h).weaken (mul_le_mul_of_nonneg_right (by simpa using
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)) (h default).nonneg)

end Paid

/-- Cost of mixed products from velocity gradient and unknown. -/
def PairCost [NormedSpace ℝ E] (k : ℕ) (L R : ℝ) (v : R3 → R3) (f : R3 → E)
    (M : ℝ) : Prop :=
  ∀ j ≤ k, ∀ a b : List (Fin 3), 0 < a.length → a.length + b.length = j + 1 →
    Paid L (fun x => ‖iteratedPartialDeriv a v x‖ * ‖iteratedPartialDeriv b f x‖) (R^j * M)

/-! ## Paying for a commutator -/

section

variable [NormedSpace ℝ E]
  {B : (R3 → R3) → (R3 → E) → R3 → E}
  {Z : Mat 3 3 →L[ℝ] E →L[ℝ] E}
  {v : R3 → R3} {u : R3 → E}

private lemma advect_paid (h : ∀ i, Paid L (fun x => ‖v x‖ * ‖partialDeriv i u x‖) M) :
    Paid L (fun x => ‖advect v u x‖) (3*M) := by
  have z := Paid.sum h; simp only [Fintype.card_fin, Nat.cast_ofNat] at z
  refine z.mono ?_
  intro x
  rw [← Finset.mul_sum]
  exact advect_norm_le v u x

private lemma stretch_paid (h : ∀ i, Paid L (fun x => ‖partialDeriv i v x‖ * ‖u x‖) M) :
    Paid L (fun x => ‖Z (jacobian v x) (u x)‖) (‖Z‖ * (3*M)) := by
  have z := Paid.sum h; simp only [Fintype.card_fin, Nat.cast_ofNat] at z
  refine (z.scale (norm_nonneg Z)).mono fun x => (Z.le_opNorm₂ ..).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg Z)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [jacobian_unitVec] using norm_clm_le_sum (jacobian v x)

lemma tr_paid (hB : IsTrAdv B Z)
    (h : ∀ i, Paid L (fun x => ‖partialDeriv i v x‖ * ‖u x‖) M)
    (h' : ∀ i, Paid L (fun x => ‖v x‖ * ‖partialDeriv i u x‖) M) :
    Paid L (fun x => ‖B v u x‖) (3 * (1 + ‖Z‖) * M) := by
  rw [mul_comm 3, mul_assoc, add_mul, one_mul]
  exact ((advect_paid h').add (stretch_paid h)).mono fun x => by rw [hB.apply]; apply norm_add_le

private lemma left_nil (a : List (Fin 3)) (b : Fin a.length → Bool) :
    pdLeft a b = [] ↔ b = (fun _ => false) := by
  induction a with
  | nil => simp [pdLeft]; exact funext fun i => Fin.elim0 i
  | cons i a ih =>
    constructor
    · rw [pdLeft]
      split
      · simp
      · rename_i h
        intro he
        funext j
        exact Fin.cases (motive := fun j => b j = false) (by simpa using h)
          (congrFun ((ih _).mp he)) j
    · rintro rfl
      simpa [pdLeft] using (ih _).mpr rfl

private lemma comm_le (hB : IsTrAdv B Z)
    (hv : ContDiff ℝ (k+1) v) (hu : ContDiff ℝ (k+1) u)
    (h : PairCost k L R v u M)
    {is : List (Fin 3)} (hi : is.length ≤ k) :
    perL2 L (iteratedPartialDeriv is (B v u) - advect v (iteratedPartialDeriv is u)) ≤
      2^k * (3 * (1 + ‖Z‖) * (R^is.length * M)) := by
  let nil : Fin is.length → Bool := fun _ => false
  let F b x := B (iteratedPartialDeriv (pdLeft is b) v) (iteratedPartialDeriv (pdRight is b) u) x -
    if b = nil then advect v (iteratedPartialDeriv is u) x else 0
  have terms b : Paid L (fun x => ‖F b x‖) (3 * (1 + ‖Z‖) * (R^is.length * M)) := by
    have hs := length_pdLeft_add is b
    have hj (i) := h _ hi (i :: pdLeft is b) (pdRight is b)
      (by simp) (by simp only [List.length_cons]; omega)
    simp only [iteratedPartialDeriv_cons] at hj
    by_cases hb : b = nil
    · have hl := (left_nil is b).mpr hb
      have hr : pdRight is b = is :=
        (pdRight_sublist ..).eq_of_length (by simpa [hl] using hs)
      -- No derivative lands on v from the commutation; just stretching.
      refine ((stretch_paid (Z := Z) hj).weaken ?_).mono fun x => ?_
      · rw [mul_comm 3 (1 + _), mul_assoc]
        apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        exact mul_nonneg (by norm_num) (hj 0).nonneg
      · unfold F
        rw [ite_eq_left hb, hB.apply, hl, hr, iteratedPartialDeriv_nil, add_sub_cancel_left]
    · simp only [F, ite_eq_right hb, sub_zero]
      exact tr_paid hB hj fun i =>
        h _ hi _ (i :: pdRight is b) (List.length_pos_iff.mpr ((left_nil ..).not.mpr hb))
          (by simp only [List.length_cons]; omega)
  have hi' : (is.length : ℕ∞ω) + 1 ≤ k + 1 := by gcongr
  refine Paid.le ((Paid.subsets terms hi).mono fun x => ?_)
  rw [Pi.sub_apply, hB.iteratedPartialDeriv _ (hv.of_le hi').contDiffAt (hu.of_le hi').contDiffAt]
  refine le_trans ?_ (norm_sum_le _ (F · x))
  simp [F, Finset.sum_sub_distrib]

end

/-! ## Energy derivative -/

open scoped RealInnerProductSpace

variable [InnerProductSpace ℝ E] {a b : ℝ}

private def pair : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

private def rate (L : ℝ) (u f : R3 → E) : ℝ :=
  2 * ∫ x in perBox L, ⟪u x, f x⟫

private lemma rate_deriv (hL : 0 < L) {u f : ℝ → R3 → E}
    (h : HasDtR u f (Icc a b)) (hu : CxPer 0 L u (Icc a b)) (hf : CxRPer 0 L f (Icc a b)) :
    HasDerivR (fun t => perL2 L (u t) ^ 2) (fun t => rate L (u t) (f t)) (Icc a b) := by
  have hd : HasDtR (fun t x => ⟪u t x, u t x⟫) (fun t x => 2 * ⟪u t x, f t x⟫) (Icc a b) := by
    intro x
    refine ⟨(h x).cont.inner (h x).cont, fun t ht => ?_⟩
    dsimp only
    rw [two_mul]
    nth_rw 2 [real_inner_comm (f t x)]
    exact ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := pair)
      ((h x).deriv t ht) ((h x).deriv t ht)
  have hp := HasDtR.perAvg hd hL (hu.bil0 hu hL (.bilin pair))
    ((hu.cxRPer hL isCompact_Icc).bil0 hf hL (.bilin ((2 : ℝ) • pair)))
  have hm := hp.map (L^3 • ContinuousLinearMap.id ℝ ℝ)
  have hne : L^3 ≠ 0 := pow_ne_zero _ hL.ne'
  simpa only [perAvg, perL2_sq, rate, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_inv_cancel_left₀ hne,
    real_inner_self_eq_norm_sq, integral_const_mul] using hm

private lemma dissipation {u : R3 → E} (hL : 0 < L) (hu : ContDiff ℝ 2 u) (hp : IsPer L u) :
    (∫ x in perBox L, ⟪u x, coordLaplacian u x⟫) ≤ 0 := by
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hd i : ContDiff ℝ 1 (partialDeriv i u) := contDiff_partialDeriv hu i le_rfl
  simp only [coordLaplacian, inner_sum]
  rw [integral_finsetSum _ (fun i _ =>
    continuous_integrableOn_perBox
      (hf := (hu.continuous.inner (𝕜 := ℝ) (continuous_partialDeriv_of_contDiff (hd i) i))) L)]
  refine Finset.sum_nonpos fun i _ => ?_
  have e : (∫ x in perBox L, ⟪partialDeriv i u x, partialDeriv i u x⟫) =
      -(∫ x in perBox L, ⟪u x, partialDeriv i (partialDeriv i u) x⟫) :=
    integral_perBox_partialDeriv_bil hL pair hu' (hd i) hp (hp.partialDeriv i) i
  rw [← neg_nonneg, ← e]
  exact integral_nonneg fun x => real_inner_self_nonneg

private lemma transport (hL : 0 < L) {u : R3 → E} {v : R3 → R3} {G : ℝ}
    (hu : ContDiff ℝ 1 u) (hp : IsPer L u) (hv : ContDiff ℝ 1 v) (hq : IsPer L v)
    (hg : ∀ x, ‖fderiv ℝ v x‖ ≤ G) :
    -(2 * ∫ x in perBox L, ⟪u x, advect v u x⟫) ≤ 3 * G * perL2 L u ^ 2 := by
  let f x := ⟪u x, u x⟫
  have hf : ContDiff ℝ 1 f := contDiff_bil_apply (hf := hu) pair hu
  have hff : IsPer L f := hp.comp (fun y => ⟪y, y⟫)
  have ha x : advect v f x = 2 * ⟪u x, advect v u x⟫ := by
    have hd := hu.differentiable one_ne_zero x
    calc
      _ = ⟪advect v u x, u x⟫ + ⟪u x, advect v u x⟫ := advect_bil v pair hd hd
      _ = _ := by rw [two_mul, real_inner_comm]
  rw [← integral_const_mul]
  simp_rw [← ha]
  rw [integral_perBox_advect hL hv hf hq hff, neg_neg, perL2_sq, ← integral_const_mul]
  apply integral_mono (continuous_integrableOn_perBox
    (hf := ((contDiff_coordDivergence hv (by simp : (0 : ℕ∞ω)+1 ≤ 1)).continuous.smul
      hf.continuous)) L)
    (continuous_integrableOn_perBox (hf := (continuous_const.mul (hu.continuous.norm.pow 2))) L)
  intro x
  dsimp only [f, smul_eq_mul, Pi.mul_apply, Pi.pow_apply]
  rw [real_inner_self_eq_norm_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold coordDivergence
  apply (Finset.sum_le_card_nsmul _ _ G (fun i _ => ?_)).trans (by simp)
  exact (le_abs_self _).trans ((PiLp.norm_apply_le _ _).trans ((norm_partialDeriv_le i).trans (hg _)))

private lemma rate_le (hL : 0 < L) {u F : R3 → E} {v : R3 → R3} {G ν : ℝ}
    (hu : ContDiff ℝ 2 u) (hp : IsPer L u) (hv : ContDiff ℝ 1 v) (hq : IsPer L v)
    (hg : ∀ x, ‖fderiv ℝ v x‖ ≤ G)
    (hn : 0 ≤ ν) (hF : Continuous F) :
    rate L u (ν • coordLaplacian u - advect v u + F) ≤
      3 * G * perL2 L u ^ 2 + 2 * (perL2 L u * perL2 L F) := by
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hl : Continuous (coordLaplacian u) :=
    (contDiff_coordLaplacian hu (m := 0) (by simp)).continuous
  have ha : Continuous (advect v u) := (contDiff_advect (hv.of_le zero_le) hu' (by simp)).continuous
  have hi := continuous_integrableOn_perBox (hf := ((hu.continuous.inner (𝕜 := ℝ) hl).const_mul ν)) L
  have hj := continuous_integrableOn_perBox (hf := (hu.continuous.inner (𝕜 := ℝ) ha)) L
  have hk := continuous_integrableOn_perBox (hf := (hu.continuous.inner (𝕜 := ℝ) hF)) L
  simp only [rate, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right]
  rw [integral_add _ hk, integral_sub hi hj, integral_const_mul, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (norm_integral_le_perL2_mul (v := fun x => ⟪u x, F x⟫) L hu.continuous hF
      (fun _ _ => norm_inner_le_norm ..)))
      (by norm_num))
  linarith only [transport hL hu' hp hv hq hg,
    mul_nonpos_of_nonneg_of_nonpos hn (dissipation hL hu hp)]
  exact hi.sub hj

/-! ## Comparison on a simultaneous budget -/

/-- A simultaneous comparison principle for a finite family of energies y
and their right derivatives d. Compare with a strict supersolution and
take a limit. -/
private lemma barrier {ι : Type} {s : Finset ι} {r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i)
    {y d : ι → ℝ → ℝ} (hy : ∀ i ∈ s, HasDerivR (y i) (d i) (Icc a b))
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hi : ∀ i ∈ s, y i a ≤ (r i * A)^2)
    (h : ∀ t ∈ Icc a b, ∀ M ≥ A, (∀ i ∈ s, y i t ≤ (r i * M)^2) →
      ∀ i ∈ s, d i t ≤ K * (r i * M)^2) :
    ∀ t ∈ Icc a b, ∀ i ∈ s, y i t ≤ (r i * (Real.exp (K*(t-a)) * A))^2 := by
  intro t ht i hi'
  let e t := Real.exp (K*(t-a))
  have hc : ContinuousAt (fun x => (r i * (e t * x))^2) A := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi A))
  filter_upwards [self_mem_nhdsWithin] with B (hB : A < B)
  let m x := e x * B
  let z i x := (r i * m x)^2
  have dz i x : HasDerivAt (z i) (2*K*z i x) x := by
    convert! ((((((hasDerivAt_id' x).sub_const a).const_mul K).exp.mul_const B).const_mul
      (r i)).pow 2) using 1
    dsimp [z, m, e]
    ring
  let S := {x | ∀ j ∈ s, y j x ≤ z j x}
  suffices Icc a b ⊆ S from this ht i hi'
  have hs : IsClosed (S ∩ Icc a b) := by
    let f (x : ℝ) (j : s) := y j x - z j x
    have cf : ContinuousOn f (Icc a b) :=
      continuousOn_pi.mpr fun j =>
        (hy j j.2).cont.sub (continuous_iff_continuousAt.mpr
          fun x => (dz j x).continuousAt).continuousOn
    have e : S = f ⁻¹' Iic 0 :=
      Set.ext fun _ => ⟨fun h j => sub_nonpos.mpr (h j j.2),
        fun h j hj => sub_nonpos.mp (h ⟨j, hj⟩)⟩
    rw [inter_comm, e]
    exact cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- The comparison is closed; by derivative slack, also propagates right.
  apply hs.Icc_subset_of_forall_mem_nhdsWithin
  · intro j hj
    simp only [z, m, e, sub_self, mul_zero, Real.exp_zero, one_mul]
    apply (hi j hj).trans
    exact pow_le_pow_left₀ (mul_nonneg (hr j hj).le hA)
      (mul_le_mul_of_nonneg_left hB.le (hr j hj).le) 2
  · rintro x ⟨hx, hx'⟩
    have he : 1 ≤ e x := Real.one_le_exp_iff.mpr (mul_nonneg hK.le (sub_nonneg.mpr hx'.1))
    have hm : A < m x := hB.trans_le (le_mul_of_one_le_left (hA.trans hB.le) he)
    apply s.eventually_all.mpr
    intro j hj
    have hd := (dz j x).hasDerivWithinAt.sub ((hy j hj).right hx')
    have hdpos : 0 < 2*K*z j x - d j x := by
      have hz : 0 < z j x := pow_pos (mul_pos (hr j hj) (hA.trans_lt hm)) _
      have : d j x ≤ K*z j x := h x ⟨hx'.1, hx'.2.le⟩ _ hm.le hx j hj
      linarith only [this, mul_pos hK hz]
    rw [hasDerivWithinAt_iff_tendsto_slope, show Ici x \ {x} = Ioi x from by ext; simp] at hd
    filter_upwards [self_mem_nhdsWithin, hd.eventually (lt_mem_nhds hdpos)] with
      x' (hx' : x < x') h'
    change 0 < _ at h'
    rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, div_pos_iff_of_pos_right
      (sub_pos.mpr hx')] at h'
    linarith only [h', hx j hj]

variable {B : (R3 → R3) → (R3 → E) → R3 → E}
  {Z : Mat 3 3 →L[ℝ] E →L[ℝ] E}

private def price (k : ℕ) (Z : Mat 3 3 →L[ℝ] E →L[ℝ] E) :=
  3 + 2 * (1 + 2^k * (3 * (1 + ‖Z‖)))

private lemma price_bound (hB : IsTrAdv B Z)
    {v : R3 → R3} {u F : R3 → E} {ν G : ℝ}
    (hL : 0 < L) (hν : 0 ≤ ν) (hG : 0 < G)
    (hv : SpatiallyPeriodic (k+1) L v)
      (hu : SpatiallyPeriodic (k+2) L u) (hF : SpatiallyPeriodic k L F)
    (hg : ∀ x, ‖fderiv ℝ v x‖ ≤ G)
    (hm : Budget k L R u M)
    (hp : PairCost k L R v u (G*M)) (hf : Budget k L R F (G*M))
    {is : List (Fin 3)} (hi : is.length ≤ k) :
    rate L (iteratedPartialDeriv is u) (iteratedPartialDeriv is (ν • coordLaplacian u - B v u + F)) ≤
      price k Z * G * (R^is.length * M)^2 := by
  let err := iteratedPartialDeriv is (B v u) - advect v (iteratedPartialDeriv is u)
  have hi₂ : (is.length : ℕ∞ω)+2 ≤ k+2 := by gcongr
  have hu₁ : ContDiff ℝ (k+1) u := hu.smooth.of_le (by gcongr; norm_num)
  have hdu : ContDiff ℝ 2 (iteratedPartialDeriv is u) :=
    contDiff_iteratedPartialDeriv hu.smooth _ (by rwa [add_comm])
  have hs : ContDiff ℝ is.length (ν • coordLaplacian u) :=
    contDiff_const.smul (contDiff_coordLaplacian hu.smooth hi₂)
  have ht : ContDiff ℝ is.length (B v u) := contDiff_trAdv (hu := hv.smooth) hB hu₁ (by gcongr)
  have hff : ContDiff ℝ is.length F := hF.smooth.of_le (by gcongr)
  have ce : Continuous err :=
    (continuous_iteratedPartialDeriv_of_contDiff ht).sub
      ((contDiff_advect (hv.smooth.of_le zero_le) hdu (by norm_num)).continuous)
  have he : iteratedPartialDeriv is (ν • coordLaplacian u - B v u + F) =
      ν • coordLaplacian (iteratedPartialDeriv is u) - advect v
        (iteratedPartialDeriv is u) + (iteratedPartialDeriv is F - err) := by
    funext x
    rw [iteratedPartialDeriv_add_pi (f := _ - _) _ (hs.sub ht).contDiffAt hff.contDiffAt,
      iteratedPartialDeriv_sub_pi _ hs.contDiffAt ht.contDiffAt, iteratedPartialDeriv_const_smul_pi]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, err,
      iteratedPartialDeriv_coordLaplacian _ (hu.smooth.of_le hi₂).contDiffAt]
    abel
  rw [he]
  apply (rate_le hL hdu (hu.per.iteratedPartialDeriv _) (hv.smooth.of_le (le_add_self)) hv.per hg hν
    ((continuous_iteratedPartialDeriv_of_contDiff hff).sub ce)).trans
  have he₂ := comm_le hB hv.smooth hu₁ hp hi
  have h₃ := (perL2_sub_le _ (continuous_iteratedPartialDeriv_of_contDiff hff) ce).trans
    (add_le_add (hf is hi) he₂)
  have h₄ := mul_le_mul (hm is hi) h₃ (perL2_nonneg ..) ((perL2_nonneg ..).trans (hm is hi))
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (perL2_nonneg ..) (hm is hi) 2) (by positivity))
    (mul_le_mul_of_nonneg_left h₄ (by norm_num))).trans
  unfold price
  exact le_of_eq (by ring)

/-- Close a derivative budget from bounds on mixed products and source
conditional on the budget itself at a time. Concludes with a power of the
exponential of a low cost G; the exponent is uniform, given maximum
duration and a normalization D. -/
theorem budget_engine [CompleteSpace E] (hB : IsTransport B) (k : ℕ) (duration : ℝ)
    {D : ℝ} (hD : 1 ≤ D) :
    ∃ c : ℕ,
      ∀ {a b L R G A : ℝ} {ν : ℝ → ℝ} {v : ℝ → R3 → R3}
        {u F : ℝ → R3 → E},
        0 < L → b-a ≤ duration → 0 < R → 1 ≤ G →
        BRCOn ν (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ ν t) →
        CxRPer (k+1) L v (Icc a b) → CxPer (k+2) L u (Icc a b) →
        CxRPer k L F (Icc a b) →
        TransportEquation B ν v F u (Icc a b) →
        (∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ G) →
        Budget k L R (u a) A →
        (∀ t ∈ Icc a b, ∀ M ≥ A, Budget k L R (u t) M →
          PairCost k L R (v t) (u t) (D*G*M) ∧ Budget k L R (F t) (D*G*M)) →
        ∀ t ∈ Icc a b, Budget k L R (u t) (Real.exp G ^ c * A) := by
  obtain ⟨Z, hZ⟩ := hB
  have hp : 0 < price k Z := by unfold price; positivity
  refine ⟨⌈duration * price k Z * D⌉₊, ?_⟩
  intro a b L R G A ν v u F hL hd hR hG hn hn' hv hu hF h hg hi hb t ht
  classical
  let f t := ν t • coordLaplacian (u t) - B (v t) (u t) + F t
  have hf : CxRPer k L f (Icc a b) :=
    IsTransport.rhs (B := B) ⟨_, hZ⟩ hL hn hv (hu.cxRPer hL isCompact_Icc) hF le_rfl le_rfl
  let s := (Finset.range (k+1)).biUnion (pdLists 3)
  have mem i : i ∈ s ↔ i.length ≤ k := by simp [s, mem_pdLists]
  let y i t := perL2 L (iteratedPartialDeriv i (u t)) ^ 2
  let d i t := rate L (iteratedPartialDeriv i (u t)) (iteratedPartialDeriv i (f t))
  let r i := R ^ List.length (α := Fin 3) i
  have hr i : 0 < r i := pow_pos hR _
  have equiv (t : ℝ) {M} (hm : 0 ≤ M) :
      Budget k L R (u t) M ↔ ∀ i ∈ s, y i t ≤ (r i * M)^2 := by
    unfold Budget
    simp_rw [mem]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    exact (sq_le_sq₀ (perL2_nonneg ..) (mul_nonneg (hr i).le hm)).symm
  -- Pay for growth over this interval.
  have hA := hi.nonneg
  have hG0 := zero_lt_one.trans_le hG
  have hDG := le_mul_of_one_le_left hG0.le hD
  have hp' := mul_pos hp (hG0.trans_le hDG)
  suffices h : Budget k L R (u t) (Real.exp (price k Z * (D*G)*(t-a)) * A) by
    refine h.mono hR.le (mul_le_mul_of_nonneg_right ?_ hA)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      _ ≤ price k Z * (D*G) * duration :=
        mul_le_mul_of_nonneg_left ((sub_le_sub ht.2 le_rfl).trans hd) hp'.le
      _ = duration * price k Z * D * G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hG0.le
  -- Apply simultaneous comparison.
  refine (equiv t (by positivity)).mpr (barrier (d := d)
    (fun i _ => hr i) ?_ hA hp' ((equiv _ hA).mp hi) ?_ t ht)
  · intro i hi
    have hik : (i.length : ℕ∞ω) ≤ k := Nat.cast_le.mpr ((mem i).mp hi)
    have hik' : (i.length : ℕ∞ω) ≤ k+2 := hik.trans le_self_add
    have hd : BUCLin ℝ i.length (iteratedPartialDeriv i (E := E)) := .iteratedPartialDeriv ℝ i
    exact rate_deriv hL (HasDtR.lin h hL hd (hu.of_le hik') (hf.of_le hik))
      (hu.lin hL hd (by rw [zero_add]; exact hik'))
      (hf.lin hL hd (by rw [zero_add]; exact hik))
  · intro t ht M hM hmt i hi
    have hm := hA.trans hM
    have hw := (equiv t hm).mpr hmt
    obtain ⟨h₁, h₂⟩ := hb t ht M hM hw
    exact price_bound hZ hL (hn' t ht) (hG0.trans_le hDG)
      (hv.slice t ht) (hu.slice t ht) (hF.slice t ht)
      (fun x => (hg t ht x).trans hDG) hw h₁ h₂ ((mem _).mp hi)

end Vorticity.Chamber.Energy

end

end OAI.Analysis.IncompressibleFlow
