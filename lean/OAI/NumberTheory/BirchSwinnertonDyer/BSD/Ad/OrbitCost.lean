module
public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost.Boost
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Lipschitz control for matrix actions from elementary matrices. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

public section
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator NNReal Topology

variable {K : Type*} [RCLike K] {ι : Type*} [Fintype ι] [DecidableEq ι]

structure ElementaryCost (c : Matrix ι ι K → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  one : c 1 ≤ 0
  mul : ∀ g h, IsUnit g → IsUnit h → c (g*h) ≤ c g + c h
  single : ∀ i j z, ‖z‖ ≤ 1/2 → c (1 + Matrix.single i j z) ≤ B * ‖z‖

section
variable {κ : Type*} [Fintype κ]

omit [DecidableEq ι] in
theorem entry_le_op (A : Matrix ι κ K) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  change ‖A i j‖₊ ≤ ‖A‖₊
  rw [linfty_opNNNorm_def]
  calc
    ‖A i j‖₊ ≤ ∑ l, ‖A i l‖₊ :=
      Finset.single_le_sum (f:=fun l => ‖A i l‖₊) (fun _ _ => zero_le) (Finset.mem_univ _)
    _ ≤ _ := Finset.le_sup (f:=fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ _)

theorem op_single [DecidableEq κ] (i : ι) (j : κ) (x : K) :
    ‖Matrix.single i j x‖ = ‖x‖ := by
  apply le_antisymm
  · change ‖Matrix.single i j x‖₊ ≤ ‖x‖₊
    rw [linfty_opNNNorm_def]
    refine Finset.sup_le fun k _ => ?_
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · by_cases h : i=k <;> simp [h]
    · intro l _ h
      simp [h.symm]
  · simpa using entry_le_op (Matrix.single i j x) i j

end

theorem unit_add_single (i j : ι) (x : K) (hx : ‖x‖ ≤ 1/2) :
    IsUnit (1 + Matrix.single i j x) := by
  rw [← sub_neg_eq_add]
  exact (Units.oneSub _ (by rw [norm_neg, op_single]; linarith)).isUnit

private theorem chart_partial (s : Finset (ι×ι)) :
    ∃ (f : Matrix ι ι K → Matrix ι ι K) (d : Matrix ι ι K →L[K] Matrix ι ι K),
      f 0 = 1 ∧ HasStrictFDerivAt f d 0 ∧
      (∀ x i j, d x i j = if (i,j) ∈ s then x i j else 0) ∧
      (∀ x, ‖x‖ ≤ 1/2 → IsUnit (f x) ∧
        ∀ c B, ElementaryCost c B → c (f x) ≤ s.card * B * ‖x‖) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, 0, rfl, hasStrictFDerivAt_const _ _, by simp,
      fun _ _ => ⟨isUnit_one, fun _ _ h => ?_⟩⟩
    simpa using h.one
  | @insert p s hp ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨f,d,h0,hf,hd,h⟩ := ih
    let e : Matrix ι ι K →L[K] Matrix ι ι K := LinearMap.toContinuousLinearMap
      { toFun := fun x => Matrix.single i j (x i j)
        map_add' := fun _ _ => Matrix.single_add _ _ _ _
        map_smul' := fun a x => (Matrix.smul_single a i j (x i j)).symm }
    refine ⟨fun x => (1 + e x) * f x, d+e, by simp [h0], ?_, ?_, ?_⟩
    · simpa [h0] using! (e.hasStrictFDerivAt.const_add 1).mul' hf
    · intro x k l
      rw [_root_.add_apply, Matrix.add_apply, hd]
      change _ + Matrix.single i j (x i j) k l = _
      rw [Matrix.single_apply]
      by_cases hkl : (k,l) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkl
        simp [hp]
      · have ne : ¬(i=k ∧ j=l) := by rintro ⟨rfl,rfl⟩; exact hkl rfl
        simp only [_root_.ite_eq_right ne, add_zero, Finset.mem_insert, hkl, false_or]
    · intro x hx
      have hl := entry_le_op x i j
      have hu : IsUnit (1 + e x) := unit_add_single i j (x i j) (hl.trans hx)
      refine ⟨hu.mul (h x hx).1, fun c B hc => (hc.mul _ _ hu (h x hx).1).trans ?_⟩
      have he : c (1 + e x) ≤ B * ‖x‖ :=
        (hc.single i j (x i j) (hl.trans hx)).trans
          (mul_le_mul_of_nonneg_left hl hc.nonneg)
      refine (add_le_add he ((h x hx).2 c B hc)).trans_eq ?_
      rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
      ring

variable (K ι) in
/-- Quantitative Lipschitz bound near identity. Uniform over all cost functions. -/
theorem elementary_bound_eventually :
    ∀ᶠ g : Matrix ι ι K in 𝓝 1, IsUnit g ∧
      ∀ c B, ElementaryCost c B → c g ≤ 2 * (Fintype.card ι : ℝ)^2 * B * ‖g-1‖ := by
  obtain ⟨f,d,h0,hf,hd,h⟩ := chart_partial (K:=K) (ι:=ι) Finset.univ
  have e : d = ContinuousLinearMap.id K _ := by
    apply ContinuousLinearMap.ext
    intro x; ext i j; simp [hd]
  subst d
  have he : Filter.map f (𝓝 0) = 𝓝 (f 0) := hf.map_nhds_eq_of_surj (by simp)
  rw [h0] at he
  rw [← he, eventually_map]
  have hevent : ∀ᶠ x : Matrix ι ι K in 𝓝 0, ‖x‖ ≤ 1/2 :=
    Metric.eventually_nhds_iff.mpr ⟨_, one_half_pos, fun x hx => (by simpa using hx.le)⟩
  filter_upwards [hevent, hf.hasFDerivAt.isLittleO.bound one_half_pos] with x hx herr
  change ‖f x - f 0 - (x-0)‖ ≤ 1/2 * ‖x-0‖ at herr
  rw [h0, sub_zero] at herr
  have hle : ‖x‖ ≤ 2 * ‖f x-1‖ := by
    have ht := norm_sub_le (f x-1) (f x-1-x)
    rw [sub_sub_cancel] at ht
    linarith
  refine ⟨(h x hx).1, fun c B hc => ((h x hx).2 c B hc).trans ?_⟩
  have := hc.nonneg
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  ring

variable {c : Matrix ι ι K → ℝ} {B : ℝ}
  {Y : Type*} [PseudoMetricSpace Y] {F : Matrix ι ι K → Y}

theorem ElementaryCost.local_bound (hc : ElementaryCost c B)
    (hf : ∀ g h, IsUnit g → IsUnit h → dist (F (g*h)) (F g) ≤ c h)
    (x : Matrix ι ι K) (hx : IsUnit x) :
    ∃ t ∈ 𝓝 x, ∀ y ∈ t, ∀ z ∈ t, dist (F y) (F z) ≤
      (2 * (Fintype.card ι : ℝ)^2 * B * (‖x⁻¹‖+1)) * dist y z := by
  have xd := x.isUnit_iff_isUnit_det.mp hx
  have hi : Tendsto (fun a : _ × Matrix ι ι K => a.1⁻¹) (𝓝 x ×ˢ 𝓝 x) (𝓝 x⁻¹) :=
    (continuousAt_matrix_inv x (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ xd.ne_zero)
      ).tendsto.comp tendsto_fst
  have hr := hi.mul tendsto_snd
  rw [nonsing_inv_mul _ xd] at hr
  have hu : ∀ᶠ a : _ × _ in 𝓝 x ×ˢ 𝓝 x, IsUnit a.1 :=
    tendsto_fst.eventually (Units.isOpen.eventually_mem hx)
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp
    (hu.and ((hr.eventually (elementary_bound_eventually K ι)).and
      (hi.norm.eventually (gt_mem_nhds (show ‖x⁻¹‖ < ‖x⁻¹‖+1 by linarith)))))
  dsimp only at h
  refine ⟨{a | p a ∧ q a}, hp.and hq, fun y hy z hz => ?_⟩
  obtain ⟨hz1, ⟨hz2, hzy⟩, hi'⟩ := h hz.1 hy.2
  have zd := z.isUnit_iff_isUnit_det.mp hz1
  have hc' := (hf z _ hz1 hz2).trans (hzy c B hc)
  rw [← mul_assoc, mul_nonsing_inv _ zd, one_mul] at hc'
  refine hc'.trans ?_
  have hb := hc.nonneg
  rw [mul_assoc _ (‖x⁻¹‖+1), dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show z⁻¹*y-1=z⁻¹*(y-z) by rw [mul_sub, nonsing_inv_mul _ zd]]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi'.le (norm_nonneg _))

theorem ElementaryCost.locallyLipschitzOn (hc : ElementaryCost c B)
    (hf : ∀ g h, IsUnit g → IsUnit h → dist (F (g*h)) (F g) ≤ c h) :
    LocallyLipschitzOn {g | IsUnit g} F := by
  intro x hx
  obtain ⟨t,ht,h⟩ := hc.local_bound hf x hx
  have hb := hc.nonneg
  exact ⟨⟨_, by positivity⟩, t, mem_nhdsWithin_of_mem_nhds ht, lipschitzOnWith_iff_dist_le_mul.mpr h⟩

end
end
end BSD.Ad

/-! Analytic frame and Lipschitz bounds. -/

namespace BSD.Ad.Boost

public section
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator UpperHalfPlane ComplexConjugate Topology NNReal

open Complex (I)

private def mCLM : ℂ × ℂ →L[ℝ] M := LinearMap.toContinuousLinearMap
  { toFun := fun x => m x.1 x.2
    map_add' := by
      intro x y
      ext i j : 2; fin_cases i <;> fin_cases j <;> simp [m]
    map_smul' := by
      intro a x
      ext i j : 2; fin_cases i <;> fin_cases j <;> simp [m] }

private theorem ne_I : I+I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero

theorem smooth_frame : ContDiffAt ℝ 1 frame I := by
  have hc : ContDiffAt ℂ 1 cay I :=
    (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) ne_I
  replace hc := hc.restrict_scalars ℝ
  have hd : ContDiffAt ℝ 1 denom I :=
    ((contDiffAt_const.sub (hc.norm_sq ℝ)).sqrt (by simp)).inv (by simp)
  have hd' : ContDiffAt ℝ 1 (fun z => (denom z:ℂ)) I :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd
  exact mCLM.contDiff.contDiffAt.comp _ (hd'.prodMk (hc.mul hd'))

theorem cay_deriv : HasDerivAt cay (I/2) I := by
  have h := ((hasDerivAt_id I).const_sub I).div ((hasDerivAt_id I).const_add I) ne_I
  simp only [id_eq, sub_self, zero_mul, sub_zero, ← two_mul, mul_pow, Complex.I_sq] at h
  rw [show I / 2 = -1 * (2 * I) / (2 ^ 2 * -1) by ring]
  exact h

theorem fderiv_frame (v : ℂ) :
    fderiv ℝ frame I v = m 0 (v * (I/2)) := by
  have hc := cay_deriv.hasFDerivAt.restrictScalars ℝ
  have hd : HasFDerivAt denom (0 : ℂ →L[ℝ] ℝ) I := by
    have hsq := ((hc.norm_sq).const_sub 1).sqrt (by simp)
    simpa using! (hasDerivAt_inv (by simp)).comp_hasFDerivAt _ hsq
  have hd' : HasFDerivAt (fun z => (denom z:ℂ)) (0 : ℂ →L[ℝ] ℂ) I := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp _ hd
  have h := mCLM.hasFDerivAt.comp _ (hd'.prodMk (hc.mul hd'))
  change HasFDerivAt frame _ I at h
  rw [h.fderiv]
  simp [denom]
  rfl

variable {p : ℂ} {t : ℝ} {c : M → ℝ} {B : ℝ}

theorem norm_boost_near (hp : ‖p‖=1) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ‖boost p t - 1‖ ≤ 2*t := by
  have hc : ‖(Real.cosh t : ℂ)-1‖ = Real.cosh t-1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh t))]
  have h : Real.exp t ≤ 1+2*t := by
    apply (Real.exp_bound_div_one_sub_of_interval ht (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0<1-t)]
    nlinarith
  rw [← Real.cosh_add_sinh] at h
  change ‖boost p t - 1‖₊ ≤ (⟨2*t, by positivity⟩:ℝ≥0)
  rw [linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_
  rw [Fin.sum_univ_two, NNReal.coe_add, coe_nnnorm, coe_nnnorm]
  change _ ≤ 2*t
  fin_cases i <;> simp [boost,m,-map_mul,-Complex.ofReal_cosh,-Complex.ofReal_sinh,hc,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht),hp] <;> linarith

theorem cost_boost (hc : ElementaryCost c B) (hp : ‖p‖=1) (ht : 0 ≤ t) :
    c (boost p t) ≤ 16 * B * t := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (elementary_bound_eventually ℂ (Fin 2))
  have hr : 0 < min (ε/2) (1/2) := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (t / (min (ε/2) (1/2)))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let s := t / n
  have hseq : s < min (ε/2) (1/2) := by
    rwa [show s=t/n from rfl, div_lt_iff₀ hn', mul_comm, ← div_lt_iff₀ hr]
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hseq
  have hsmall := norm_boost_near hp (by unfold s; positivity) hs₂.le
  have he : dist (boost p s) 1 < ε := by rw [dist_eq_norm]; linarith
  have hb : c (boost p s) ≤ 16 * B * s := by
    have := hc.nonneg
    refine ((h he).2 c B hc).trans ((mul_le_mul_of_nonneg_left hsmall ?_).trans_eq ?_)
    · positivity
    · rw [Fintype.card_fin]
      push_cast
      ring
  suffices ∀ k : ℕ, c (boost p (k*s)) ≤ 16 * B * (k*s) by
    simpa [s, mul_div_cancel₀ t hn'.ne'] using this n
  intro k
  induction k with
  | zero => simpa using hc.one
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, boost_add hp, mul_add]
    exact (hc.mul _ _ (isUnit_boost hp _) (isUnit_boost hp _)).trans (add_le_add ih hb)

theorem cost_frame (hc : ElementaryCost c B) (z : ℍ) :
    c (frame z) ≤ 8 * B * dist z UpperHalfPlane.I := by
  obtain ⟨p,hp,e⟩ := frame_boost z
  rw [e]
  exact (cost_boost hc hp (by positivity)).trans_eq (by ring)

end
end
end BSD.Ad.Boost

end OAI.NumberTheory.BirchSwinnertonDyer
