module

public import OAI.NumberTheory.Langlands.FiniteRS.Criterion

/-! # Dual equivariance and the functional equation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}

open Mirabolic (IsRS)
open scoped Matrix NNReal

variable [Analysis] [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}
variable {ψ : AddCharacter K} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

local notation "Mat" => Matrix (Fin m) (Fin d) K


omit [Analysis] in
lemma Tests.dual_rel (t : Tests ψ π τ W W' Φ) (hp : Good ψ π τ μ)
    {T : Mat → Mat} {b : ℝ≥0} (hb : b ≠ 0)
    (hT : MeasurePreserving T (matMeasure _ _ ψ.haar) (b • matMeasure _ _ ψ.haar))
    (u : MGL m K) {s c : ℂ} {f : MGL m K × Mat → ℂ}
    (e : ∀ x A, b • f (x,A) = c * dual W W' Φ s (x * u,T A)) :
    Rel (dualMeasure ψ μ d) f (dual W W' Φ s) c := by
  unfold dualMeasure
  let := hp.measure.sigmaFinite
  intro hf hg
  let g := dual W W' Φ s
  let ν : Measure Mat := matMeasure _ _ ψ.haar
  let G (A : Mat) := ∫ x, g (x,A) ∂μ
  have hG : Measurable (fun A => c * G A) :=
    measurable_const.mul (t.dual_slice_lc.comp (fun F => ∫ x, F s x ∂μ)).continuous.measurable
  rw [integral_prod_symm _ hf, integral_prod_symm _ hg]
  refine smul_right_injective ℂ hb ?_
  calc
    _ = ∫ A, c * G (T A) ∂ν := by
      dsimp only
      simp only [NNReal.smul_def] at e ⊢
      rw [← integral_smul]
      apply integral_congr_ae
      refine .of_forall (fun A => ?_)
      have h := hp.measure.right
        (((t.dual_lc s).comp_continuous (continuous_id.prodMk continuous_const)).continuous.measurable)
        (t.dual_inv hp.char s (T A)) u
      dsimp only
      rw [← integral_smul]
      simp_rw [e]
      rw [integral_const_mul]
      exact congrArg _ h.integral_eq

    _ = ∫ A, c * G A ∂(ν.map T) :=
      (integral_map hT.measurable.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by
      rw [show ν.map T = b • ν from hT.map_eq, integral_smul_nnreal_measure, integral_const_mul]


omit [Analysis] [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] in
lemma leftFactor_ne (d : ℕ) (u : MGL m K) : leftFactor d u ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (Real.toNNReal_pos.mpr (detNorm_pos _)).ne')

lemma Tests.diag_rel (t : Tests ψ π τ W W' Φ) (p : Good ψ π τ μ) (z : ℂ) (u : MGL m K) :
    Rel (dualMeasure ψ μ d)
      (dual (R W (ul d u)) (R W' u) (ψ.fourierVec (vecT Φ u)) z)
      (dual W W' (ψ.fourierVec Φ) z)
      (nu (d/2-z) u) := by
  refine (t.hat p.char).dual_rel p (leftFactor_ne d u⁻¹) (Jacobian.left _ _) u (fun x A => ?_)
  have l : u.val * ((u⁻¹).val * A) = A := by rw [← Matrix.mul_assoc]; simp
  have col := columnTest_ul x ((u⁻¹).val * A) u
  rw [l] at col
  have e : (u⁻¹).val *ᵥ columnTest x A = columnTest (x*u) ((u⁻¹).val * A) := by
    rw [col, Matrix.mulVec_mulVec]; simp
  have scalar : nu (-d) u⁻¹ * nu (-1) u = nu (d/2-z) u * nu (z-1+d/2) u := by
    rw [nu_neg, map_inv, inv_inv, ← nu_add, ← nu_add]
    congr 2; ring
  simp only [dual, R]
  rw [leftFactor_smul, hat_vecT p.char t.sb, e, pivot_ul, l, map_mul]
  linear_combination W (pivot x A * ul d u) * W' (x*u) *
    ψ.fourierVec Φ (columnTest (x*u) ((u⁻¹).val * A)) * nu (z-1+d/2) x * scalar


lemma Tests.tail_rel (t : Tests ψ π τ W W' Φ) (p : Good ψ π τ μ) (z : ℂ)
    {u} (hu : u ∈ unip d K) :
    Rel (dualMeasure ψ μ d)
      (dual (R W (block₂ m d rfl (1,u))) W' Φ z)
      (dual W W' Φ z) (ψ (simpleSum u)) := by
  refine t.dual_rel p (leftFactor_ne m u) (Jacobian.right _ _) 1 (fun x A => ?_)
  simp only [dual,R,mul_one]
  rw [leftFactor_smul,nu_unip _ hu, one_mul,pivot_tail,columnTest_tail _ _ hu,
    wh_block_left _ (Whittaker_isWhittaker t.hw) hu (Subgroup.one_mem _)]
  simp [mul_assoc]

lemma Tests.rad_rel (t : Tests ψ π τ W W' Φ) (p : Good ψ π τ μ) (z : ℂ)
    (Y : Mat) :
    Rel (dualMeasure ψ μ d)
      (dual (R W (rad₂ _ _ rfl Y)) W' (ψ.fourierVec Φ) z)
      (dual W W' (ψ.fourierVec (columnMod ψ Φ Y)) z) 1 := by
  have k : Tests ψ π τ W W' (columnMod ψ Φ Y) :=
    ⟨t.hw,t.hw',sb_modulate ψ t.sb _⟩
  refine (k.hat p.char).dual_rel p (T := (· + Y)) one_ne_zero
    (by rw [one_smul]; exact measurePreserving_add_right ..) 1 (fun x A => ?_)
  simp only [dual,R,mul_one,one_smul,one_mul,columnMod]
  rw [pivot_add, columnTest_add, fourier_modulate, sub_add_cancel]


lemma Good.dual_rs (p : Good ψ π τ μ) (L : wh ψ π) (M : wh ψ⁻¹ τ) :
    ∀ᶠ s in leftHalf, IsRS ψ rfl π τ (d/2-s)
      (fun v w Φ => dualZ ψ μ (whFn L v) (whFn M w) (ψ.fourierVec Φ) s) := by
  filter_upwards [p.dual_left] with s hs
  apply rs_continue leftHalf (dualMeasure ψ μ d) s
    (fun v w Φ => dual (whFn L v) (whFn M w) (ψ.fourierVec Φ))
  · intro Φ h v w
    have t := (testsFn L M h v w).hat p.char
    exact ⟨(hs t).reg,p.dual_left.mono fun _ e => e t,left_neBot⟩
  · intro z x
    exact trilin_wh _ _ _ _ (fun Φ => ψ.fourierVec Φ (columnTest x.1 x.2)) _
      (fun _ _ h h' => congrFun (hat_add p.char h h') _)
      (fun _ h c => congrFun (hat_smul p.char h c) _)
  · intro Φ h v w z g
    rw [whFn_ρ,whFn_ρ]
    exact (testsFn L M h v w).diag_rel p z g
  · intro Φ h v w z u hu
    rw [whFn_ρ]
    exact ((testsFn L M h v w).hat p.char).tail_rel p z hu
  · intro Φ h _ v w z A
    rw [whFn_ρ]
    exact (testsFn L M h v w).rad_rel p z A


lemma Good.exists_ratio (p : Good ψ π τ μ) :
    ∃ z : Mer, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      dualZ ψ μ W W' (ψ.fourierVec Φ) = z * primalZ μ W W' Φ := by
  obtain ⟨L,hL⟩ := p.left.exists_wh
  obtain ⟨M,hM⟩ := p.right.exists_wh
  have un := (cocount_tend (f := fun s => d/2-s) (by intro x y h; simpa using h)).eventually
    (Mirabolic.Uniqueness.rs rfl p.pos p.char p.left.small p.right.small p.left.exps p.right.exps)
  obtain ⟨_,_,F,h,e⟩ := p.test
  obtain ⟨v,rfl⟩ := p.left.model hL h.hw
  obtain ⟨w,rfl⟩ := p.right.model hM h.hw'
  let z := dualZ ψ μ (whFn L v) (whFn M w) (ψ.fourierVec F)
  refine ⟨z, fun W W' Φ t => ?_⟩
  obtain ⟨x,rfl⟩ := p.left.model hL t.hw
  obtain ⟨y,rfl⟩ := p.right.model hM t.hw'
  apply good_ext
  filter_upwards [un.filter_mono good_cocount,(p.primal_rs L M).filter_mono good_left,
    (p.dual_rs L M).filter_mono good_left,p.reg_left.filter_mono good_left,good_reg z]
    with s hs pr du r rz
  obtain ⟨c,hc⟩ := hs pr du ⟨F,h.sb,v,w,by rw [e]; simp⟩
  have eq : z s = c := by simpa [z,e] using hc h.sb v w
  rw [Mer.mul_apply rz (r t),eq]
  exact hc t.sb x y


omit [Analysis] [IsUltrametricDist K] [BorelSpace K] [LocalFld K] in
lemma Good.change (p : Good ψ π τ μ) {ν : Measure (MGL m K)} (hn : IsMeasure ν) :
    Good ψ π τ ν :=
  ⟨p.pos,p.left,p.right,hn⟩

lemma Good.change_measure (p : Good ψ π τ μ) {ν : Measure (MGL m K)} (hn : IsMeasure ν) :
    ∃ c : Mer, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      primalZ ν W W' Φ = c * primalZ μ W W' Φ ∧
      dualZ ψ ν W W' Φ = c * dualZ ψ μ W W' Φ := by
  let := p.measure.sigmaFinite
  let := hn.sigmaFinite
  obtain ⟨c,_,h⟩ := hn.compare p.measure
  have hi (f : MGL m K → ℂ) (hf : Continuous f) (hw : LeftInv f) :
      ∫ g, f g ∂ν = ((c:ℝ):ℂ) * ∫ g, f g ∂μ := by
    rw [(h f hf.measurable hw).integral_eq]
    simp only [NNReal.smul_def,Complex.real_smul,integral_const_mul]
  refine ⟨Mer.const ((c:ℝ):ℂ), fun W W' Φ t => ⟨?_,?_⟩⟩
  · apply mer_ext right_neBot
    filter_upwards [(p.change hn).primal_right,p.primal_right] with s v w
    rw [Mer.const_mul_apply,(v t).eq,(w t).eq]
    exact hi _ (t.primal_lc s).continuous (t.primal_inv s)

  · apply mer_ext left_neBot
    filter_upwards [(p.change hn).dual_left,p.dual_left] with s v w
    rw [Mer.const_mul_apply,(v t).eq,(w t).eq]
    unfold dualMeasure
    rw [integral_prod_symm _ (v t).integrable,integral_prod_symm _ (w t).integrable,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun A =>
      hi _ ((t.dual_lc s).continuous.comp (continuous_id.prodMk continuous_const))
        (t.dual_inv p.char _ A))

/-- Ratio, **including** the central sign. -/
def ratio (ψ : AddCharacter K) (π : SmRep (MGL (m+d) K)) (τ : SmRep (MGL m K)) : Mer :=
  Classical.epsilon fun z => ∀ ⦃μ : Measure (MGL m K)⦄, IsMeasure μ →
    ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      dualZ ψ μ W W' (ψ.fourierVec Φ) = z * primalZ μ W W' Φ

lemma Good.fe (p : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ) :
    dualZ ψ μ W W' (ψ.fourierVec Φ) = ratio ψ π τ * primalZ μ W W' Φ := by
  unfold ratio
  obtain ⟨z,hz⟩ := p.exists_ratio
  suffices ∃ z : Mer, ∀ ⦃ν : Measure (MGL m K)⦄, IsMeasure ν →
      ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
        dualZ ψ ν W W' (ψ.fourierVec Φ) = z * primalZ ν W W' Φ from
    Classical.epsilon_spec this p.measure t
  refine ⟨z,?_⟩
  intro ν hn f g F h
  obtain ⟨c,hc⟩ := p.change_measure hn
  rw [(hc (h.hat p.char)).2,hz h,(hc h).1,mul_left_comm]


lemma Good.fe_value (p : Good ψ π τ μ) :
    ∀ᶠ s in leftHalf, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      ∫ x, dual W W' (ψ.fourierVec Φ) s x ∂(dualMeasure ψ μ d) =
        ratio ψ π τ s * primalZ μ W W' Φ s := by
  obtain ⟨_,_,_,h,e⟩ := p.test
  filter_upwards [p.dual_left,p.reg_left] with s v r W W' Φ t
  have rz := (v (h.hat p.char)).reg
  rw [p.fe h,e,mul_one] at rz
  rw [← (v (t.hat p.char)).eq,p.fe t,Mer.mul_apply rz (r t)]

lemma Good.ratio_rat (p : Good ψ π τ μ) : ratio ψ π τ ∈ rational (resCard K) := by
  obtain ⟨_,_,_,h,e⟩ := p.test
  have hr := p.dual_rat (h.hat p.char)
  rwa [p.fe h,e,mul_one] at hr

end OAI.NumberTheory.Langlands.FiniteRS
