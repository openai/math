module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # Spin splitting and projection -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

namespace SpinRep
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : SpinRep E)
  {c : ℂ} {u : Q} {f g : Q → E}

/-! ### Coordinates and weights -/

lemma coord_smul (i : Bool) (c : ℂ) (u : Q) : coord i (c • u) = c * coord i u := by
  cases i <;> rfl

lemma bump_smul (i : Bool) (hc : c ≠ 0) (u : Q) : bump i (c • u) = bump i u := by
  rw [bump, coord_smul, qsq_smul, map_mul, mul_div_mul_left _ _ (Complex.normSq_pos.mpr hc).ne']
  rfl

lemma weight_smul (i : Bool) (hc : c ≠ 0) (u : Q) : weight i (c • u) = weight i u := by
  simp only [weight, bump_smul _ hc]

lemma gauge_smul (i : Bool) (hc : c ≠ 0) (u : Q) : gauge i (c • u) = c * gauge i u := by
  rw [gauge, gauge, qsq_smul, coord_smul, map_mul,
    mul_div_mul_left _ _ (Complex.normSq_pos.mpr hc).ne', mul_smul_comm]

private lemma bump_pos (hu : u ≠ 0) : 0 < bump false u ^ 2 + bump true u ^ 2 := by
  let r (i) := Complex.normSq (coord i u) / qsq u
  have rs : r false + r true = 1 := by
    unfold r
    rw [← add_div]
    exact div_self (qsq_pos hu).ne'
  have hp (i) (h : 1/4 < r i) : 0 < bump i u ^ 2 :=
    pow_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr h)) _
  by_cases h : 1/4 < r false
  · exact add_pos_of_pos_of_nonneg (hp _ h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hp true (by linarith))

lemma weight_sq (hu : u ≠ 0) : weight false u ^ 2 + weight true u ^ 2 = 1 := by
  simp only [weight, div_pow, Real.sq_sqrt (bump_pos hu).le]
  rw [← add_div, div_self (bump_pos hu).ne']

lemma cd_coord (i : Bool) : ContDiff ℝ ∞ (coord i) := by
  cases i
  · exact contDiff_fst
  · exact contDiff_snd

private lemma cd_ratio (i : Bool) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => Complex.normSq (coord i u) / qsq u) u :=
  (spinContDiff_normSq.comp (cd_coord i)).contDiffAt.div
    contDiff_qsq.contDiffAt (qsq_pos hu).ne'

lemma cd_weight (i : Bool) (hu : u ≠ 0) : ContDiffAt ℝ ∞ (weight i) u := by
  have hb (i) : ContDiffAt ℝ ∞ (bump i) u :=
    expNegInvGlue.contDiff.contDiffAt.comp u ((cd_ratio i hu).sub
      (contDiffAt_const (c := (1/4 : ℝ))))
  have hp := bump_pos hu
  exact (hb i).div ((((hb false).pow 2).add ((hb true).pow 2)).sqrt hp.ne')
    (Real.sqrt_pos.2 hp).ne'

variable {i : Bool}

lemma eventually_weight_zero (hu : u ≠ 0) (hi : coord i u = 0) :
    ∀ᶠ v in 𝓝 u, weight i v = 0 := by
  have h : Complex.normSq (coord i u) / qsq u < 1/4 := by rw [hi,map_zero,zero_div]; norm_num
  filter_upwards [(cd_ratio i hu).continuousAt.eventually (gt_mem_nhds h)]
    with v (hv : Complex.normSq (coord i v) / qsq v < 1/4)
  rw [weight, bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hv.le), zero_div]

lemma cd_gauge (hu : u ≠ 0) (hi : coord i u ≠ 0) : ContDiffAt ℝ ∞ (gauge i) u := by
  have hp := Complex.normSq_pos.mpr hi
  have hr := contDiff_qsq.contDiffAt.div (spinContDiff_normSq.comp
    (cd_coord i)).contDiffAt hp.ne'
  exact (hr.sqrt (div_pos (qsq_pos hu) hp).ne').smul (cd_coord i).contDiffAt

lemma gauge_spec (hu : u ≠ 0) (hi : coord i u ≠ 0) :
    gauge i u ≠ 0 ∧ qsq ((gauge i u)⁻¹ • u) = 1 := by
  have hp := Complex.normSq_pos.mpr hi
  have hq : Complex.normSq (gauge i u) = qsq u := by
    rw [gauge, Complex.real_smul, map_mul, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (div_pos (qsq_pos hu) hp).le, div_mul_cancel₀ _ hp.ne']
  exact ⟨Complex.normSq_pos.mp (hq ▸ qsq_pos hu),
    by rw [qsq_smul, map_inv₀, hq, qsq_inv_mul hu]⟩

lemma weight_spec (hu : u ≠ 0) (hw : weight i u ≠ 0) :
    gauge i u ≠ 0 ∧ qsq ((gauge i u)⁻¹ • u) = 1 :=
  gauge_spec hu fun h => hw (eventually_weight_zero hu h).self_of_nhds

lemma local_gauge (i : Bool) (hu : u ≠ 0) :
    ∃ g : Q → ℂ, ContDiffAt ℝ ∞ g u ∧ ∀ᶠ v in 𝓝 u,
      g v ≠ 0 ∧ qsq ((g v)⁻¹ • v) = 1 ∧ (weight i v = 0 ∨ gauge i v = g v) := by
  obtain ⟨j,hj,h⟩ : ∃ j, coord j u ≠ 0 ∧ ∀ᶠ v in 𝓝 u, weight i v = 0 ∨ i = j := by
    by_cases hi : coord i u = 0
    · obtain ⟨j,hj⟩ : ∃ j, coord j u ≠ 0 := by
        by_contra! h
        exact hu (Prod.ext (h false) (h true))
      exact ⟨j,hj,(eventually_weight_zero hu hi).mono (fun _ => Or.inl)⟩
    · exact ⟨i,hi,.of_forall (fun _ => Or.inr rfl)⟩
  refine ⟨gauge j, cd_gauge hu hj, ?_⟩
  filter_upwards [eventually_ne_nhds hu, (cd_coord j).continuous.continuousAt.eventually_ne hj, h]
    with v hv hjv he
  exact ⟨(gauge_spec hv hjv).1, (gauge_spec hv hjv).2, he.imp_right (by rintro rfl; rfl)⟩

/-! ### Splitting -/

private lemma column_row_cd (i : Bool) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (R.column i) u ∧ ContDiffAt ℝ ∞ (R.row i) u := by
  obtain ⟨g,hg,he⟩ := local_gauge i hu
  have hn := he.self_of_nhds.1
  constructor
  · apply ((cd_weight i hu).smul ((R.cd _ hn).comp u hg)).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    change R.column i v = weight i v • R.act (g v)
    rcases hv.2.2 with h|h <;> simp [column,h]
  · apply ((cd_weight i hu).smul ((R.cd _ (inv_ne_zero hn)).comp u
      (hg.fun_inv hn))).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    change R.row i v = weight i v • R.act ((g v)⁻¹)
    rcases hv.2.2 with h|h <;> simp [row,h]

lemma T_apply (u : Q) (x : E × E) :
    R.T u x = R.column false u x.1 + R.column true u x.2 := rfl

lemma S_apply (u : Q) (y : E) : R.S u y = (R.row false u y, R.row true u y) := rfl

lemma contDiffAt_T (hu : u ≠ 0) : ContDiffAt ℝ ∞ R.T u := by
  unfold T
  exact ((R.column_row_cd false hu).1.clm_comp contDiffAt_const).add
    ((R.column_row_cd true hu).1.clm_comp contDiffAt_const)

lemma contDiffAt_S (hu : u ≠ 0) : ContDiffAt ℝ ∞ R.S u := by
  exact (ContinuousLinearMap.prodL ℝ).contDiff.contDiffAt.comp u
    ((R.column_row_cd false hu).2.prodMk (R.column_row_cd true hu).2)

lemma T_smul (hc : c ≠ 0) (hu : u ≠ 0) (x : E × E) :
    R.T (c • u) x = R.act c (R.T u x) := by
  have h (i) (y : E) : R.column i (c • u) y = R.act c (R.column i u y) := by
    simp only [column, weight_smul _ hc, gauge_smul _ hc, smul_apply, map_smul]
    by_cases hw : weight i u = 0
    · simp [hw]
    · rw [R.mul hc (weight_spec hu hw).1]
  rw [T_apply, T_apply, map_add, h, h]

lemma S_smul (hc : c ≠ 0) (hu : u ≠ 0) (y : E) :
    R.S (c • u) (R.act c y) = R.S u y := by
  have h (i) : R.row i (c • u) (R.act c y) = R.row i u y := by
    simp only [row, weight_smul _ hc, gauge_smul _ hc, smul_apply]
    by_cases hw : weight i u = 0
    · simp [hw]
    · rw [← R.mul (inv_ne_zero (mul_ne_zero hc (weight_spec hu hw).1)) hc,
        mul_inv_rev, inv_mul_cancel_right₀ hc]
  rw [S_apply, S_apply, h, h]

lemma T_S (hu : u ≠ 0) (y : E) : R.T u (R.S u y) = y := by
  have h (i) : R.column i u (R.row i u y) = weight i u ^ 2 • y := by
    simp only [column, row, smul_apply, map_smul, smul_smul, sq]
    by_cases hw : weight i u = 0
    · simp [hw]
    · have hn := (weight_spec hu hw).1
      rw [← R.mul hn (inv_ne_zero hn), mul_inv_cancel₀ hn, R.one]
  rw [T_apply, S_apply]
  dsimp only
  rw [h, h, ← add_smul, weight_sq hu, one_smul]

/-! ### Projection -/

lemma proj_smul (hc : c ≠ 0) (hu : u ≠ 0) (f : Q → E) :
    R.proj f (c • u) = R.act c (R.proj f u) := by
  have h (i) : R.sample i f (c • u) = R.act c (R.sample i f u) := by
    simp only [sample, weight_smul _ hc, gauge_smul _ hc, map_smul]
    by_cases hw : weight i u = 0
    · simp [hw]
    · rw [R.mul hc (weight_spec hu hw).1, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hc]
  rw [proj, proj, h, h, map_add]

lemma proj_eq (hu : u ≠ 0) {y : E}
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 → f (c • u) = R.act c y) :
    R.proj f u = y := by
  have hs (i) : R.sample i f u = weight i u ^ 2 • y := by
    by_cases hw : weight i u = 0
    · simp [sample, hw]
    obtain ⟨hn,hq⟩ := weight_spec hu hw
    rw [sample, h _ (inv_ne_zero hn) hq, ← R.mul hn (inv_ne_zero hn), mul_inv_cancel₀ hn, R.one]
  rw [proj, hs, hs, ← add_smul, weight_sq hu, one_smul]

lemma proj_congr (hu : u ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 → f (c • u) = g (c • u)) :
    R.proj f u = R.proj g u := by
  have hs (i) : R.sample i f u = R.sample i g u := by
    by_cases hw : weight i u = 0
    · simp [sample, hw]
    obtain ⟨hn,hq⟩ := weight_spec hu hw
    rw [sample, sample, h _ (inv_ne_zero hn) hq]
  rw [proj, proj, hs, hs]

lemma proj_local (hu : u ≠ 0) :
    ∃ w : Q → ℝ, ∃ c₀ c₁ : Q → ℂ,
      ContDiffAt ℝ ∞ w u ∧ ContDiffAt ℝ ∞ c₀ u ∧ ContDiffAt ℝ ∞ c₁ u ∧
      ∀ᶠ v in 𝓝 u,
        (c₀ v ≠ 0 ∧ qsq (c₀ v • v) = 1) ∧
        (c₁ v ≠ 0 ∧ qsq (c₁ v • v) = 1) ∧
        ∀ f, R.proj f v =
          w v • R.act ((c₀ v)⁻¹) (f (c₀ v • v)) +
          (1 - w v) • R.act ((c₁ v)⁻¹) (f (c₁ v • v)) := by
  have hs (i : Bool) :
      ∃ c : Q → ℂ, ContDiffAt ℝ ∞ c u ∧ ∀ᶠ v in 𝓝 u,
        (c v ≠ 0 ∧ qsq (c v • v) = 1) ∧ ∀ f, R.sample i f v =
          weight i v ^ 2 • R.act ((c v)⁻¹) (f (c v • v)) := by
    obtain ⟨g,hg,he⟩ := local_gauge i hu
    refine ⟨_, hg.fun_inv he.self_of_nhds.1, ?_⟩
    filter_upwards [he] with v hv
    refine ⟨⟨inv_ne_zero hv.1,hv.2.1⟩,fun f => ?_⟩
    rcases hv.2.2 with h|h <;> simp [sample,h]
  obtain ⟨c₀,h₀,e₀⟩ := hs false
  obtain ⟨c₁,h₁,e₁⟩ := hs true
  refine ⟨fun v => weight false v ^ 2, c₀, c₁, (cd_weight false hu).pow 2, h₀, h₁, ?_⟩
  filter_upwards [eventually_ne_nhds hu,e₀,e₁] with v hv v₀ v₁
  refine ⟨v₀.1,v₁.1,fun f => ?_⟩
  rw [proj, v₀.2, v₁.2, ← weight_sq hv, add_sub_cancel_left]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P} {m : ℕ∞ω}

lemma tendsCAt_proj {ι : Type*} {l : Filter ι} {f : ι → P → Q → E} {g : P → Q → E}
    (hu : u ≠ 0) (hm : m ≤ ∞)
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 →
      TendsCAt m l (fun i => Function.uncurry (f i)) (Function.uncurry g) (x, c • u)) :
    TendsCAt m l (fun i p => R.proj (f i p.1) p.2) (fun p => R.proj (g p.1) p.2) (x,u) := by
  obtain ⟨w,c₀,c₁,hw,h₀,h₁,he⟩ := R.proj_local hu
  have hs {w : Q → ℝ} {c : Q → ℂ} (hw : ContDiffAt ℝ ∞ w u) (hc : ContDiffAt ℝ ∞ c u)
      (hc' : c u ≠ 0 ∧ qsq (c u • u) = 1) :
      TendsCAt m l
        (fun i p => w p.2 • R.act ((c p.2)⁻¹) (f i p.1 (c p.2 • p.2)))
        (fun p => w p.2 • R.act ((c p.2)⁻¹) (g p.1 (c p.2 • p.2))) (x,u) := by
    have a := (hc.of_le hm).comp (x,u) contDiffAt_snd
    have b := ((R.cd _ (inv_ne_zero hc'.1)).of_le hm).comp (x,u) (a.fun_inv hc'.1)
    have d := (contDiffAt_fst.prodMk (a.smul contDiffAt_snd)).tendsCAt.andThen
      (h _ hc'.1 hc'.2)
    exact ((hw.of_le hm).comp (x,u) contDiffAt_snd).tendsCAt.smul (b.tendsCAt.clm_apply d)
  apply ((hs hw h₀ he.self_of_nhds.1).add
    (hs ((contDiffAt_const (c := (1:ℝ))).sub hw) h₁ he.self_of_nhds.2.1)).congr
  · exact (tendsto_snd.eventually ((continuous_snd.tendsto (x,u)).eventually he)).mono
      (fun _ hp => (hp.2.2 _).symm)
  · exact ((continuous_snd.tendsto (x,u)).eventually he).mono (fun _ hp => (hp.2.2 _).symm)

lemma contDiffAt_proj {f : P → Q → E} (hu : u ≠ 0) (hm : m ≤ ∞)
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 →
      ContDiffAt ℝ m (Function.uncurry f) (x, c • u)) :
    ContDiffAt ℝ m (fun p : P × Q => R.proj (f p.1) p.2) (x,u) := by
  exact (R.tendsCAt_proj (l := (⊥ : Filter Unit)) (f := fun _ => f) hu hm
    (fun c h₁ h₂ => (h c h₁ h₂).tendsCAt)).contDiffAt

lemma fderiv_proj_param {f : P → Q → E} (hu : u ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 →
      DifferentiableAt ℝ (fun y => f y (c • u)) x) (v : P) :
    fderiv ℝ (fun y => R.proj (f y) u) x v =
      R.proj (fun u => fderiv ℝ (fun y => f y u) x v) u := by
  obtain ⟨w,c₀,c₁,_,_,_,he⟩ := R.proj_local hu
  obtain ⟨h₀,h₁,eq⟩ := he.self_of_nhds
  let L := w u • R.act ((c₀ u)⁻¹)
  let M := (1 - w u) • R.act ((c₁ u)⁻¹)
  have a := L.hasFDerivAt.comp x (h _ h₀.1 h₀.2).hasFDerivAt
  have b := M.hasFDerivAt.comp x (h _ h₁.1 h₁.2).hasFDerivAt
  rw [funext (fun y => eq (f y)), eq]
  exact DFunLike.congr_fun (a.add b).fderiv v

lemma fderiv_proj {f : P × Q → E} (hu : u ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → qsq (c • u) = 1 → ContDiffAt ℝ 1 f (x, c • u)) (v : P) :
    fderiv ℝ (fun p => R.proj (fun u => f (p.1,u)) p.2) (x,u) (v,0) =
      R.proj (fun u => fderiv ℝ f (x,u) (v,0)) u := by
  have hp := (R.contDiffAt_proj (f := fun y u => f (y,u)) hu
    (m := 1) (by simp) h).differentiableAt one_ne_zero
  have hs (c) (hc : c ≠ 0) (hq : qsq (c • u) = 1) :=
    (h c hc hq).differentiableAt one_ne_zero
  refine (DFunLike.congr_fun (fderiv_slice1 hp) v).symm.trans ?_
  refine (R.fderiv_proj_param (f := fun y u => f (y,u)) hu (fun c hc hq =>
    (hs c hc hq).comp x (differentiableAt_id.prodMk (differentiableAt_const (c • u)))) v).trans ?_
  exact R.proj_congr hu (fun c hc hq => DFunLike.congr_fun (fderiv_slice1 (hs c hc hq)) v)

end SpinRep

/-! ### Partition on the sphere -/

open SpinRep

lemma exists_spin_partition :
    ∃ a : Bool → V 3 → ℝ, ∃ f : Bool → V 3 → Q,
      ∀ x : V 3, x ≠ 0 →
      a false x + a true x = 1 ∧
      ∀ i, 0 ≤ a i x ∧ ContDiffAt ℝ ∞ (a i) x ∧
        qsq (f i x) = 1 ∧ n (f i x) = dir x ∧
        (ContDiffAt ℝ ∞ (f i) x ∨ ∀ᶠ y in 𝓝 x, a i y = 0) := by
  classical
  refine ⟨fun i x => weight i (spinor x) ^ 2,
    fun i x => if coord i (spinor x) = 0 then spinor x
      else (gauge i (spinor x))⁻¹ • spinor x, ?_⟩
  intro x hx
  have hu := spinor_ne_zero hx
  obtain ⟨s,cd,sx,he⟩ := exists_local_spinor_through hx hu (n_spinor hx)
  have cd := cd.of_le (show ∞ ≤ (⊤ : ℕ∞ω) from le_top)
  have hs : s x ≠ 0 := sx ▸ hu
  have hsq := qsq_spinor hx
  have ec : ∀ᶠ y in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ spinor y = c • s y := by
    filter_upwards [eventually_ne_nhds hx, he] with y hy h
    exact (n_eq_iff (ne_zero_of_qsq (h.1.trans hsq)) (spinor_ne_zero hy)).mp
      ((n_spinor hy).trans h.2.symm)
  refine ⟨weight_sq hu, fun i => ?_⟩
  have ew : ∀ᶠ y in 𝓝 x, weight i (spinor y) = weight i (s y) := by
    filter_upwards [ec] with y h
    obtain ⟨c,hc,eq⟩ := h
    rw [eq, weight_smul _ hc]
  refine ⟨sq_nonneg _, (((cd_weight i hs).comp x cd).congr_of_eventuallyEq ew).pow 2, ?_⟩
  dsimp only
  split
  next hi =>
    refine ⟨hsq,n_spinor hx,Or.inr ?_⟩
    filter_upwards [ew, cd.continuousAt.eventually
      (eventually_weight_zero hs (i := i) (sx ▸ hi))] with y e h
    rw [e,h]; norm_num
  next hi =>
    have hg := gauge_spec hu hi
    refine ⟨hg.2,(n_smul (inv_ne_zero hg.1) _).trans (n_spinor hx),Or.inl ?_⟩
    have his : coord i (s x) ≠ 0 := sx ▸ hi
    have cg := (cd_gauge hs his).fun_inv (gauge_spec hs his).1
    apply ((cg.comp x cd).smul cd).congr_of_eventuallyEq
    filter_upwards [ec, ((cd_coord i).contDiffAt.comp x cd).continuousAt.eventually_ne his]
      with y h h'
    obtain ⟨c,hc,eq⟩ := h
    change coord i (s y) ≠ 0 at h'
    rw [eq, coord_smul, ite_eq_right (mul_ne_zero hc h'), gauge_smul _ hc,
      smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hc]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
