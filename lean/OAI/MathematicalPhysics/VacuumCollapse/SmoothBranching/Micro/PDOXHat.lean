module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus

/-!
# The Fourier Taylor formula

Exact mechanism behind composition and changes of quantization,
and symbol Fourier decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J K : Type}

def xhatL (α : Λ n) (ξ : V n) : MSym n I J →ₗ[ℂ] Matrix J I ℂ :=
  LinearMap.proj α ∘ₗ manalyze ∘ₗ LinearMap.pi fun x => LinearMap.proj (x,ξ)

theorem xhatL_apply (a : MSym n I J) (α ξ) :
    xhatL α ξ a = xhat a α ξ := rfl

theorem xhat_sum {ι : Type*} (s : Finset ι) (f : ι → MSym n I J) (α ξ) :
    xhat (∑ i ∈ s, f i) α ξ = ∑ i ∈ s, xhat (f i) α ξ :=
  map_sum (xhatL α ξ) f s

theorem xhat_smul (z : ℂ) (a : MSym n I J) (α ξ) :
    xhat (z • a) α ξ = z • xhat a α ξ :=
  map_smul (xhatL α ξ) z a

variable [Fintype I] [Fintype J] [Fintype K]

section
variable {a : MSym n I J}

omit [Fintype I] [Fintype J] in
theorem continuous_xhat (ha : Continuous a) (α : Λ n) :
    Continuous (xhat a α) :=
  continuousOn_univ.mp (manalyze_param_cont (f := fun ξ x => a (x,ξ))
    ((ha.comp (continuous_snd.prodMk continuous_fst)).continuousOn) α)

theorem xhat_line (ha : ContDiff ℝ 1 a) (α : Λ n) (ξ v : V n) (t : ℝ) :
    HasDerivAt (fun h => xhat a α (ξ + h • v))
      (∑ i, (v i : ℂ) • xhat (pξ i a) α (ξ + t • v)) t := by
  let g : MSym n I J := ∑ i, (v i : ℂ) • pξ i a
  have hg : Continuous g := by
    change Continuous (fun z => g z)
    simp only [g, Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_const (y := (v i : ℂ))).smul
      (pξ_cd ha (k' := 0) (by simp) i).continuous
  have hq : Continuous (fun p : ℝ × V n => (p.2, ξ + p.1 • v)) :=
    continuous_snd.prodMk (continuous_const.add (continuous_fst.smul continuous_const))
  simp only [← xhat_smul, ← xhat_sum]
  rw [← hasDerivWithinAt_univ]
  refine manalyze_param_deriv (f := fun t x => a (x, ξ + t • v))
    (g := fun t x => g (x, ξ + t • v)) isPreconnected_univ
    (ha.continuous.comp hq).continuousOn (hg.comp hq).continuousOn
    (fun t _ x => HasDerivAt.hasDerivWithinAt ?_) (Set.mem_univ t) α
  have he : g (x, ξ+t • v) = fderiv ℝ a (x, ξ+t • v) (0,v) := by
    simp [g, fderiv_phase]
  rw [he]
  have hd : HasDerivAt (fun t : ℝ => (x, ξ + t • v)) (0,v) t := by
    have eqn : (fun t : ℝ => (x, ξ + t • v)) = (fun t => (x,ξ)+ t • (0,v)) :=
      funext fun _ => Prod.ext (by simp) rfl
    rw [eqn]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const ((0,v) : PS n)).const_add (x,ξ)
  exact (ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd

end

def matProdCLM : Matrix K J ℂ →L[ℝ] Matrix J I ℂ →L[ℝ] Matrix K I ℂ :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (· * ·) (fun _ _ _ => Matrix.add_mul ..)
      (fun _ _ _ => Matrix.smul_mul ..) (fun _ _ _ => Matrix.mul_add ..)
      (fun _ _ _ => Matrix.mul_smul ..)

theorem hasDerivAt_matProd
    {a : ℝ → Matrix K J ℂ} {c : ℝ → Matrix J I ℂ} {a' c' t}
    (ha : HasDerivAt a a' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => a t * c t) (a' * c t + a t * c') t := by
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := matProdCLM)
    (fun _ => ha) (fun _ => hc)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SymCD (k : ℕ) (a : PS n → E) : Prop where
  per (ξ : V n) : TPer fun x => a (x,ξ)
  cd : ContDiff ℝ k a

namespace SymCD

variable {a : PS n → E} {k l : ℕ}

theorem mono (h : SymCD k a) (hl : l ≤ k) : SymCD l a :=
  ⟨h.per, h.cd.of_le (by exact_mod_cast hl)⟩

theorem continuous (h : SymCD k a) : Continuous a :=
  h.cd.continuous

theorem pzs (h : SymCD k a) (w : List (PhaseDir n)) (hl : l + w.length ≤ k) :
    SymCD l (Micro.pzs w a) :=
  ⟨tper_xy_pzs h.per w, pzs_cd h.cd w (by exact_mod_cast hl)⟩

theorem px (h : SymCD k a) (i : Fin n) (hl : l+1 ≤ k) : SymCD l (Micro.px i a) :=
  h.pzs [.inl i] hl

theorem pξ (h : SymCD k a) (i : Fin n) (hl : l+1 ≤ k) : SymCD l (Micro.pξ i a) :=
  h.pzs [.inr i] hl

end SymCD

theorem SymOn.symCD {b : Budget} {ρ δ m : ℝ} {k : ℕ∞} {a : Hy (PS n → E)}
    (ha : RawSym b ρ δ m k a) {j : ℕ} (hj : j ≤ k) :
    Ev (SymCD j a) :=
  (ha.per.and (ha.cd hj)).mono fun h => ⟨h.1, h.2⟩

end

theorem xhat_px {a : MSym n I J} (ha : SymCD 1 a) (i : Fin n) (α ξ) :
    xhat (px i a) α ξ = (Complex.I * freq α i) • xhat a α ξ := by
  ext l j
  let L := (Matrix.entryLinearMap ℝ ℂ l j).toContinuousLinearMap
  let f : V n → ℂ := L ∘ a ∘ fun x => (x,ξ)
  have hp : TPer f := fun x k => congrArg L (ha.per ξ x k)
  have hc : ContDiff ℝ 1 a := by simpa using ha.cd
  have hf : ContDiff ℝ 1 f :=
    L.contDiff.comp (hc.comp (contDiff_id.prodMk contDiff_const))
  have he : (fun x => px i a (x,ξ) l j) = pd i f := by
    funext x
    have hd := L.hasFDerivAt.comp x ((hc.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x)))
    change HasFDerivAt f _ x at hd
    rw [pd, hd.fderiv]
    rfl
  rw [xhat_entry,he,analyze_pd hp hf]
  rfl

/-! ## Mixed derivatives -/

section

variable {a : MSym n J K} {c : MSym n I J}

/-- Differentiate the deformation parameter of one product of Fourier coefficients. -/
theorem mixEntry_deriv (ha : SymCD 2 a) (hc : SymCD 2 c) (σ : Mix) (α β ξ t) :
    HasDerivAt (fun h => mixEntry σ α β ξ h a c)
      (mixD σ (mixEntry σ α β ξ t) a c) t := by
  have ha' := ha.mono (by decide : 1 ≤ 2)
  have hc' := hc.mono (by decide : 1 ≤ 2)
  have ha1 : ContDiff ℝ 1 a := by simpa using ha'.cd
  have hc1 : ContDiff ℝ 1 c := by simpa using hc'.cd
  have hv := hasDerivAt_matProd
    (xhat_line ha1 α ξ (σ.s • freq α + σ.t • freq β) t)
    (xhat_line hc1 β ξ (σ.u • freq α + σ.v • freq β) t)
  refine hv.congr_deriv ?_
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib, mixD]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mixEntry
  rw [xhat_px (ha.pξ i le_rfl), xhat_px hc', xhat_px ha', xhat_px (hc.pξ i le_rfl)]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, add_smul,
    smul_smul, ← mul_assoc, div_mul_cancel₀ _ Complex.I_ne_zero, add_assoc]

/-- The iterated parameter derivatives (unnormalized). -/
def mixJet (σ : Mix) (j : ℕ) (α β : Λ n) (ξ : V n) (t : ℝ)
    (a : MSym n J K) (c : MSym n I J) : Matrix K I ℂ :=
  mixIter σ j (mixEntry σ α β ξ t) a c

theorem mixJet_zero (σ α β ξ t) :
    mixJet σ 0 α β ξ t a c = mixEntry σ α β ξ t a c := by
  rw [mixJet, mixIter_zero]

theorem mixJet_eq (σ j α β ξ t) :
    mixJet σ j α β ξ t a c =
      ∑ w : MixTrace n j, w.coeff σ •
        mixEntry σ α β ξ t (pzs w.left a) (pzs w.right c) :=
  mixIter_eq ..

theorem continuous_mixJet {k : ℕ} (ha : SymCD k a) (hc : SymCD k c)
    (σ : Mix) {j : ℕ} (hj : 2 * j ≤ k) (α β ξ) :
    Continuous (fun t => mixJet σ j α β ξ t a c) := by
  simp only [mixJet_eq, mixEntry]
  refine continuous_finsetSum _ fun w _ =>
    Continuous.fun_smul continuous_const (Continuous.matrix_mul ?_ ?_)
  · exact (continuous_xhat
      (ha.pzs w.left (l := 0) (by simpa using w.left_le.trans hj)).continuous α).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  · exact (continuous_xhat
      (hc.pzs w.right (l := 0) (by simpa using w.right_le.trans hj)).continuous β).comp
      (continuous_const.add (continuous_id.smul continuous_const))

theorem mixJet_deriv {k : ℕ} (ha : SymCD k a) (hc : SymCD k c)
    (σ : Mix) {j : ℕ} (hj : 2 * (j + 1) ≤ k) (α β ξ t) :
    HasDerivAt (fun h => mixJet σ j α β ξ h a c) (mixJet σ (j+1) α β ξ t a c) t := by
  unfold mixJet
  rw [mixIter_succ]
  simp only [mixIter_eq]
  exact HasDerivAt.fun_sum fun w _ => (mixEntry_deriv
    (ha.pzs w.left (by have := w.left_le; omega))
    (hc.pzs w.right (by have := w.right_le; omega)) σ α β ξ t).const_smul (w.coeff σ)

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → ℝ → E)

private theorem taylorMoving_deriv (k : ℕ) (x : ℝ)
    (hf : ∀ j ≤ k, HasDerivAt (f j) (f (j+1) x) x) :
    HasDerivAt
      (fun t : ℝ => ∑ j ∈ Finset.range (k+1), ((1-t)^j / j.factorial) • f j t)
      (((1-x)^k / k.factorial) • f (k+1) x) x := by
  induction k with
  | zero => simpa using hf 0 le_rfl
  | succ k ih =>
    have hp : HasDerivAt (fun t : ℝ => (1-t)^(k+1)/(k+1).factorial)
        (-((1-x)^k/k.factorial)) x := by
      have hq := (((hasDerivAt_id' x).const_sub 1).pow (k+1)).div_const (↑(k+1).factorial)
      refine hq.congr_deriv ?_
      rw [Nat.factorial_succ]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
    simp only [Finset.sum_range_succ (n := k+1)]
    refine ((ih (fun j hj => hf j (Nat.le_succ_of_le hj))).add
      (hp.smul (hf _ le_rfl))).congr_deriv ?_
    rw [neg_smul]
    abel

/-- Simple (nonsharp) Taylor estimate for a derivative tower. -/
theorem taylor_one_bound (k : ℕ)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ j < k, HasDerivAt (f j) (f (j+1) x) x)
    (hc : ContinuousOn (f k) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      ‖f 0 1 - ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ • f j 0‖ ≤ ‖f k x‖ := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  cases k with
  | zero => exact ⟨1,h₁,by simp⟩
  | succ k =>
    obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h₁⟩ hc.norm
    refine ⟨x,hx,?_⟩
    have hb (y) (hy : y ∈ Set.Icc (0:ℝ) 1) :
        ‖((1-y)^k / k.factorial) • f (k+1) y‖ ≤ ‖f (k+1) x‖ := by
      have hz := pow_nonneg (sub_nonneg.mpr hy.2) k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
        ((pow_le_one₀ (sub_nonneg.mpr hy.2) (sub_le_self _ hy.1)).trans
          (by exact_mod_cast Nat.factorial_pos k)) (by positivity))).trans (h hy)
    have ht := (convex_Icc (𝕜 := ℝ) 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (taylorMoving_deriv f k y fun j hj =>
        hf y hy j (Nat.lt_succ_of_le hj)).hasDerivWithinAt) hb h₀ h₁
    rw [Finset.sum_range_succ'] at ht
    simpa using ht

end

/-- Normalized term in the Taylor formula at parameter zero. -/
def mixCoeff (σ : Mix) (j : ℕ) (α β : Λ n) (ξ : V n)
    (a : MSym n J K) (c : MSym n I J) : Matrix K I ℂ :=
  (j.factorial : ℂ)⁻¹ • mixJet σ j α β ξ 0 a c

theorem mixEntry_taylor {a : MSym n J K} {c : MSym n I J} {k : ℕ}
    (ha : SymCD k a) (hc : SymCD k c)
    (σ : Mix) {N : ℕ} (hN : 2*N ≤ k) (α β ξ) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      ‖mixEntry σ α β ξ 1 a c - ∑ j ∈ Finset.range N, mixCoeff σ j α β ξ a c‖ ≤
        ‖mixJet σ N α β ξ x a c‖ := by
  have h (j : ℕ) : (j.factorial : ℂ)⁻¹ = (((j.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  simp only [mixCoeff, h, Complex.coe_smul, ← mixJet_zero]
  exact taylor_one_bound (fun j h => mixJet σ j α β ξ h a c) N
    (fun x _ j hj => mixJet_deriv ha hc σ (by omega) α β ξ x)
    (continuous_mixJet ha hc σ hN α β ξ).continuousOn

/-! ## Fourier decay -/

open MeasureTheory

theorem norm_manalyze_le_some {f : V n → Matrix J I ℂ} (hp : TPer f) (hf : Continuous f) :
    ∃ x, ∀ α, ‖manalyze f α‖ ≤ ‖f x‖ := by
  obtain ⟨_, ⟨x,rfl⟩,hx⟩ := (hp.isCompact_range hf).exists_isMaxOn
    (Set.range_nonempty _) continuous_norm.continuousOn
  refine ⟨x, fun α => (Matrix.norm_le_iff (norm_nonneg _)).mpr fun j i => ?_⟩
  have hi : Integrable (fun y => f y j i) tvol := integrable_tvol (hf.matrix_elem j i)
  refine (norm_analyze_le hi α).trans ((integral_mono hi.norm (integrable_const ‖f x‖)
    (fun y => (Matrix.norm_entry_le_entrywise_sup_norm (f y)).trans
      (hx (Set.mem_range_self y)))).trans ?_)
  simp

section
variable {b : Budget} {ρ δ m : ℝ} {k : ℕ∞} {a : Hy (MSym n I J)}

theorem SymOn.xhat_value (ha : RawSym b ρ δ m k a)
    (α : Hy (Λ n)) (ξ : Hy (V n)) :
    ‖xhat a α ξ‖ ≲[b] brk ξ ^ m := by
  obtain ⟨x,hx⟩ := ev_exists.mp ((ha.per.and ha.continuous).mono fun h =>
    norm_manalyze_le_some (h.1 ξ) (h.2.comp (continuous_id.prodMk continuous_const)))
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hx.mono fun h => h α)) (ha.val (x,ξ))

private theorem exists_coord {v : Hy (V n)} (h : Ev (0 < ‖v‖)) :
    ∃ i : Fin n, Ev (‖v‖ ≤ ‖v i‖) := by
  by_contra! hall
  have hh : Ev (∀ i : Fin n, ‖v i‖ < ‖v‖) :=
    Filter.eventually_all.mpr fun i => (ev_not.mpr (hall i)).mono not_le.mp
  obtain ⟨_,h,h'⟩ := (h.and hh).exists
  exact lt_irrefl _ ((pi_norm_lt_iff h).mpr h')

theorem SymOn.xhat_nat (ha : RawSym b ρ δ m k a) (hδ : 0 ≤ δ)
    (α : Hy (Λ n)) (ξ : Hy (V n)) {j : ℕ} (hj : j ≤ k) :
    ‖xhat a α ξ‖ * brk (freq α)^j ≲[b] brk ξ ^ (m + δ * j) := by
  induction j generalizing m k a with
  | zero => simpa using ha.xhat_value α ξ
  | succ j ih =>
    by_cases hz : Ev (α = 0)
    · refine Budget.Bound.trans (.of_abs_le ?_)
        ((ha.xhat_value α ξ).trans (brk_pow_mono _ (le_add_of_nonneg_right (by positivity))))
      filter_upwards [hz] with i h
      rw [h, freq_zero, brk_zero, one_pow, mul_one]
    have h₁ : Ev (1 ≤ ‖freq α‖) := (ev_not.mpr hz).mono fun h =>
      le_trans (by linarith [Real.two_le_pi]) (two_pi_le_norm_freq h)
    obtain ⟨i,hi⟩ := exists_coord (h₁.mono (zero_lt_one.trans_le ·))
    have hk : (1 : ℕ) ≤ k := le_trans (by exact_mod_cast Nat.succ_pos j) hj
    rw [Nat.cast_succ, show m + δ * (j+1 : ℝ) = m + δ + δ*j by ring]
    let N := (Fintype.card (Fin n) : ℝ)
    refine Budget.Bound.trans (.of_le (.of_forall
      (mul_nonneg (norm_nonneg _) (pow_nonneg (brk_nonneg _) _))) ?_)
      (.mul_left (.const (1+N))
        (ih (ha.px_of_le i (k' := j) (by simpa using hj)) le_rfl))
    filter_upwards [ha.symCD hk, hi, h₁] with t ha hi h₁
    have hb : brk (freq α) ≤ (1+N) * ‖freq α i‖ :=
      (brk_le _).trans (by
        rw [add_mul, one_mul]
        exact add_le_add (h₁.trans hi) (mul_le_mul_of_nonneg_left hi (by positivity)))
    rw [xhat_px ha, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
      pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _)
      (pow_nonneg (brk_nonneg _) _))).trans (le_of_eq (by ring))

theorem SymOn.xhat_real (ha : RawSym b ρ δ m k a) (hδ : 0 ≤ δ)
    (α : Hy (Λ n)) (ξ : Hy (V n)) {D : ℝ} (hD : 0 ≤ D)
    {j : ℕ} (hj : j ≤ k) (hDj : D ≤ j) :
    ‖xhat a α ξ‖ * brk (freq α)^D ≲[b] brk ξ ^ (m + δ * D) := by
  by_cases h : Ev (brk (freq α) ≤ brk ξ ^ δ)
  · have hb : brk (freq α)^D ≲[b] brk ξ ^ (δ*D) :=
      .of_le (.of_forall (Real.rpow_nonneg (brk_nonneg _) _)) (h.mono fun h =>
        (Real.rpow_le_rpow (brk_nonneg _) h hD).trans
          (Real.rpow_mul (brk_nonneg _) δ D).symm.le)
    simpa only [Real.rpow_add (brk_pos _)] using (ha.xhat_value α ξ).mul hb
  · have hb : brk (freq α)^(D-j) ≲[b] brk ξ ^ (δ*(D-j)) :=
      .of_le (.of_forall (Real.rpow_nonneg (brk_nonneg _) _)) ((ev_not.mpr h).mono fun h =>
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (brk_pos _) _)
          (not_le.mp h).le (sub_nonpos.mpr hDj)).trans
          (Real.rpow_mul (brk_nonneg _) δ _).symm.le)
    have g := (ha.xhat_nat hδ α ξ hj).mul hb
    simpa only [mul_assoc (‖_‖), ← Real.rpow_natCast,
      ← Real.rpow_add (brk_pos _), add_sub_cancel,
      show m + δ*j + δ*(D-j) = m + δ*D by ring] using g

theorem SymOn.xhat_decay_all (ha : Symb b ρ δ m a) (hδ : 0 ≤ δ)
    (α : Hy (Λ n)) (ξ : Hy (V n)) {D : ℝ} (hD : 0 ≤ D) :
    ‖xhat a α ξ‖ * brk (freq α)^D ≲[b] brk ξ ^ (m + δ * D) :=
  ha.xhat_real hδ α ξ hD le_top (Nat.le_ceil _)

end

/-! ## Identifying Taylor terms -/

theorem hasSum_manalyze_mul {f : V n → Matrix K J ℂ} {g : V n → Matrix J I ℂ}
    (hf : Continuous f) (hg : Continuous g) (γ : Λ n) :
    HasSum (fun β => manalyze f (γ-β) * manalyze g β)
      (manalyze (fun x => f x * g x) γ) := by
  refine Pi.hasSum.mpr fun k => Pi.hasSum.mpr fun i => ?_
  have he : (fun x => (f x * g x) k i) = ∑ j, (fun x => f x k j) * (fun x => g x j i) := by
    funext x; rw [Matrix.mul_apply, Finset.sum_apply]; rfl
  rw [manalyze_apply, he, map_sum, Finset.sum_apply]
  simp only [Matrix.mul_apply, manalyze_apply]
  exact hasSum_sum fun j _ => hasSum_analyze_mul
    (memLp_tvol (hf.matrix_elem k j) _) (memLp_tvol (hg.matrix_elem j i) _) γ

variable {a : MSym n J K} {c : MSym n I J}

theorem hasSum_xhat_mul (ha : Continuous a) (hc : Continuous c) (γ ξ) :
    HasSum (fun β => xhat a (γ-β) ξ * xhat c β ξ)
      (xhat (fun z => a z * c z) γ ξ) :=
  hasSum_manalyze_mul (ha.comp (continuous_id.prodMk (continuous_const (y := ξ))))
    (hc.comp (continuous_id.prodMk continuous_const)) γ

theorem hasSum_mixCoeff {k : ℕ} (ha : SymCD k a) (hc : SymCD k c)
    (σ : Mix) {j : ℕ} (hj : 2*j ≤ k) (γ ξ) :
    HasSum (fun β => mixCoeff σ j (γ-β) β ξ a c)
      (xhat (mixTerm σ j a c) γ ξ) := by
  have he : mixTerm σ j a c = (j.factorial : ℂ)⁻¹ •
      ∑ w : MixTrace n j, w.coeff σ • (fun z => pzs w.left a z * pzs w.right c z) := by
    funext z
    simp only [mixTerm_eq, Pi.smul_apply, Finset.sum_apply]
  simp only [mixCoeff, mixJet_eq, mixEntry, zero_smul, add_zero, he, xhat_smul, xhat_sum]
  refine HasSum.const_smul _ (hasSum_sum (fun w _ => ?_))
  exact (hasSum_xhat_mul
    (ha.pzs w.left (l := 0) (by simpa using w.left_le.trans hj)).continuous
    (hc.pzs w.right (l := 0) (by simpa using w.right_le.trans hj)).continuous γ ξ).const_smul _

/-! ## Coefficient identity for composition -/

omit [Fintype I] [Fintype K] in
theorem mixEntry_comp (a : MSym n J K) (c : MSym n I J) (r t h : ℝ)
    (k q l : Λ n) :
    mixEntry (.comp r t h) (k-q) (q-l) (qtCenter h k l) 1 a c =
      qtKernel r a k q * qtKernel t c q l := by
  unfold mixEntry
  rw [qtKernel_apply, qtKernel_apply]
  have e : freq (k-l) = freq (k-q) + freq (q-l) := by
    rw [← freq_add]
    congr 1; abel
  have g : freq q = freq l + freq (q-l) := by
    rw [← freq_add, add_sub_cancel]
  simp only [Mix.comp, qtCenter, one_smul, e, g]
  congr 2 <;> module

omit [Fintype K] in
theorem mat_qt_comp (a : MSym n J K) (c : MSym n I J) (r t h : ℝ)
    (k l : Λ n) (j i) :
    mat (qt r a ∘ₗ qt t c) (k,j) (l,i) =
      freqSum fun q => mixEntry (.comp r t h) (k-q) (q-l) (qtCenter h k l) 1 a c j i := by
  have hc (q : Λ n) (j : J) : qt t c (unit (l,i)) (q,j) = qtKernel t c q l j i :=
    mat_qt ..
  change qt r a _ (k,j) = _
  rw [qt_eq]
  unfold matK
  rw [LinearMap.comp_apply, block_apply]
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, scalarK_apply]
  change (∑ m : J, freqSum fun q => qtKernel r a k q j m * qt t c (unit (l,i)) (q,m)) = _
  rw [← map_sum]
  congr 1
  funext q
  rw [mixEntry_comp, Matrix.mul_apply, Finset.sum_apply]
  simp only [hc]

/-- Entrywise Taylor remainder, before summation. -/
def mixErr (σ : Mix) (N : ℕ) (α β : Λ n) (ξ : V n)
    (a : MSym n J K) (c : MSym n I J) : Matrix K I ℂ :=
  mixEntry σ α β ξ 1 a c - ∑ j ∈ Finset.range N, mixCoeff σ j α β ξ a c

/-- Composition remainder. -/
def qtErr (r t h : ℝ) (N : ℕ) (a : MSym n J K) (c : MSym n I J) : FOp n I K :=
  (qt r a ∘ₗ qt t c) - qt h (∑ j ∈ Finset.range N, mixTerm (.comp r t h) j a c)

theorem mat_qtErr {d : ℕ} (ha : SymCD d a) (hc : SymCD d c) (r t h : ℝ)
    {N : ℕ} (hN : 2*N ≤ d) (k l : Λ n) (j i) :
    mat (qtErr r t h N a c) (k,j) (l,i) =
      freqSum fun q => mixErr (.comp r t h) N (k-q) (q-l) (qtCenter h k l) a c j i := by
  let σ := Mix.comp r t h
  let ξ := qtCenter h k l
  have ht : HasSum (fun q => ∑ j ∈ Finset.range N, mixCoeff σ j (k-q) (q-l) ξ a c)
      (xhat (∑ j ∈ Finset.range N, mixTerm σ j a c) (k-l) ξ) := by
    rw [xhat_sum]
    refine hasSum_sum fun j hj => ?_
    replace hj := Finset.mem_range.mp hj
    have h := (Equiv.subRight l).hasSum_iff.mpr
      (hasSum_mixCoeff ha hc σ (j := j) (by omega) (k-l) ξ)
    exact h.congr_fun fun q => by
      change _ = mixCoeff _ _ (k-l-(q-l)) _ _ _ _
      rw [show k-l-(q-l) = k-q by abel]
      rfl
  have he := freqSum_eq_of_hasSum (Pi.hasSum.mp (Pi.hasSum.mp ht j) i)
  unfold qtErr
  rw [mat_sub, mat_qt_comp a c r t h, mat_qt, ← he, ← map_sub]
  rfl

/-! ## Combining shifted factors

A convenient dichotomy for remainder estimates. A Fourier coefficient at
frequency shift `a` and base `x` has an expected power of `brk x`, and very
rapid decay when `brk x` is at most of order `brk a`.

In a product with two shifts, all bases differ by at most the order of the
larger shift. So either all relevant bases have comparable weights, or
we have rapid decay winning against arbitrary power losses.
-/

namespace Shift
open scoped Ultra.Grow

def Decays (b : Budget) (u : Hy (V n)) (f : Hy ℝ) :=
  ∀ m : ℝ, f ≲[b] brk u ^ m

/-- A bound at base `x`, with rapid decay if shift `u` dominates. -/
structure Factor (b : Budget) (m : ℝ) (u x : Hy (V n)) (f : Hy ℝ) : Prop where
  bound : f ≲[b] brk x ^ m
  rapid : brk x ≲[b] brk u → Decays b u f

variable {b : Budget} {u v x y z w : Hy (V n)} {f g : Hy ℝ} {m l : ℝ}

theorem Decays.mul (hf : Decays b u f) (hg : g ≲[b] brk x ^ m)
    (hx : brk x ≲[b] brk u) :
    Decays b u (f*g) := by
  intro p
  have h : g ≲[b] brk u ^ |m| :=
    hg.trans ((brk_pow_mono x (le_abs_self _)).trans
      (rpow_bound hx (.of_forall (brk_nonneg _)) (abs_nonneg _)))
  simpa only [← Real.rpow_add (brk_pos _), sub_add_cancel] using (hf (p-|m|)).mul h

theorem Decays.mono (hf : Decays b u f) (hv : brk v ≲[b] brk u) :
    Decays b v f := by
  intro p
  have h := (hf.mul (m := -p) .rfl hv) 0
  simp only [Real.rpow_zero] at h
  simpa only [mul_assoc, ← Real.rpow_add (brk_pos _), neg_add_cancel, Real.rpow_zero, mul_one]
    using h.mul_left (show brk v ^ p ≲[b] _ from .rfl)

theorem brk_diff : brk x - brk w ≲[b] ‖x-w‖ :=
  Budget.Bound.trans (.of_abs_le (.of_forall ((abs_brk_sub_le _ _).trans (le_abs_self _))))
    (.mul_left (.const _) .rfl)

private theorem pair_direct (hf : Factor b m u x f) (hg : Factor b l v y g)
    (hx : ‖x-w‖ ≲[b] brk u) (hy : ‖y-w‖ ≲[b] brk u) (hz : ‖z-w‖ ≲[b] brk u)
    (s : ℝ) :
    f * g * brk z ^ s ≲[b] brk w ^ (m + l + s) := by
  by_cases h : brk w ≲[b] brk u
  · have big (x : Hy (V n)) (hx : ‖x-w‖ ≲[b] brk u) : brk x ≲[b] brk u := by
      simpa using (brk_diff.trans hx).add h
    exact ((((hf.rapid (big x hx)).mul hg.bound (big y hy)).mul .rfl (big z hz)).mono h) _
  · have same (x : Hy (V n)) (hx : ‖x-w‖ ≲[b] brk u) : brk x ≐[b] brk w := by
      have : brk x - brk w ≲[b] brk u := brk_diff.trans hx
      ugrow [this,h]
    simpa only [← Real.rpow_add (brk_pos _)] using
      ((hf.bound.trans (brk_pow_same (same x hx) _).1).mul
        (hg.bound.trans (brk_pow_same (same y hy) _).1)).mul
          (brk_pow_same (same z hz) s).1

theorem Factor.pair (hf : Factor b m u x f) (hg : Factor b l v y g)
    (hx : ‖x-w‖ ≲[b] brk u + brk v) (hy : ‖y-w‖ ≲[b] brk u + brk v)
    (hz : ‖z-w‖ ≲[b] brk u + brk v) (s : ℝ) :
    f * g * brk z ^ s ≲[b] brk w ^ (m + l + s) := by
  rcases b.total (brk v) (brk u) with h|h
  · have h' := Budget.Bound.add .rfl h
    exact pair_direct hf hg (hx.trans h') (hy.trans h') (hz.trans h') s
  · have h' := h.add .rfl
    simpa only [mul_comm, add_comm l m] using
      pair_direct hg hf (hy.trans h') (hx.trans h') (hz.trans h') s

theorem Factor.transfer (hf : Factor b m u x f)
    (hx : ‖x-w‖ ≲[b] brk u) (hz : ‖z-w‖ ≲[b] brk u) (s : ℝ) :
    f * brk z ^ s ≲[b] brk w ^ (m + s) := by
  have h : Factor b 0 0 x 1 :=
    ⟨by simp only [Real.rpow_zero]; exact .rfl,
     fun _ p => by simp only [brk_zero, Real.one_rpow]; exact .rfl⟩
  simpa using pair_direct hf h hx hx hz s

theorem factor_of_decay {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1)
    (hf : ∀ D : ℝ, 0 ≤ D → f * brk u ^ D ≲[b] brk x ^ (m + δ * D)) :
    Factor b m u x f := by
  refine ⟨by simpa using hf 0 le_rfl, fun h p => ?_⟩
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((|m|-p)/(1-δ)))
  have h₀ : 0 ≤ r := (le_max_left ..).trans hr.le
  have he : |m| + δ*r ≤ p+r := by
    have := (div_lt_iff₀ (sub_pos.mpr hd)).mp ((le_max_right ..).trans_lt hr)
    linarith only [this]
  have hh : f * brk u ^ r ≲[b] brk u ^ (p+r) :=
    (hf r h₀).trans <| (brk_pow_mono x (add_le_add_left (le_abs_self _) _)).trans <|
      (rpow_bound h (.of_forall (brk_nonneg _)) (by positivity)).trans (brk_pow_mono u he)
  simpa only [mul_assoc, ← Real.rpow_add (brk_pos _), add_neg_cancel,
    add_neg_cancel_right, Real.rpow_zero, mul_one]
    using hh.mul (show brk u ^ (-r) ≲[b] _ from .rfl)

end Shift

section
variable {b : Budget} {ρ δ m l : ℝ} {A : Hy (MSym n J K)} {C : Hy (MSym n I J)}

theorem SymOn.xhatFactor (ha : Symb b ρ δ m A) (good : QTGood ρ δ)
    (α : Hy (Λ n)) (ξ : Hy (V n)) {D : ℝ} (hD : 0 ≤ D) :
    Shift.Factor b (m + δ*D) (freq α) ξ (‖xhat A α ξ‖ * brk (freq α)^D) := by
  refine Shift.factor_of_decay good.nonneg (good.lt.trans_le good.le) fun E hE => ?_
  simpa only [mul_add, Real.rpow_add (brk_pos _), add_assoc, mul_assoc] using
    ha.xhat_decay_all good.nonneg α ξ (add_nonneg hD hE)

theorem SymOn.qtKernel_decay (ha : Symb b ρ δ m A) (good : QTGood ρ δ)
    (t : ℝ) (k q : Hy (Λ n)) (s : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ‖qtKernel t A k q‖ * brk (freq (k-q))^D * brk (freq k)^s ≲[b]
      brk (freq q)^(m + δ*D + s) := by
  have hd : ‖freq (k-q)‖ ≲[b] brk (freq (k-q)) :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))
  simp only [qtKernel_apply]
  refine (ha.xhatFactor good (k-q) (qtCenter t k q) hD).transfer ?_ ?_ s
  · simpa only [qtCenter, add_sub_cancel_left, norm_smul] using
      Budget.Bound.mul_left (.const ‖t‖) hd
  · simpa only [freq_sub] using hd

def shiftSize (α β : Λ n) := brk (freq α) + brk (freq β)
def shiftWeight (D : ℝ) (α β : Λ n) := brk (freq α)^D * brk (freq β)^D

theorem shiftWeight_pos (D : ℝ) (α β : Λ n) : 0 < shiftWeight D α β :=
  mul_pos (Real.rpow_pos_of_pos (brk_pos _) _) (Real.rpow_pos_of_pos (brk_pos _) _)

theorem freq_shiftSize (α β : Hy (Λ n)) :
    ‖freq α‖ ≲[b] shiftSize α β ∧ ‖freq β‖ ≲[b] shiftSize α β :=
  ⟨.of_le (.of_forall (norm_nonneg _))
     (.of_forall ((norm_le_brk _).trans (le_add_of_nonneg_right (brk_nonneg _)))),
   .of_le (.of_forall (norm_nonneg _))
     (.of_forall ((norm_le_brk _).trans (le_add_of_nonneg_left (brk_nonneg _))))⟩

section

variable {α β : Hy (Λ n)} {ξ η ζ : Hy (V n)} {h : Hy ℝ}

theorem shift_add {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E} {a : Hy ℝ}
    (hx : ‖x‖ ≲[b] a) (hy : ‖y‖ ≲[b] a) : ‖x+y‖ ≲[b] a :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _))) (hx.add hy)

theorem shift_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {a : Hy ℝ} (hh : h ≲[b] 1) (hx : ‖x‖ ≲[b] a) :
    ‖h • x‖ ≲[b] a := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact hh.abs.mul_left hx

theorem freq_mixedSize (hh : h ≲[b] 1) (hξ : ‖ξ-η‖ ≲[b] shiftSize α β)
    (r t : ℝ) :
    ‖ξ + h • (r • freq α + t • freq β) - η‖ ≲[b] shiftSize α β := by
  obtain ⟨ha,hb⟩ := freq_shiftSize (b := b) α β
  simp only [add_sub_right_comm _ (_ • _) _]
  exact shift_add hξ (shift_smul hh
    (shift_add (shift_smul (.const _) ha) (shift_smul (.const _) hb)))

theorem matProd_budget (M : Hy (Matrix K J ℂ)) (N : Hy (Matrix J I ℂ)) :
    ‖M*N‖ ≲[b] ‖M‖ * ‖N‖ := by
  have he : ‖M*N‖ ≲[b] ‖(matProdCLM (I := I) (J := J) (K := K))‖ * ‖M‖ * ‖N‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (matProdCLM.le_opNorm₂ M N))
  simp only [mul_assoc] at he
  exact he.trans (.mul_left (.const _) .rfl)

theorem mixEntry_decay (ha : Symb b ρ δ m A) (hc : Symb b ρ δ l C)
    (good : QTGood ρ δ) (σ : Mix) (hh : h ≲[b] 1)
    (hξ : ‖ξ-η‖ ≲[b] shiftSize α β) (hζ : ‖ζ-η‖ ≲[b] shiftSize α β)
    {D : ℝ} (hD : 0 ≤ D) (s : ℝ) :
    ‖mixEntry σ α β ξ h A C‖ * (shiftWeight D α β * brk ζ ^ s) ≲[b]
      brk η ^ (m + l + 2*δ*D + s) := by
  have hp := (ha.xhatFactor good α _ hD).pair (hc.xhatFactor good β _ hD)
    (freq_mixedSize hh hξ σ.s σ.t) (freq_mixedSize hh hξ σ.u σ.v) hζ s
  unfold mixEntry shiftWeight
  rw [show m+l+2*δ*D = m+δ*D+(l+δ*D) by ring]
  refine Budget.Bound.trans (.mul (matProd_budget _ _) .rfl) (Budget.Bound.trans (.of_abs_le ?_) hp)
  exact .of_forall (by intro i; rw [← mul_assoc, mul_mul_mul_comm])

private theorem shift_sum_mul {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    {f : Hy (ι → E)} {z g : Hy ℝ}
    (hf : ∀ i, ‖f i‖ * z ≲[b] g) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖ * z ≲[b] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, zero_mul]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine Budget.Bound.trans (.of_abs_le ?_) ((hf i).add ih)
    exact .of_forall (by
      intro i
      rw [← add_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _))

theorem mixJet_decay (ha : Symb b ρ δ m A) (hc : Symb b ρ δ l C)
    (good : QTGood ρ δ) (σ : Mix) (N : ℕ) (hh : h ≲[b] 1)
    (hξ : ‖ξ-η‖ ≲[b] shiftSize α β) (hζ : ‖ζ-η‖ ≲[b] shiftSize α β)
    {D : ℝ} (hD : 0 ≤ D) (s : ℝ) :
    ‖mixJet σ N α β ξ h A C‖ * (shiftWeight D α β * brk ζ ^ s) ≲[b]
      brk η ^ (m + l - N*(ρ-δ) + 2*δ*D + s) := by
  simp only [mixJet_eq]
  refine shift_sum_mul (fun w => ?_) _
  have hp := mixEntry_decay (ha.pzs w.left) (hc.pzs w.right) good σ hh hξ hζ hD s
  rw [add_add_add_comm m _ l, w.order,
    show m+l+N*(δ-ρ) = m+l-N*(ρ-δ) by ring] at hp
  simpa only [norm_smul, mul_assoc] using
    Budget.Bound.mul_left (.const ‖w.coeff σ‖) hp

theorem mixErr_decay (ha : Symb b ρ δ m A) (hc : Symb b ρ δ l C)
    (good : QTGood ρ δ) (σ : Mix) (N : ℕ)
    (hξ : ‖ξ-η‖ ≲[b] shiftSize α β) (hζ : ‖ζ-η‖ ≲[b] shiftSize α β)
    {D : ℝ} (hD : 0 ≤ D) (s : ℝ) :
    ‖mixErr σ N α β ξ A C‖ * (shiftWeight D α β * brk ζ ^ s) ≲[b]
      brk η ^ (m + l - N*(ρ-δ) + 2*δ*D + s) := by
  obtain ⟨x,hx⟩ := ev_exists.mp (((ha.symCD (j := 2*N) le_top).and
    (hc.symCD (j := 2*N) le_top)).mono fun p =>
      mixEntry_taylor p.1 p.2 σ (N := N) le_rfl α β ξ)
  have hx' : x ≲[b] 1 := .of_le (hx.mono fun p => p.1.1) (hx.mono fun p => p.1.2)
  exact Budget.Bound.trans (.mul (.of_le (.of_forall (norm_nonneg _))
    (hx.mono And.right)) .rfl) (mixJet_decay ha hc good σ N hx' hξ hζ hD s)

end

private theorem freqSum_bound {D C : ℝ} (hD : (n : ℝ) < D)
    (f : Arr (Λ n)) (q : Λ n) (h : ∀ k, ‖f k‖ * sob D (k-q) ≤ C) :
    ‖freqSum f‖ ≤ C * ∑' k : Λ n, sob (-D) k := by
  have hs := ((Equiv.subRight q).hasSum_iff.mpr
    (summable_sob (neg_lt_neg hD)).hasSum).mul_left C
  have he (k) : ‖f k‖ ≤ C * sob (-D) (k-q) := by
    rw [sob_neg, Wt.inv_apply, ← div_eq_mul_inv]
    exact (le_div_iff₀ ((sob D).pos _)).mpr (h k)
  have hf : Summable f := .of_norm_bounded hs.summable he
  rw [freqSum_eq_of_hasSum hf.hasSum]
  exact (norm_tsum_le_tsum_norm hf.norm).trans (hasSum_le he hf.norm.hasSum hs)

theorem freqSum_decay {D : ℝ} (hD : (n : ℝ) < D)
    {f : Hy (Arr (Λ n))} {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (q : Hy (Λ n))
    (h : ∀ k : Hy (Λ n), ‖f k‖ * x * sob D (k-q) ≲[b] y) :
    ‖freqSum f‖ * x ≲[b] y := by
  obtain ⟨c,hc,_,hv⟩ := b.uniform (fun _ => True)
    (fun k => ‖f k‖ * x * sob D (k-q)) (fun _ => y) (fun k _ => h k)
  refine Budget.Bound.trans (.of_le (hx.mono fun h => mul_nonneg (norm_nonneg _) h) ?_)
    (Budget.Bound.mul_right (.mul_left ((b.bound_one).mpr hc) .rfl)
      (.const (∑' k : Λ n, sob (-D) k)))
  filter_upwards [hx,hy,hv] with i hx hy hv
  have ht := freqSum_bound (C := c*y) hD ((x : ℂ) • f) q (by
    intro k
    specialize hv k trivial
    rw [abs_of_nonneg hy] at hv
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, mul_comm x]
    exact (le_abs_self _).trans hv)
  rwa [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, mul_comm x] at ht

theorem shiftWeight_add (α β : Hy (Λ n)) {D : ℝ} (hD : 0 ≤ D) :
    sob D (α+β) * sob D β ≲[b] shiftWeight (2*D) α β := by
  have hh : sob D (α+β) ≲[b] shiftWeight D α β := by
    refine Budget.Bound.trans (.of_le (.of_forall ((sob D).pos _).le) ?_)
      (.mul_left (.const ((2:ℝ)^D)) .rfl)
    apply Filter.Eventually.of_forall
    intro i
    have hp := brk_rpow_le (freq (α+β)) (freq β) D
    rwa [abs_of_nonneg hD, Real.mul_rpow (by norm_num) (brk_nonneg _),
      freq_add, add_sub_cancel_right, mul_assoc, ← freq_add] at hp
  unfold shiftWeight at *
  refine Budget.Bound.trans (.mul hh .rfl) ?_
  simp only [two_mul, mul_assoc, sob_apply]
  exact Budget.Bound.mul (brk_pow_mono _ (le_add_of_nonneg_right hD))
    (by simp only [Real.rpow_add (brk_pos _)]; exact .rfl)

theorem qtErr_decay (ha : Symb b ρ δ m A) (hc : Symb b ρ δ l C)
    (good : QTGood ρ δ) (r t h : ℝ) (N : ℕ)
    (p : Hy (Λ n × K)) (q : Hy (Λ n × I))
    {D : ℝ} (hD : (n : ℝ) < D) (s : ℝ) :
    ‖mat (qtErr r t h N A C) p q‖ * (sob D (p.1-q.1) * sob s p.1) ≲[b]
      sob (m + l - N*(ρ-δ) + 2*δ*(2*D) + s) q.1 := by
  have hD' := (Nat.cast_nonneg _).trans hD.le
  let σ := Mix.comp r t h
  let ξ : Hy (V n) := qtCenter h p.1 q.1
  have he : Ev (mat (qtErr r t h N A C) p q =
      freqSum fun k => mixErr σ N (p.1-k) (k-q.1) ξ A C p.2 q.2) :=
    ((ha.symCD (j := 2*N) le_top).and (hc.symCD (j := 2*N) le_top)).mono fun hh =>
      mat_qtErr hh.1 hh.2 r t h (N := N) le_rfl ..
  refine Budget.Bound.trans (.mul (.of_ev_eq (he.mono (congrArg _))) .rfl)
    (freqSum_decay hD (.of_forall (mul_pos ((sob D).pos _) ((sob s).pos _)).le)
      (.of_forall ((sob _).pos _).le) q.1 (fun k => ?_))
  obtain ⟨h₁,h₂⟩ := freq_shiftSize (b := b) (p.1-k) (k-q.1)
  have hd := shift_add h₁ h₂
  simp only [← freq_add, sub_add_sub_cancel] at hd
  have hζ : ‖freq p.1 - freq q.1‖ ≲[b] shiftSize (p.1-k) (k-q.1) := by
    simpa only [← freq_sub] using hd
  have hξ : ‖ξ - freq q.1‖ ≲[b] shiftSize (p.1-k) (k-q.1) := by
    simpa only [ξ, qtCenter, add_sub_cancel_left] using shift_smul (.const h) hd
  have hb := mixErr_decay ha hc good σ N hξ hζ (D := 2*D) (by positivity) s
  have hw := shiftWeight_add (b := b) (p.1-k) (k-q.1) hD'
  simp only [sub_add_sub_cancel] at hw
  refine Budget.Bound.trans (.of_abs_le ?_) (Budget.Bound.trans (.mul
    (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (show ‖mixErr σ N (p.1-k) (k-q.1) ξ A C p.2 q.2‖ ≤ _ from
        Matrix.norm_entry_le_entrywise_sup_norm _))) (.mul hw .rfl)) hb)
  exact .of_forall (by intro i; rw [mul_assoc, mul_right_comm (sob D _)]; exact le_rfl)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
