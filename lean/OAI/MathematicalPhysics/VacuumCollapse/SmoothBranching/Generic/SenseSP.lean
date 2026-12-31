module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Spark

/-!
# Signal algebra for Cf

Evaluate a combination of jets of a `Spark` on polarization pairs:

* a general spatial jet test,
* plus a spatial derivative of the slow derivative.

If all entries are infinitesimal, we constrain the tag matrix. When
`r > 0`, we use only the principal scale (order `r+1` if no higher
jet); there may also be a scalar phase-derivative term if `r=1`.
When `r = 0`, we look one order down and take the symmetric tracefree
part; the untagged derivatives do not contribute. This avoids tracking
the subprincipal amplitude.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Filter Taylor Spark
open scoped Topology ContDiff Matrix FastInstances FastInstances.Normed

local notation "I" => Complex.I

/-! ## Auxiliary -/

lemma Spark.freq_pos [UIdx] : 0 < (K : ℝ) := lt_max_of_lt_left (by norm_num)

lemma Spark.inv_freq : Limit K⁻¹ 0 := by
  have h : Tendsto @K uf atTop :=
    tendsto_atTop.2 fun b => (huge_K b (.const b)).mono fun hb => hb.le
  exact tendsto_inv_atTop_zero.comp h

section
variable {R ι : Type*} [TopologicalSpace R]
    {x : Hy (Matrix ι ι R)} {a : Matrix ι ι R}

lemma Limit.matrix (h : ∀ i j, Limit (x i j) (a i j)) : Limit x a :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

lemma Limit.entry (h : Limit x a) (i j) : Limit (x i j) (a i j) :=
  h.map (continuous_id.matrix_elem i j).continuousAt

end

lemma Limit.stf {R : Type*} [NontriviallyNormedField R]
    {x : Hy (Matrix (Fin 2) (Fin 2) R)} {a : Matrix (Fin 2) (Fin 2) R}
    (h : Limit x a) :
    Limit (stf R x) (stf R a) :=
  h.map (by
    change ContinuousAt (fun A => Aᵀ + A - A.trace • 1) a
    fun_prop)

namespace Spark

variable {E F : Type*}

def imag (A : M2C) : M2 := Matrix.of fun i j => (A i j).im

lemma stf_imag (A : M2C) : stf ℝ (imag A) = imag (stf ℂ A) := by
  ext i j
  simp [stf_apply, imag, Matrix.trace, Matrix.one_apply]
  split <;> simp

lemma tag_imag (l : Spark E) (r) (B) :
    imag (l.tag r B) = (l.c * I ^ r).im • B := by
  ext i j
  simp [tag, imag]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def d (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

section
variable {x : E} {f : E → F} {m : ℕ}

lemma cd_d (h : ContDiffAt ℝ (↑m+1) f x) (v) :
    ContDiffAt ℝ m (d v f) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma jet_d {b : Budget} {f : Hy (E → F)} {x : Hy E} {A : Hy ℝ}
    (h : JetAt b (m+1) A f x) (v) : JetAt b m A (d v f) x := by
  have hd := h.fderiv.clm_apply_const (c := v) (.const _)
  simp only [one_mul] at hd
  exact hd

end

lemma exists_imlim {a : Hy (E → ℂ)} {x : Hy E}
    (h : JetAt .base 1 1 a x) (v) :
    ∃ c, Limit (d v a x).im c := by
  obtain ⟨c, hc⟩ := Limit.exists_of_bound (Budget.bound_base.mp (jet_d (m := 0) h v).val)
  exact ⟨_, hc.map Complex.continuous_im.continuousAt⟩

/-! ## Second-order asymptotics -/

def signal (k : ℝ) (φ : E → ℝ) (a : E → ℂ) : E → ℝ :=
  fun x => (oscillate k φ a x).re

section
variable {x : E} {φ : E → ℝ} {a : E → ℂ} (k : ℝ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma signal_eq (hz : φ x = 0) : signal k φ a x = (a x).re := by
  simp [signal, oscillate, hz]

lemma signal_cd {m : ℕ} (hφ : ContDiffAt ℝ m φ x) (ha : ContDiffAt ℝ m a x) :
    ContDiffAt ℝ m (signal k φ a) x := by
  exact Complex.reCLM.contDiff.comp_contDiffAt x
    (((contDiffAt_const (c := I * k)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x hφ)).cexp.mul ha)

def update (k : ℝ) (φ : E → ℝ) (a : E → ℂ) (w x : E) : ℂ :=
  I * k * (d w φ x) * a x + d w a x

lemma d_signal (hφ : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x) (w) :
    d w (signal k φ a) x = signal k φ (update k φ a w) x := by
  have h := Complex.reCLM.hasFDerivAt.comp x
    (((hasFDerivAt_const (I * k) x).mul
      (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt)).cexp.mul ha.hasFDerivAt)
  change HasFDerivAt (signal k φ a) _ x at h
  rw [d, h.fderiv]
  unfold signal oscillate update d
  rw [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  apply congrArg
  simp
  ring

lemma d2_signal (hz : φ x = 0) (hφ : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 a x) (v w) :
    d v (d w (signal k φ a)) x =
      -k ^ 2 * d v φ x * d w φ x * (a x).re +
      k * (-(d v φ x) * (d w a x).im -
        d v (d w φ) x * (a x).im - d w φ x * (d v a x).im) +
      (d v (d w a) x).re := by
  have eq : d w (signal k φ a) =ᶠ[𝓝 x] signal k φ (update k φ a w) := by
    filter_upwards [hφ.eventually (by simp), ha.eventually (by simp)] with y hf hg
    exact d_signal k (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)) w
  have h := (((hasFDerivAt_const (I * k) x).mul
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (((cd_d (m := 1) hφ w).differentiableAt (by simp)).hasFDerivAt))).mul
    (ha.differentiableAt (by simp)).hasFDerivAt).add
      ((cd_d (m := 1) ha w).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (update k φ a w) _ x at h
  rw [d, eq.fderiv_eq, ← d, d_signal k (hφ.differentiableAt (by simp)) h.differentiableAt,
    signal_eq k hz, update]
  simp only [d, h.fderiv]
  simp [update, d]
  ring

end

section
variable {x : E} {φ : Hy (E → ℝ)} {a : Hy (E → ℂ)}

lemma limit_signal_d2 {v w : E} {c av aw fv fw h : ℝ}
    (hz : Ev (φ x = 0)) (hφ : Ev (ContDiffAt ℝ 2 φ x))
    (ha : JetAt .base 2 1 a x)
    (hc : Limit (a x).im c)
    (hav : Limit (d v a x).im av) (haw : Limit (d w a x).im aw)
    (hv : Limit (d v φ x) fv) (hw : Limit (d w φ x) fw)
    (hh : Limit (d v (d w φ) x) h) :
    Limit (K⁻¹ * d v (d w (signal K φ a)) x +
      K * d v φ x * d w φ x * (a x).re)
      (-fv * aw - h * c - fw * av) := by
  obtain ⟨_, had⟩ := Limit.exists_of_bound (Budget.bound_base.mp
    (jet_d (m := 0) (jet_d (m := 1) ha w) v).val)
  have hl := (((hv.neg.mul haw).sub (hh.mul hc)).sub (hw.mul hav)).add
    (inv_freq.mul had.re)
  rw [zero_mul, add_zero] at hl
  apply hl.congr
  filter_upwards [hz, hφ, ha.cd] with _ hz hφ ha
  rw [d2_signal K hz hφ ha]
  field_simp [freq_pos.ne']
  ring

end

def resizeL (r : ℕ) : Hy (ℝ × E →L[ℝ] ℝ × E) :=
  ((K ^ r)⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

lemma resizeL_apply [UIdx] (r : ℕ) (z : ℝ × E) : resizeL r z = resize r z := by
  simp [resizeL, resize, div_eq_inv_mul]

lemma resize_cd [UIdx] (r : ℕ) (m : ℕ) : ContDiff ℝ m (resize (E := E) r) := by
  rw [← show ⇑(resizeL r) = resize (E := E) r from funext (resizeL_apply r)]
  exact (resizeL (E := E) r).contDiff

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma resize_slice [UIdx] (r : ℕ) (z : E) : resize r (0, z) = (0, z) := by
  simp [resize]

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (L : E →L[ℝ] F) {f : F → G} {x : E}

lemma d_comp (h : DifferentiableAt ℝ f (L x)) (v) :
    d v (f ∘ L) x = d (L v) f (L x) := by
  rw [d, (h.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  rfl

lemma d2_comp' (h : ContDiffAt ℝ 2 f (L x)) (v w) (b : ℝ) (w' : F) (hw : L w = b • w') :
    d v (d w (f ∘ L)) x = b • d (L v) (d w' f) (L x) := by
  have hh : d w (f ∘ L) =ᶠ[𝓝 x] b • (d w' f ∘ L) := by
    filter_upwards [L.continuous.continuousAt.eventually (h.eventually (by simp))] with y hy
    rw [d_comp L (hy.differentiableAt (by simp)), hw, d, map_smul]
    rfl
  rw [d, hh.fderiv_eq, ((((cd_d (m := 1) h w').differentiableAt (by simp)).hasFDerivAt.comp x
    L.hasFDerivAt).const_smul b).fderiv]
  rfl

end

section
variable (l : Spark E)

def grad (w : ℝ × E) := d w l.phase 0

def core : Hy M2 := Matrix.of fun i j => (l.amp i j 0).re

def mixed (r : ℕ) (v : E) (w : ℝ × E) : Hy M2 :=
  Matrix.of fun i j => d (0, v) (d w (l.drive r i j)) 0

end

namespace Glow

section

variable {l : Spark E} {m r : ℕ} {B : M2}
    (h : l.Glow m r 0 B)

include h

lemma cd_drive (i j) : Ev (ContDiffAt ℝ m (l.drive r i j) 0) := by
  filter_upwards [(h.jet i j).cd] with _ ha
  refine signal_cd K (ContDiffAt.comp _ ?_ (resize_cd r m).contDiffAt) ha
  rw [show resize r 0 = ((0, 0) : ℝ × E) from resize_slice ..]
  exact h.cd

lemma c_entry (i j) :
    Limit (l.amp i j 0) (l.c * ((1 : M2) i j : ℂ)) := by
  rw [show ((1 : M2) i j : ℂ) = (1 : M2C) i j by
    simp only [Matrix.one_apply]; split <;> simp]
  exact h.value i j

lemma core_lim : Limit l.core (l.c.re • (1 : M2)) := by
  refine Limit.matrix fun i j => ?_
  simpa [core] using (h.c_entry i j).re

lemma exists_slope_lim (hm : 1 ≤ m) (w : ℝ × E) :
    ∃ a, Limit (imag (l.slope 0 w)) a := by
  choose a ha using fun i j =>
    exists_imlim ((h.jet i j).of_le (.of_forall hm)) w
  exact ⟨Matrix.of a, Limit.matrix fun i j => ha i j⟩

private lemma d2_lim (hm : 2 ≤ m) (v : E) (w : ℝ × E)
    {b : Hy ℝ} {b' : ℝ} {V W : M2}
    (hw : ∀ [UIdx], resize r w = b • w) (hb : Limit b b')
    (hv : Limit (imag (l.slope 0 (0, v))) V)
    (ha : Limit (imag (l.slope 0 w)) W) :
    Limit (K⁻¹ • l.mixed r v w +
      (K * l.grad (0, v) * (b * l.grad w)) • l.core)
      (-(l.grad (0, v)) • W -
        (b' * d (0, v) (d w l.phase) 0) • (l.c.im • (1 : M2)) -
        (b' * l.grad w) • V) := by
  have eq [UIdx] : (resize r : ℝ × E → ℝ × E) = resizeL r :=
    (funext (resizeL_apply _)).symm
  have cd [UIdx] : ContDiffAt ℝ 2 l.phase (resizeL r 0) := by
    rw [map_zero]
    exact h.cd.of_le (by exact_mod_cast hm)
  have ev [UIdx] : d (0, v) (l.phase ∘ resize r) 0 = l.grad (0, v) := by
    rw [eq, d_comp _ (cd.differentiableAt (by simp)), map_zero, resizeL_apply, resize_slice]
    rfl
  have ew [UIdx] : d w (l.phase ∘ resize r) 0 = b * l.grad w := by
    rw [eq, d_comp _ (cd.differentiableAt (by simp)), map_zero, resizeL_apply, hw, d, map_smul]
    rfl
  refine Limit.matrix fun i j => ?_
  have hc := (h.c_entry i j).map Complex.continuous_im.continuousAt
  simp at hc
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (limit_signal_d2 (φ := l.phase ∘ resize r)
    (x := 0) (v := (0, v)) (w := w) ?_ ?_ ((h.jet i j).of_le (.of_forall hm)) hc
    (hv.entry i j) (ha.entry i j) ?_ ?_ ?_).congr ?_
  · exact .of_forall (by intro; rw [eq, Function.comp_apply, map_zero]; exact h.zero)
  · exact .of_forall (by intro; rw [eq]; exact cd.comp _ (resizeL (E := E) r).contDiff.contDiffAt)
  · simp only [ev]; exact Limit.const _
  · simp only [ew]; exact hb.mul (Limit.const _)
  · refine (hb.mul (Limit.const _)).congr (.of_forall ?_)
    intro
    rw [eq, d2_comp' _ cd _ _ b w (by rw [← eq]; exact hw), map_zero,
      resizeL_apply, resize_slice, smul_eq_mul]
  · exact .of_forall (by intro; rw [ev, ew]; rfl)

end

private lemma imag_continuous : Continuous imag := by
  unfold imag
  exact continuous_matrix fun i j =>
    Complex.continuous_im.comp (continuous_id.matrix_elem i j)

lemma turn (n) (c : ℂ) : (I ^ (n + 1) * c).re = -(c * I ^ n).im := by
  rw [pow_succ', mul_assoc, mul_comm (I ^ n)]
  simp

private lemma change_lim {A : Type*} [TopologicalSpace A] {x y : Hy A} {a b}
    (h : Limit x a) (e : a = b) (xy : Ev (x = y)) : Limit y b :=
  e ▸ h.congr xy

private lemma cancel_mixed {A : Type*} [AddCommGroup A] [Module ℝ A]
    {r d : ℕ} (hr : r + 1 ≤ d) (hd : 2 ≤ d)
    {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (x y : A) :
    k⁻¹ ^ (d - (r + 1)) • (k⁻¹ • x + (k * a * (k⁻¹ ^ r * b)) • y) -
      k⁻¹ ^ (d - 2) • a • b • y = k⁻¹ ^ d • k ^ r • x := by
  rw [smul_add, add_sub_assoc]
  simp only [smul_smul, pow_sub₀ _ (inv_ne_zero hk) hr, pow_sub₀ _ (inv_ne_zero hk) hd]
  refine (congrArg₂ (· + ·)
    (congrArg (· • x) ?_)
    (sub_eq_zero.mpr (congrArg (· • y) ?_))).trans (add_zero _)
  · rw [pow_succ, mul_inv_rev, inv_inv, inv_pow, inv_pow, inv_inv, mul_comm k,
      ← mul_assoc, mul_inv_cancel_right₀ hk]
  · rw [pow_succ, pow_two, mul_inv_rev, inv_inv]
    have nz : k⁻¹ ^ r ≠ 0 := pow_ne_zero _ (inv_ne_zero hk)
    generalize k⁻¹ ^ r = t at *
    field_simp

lemma mixed_lim {l : Spark E} {m r : ℕ} {B : M2}
    (h : l.Glow m r 0 B)
    (hm : 2 ≤ m) (v : E)
    (d : ℕ) (hr : r + 1 ≤ d) (hd : 2 ≤ d) :
    Limit (K⁻¹ ^ d • K ^ r • l.mixed r v (1, 0))
      ((if d = r + 1 then (I ^ d * l.c).re • l.grad (0, v) • B else 0) -
        (if d = 2 then
          l.grad (0, v) • l.grad (1, 0) • l.c.re • (1 : M2)
         else 0)) := by
  obtain ⟨V, hv⟩ := h.exists_slope_lim (by omega) (0, v)
  obtain ⟨W, hw⟩ := h.exists_slope_lim (by omega) (1, 0)
  have hx := h.d2_lim hm v (1, 0)
    (by intro; simp [resize, inv_pow]) (inv_freq.pow r) hv hw
  have hy := ((inv_freq.pow (d - (r + 1))).smul hx).sub
    ((inv_freq.pow (d - 2)).smul
      ((Limit.const (l.grad (0, v))).smul
        ((Limit.const (l.grad (1, 0))).smul h.core_lim)))
  apply change_lim hy
  · apply congrArg₂ (· - ·)
    · split
      · subst d
        have hr0 : 0 < r := by omega
        rw [hw.unique ((h.slow' hr0).map imag_continuous.continuousAt), tag_imag,
          turn, zero_pow hr0.ne']
        simp only [Nat.sub_self, pow_zero, one_mul, zero_mul, zero_smul, sub_zero, smul_smul,
          neg_mul]
        rw [mul_comm (l.grad ..)]
      · rw [zero_pow (by omega), zero_smul]
    · split
      · subst d; simp
      · rw [zero_pow (by omega), zero_smul]
  · exact .of_forall (by intro; exact cancel_mixed hr hd freq_pos.ne' _ _ _ _)

section
variable {l : Spark E} {m : ℕ} {B : M2} (h : l.Glow m 0 0 B)
include h

omit h in
private lemma stfSlope (w : ℝ × E) {T : M2C} {W : M2}
    (hw : Limit (stf ℂ (l.slope 0 w)) (stf ℂ T))
    (hl : Limit (imag (l.slope 0 w)) W) :
    stf ℝ W = stf ℝ (imag T) := by
  apply hl.stf.unique
  simp only [stf_imag]
  exact hw.map imag_continuous.continuousAt

private lemma stfSpatial (v : E) {V : M2} (hl : Limit (imag (l.slope 0 (0, v))) V) :
    stf ℝ V = 0 := by
  rw [stfSlope (T := 0) _ _ hl]
  · exact map_zero _
  · rw [map_zero]
    exact h.clean v

private lemma stfMixed (hm : 2 ≤ m) (v : E) (w : ℝ × E) {S : M2}
    (hs : ∀ W, Limit (imag (l.slope 0 w)) W → stf ℝ W = S) :
    Limit (stf ℝ (K⁻¹ • l.mixed 0 v w +
      (K * (l.grad (0, v) * l.grad w)) • l.core)) (-(l.grad (0, v)) • S) := by
  obtain ⟨V, hv⟩ := h.exists_slope_lim (by omega) (0, v)
  obtain ⟨W, hw⟩ := h.exists_slope_lim (by omega) w
  have hx := h.d2_lim hm v w (by intro; simp [resize]) (Limit.const 1) hv hw
  simp only [one_mul, mul_assoc] at hx
  convert hx.stf using 1
  rw [map_sub, map_sub, map_smul, hs W hw, map_smul, map_smul, stf_one, smul_zero, smul_zero,
    map_smul, h.stfSpatial v hv, smul_zero, sub_zero, sub_zero]

private lemma stfSlow (hm : 2 ≤ m) (v : E) :
    Limit (stf ℝ (K⁻¹ • l.mixed 0 v (1, 0) +
      (K * (l.grad (0, v) * l.grad (1, 0))) • l.core))
      (-(l.grad (0, v)) • l.c.im • stf ℝ B) := by
  refine h.stfMixed hm _ _ fun W hw => ?_
  rw [stfSlope _ h.slow hw, tag_imag, pow_zero, mul_one, map_smul]

private lemma stfSpace (hm : 2 ≤ m) (v w : E) :
    Limit (stf ℝ (K⁻¹ • l.mixed 0 v (0, w) +
      (K * (l.grad (0, v) * l.grad (0, w))) • l.core)) 0 := by
  simpa only [smul_zero] using h.stfMixed hm v (0, w) (fun _ => h.stfSpatial w)

end

end Glow

/-! ## Jet tests -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (l : Spark (ι → ℝ))

def gradient (i : ι) := l.grad (0, Pi.single i 1)

def test (r : ℕ) (S : Finset (Multiset ι)) (w : S → ℝ) : Hy M2 :=
  Matrix.of fun i j => jetTest S w (fun y => l.drive r i j (0, y))

def tcoeff (r : ℕ) (s : Multiset ι) : Hy M2 :=
  Matrix.of fun i j => coeff (fun y => l.drive r i j (0, y)) s

omit [Fintype ι] in
lemma test_eq [UIdx] (r : ℕ) (S : Finset (Multiset ι)) (w : S → ℝ) :
    l.test r S w = ∑ s : S, w s • l.tcoeff r s.val := by
  ext i j
  simp [test, jetTest, tcoeff, Matrix.sum_apply]

end

namespace Glow

variable {l : Spark (ι → ℝ)} {m r : ℕ} {B : M2} {S : Finset (Multiset ι)} {w : S → ℝ}

theorem test_lim (h : l.Glow m r 0 B) (hm : 1 ≤ m)
    (n : ℕ) (hw : ∀ s : S, w s ≠ 0 → s.val.card ≤ n ∧ s.val.card ≤ m) :
    Limit (K⁻¹ ^ n • l.test r S w)
      ((jetSym S w n l.gradient * (I ^ n * l.c).re) • (1 : M2)) := by
  let R := ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)
  have hc : ContDiffAt ℝ m l.phase (R 0) := h.cd
  have hc' : DifferentiableAt ℝ l.phase (R 0) := hc.differentiableAt (by simp; omega)
  have hg (i : ι) : Limit (pd i (l.phase ∘ R) 0) (l.gradient i) := by
    rw [pd, (hc'.hasFDerivAt.comp 0 R.hasFDerivAt).fderiv]
    exact Limit.const _
  refine Limit.matrix fun i j => ?_
  have hr : JetAt .base m 1 R 0 :=
    .of_near R.contDiff.contDiffAt tendsto_const_nhds
  have hp : JetAt .base m 1 (l.phase ∘ R) 0 :=
    .of_near (hc.comp _ R.contDiff.contDiffAt) tendsto_const_nhds
  have ha : JetAt .base m 1 (l.amp i j ∘ R) 0 :=
    hr.comp_left (h.jet i j) (.const _)
  have hx := limit_jetTest w n m hw (.of_forall freq_pos.ne') inv_freq hp ha
    (.of_forall h.zero) hg (h.c_entry i j)
  rw [← mul_assoc (I ^ n), Complex.re_mul_ofReal, ← mul_assoc] at hx
  apply hx.congr (.of_forall ?_)
  intro
  simp only [test, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, drive, oscillate,
    Function.comp_apply, resize_slice]
  rfl

private lemma pair_coeff {f : ℝ × (ι → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f 0) (b a : ι) :
    coeff (fun x => f (0, x)) (b ::ₘ a ::ₘ 0) =
      d (0, Pi.single a 1) (d (0, Pi.single b 1) f) 0 := by
  let R := ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)
  change ContDiffAt ℝ 2 f (R 0) at hf
  have hc : ContDiffAt ℝ 2 (f ∘ R) 0 := hf.comp _ R.contDiff.contDiffAt
  change coeff (f ∘ R) _ = _
  rw [← coeff_pd b (by simp; exact hc),
    ← coeff_pd a (by simp; exact cd_d (m := 1) hc (Pi.single b 1))]
  simp
  have h := d2_comp' R (f := f) (x := 0) hf (Pi.single a 1) (Pi.single b 1)
    1 _ (one_smul ℝ _).symm
  rw [one_smul] at h
  exact h

private lemma stfCoeff (h : l.Glow m 0 0 B) (hm : 2 ≤ m)
    (s : Multiset ι) (hs : s.card ≤ 2) :
    Limit (stf ℝ (K⁻¹ • l.tcoeff 0 s +
      (K * if s.card = 2 then powMon s l.gradient else 0) • l.core)) 0 := by
  split
  next he =>
    obtain ⟨b, a, he⟩ := Multiset.card_eq_two.mp he
    rw [show s = b ::ₘ a ::ₘ 0 from he, powMon_cons, powMon_cons,
      show powMon 0 l.gradient = 1 by simp [powMon], mul_one, mul_comm (l.gradient b)]
    have ht : Ev (l.tcoeff 0 (b ::ₘ a ::ₘ 0) =
        l.mixed 0 (Pi.single a 1) (0, Pi.single b 1)) := by
      filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => h.cd_drive i j]
        with _ he
      ext i j
      exact pair_coeff ((he i j).of_le (by exact_mod_cast hm)) b a
    exact (h.stfSpace hm (Pi.single a 1) (Pi.single b 1)).congr
      (ht.mono fun ht => by rw [ht]; rfl)
  next he =>
    simp only [mul_zero, zero_smul, add_zero]
    have hl := (h.test_lim (S := {s}) (w := fun _ => 1) (by omega) 1
      (fun ⟨t, ht⟩ _ => by
        obtain rfl := Finset.mem_singleton.mp ht
        exact ⟨show t.card ≤ 1 by omega, show t.card ≤ m by omega⟩)).stf
    rw [map_smul, stf_one, smul_zero] at hl
    simpa [test_eq] using hl

private lemma stfTest (h : l.Glow m 0 0 B) (hm : 2 ≤ m)
    (hw : ∀ s : S, w s ≠ 0 → s.val.card ≤ 2) :
    Limit (stf ℝ (K⁻¹ • l.test 0 S w +
      (K * jetSym S w 2 l.gradient) • l.core)) 0 := by
  rw [show (0 : M2) = ∑ _s : S, (0 : M2) by simp]
  simp only [test_eq, Finset.smul_sum, jetSym, Finset.mul_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib, map_sum]
  refine Limit.sum fun s _ => ?_
  by_cases hs : w s = 0
  · simp only [hs, zero_smul, smul_zero, zero_mul, ite_self, mul_zero,
      add_zero, map_zero]
    exact Limit.const _
  refine change_lim ((Limit.const (w s)).smul (h.stfCoeff hm s.val (hw s hs)))
    (smul_zero _) (.of_forall ?_)
  intro
  rw [← map_smul, smul_add, smul_comm (w s) K⁻¹, smul_smul (w s), mul_left_comm,
    mul_ite, mul_zero]

/-! ## The obstruction -/

omit [DecidableEq ι] in
private lemma cne (h : l.Glow m r 0 B) (n : ℕ) :
    (I ^ n * l.c).re ≠ 0 ∧ (I ^ n * l.c).im ≠ 0 := by
  induction n with
  | zero =>
      rw [pow_zero, one_mul]
      exact ⟨h.re, h.im⟩
  | succ n ih =>
      rw [pow_succ', mul_assoc, Complex.I_mul_re, Complex.I_mul_im]
      exact ⟨neg_ne_zero.mpr ih.2, ih.1⟩

end Glow

/-- A jet equation for this pair at this frequency (on the real responses). -/
def Dull (l : Spark (ι → ℝ)) (r : ℕ) (v : ι → ℝ)
    (S : Finset (Multiset ι)) (w : S → ℝ) : Prop :=
  Limit (l.test r S w + K ^ r • l.mixed r v (1, 0)) 0

namespace Glow
variable {l : Spark (ι → ℝ)} {m r : ℕ} {B : M2} {S : Finset (Multiset ι)}
  {w : S → ℝ} {v : ι → ℝ}

theorem leading (h : l.Glow m r 0 B) (hm : 2 ≤ m)
    (hs : l.Dull r v S w) (n : ℕ) (hr : r + 1 ≤ n) (hn : 2 ≤ n)
    (hw : ∀ s : S, w s ≠ 0 → s.val.card ≤ n ∧ s.val.card ≤ m) :
    (jetSym S w n l.gradient +
      if n = 2 then l.grad (0, v) * l.grad (1, 0) else 0) • (1 : M2) +
      (if n = r + 1 then l.grad (0, v) • B else 0) = 0 := by
  have eq := ((inv_freq.pow n).smul hs)
  simp only [smul_add, smul_zero] at eq
  have e := ((h.test_lim (by omega) n hw).add (h.mixed_lim hm v n hr hn)).unique eq
  refine (smul_eq_zero.mp (Eq.trans ?_ e)).resolve_left (h.cne n).1
  rw [add_smul, add_right_comm, add_assoc, smul_add, smul_smul,
    mul_comm (I ^ n * l.c).re]
  refine congrArg₂ (· + ·) rfl ?_
  rw [smul_add, sub_eq_add_neg]
  apply congrArg₂
  · split
    · rfl
    · exact smul_zero _
  · split
    · subst n
      rw [Complex.I_sq, neg_one_mul, Complex.neg_re, smul_smul, smul_smul, smul_smul,
        neg_mul, neg_smul, mul_comm l.c.re]
    · simp

theorem stf_zero (h : l.Glow m 0 0 B) (hm : 2 ≤ m) (hs : l.Dull 0 v S w)
    (hv : l.grad (0, v) ≠ 0) (hw : ∀ s : S, w s ≠ 0 → s.val.card ≤ 2) :
    stf ℝ B = 0 := by
  have lead := h.leading hm hs 2 (by decide) le_rfl
    (fun s he => ⟨hw s he, (hw s he).trans hm⟩)
  simp only [ite_eq_left, ite_eq_right (by decide : 2 ≠ 0 + 1), add_zero, smul_eq_zero,
    one_ne_zero, or_false] at lead
  have e := (h.stfTest hm hw).add (h.stfSlow hm v)
  have t := (inv_freq.smul hs).stf
  simp only [pow_zero, one_smul, smul_zero, map_zero] at t
  rw [zero_add] at e
  suffices eq : -l.grad (0, v) • l.c.im • stf ℝ B = 0 by
    simpa [hv, h.im] using eq
  refine e.unique (t.congr (.of_forall ?_))
  intro
  rw [← map_add, add_add_add_comm, ← add_smul, ← mul_add, lead, mul_zero, zero_smul,
    add_zero, smul_add]

end Glow

/-! ## Change of ray variables -/

lemma jet_resize (m r : ℕ) (x : ℝ × E) :
    JetAt .base m 1 (resize r) x := by
  have hb : (K ^ r)⁻¹ ≲[Budget.base] 1 := by
    simp_rw [← inv_pow]
    exact Budget.bound_base.mpr ((abs_same _).2.trans (inv_freq.pow r).bound)
  have hi : JetAt .base m 1 id x := .id (.const _)
  have hf := hi.fst.const_smul hb
  simp only [id_eq, smul_eq_mul, one_mul, ← div_eq_inv_mul] at hf
  exact hf.prodMk hi.snd

section
variable (l : Spark F) (r : ℕ) (f : ℝ × E → F)

/-- Substitute ray parameters at scaled time. -/
def lift : Hy (ℝ × E → ℝ × F) :=
  fun y => (y.1, f (resize r y))

def precomp : Spark E where
  phase y := l.phase (y.1, f y)
  amp i j := l.amp i j ∘ lift r f
  c := l.c

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma drive_precomp [UIdx] (i j) :
    (l.precomp r f).drive r i j = l.drive r i j ∘ lift r f := rfl

lemma lift_start [UIdx] (x : E) : lift r f (0, x) = (0, f (0, x)) := by
  simp [lift]

end

section

variable {l : Spark F} {m r : ℕ} {B : M2} {f : ℝ × E → F} {x : E}
    (hc : ContDiffAt ℝ m f (0, x))
include hc

lemma jet_lift : JetAt .base m 1 (lift r f) (0, x) := by
  have hj : JetAt .base m 1 f (resize r (0, x)) := by
    simp_rw [resize_slice]
    exact .of_near hc tendsto_const_nhds
  exact (JetAt.id (.const _)).fst.prodMk
    ((jet_resize m r _).comp_left hj (.const m))

namespace Glow

variable (hm : m ≠ 0) (h : l.Glow m r (f (0, x)) B)
include h hm

private lemma slope_precomp (v : ℝ × E) :
    Ev ((l.precomp r f).slope x v =
      l.slope (f (0, x)) (v.1, fderiv ℝ f (0, x) (resize r v))) := by
  have hn : (m : ℕ∞ω) ≠ 0 := by simpa
  filter_upwards [eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (h.jet i j).cd] with _ hd
  have hA := (resizeL (E := E) r).hasFDerivAt (x := (0, x))
  rw [show ⇑(resizeL (E := E) r) = resize r from funext (resizeL_apply _)] at hA
  have hL := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0, x))).prodMk
    ((show DifferentiableAt ℝ f (resize r (0, x)) from
      by rw [resize_slice]; exact hc.differentiableAt hn).hasFDerivAt.comp _ hA)
  rw [resize_slice] at hL
  change HasFDerivAt (lift r f) _ _ at hL
  ext i j
  have ht : DifferentiableAt ℝ (l.amp i j) (lift r f (0, x)) := by
    rw [lift_start]
    exact (hd i j).differentiableAt hn
  change (fderiv ℝ (l.amp i j ∘ lift r f) _ _) = _
  rw [(ht.hasFDerivAt.comp _ hL).fderiv, lift_start, ← resizeL_apply]
  rfl

private lemma slope_slow :
    Ev ((l.precomp r f).slope x (1, 0) =
      l.slope (f (0, x)) (1, 0) +
      K⁻¹ ^ r • l.slope (f (0, x)) (0, fderiv ℝ f (0, x) (1, 0))) := by
  filter_upwards [h.slope_precomp hc hm (1, 0)] with _ he
  rw [he, show resize r ((1, 0) : ℝ × E) = K⁻¹ ^ r • (1, 0) by simp [resize, inv_pow],
    map_smul]
  let z := fderiv ℝ f (0, x) (1, 0)
  rw [show ((1 : ℝ), K⁻¹ ^ r • z) = (1, 0) + K⁻¹ ^ r • (0, z) by simp]
  ext i j
  simp only [slope, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul]
  rfl

theorem precomp : (l.precomp r f).Glow m r x B := by
  refine ⟨h.re, h.im, ?_, h.zero, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffAt.comp _ (f := fun y => (y.1, f y)) h.cd (contDiffAt_fst.prodMk hc)
  · intro i j
    refine (jet_lift hc).comp_left (g := l.amp i j) ?_ (.const _)
    simp_rw [lift_start]
    exact h.jet ..
  · intro i j
    exact (h.value i j).congr (.of_forall (by intro; exact congrArg _ (lift_start ..).symm))
  · intro v
    refine (h.clean (fderiv ℝ f (0, x) (0, v))).congr ((h.slope_precomp hc hm (0, v)).mono ?_)
    intro _ he
    rw [he, resize_slice]
  · refine change_lim (h.slow.add ((inv_freq.pow r).smul
      (h.clean (fderiv ℝ f (0, x) (1, 0))))) ?_ ((h.slope_slow hc hm).mono ?_)
    · rw [smul_zero, add_zero]; rfl
    · intro _ he
      rw [he, map_add, LinearMap.map_smul_of_tower]
  · intro hr
    refine Limit.matrix fun i j => ?_
    have hd := jet_d (m := 0) ((h.jet i j).of_le (.of_forall (show 1 ≤ m by omega)))
      (0, fderiv ℝ f (0, x) (1, 0))
    obtain ⟨_, hl⟩ := Limit.exists_of_bound (Budget.bound_base.mp hd.val)
    refine change_lim (((h.slow' hr).entry i j).add ((inv_freq.pow r).smul hl)) ?_
      ((h.slope_slow hc hm).mono ?_)
    · rw [zero_pow hr.ne', zero_smul, add_zero]; rfl
    · intro _ he
      rw [he]; rfl

end Glow

end

end Spark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
