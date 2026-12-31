module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonstationary phase

Rapid decay of a compactly supported oscillatory integral given pointwise jet bounds.

* `NSP.ibp`: integration by parts along a vector field.
* `nonstationary`: rapid decay. Phase jets and reciprocal of gradient norm
  bounded in a budget. More general versions:
  `nonstationary_jet` for a single order (possibly a hypernatural,
  when the budget is suitably power-closed),
  `nonstationary_rel` for relative bounds on gradient jets,
  `nonstationary_field` for a given vector field differentiating the phase to 1.

Proof: ordinary IBP iterates (`NSP.iterate`) with an explicit cost
`C^k` for `k` steps, assuming each costs `C` on pointwise jets, losing
one order. We bound the one-step cost on the relevant data using
`jetAt_uniform` (`NSP.has_step_bound`).

Used for the oscillatory tests as in MS Hm and [V]/M.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

noncomputable section

open scoped Grow

open scoped FastInstances FastInstances.Normed
open Set Filter MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type*} [Fintype ι]

namespace NSP

@[expose] public def expn (n : ℝ) (φ : E → ℝ) (x : E) := Complex.exp (Complex.I * n * (φ x : ℂ))

/-- Amplitude after one IBP, up to a sign and factor of `I*n`. -/
@[expose] public def div (v : ι → E) (w : ι → E → ℝ) (a : E → F) (x : E) : F :=
  ∑ i, fderiv ℝ (fun y => w i y • a y) x (v i)

theorem fderiv_expn {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x)
    (n : ℝ) (v : E) :
    fderiv ℝ (expn n φ) x v = expn n φ x * (Complex.I * n * (fderiv ℝ φ x v : ℂ)) := by
  rw [show fderiv ℝ (expn n φ) x = _ from
    (((Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul
      (Complex.I * n)).cexp).fderiv]
  rfl

section Ordinary

variable {S : Set E} {a : E → F} {φ : E → ℝ} {n : ℝ}

theorem ds_zero (hS : IsClosed S) (h : ∀ x ∉ S, a x = 0) (w : E → ℝ) (v : E)
    (x : E) (hx : x ∉ S) :
    fderiv ℝ (fun y => w y • a y) x v = 0 := by
  have hz : (fun y => w y • a y) =ᶠ[nhds x] 0 :=
    (hS.isOpen_compl.eventually_mem hx).mono fun y hy => by dsimp; rw [h y hy, smul_zero]
  rw [hz.fderiv_eq, fderiv_zero]
  rfl

public theorem div_zero (hS : IsClosed S) (h : ∀ x ∉ S, a x = 0) (v : ι → E) (w : ι → E → ℝ)
    (x : E) (hx : x ∉ S) : div v w a x = 0 :=
  Finset.sum_eq_zero fun i _ => ds_zero hS h (w i) (v i) x hx

section IBP

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
public theorem integ (hS : IsCompact S) (h : ∀ x ∈ S, ContinuousAt a x)
    (z : ∀ x ∉ S, a x = 0) : Integrable a μ := by
  classical
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun x =>
    if hx : x ∈ S then h x hx else continuousAt_const.congr
      ((hS.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => (z y hy).symm)
  exact hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hS fun x hx =>
    by_contra fun hx' => hx (z x hx'))

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

@[expose] public def osc (μ : Measure E) (n : ℝ) (φ : E → ℝ) (a : E → F) : F :=
  ∫ x, expn n φ x • a x ∂μ

public theorem ibp {v : ι → E} {w : ι → E → ℝ}
    (hS : IsCompact S) (hp : ∀ x ∈ S, ContDiffAt ℝ 1 φ x)
    (hw : ∀ x ∈ S, ∀ i, ContDiffAt ℝ 1 (w i) x)
    (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x) (z : ∀ x ∉ S, a x = 0) :
    osc μ n φ (div v w a) = -((Complex.I * n) • osc μ n φ
      (fun x => (∑ i, fderiv ℝ φ x (v i) * w i x) • a x)) := by
  have hc x (hx : x ∈ S) : ContDiffAt ℝ 1 (expn n φ) x :=
    ((contDiffAt_const (c := Complex.I*n)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x (hp x hx))).cexp
  let g i y := w i y • a y
  have zg i x (hx : x ∉ S) : g i x = 0 := by dsimp [g]; rw [z x hx, smul_zero]
  have sg i : tsupport (g i) ⊆ S :=
    closure_minimal (fun x hx => by_contra fun hn => hx (zg i x hn)) hS.isClosed
  have cg i x : ContDiffAt ℝ 1 (g i) x := by
    by_cases hx : x ∈ S
    · exact (hw x hx i).smul (ha x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (sg i h)))
  have int₁ i : Integrable (fun x => expn n φ x • fderiv ℝ (g i) x (v i)) μ :=
    integ hS (fun x hx => (hc x hx).continuousAt.smul
      (((cg i x).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const))
      (fun x hx => by rw [ds_zero hS.isClosed z _ _ x hx, smul_zero])
  have int₂ i : Integrable (fun x => fderiv ℝ (expn n φ) x (v i) • g i x) μ :=
    integ hS (fun x hx =>
      (((hc x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).smul
        (cg i x).continuousAt) (fun x hx => by rw [zg i x hx, smul_zero])
  have int₃ i : Integrable (fun x => expn n φ x • g i x) μ :=
    integ hS (fun x hx => (hc x hx).continuousAt.smul (cg i x).continuousAt)
      (fun x hx => by rw [zg i x hx, smul_zero])
  have step i := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (int₂ i) (int₁ i) (int₃ i)
    (fun x hx => (hc x (sg i hx)).differentiableAt one_ne_zero)
    (fun x _ => (cg i x).differentiableAt one_ne_zero)
  unfold osc div
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => int₁ i)]
  simp only [step, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => int₂ i), ← integral_smul]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change ∑ i, _ = _
  by_cases hx : x ∈ S
  · have hcast (r : ℝ) (z : F) : (r : ℂ) • z = r • z :=
      IsScalarTower.algebraMap_smul ℂ r z
    simp only [g, fderiv_expn ((hp x hx).differentiableAt one_ne_zero), mul_smul,
      hcast, ← Finset.smul_sum]
    simp only [← mul_smul, ← Finset.sum_smul]
    rw [mul_comm (expn n φ x), mul_smul, mul_smul n, smul_comm (expn n φ x) n]
  · simp only [g, z x hx, smul_zero, Finset.sum_const_zero]

/-- Cost of applying one divergence. -/
def StepBound (k : ℕ) (v : ι → E) (w : ι → E → ℝ) (S : Set E) (C : ℝ) : Prop :=
  ∀ m < k, ∀ (g : E → F) (x : E), x ∈ S → ContDiffAt ℝ (m+1 : ℕ) g x →
    ContDiffAt ℝ m (div v w g) x ∧
    jnorm m (div v w g) x ≤ C * jnorm (m+1) g x

theorem iterate {v : ι → E} {w : ι → E → ℝ} {C : ℝ} {k : ℕ}
    (hS : IsCompact S) (hp : ∀ x ∈ S, ContDiffAt ℝ 1 φ x)
    (hw : ∀ x ∈ S, ∀ i, ContDiffAt ℝ k (w i) x)
    (hid : ∀ x ∈ S, ∑ i, fderiv ℝ φ x (v i) * w i x = 1)
    (hC : 0 < C) (cost : StepBound (F := F) k v w S C)
    {m : ℕ} (hm : m ≤ k) {A : ℝ}
    (ha : ∀ x ∈ S, ContDiffAt ℝ m a x ∧ jnorm m a x ≤ A)
    (z : ∀ x ∉ S, a x = 0) :
    ‖osc μ n φ a‖ * |n|^m ≤ C^m * A * μ.real S := by
  induction m generalizing A a with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, one_mul, osc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
    · refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top (fun x hx => ?_)
      rw [norm_smul, expn, mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_le_jnorm ..).trans (ha x hx).2
    · exact fun x hx => by rw [z x hx, smul_zero]
  | succ m ih =>
    have ib := ibp (v := v) (μ := μ) (n := n) hS hp (fun x hx i =>
      (hw x hx i).of_le (by exact_mod_cast Nat.one_le_of_lt hm))
      (fun x hx => (ha x hx).1.of_le (by exact_mod_cast Nat.succ_pos _)) z
    have he : (fun x => (∑ i, fderiv ℝ φ x (v i) * w i x) • a x) = a := by
      funext x
      by_cases hx : x ∈ S
      · rw [hid x hx, one_smul]
      · rw [z x hx, smul_zero]
    rw [he] at ib
    replace ib := congrArg norm ib
    rw [norm_neg, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_comm] at ib
    rw [pow_succ', ← mul_assoc, ← ib, pow_succ, mul_assoc (C^m)]
    refine ih (Nat.le_of_succ_le hm) (fun x hx => ?_) (div_zero hS.isClosed z v w)
    obtain ⟨hc,h⟩ := cost m hm a x hx (ha x hx).1
    exact ⟨hc, h.trans (mul_le_mul_of_nonneg_left (ha x hx).2 hC.le)⟩

end IBP

end Ordinary

variable {b : Budget} {k : Hy ℕ} {A n : Hy ℝ} {S : Hy (Set E)}
  {a : Hy (E → F)} {φ : Hy (E → ℝ)} {v : Hy (ι → E)} {w : Hy (ι → E → ℝ)}

theorem has_step_bound (hk : b.PowClosed k) (hv : ∀ i, ‖v i‖ ≲[b] 1)
    (hw : ∀ x : Hy E, Ev (x ∈ S) → ∀ i, JetAt b k 1 (w i) x) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (StepBound (F := F) k v w S C) := by
  let p : Hy (ℕ × (E → F) × E → Prop) :=
    fun (m,g,x) => m < k ∧ x ∈ S ∧ ContDiffAt ℝ (m+1 : ℕ) g x
  refine (jetAt_uniform b p Prod.fst
    (fun t => jnorm (t.1+1) t.2.1 t.2.2) (fun t => div v w t.2.1) (fun t => t.2.2) ?_).elim
      (fun C ⟨hC, cp, h⟩ => ?_)
  swap
  · refine ⟨C, hC, cp, ?_⟩
    filter_upwards [h] with _ hi
    intro m hm g x hx cg
    obtain ⟨hc,h⟩ := hi (m,g,x) ⟨hm,hx,cg⟩
    rw [abs_of_nonneg (jnorm_nonneg ..)] at h
    exact ⟨hc,h⟩
  · intro t ht
    let m : Hy ℕ := t.1
    let g : Hy (E → F) := t.2.1
    let x : Hy E := t.2.2
    change Ev (m+1 ≤ k ∧ x ∈ S ∧ ContDiffAt ℝ (m+1 : ℕ) g x) at ht
    have hg : JetAt b (m+1) (jnorm (m+1) g x) g x := ⟨ht.right.right,.rfl⟩
    refine JetAt.sum (f := fun i y => fderiv ℝ (fun y => w i y • g y) y (v i)) fun i _ => ?_
    have hm := ((hw x ht.right.left i).of_le ht.left).smul hg (hk.of_le ht.left)
    simpa only [one_mul] using hm.fderiv.clm_apply_const (c := v i) (hv i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (hk : b.PowClosed k) (hv : ∀ i, ‖v i‖ ≲[b] 1)
    (hS : Ev (IsCompact S)) (z : Ev (∀ x ∉ S, a x = 0))
    (h : ∀ x : Hy E, Ev (x ∈ S) →
      Ev (ContDiffAt ℝ 1 φ x) ∧
      Ev (∑ i, fderiv ℝ φ x (v i) * w i x = 1) ∧
      (∀ i, JetAt b k 1 (w i) x) ∧
      JetAt b k A a x) :
    ‖osc μ n φ a‖ * |n|^k ≲[b] A * μ.real S := by
  obtain ⟨C, hC, cp, cost⟩ := has_step_bound (F := F) (k := k) (S := S) (v := v) (w := w) hk hv
    (fun x hx => (h x hx).2.2.1)
  obtain ⟨D, hD, _, hd⟩ := jetAt_uniform b (· ∈ S) (fun _ => k) (fun _ => A) (fun _ => a)
    id (fun x hx => (h x hx).2.2.2)
  have hp : Ev (∀ x ∈ S, ContDiffAt ℝ 1 φ x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  have hid : Ev (∀ x ∈ S, ∑ i, fderiv ℝ φ x (v i) * w i x = 1) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).2.1
  have hw : Ev (∀ x ∈ S, ∀ i, ContDiffAt ℝ k (w i) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      eventually_all.mpr fun i => ((h x hx).2.2.1 i).cd
  calc
    _ ≲[b] C^k * (D * |A|) * μ.real S := by
      apply Budget.Bound.of_le (.of_forall (by intro; positivity))
      filter_upwards [hS, hp, hid, hw, cp, cost, hd, z] with _ hs hp hid hw hc cost hd z
      exact iterate hs hp hw hid hc cost le_rfl hd z
    _ ≲[b] _ := ((hk hC).mul_left (hD.mul_left (.abs .rfl))).mul .rfl

end NSP

variable {b : Budget} {k : Hy ℕ} {A n : Hy ℝ} {x : Hy E}

public theorem JetAt.inv_real {f : Hy (E → ℝ)} (h : JetAt b k A f x)
    (ha : A ≲[b] f x) (hn : Ev (f x ≠ 0)) (hk : b.PowClosed k) :
    JetAt b k A⁻¹ (fun y => (f y)⁻¹) x := by
  have hinv : JetAt b k 1 (fun y : ℝ => y⁻¹) 1 := by
    apply JetAt.of_iter (.of_forall (contDiffAt_inv ℝ one_ne_zero))
    intro j hj
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      iter_deriv_inv, one_zpow, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Real.norm_natCast]
    exact (hk.of_le hj).factorial
  have hu : JetAt b k 1 (fun y => (f x)⁻¹ • f y) x :=
    (h.const_smul (.refl _)).mono (by ugrow [ha])
  have hv := hu.comp_left (hinv.congr_point (hn.mono fun h => (inv_mul_cancel₀ h).symm)) hk
  apply JetAt.congr ((hv.const_smul (c := (f x)⁻¹) (.refl _)).mono ?_)
  · filter_upwards [hn] with _ hn
    apply Eventually.of_forall
    intro y
    simp only [smul_eq_mul, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · have : |f x| ≲[b] A := by simpa only [Real.norm_eq_abs] using h.val
    ugrow [hn, ha, this]

variable [FiniteDimensional ℝ E] {φ : Hy (E → ℝ)} {a : Hy (E → F)} {S : Hy (Set E)}

namespace NSP

open ContinuousLinearMap

def Q (v : Module.Basis ι ℝ E) (L : E →L[ℝ] ℝ) := ∑ i, L (v i) * L (v i)

theorem Q_le (v : Module.Basis ι ℝ E) : ∃ C : ℝ, ∀ L : E →L[ℝ] ℝ, ‖L‖^2 ≤ C * Q v L := by
  let w (i : ι) := (v.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖w i‖^2, fun L => ?_⟩
  have e : ∑ i, (w i).smulRight (L (v i)) = L := by
    ext y
    simp only [sum_apply, smulRight_apply]
    change ∑ i, v.repr y i • L (v i) = _
    simp only [← map_smul, ← map_sum, v.sum_repr]
  have h := norm_sum_le Finset.univ (fun i => (w i).smulRight (L (v i)))
  rw [e] at h
  simp only [norm_smulRight_apply] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [Q, Real.norm_eq_abs, sq_abs, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖L (v i)‖)

def field (v : Module.Basis ι ℝ E) (f : E → ℝ) (i : ι) (y : E) :=
  fderiv ℝ f y (v i) * (Q v (fderiv ℝ f y))⁻¹

theorem field_ok (v : Module.Basis ι ℝ E)
    (hj : JetAt b k ‖fderiv ℝ φ x‖ (fderiv ℝ φ) x) (hl : 1 ≲[b] ‖fderiv ℝ φ x‖)
    (hk : b.PowClosed k) :
    Ev (∑ i, fderiv ℝ φ x (v i) * field v φ i x = 1) ∧
      ∀ i, JetAt b k 1 (field v φ i) x := by
  let d : Hy ℝ := ‖fderiv ℝ φ x‖
  let q : Hy (E → ℝ) := fun y => Q v (fderiv ℝ φ y)
  change 1 ≲[b] d at hl
  have hlo : d*d ≲[b] q x := by
    obtain ⟨C, hC⟩ := Q_le v
    have h : Ev (d^2 ≤ C * q x) := .of_forall (hC _)
    ugrow [h]
  have hn : Ev (q x ≠ 0) := by ugrow [hl, hlo]
  constructor
  · filter_upwards [hn] with _ hn
    simp only [field, ← mul_assoc, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hn
  have ji i : JetAt b k d (fun y => fderiv ℝ φ y (v i)) x := by
    simpa only [one_mul] using hj.clm_apply_const (c := v i) (.const _)
  have jq : JetAt b k (d*d) q x :=
    JetAt.sum (f := fun i y => fderiv ℝ φ y (v i) * fderiv ℝ φ y (v i))
      fun i _ => (ji i).mul (ji i) hk
  exact fun i => ((ji i).mul (jq.inv_real hlo hn hk) hk).mono (by ugrow [hl])

end NSP

public section

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- IBP with a specified vector field `∑ i, w i x • v i`. -/
theorem nonstationary_field (v : Hy (ι → E)) (w : Hy (ι → E → ℝ)) (n : Hy ℝ)
    (hk : b.PowClosed k) (hv : ∀ i, ‖v i‖ ≲[b] 1)
    (hS : Ev (IsCompact S)) (hs : Ev (Function.support a ⊆ S))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) →
      Ev (ContDiffAt ℝ 1 φ x) ∧
      Ev (∑ i, fderiv ℝ φ x (v i) * w i x = 1) ∧
      (∀ i, JetAt b k 1 (w i) x) ∧ JetAt b k A a x) :
    ‖∫ x, Complex.exp (Complex.I * n * (φ x : ℂ)) • a x ∂μ‖ * |n|^k ≲[b] A * μ.real S := by
  have ht : Ev (tsupport a ⊆ S) := by
    filter_upwards [hs, hS] with _ ha hc using closure_minimal ha hc.isClosed
  refine (NSP.bound μ (S := tsupport a) (a := a) (A := A) (n := n) (φ := φ) (w := w)
    hk hv ?_ (.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx) h).trans
    (Budget.Bound.mul .rfl (.of_le (.of_forall measureReal_nonneg) ?_))
  · filter_upwards [ht, hS] with _ ht hc using hc.of_isClosed_subset (isClosed_tsupport _) ht
  · filter_upwards [ht, hS] with _ ht hc using measureReal_mono ht hc.measure_ne_top

/-- Nonstationary phase. Only need relative jet bounds for the derivative of the phase.
`k` may be standard (`.const _` for `hk`) or hypernatural. -/
theorem nonstationary_rel (n : Hy ℝ)
    (hk : b.PowClosed k)
    (hS : Ev (IsCompact S)) (hs : Ev (Function.support a ⊆ S))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) →
      Ev (ContDiffAt ℝ 1 φ x) ∧
      JetAt b k ‖fderiv ℝ φ x‖ (fderiv ℝ φ) x ∧
      1 ≲[b] ‖fderiv ℝ φ x‖ ∧
      JetAt b k A a x) :
    ‖∫ x, Complex.exp (Complex.I * n * (φ x : ℂ)) • a x ∂μ‖ * |n|^k ≲[b] A * μ.real S := by
  let v := Module.finBasis ℝ E
  refine nonstationary_field μ (fun i => v i) (NSP.field v φ) n hk (fun i => .const _)
    hS hs (fun x hx => ?_)
  obtain ⟨hc, hj, hl, ha⟩ := h x hx
  obtain ⟨hid, hw⟩ := NSP.field_ok v hj hl hk
  exact ⟨hc, hid, hw, ha⟩

theorem nonstationary_jet (n : Hy ℝ)
    (hk : b.PowClosed k)
    (hS : Ev (IsCompact S)) (hs : Ev (Function.support a ⊆ S))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) →
      JetAt b (k+1) 1 φ x ∧ 1 ≲[b] ‖fderiv ℝ φ x‖ ∧ JetAt b k A a x) :
    ‖∫ x, Complex.exp (Complex.I * n * (φ x : ℂ)) • a x ∂μ‖ * |n|^k ≲[b] A * μ.real S :=
  nonstationary_rel μ n hk hS hs fun x hx => by
    obtain ⟨hj,hl,ha⟩ := h x hx
    exact ⟨hj.cd.mono fun h => h.of_le (by exact_mod_cast Nat.succ_pos _),
      hj.fderiv.mono hl, hl, ha⟩

theorem nonstationary (n : Hy ℝ) (k : ℕ)
    {K : Set E} (hK : IsCompact K) (hs : Ev (Function.support a ⊆ K))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport a) →
      AllJetAt b 1 φ x ∧ 1 ≲[b] ‖fderiv ℝ φ x‖ ∧ AllJetAt b A a x) :
    ‖∫ x, Complex.exp (Complex.I * n * (φ x : ℂ)) • a x ∂μ‖ * |n|^k ≲[b] A := by
  refine (nonstationary_jet μ (A := A) (φ := φ) n (.const k)
    (S := fun [UIdx] => K) (ev_const.mpr hK) hs
    (fun x hx => ?_)).trans (.mul_right .rfl (.const _))
  obtain ⟨hj,hl,ha⟩ := h x hx
  exact ⟨hj _,hl,ha _⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
