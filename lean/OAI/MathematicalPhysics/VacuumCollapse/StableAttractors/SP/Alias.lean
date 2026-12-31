module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Gain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Impl -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Oscillatory lattices without aliasing

Sampling with spacing `M⁻¹` approximates `M^d` times the integral,
for phase `M φ` and amplitudes with rates cheaper than `M`. Assume
the gradient of `φ` stays below `2π` componentwise, with a gap;
more precisely, we take bound 6. The nonzero aliases then enjoy
uniform nonstationary phase; combine with Poisson summation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory

open Torus

-- begin internal

namespace Mesh
open scoped Price

open Gauge
open scoped Real

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Poisson summation, vector-valued version. -/
theorem poisson [CompleteSpace F] {f : X d → F} {c : Z d → F}
    (hf : Continuous f) (cp : HasCompactSupport f)
    (hc : ∀ k, c k = cvol d • ∫ x, wave (-lat k) x • f x) (hs : Summable c) :
    ∑' k, f (step k) = ∑' k, c k := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  intro L
  have sum : Summable (fun k => f (step k)) :=
    summable_of_hasFiniteSupport (by
      simpa [Function.HasFiniteSupport, Function.support] using finite_roll cp 0)
  rw [L.map_tsum sum, L.map_tsum hs]
  have cont := L.continuous.comp hf
  have supp := cp.comp_left (map_zero L)
  have eqn : fc (roll (L ∘ f)) = L ∘ c := by
    funext k
    have cw : Continuous (wave (-lat k)) := by unfold wave dotProduct; fun_prop
    have hi : Integrable (fun x => wave (-lat k) x • f x) :=
      (cw.smul hf).integrable_of_hasCompactSupport (cp.smul_left (f := wave (-lat k)))
    rw [fc_roll (cont.integrable_of_hasCompactSupport supp), Function.comp_apply, hc k,
      L.map_smul_of_tower, ← L.integral_comp_comm hi]
    simp only [map_smul, ft, Function.comp_apply, smul_eq_mul]
  have sr : Summable (fc (roll (L ∘ f))) := eqn.symm ▸ L.summable hs
  have h := syn_fc (per_roll _) (continuous_roll supp cont) sr
  rw [eqn] at h
  simpa [roll, syn, wave] using congrFun h.symm 0

section Exact

def shifted (M : ℝ) (φ : X d → ℝ) (k : Z d) (x : X d) :=
  M * (φ x + (-step k) ⬝ᵥ x)

def term (M : ℝ) (φ : X d → ℝ) (a : X d → F) (k : Z d) :=
  if k = 0 then 0 else M^d • osc (shifted M φ k) a

theorem exact_sum [CompleteSpace F] (M : ℝ) (φ : X d → ℝ) (a : X d → F)
    (pos : 0 < M) (cp : HasCompactSupport a)
    (cont : Continuous (fun x => cis (M * φ x) • a x))
    (hs : Summable (term M φ a)) :
    ((∑' k : Z d, cis (M * φ (M⁻¹ • lat k)) • a (M⁻¹ • lat k)) -
      M^d • osc (fun x => M * φ x) a) = ∑' k, term M φ a k := by
  let R := 2*π*M
  have hr : 0 < R := by unfold R; positivity
  let f := fun x => cis (M * φ (R⁻¹ • x)) • a (R⁻¹ • x)
  have cf : Continuous f := cont.comp (continuous_const_smul R⁻¹)
  have sf : HasCompactSupport f :=
    (cp.smul_left (f := fun x => cis (M * φ x))).comp_homeomorph
      (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hr.ne'))
  let c := fun k => M^d • osc (shifted M φ k) a
  have sum : Summable c := by
    refine ((hasSum_ite_eq (0 : Z d) (c 0)).summable.add hs).congr ?_
    intro k
    by_cases h : k = 0 <;> simp [term, h, c]
  have hc (k) : c k = cvol d • ∫ x, wave (-lat k) x • f x := by
    have h (x) : wave (-lat k) x • f x =
        cis (shifted M φ k (R⁻¹ • x)) • a (R⁻¹ • x) := by
      have hp : shifted M φ k (R⁻¹ • x) = (-lat k) ⬝ᵥ x + M * φ (R⁻¹ • x) := by
        rw [shifted, step, dotProduct_smul, neg_dotProduct, smul_dotProduct, neg_dotProduct,
          smul_eq_mul, smul_eq_mul]
        unfold R; field_simp; ring
      rw [hp, cis_add, mul_smul]
      rfl
    simp_rw [h]
    rw [Measure.integral_comp_inv_smul_of_nonneg _
      (fun x => cis (shifted M φ k x) • a x) hr.le,
      show Module.finrank ℝ (X d) = d by simp [X], smul_smul]
    have : cvol d * R^d = M^d := by
      unfold cvol R
      rw [mul_pow (2*π), inv_mul_cancel_left₀ (by positivity)]
    rw [this]
    rfl
  have lead : c 0 = M^d • osc (fun x => M * φ x) a := by
    simp [c, osc, shifted, step, lat_zero]
  have he (k : Z d) : cis (M * φ (M⁻¹ • lat k)) • a (M⁻¹ • lat k) = f (step k) := by
    unfold f
    rw [step, smul_smul, show R⁻¹ * (2*π) = M⁻¹ by unfold R; field_simp]
  simp_rw [he]
  rw [poisson cf sf hc sum, sum.tsum_eq_add_tsum_ite 0, lead, add_sub_cancel_left]
  rfl

end Exact

section Gradient

def theta (k : Z d) : X d →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ (-step k)).toContinuousLinearMap

theorem gradient (M : ℝ) (φ : X d → ℝ) (k : Z d) (x : X d) (h : CAt 1 φ x) :
    grd (shifted M φ k) =ᶠ[nhds x] fun y => M • (grd φ y + -step k) := by
  filter_upwards [h.eventually (by decide)] with y hy
  have dy : DifferentiableAt ℝ φ y := CAt.diff1 hy
  funext i
  let L := M • ContinuousLinearMap.id ℝ ℝ
  change pd i (fun y => L (φ y + theta k y)) y = _
  have ht : pd i (theta k) y = (-step k) i := by
    rw [pd, (theta k).fderiv]
    change (-step k) ⬝ᵥ Pi.single i 1 = _
    simp
  rw [pd_clm (f := fun y => φ y + theta k y) i L (dy.add (theta k).differentiableAt),
    pd_add i dy (theta k).differentiableAt, ht]
  rfl

theorem gap (v : X d) (k : Z d) (hne : k ≠ 0) (hv : ‖v‖ ≤ 6) :
    wt k ≤ (8*(d+1) : ℝ) * ‖v + -step k‖ := by
  have hk : 1 ≤ ‖k‖ := by
    have h := norm_step_ge hne
    rwa [norm_step, le_mul_iff_one_le_right (by positivity)] at h
  have h := norm_sub_norm_le (step k) v
  rw [norm_step, norm_sub_rev, sub_eq_add_neg v] at h
  have hp : 25/8 ≤ π := by linarith only [Real.pi_gt_d20]
  have hz : 1 + ‖k‖ ≤ 8 * ‖v + -step k‖ := by price! only [h, hv, hk, hp]
  price only [hz, wt_le_norm k]

theorem shifted_nonstationary {g : Gauge} {n : ℕ} {φ : ℋ (X d → ℝ)} {M B : ℋ ℝ}
    {k : ℋ (Z d)} {x : ℋ (X d)} (hne : Ev (k ≠ 0))
    (hp : UCAt (n+1) φ x) (hg : g.Sym n (grd φ) x (fun _ => B) 1)
    (hv : Ev (‖grd φ x‖ ≤ 6)) :
    Nonstationary g n (shifted M φ k) x B (M * wt k) := by
  have he : Ev (grd (shifted M φ k) =ᶠ[nhds x] fun y => M • (grd φ y + -step k)) :=
    (hp.ev_one (by simp)).mono fun h => gradient M φ k x h
  have sep : g.Dom (M * wt k) ‖grd (shifted M φ k) x‖ := by
    refine Dom.of_const (C := 8*(d+1)) ?_
    evt [he, hne, hv]
    rw [he.self_of_nhds, abs_norm, norm_smul, norm_mul, Real.norm_of_nonneg (wt_pos k).le,
      mul_left_comm (8 * _)]
    exact mul_le_mul_of_nonneg_left (gap _ _ hne hv) (norm_nonneg _)
  refine ⟨?_, sep, ?_⟩
  · have ht : UCAt (n+1) (fun y => theta k y) x :=
      UCAt.of_ev (by evt []; exact (theta k).contDiff.contDiffAt)
    exact (hp.add ht).clm (M • ContinuousLinearMap.id ℝ ℝ)
  · have h₁ : g.Dom (1 : ℋ ℝ) (wt k) := Dom.of_le (by evt []; price only [one_le_wt k])
    have h₂ : g.Dom (-step k) (wt k) := by
      refine Dom.of_const (C := 2*π) ?_
      evt []
      rw [norm_neg, norm_step, abs_of_pos (wt_pos k)]
      exact mul_le_mul_of_nonneg_left (norm_le_wt k) (by positivity)
    exact (((Sym.const (Dom.refl (a := M))).smul
      ((hg.mono h₁).add (Sym.const h₂))).mono sep).congr he

end Gradient

omit [NormedSpace ℂ F] in
theorem sum_wt {g : Gauge} {f : ℋ (Z d → F)} {r : ℋ ℝ} {n : ℕ} (ord : d < n)
    (hf : ∀ k : ℋ (Z d), g.Dom (f k) ((wt k)⁻¹ ^ n * r)) :
    g.SumDom f r := by
  have hw : Summable (fun k : Z d => (wt k)⁻¹ ^ n) := by
    refine (summable_wt (s := -(n:ℝ)) (by price only [ord])).congr fun k => ?_
    rw [Real.rpow_neg (wt_pos k).le, Real.rpow_natCast, inv_pow]
  have hs : g.SumDom (fun k : Z d => (wt k)⁻¹ ^ n) 1 :=
    ⟨Ev.all hw.norm, Dom.const _⟩
  refine (hs.scale r fun k => (hf k).congr_right ?_).trans ?_
  · evt []
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (wt_pos k).le) _)]
  · exact Dom.refl.congr_right (Ev.all (one_mul _))

end Mesh

open Mesh Gauge

-- end internal

public section

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]
  {φ : ℋ (X d → ℝ)} {a : ℋ (X d → F)} {M B A : ℋ ℝ}

/-- Gain `(B/M)^n`, for `B` the costs of the amplitude and gradient. -/
theorem dom_alias {g : Gauge} {n : ℕ} (ord : d < n) {V : ℋ ℝ}
    (pos : Ev (0 < M))
    (cp : Ev (HasCompactSupport a))
    (vol : g.Dom (volume.real (tsupport a)) V)
    (amp : ∀ x : ℋ (X d), Ev (x ∈ tsupport a) → g.Sym n a x (fun _ => B) A)
    (phase : ∀ x : ℋ (X d), Ev (x ∈ tsupport a) →
      UCAt (n+1) φ x ∧ g.Sym n (grd φ) x (fun _ => B) 1 ∧ Ev (‖grd φ x‖ ≤ 6)) :
    g.Dom
      ((∑' k : Z d, cis (M * φ (M⁻¹ • lat k)) • a (M⁻¹ • lat k)) -
        M^d • osc (fun x => M * φ x) a)
      (M^d * V * A * (B/M)^n) := /-impl-/ by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  have ht : g.SumDom (term M φ a) (M^d * V * A * (B/M)^n) := by
    refine sum_wt ord fun k => ?_
    by_cases h : Ev (k = 0)
    · exact Dom.zero.congr (by evt [h]; simp [term, h])
    have hn := Ev.not_iff.mpr h
    have hp : Ev (0 < M * wt k) := pos.mono fun p => mul_pos p (wt_pos k)
    have ho := dom_osc (φ := shifted M φ k) n hp cp amp
      (fun x hx => shifted_nonstationary hn (phase x hx).1 (phase x hx).2.1 (phase x hx).2.2) vol
    refine (((Dom.refl (a := M^d)).smul ho).congr ?_).congr_right ?_
    · evt [hn]; simp [term, hn]
    · evt []
      ring
  refine ht.dom.congr ?_
  have hc : Ev (∀ x ∈ tsupport a, ContinuousAt (fun y => cis (M * φ y) • a y) x) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [(amp x hx).uc.continuous, (phase x hx).1 0 (by simp)] with ha hp
    exact (Impl.cat_cis ((CAt.const M).mul hp)).continuousAt.smul ha
  evt [cp, pos, hc, ht.summable] with cp pos hc hs
  exact (exact_sum M φ a pos cp
    (continuous_of_tsupport fun x hx => hc x (tsupport_smul_subset_right _ _ hx)) hs).symm

/-- No aliasing modulo negligible errors. -/
theorem negl_alias {K : Scale} {r b : ℝ}
    (pos : Ev (0 < M))
    (mag : K.Mag r M)
    (cost : K.Bd b B) (gap : b < r)
    (cp : Ev (HasCompactSupport a))
    (vol : K.Modt (volume.real (tsupport a)))
    (size : K.Modt A)
    (amp : ∀ x : ℋ (X d), Ev (x ∈ tsupport a) → K.g.Sym ⊤ a x (fun _ => B) A)
    (phase : ∀ x : ℋ (X d), Ev (x ∈ tsupport a) →
      UCAt ⊤ φ x ∧ K.g.Sym ⊤ (grd φ) x (fun _ => B) 1 ∧ Ev (‖grd φ x‖ ≤ 6)) :
    K.Negl
      ((∑' k : Z d, cis (M * φ (M⁻¹ • lat k)) • a (M⁻¹ • lat k)) -
        M^d • osc (fun x => M * φ x) a) := /-impl-/ by
  refine negl_decay (d+1) ((mag.bd.pow d).modt.mul vol) size (sub_neg.mpr gap)
    (cost.div mag.lo) fun n hn => ?_
  refine (dom_alias hn pos cp Dom.refl (fun x hx => (amp x hx).lower le_top) ?_).congr_right ?_
  · intro x hx
    obtain ⟨p, h, l⟩ := phase x hx
    exact ⟨p.lower le_top, h.lower le_top, l⟩
  · evt []; exact mul_assoc ..

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP
