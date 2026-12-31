module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesPrep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mf3: the energy current; localizing estimates

The energy current of the scalar divergence-form wave, used also in the
shell estimate. We first prove abstract bounds on gradients. Constants are
handled purely with nonstandard asymptotic notation, in the budgets of
`RigM.Spaces`.

* `Cloud`, `atom_sup`, `local_l2`, `thin_high`, `thin_half`, `slab`:
  local Bernstein estimates applied to square-integrals on thin sets.
* `flux`, `J`, `balance`: classical pointwise algebra.
* `Cost`: package the bounds on the current, including an L¹ cost for
  its divergence (`Cost.make`).
* `makeWaveEnergyAPI`: derivative slice trace estimate. Integrate
  the divergence against the sawtooth (`trace_zero`).
* `Cost.slab`: volume estimate on a set locally contained in a time
  slab. For this we use `Cost.test` (testing with cutoffs), a monotone
  step in the local time function (`Cost.slab_local`), and `spread`:
  to get a global estimate, it's enough to get a local estimate for every
  negligible-radius ball (no measurable choices or uniform radii needed).
  Also records a version with thickening.
* `atom_slice`, `atom_slab`: pass to atoms, recovering values from
  gradients by taking atomic primitives (`via_current`; assumes `TorAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

section

open MeasureTheory _root_.Set Micro Ultra Gauge Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "I" => Fin 4
local notation "M" => Mat 4 4

/-! ### Pointwise positivity -/

abbrev ei (i : I) : X := Pi.single i 1

local notation "τ" => ei 0

/-- Flux across a surface with conormal `p`, for multiplier
the index-raised time covector (up to convention on sign). -/
def flux (a : M) (v p : X) : ℝ :=
  (2 * bil a τ v) * bil a p v - bil a p τ * bil a v v

variable {a : M}

lemma sliced_time {g : M} (h : Sliced g) : bil g⁻¹ τ τ < 0 := by
  rw [ei, bil_single]; exact h.inv_neg

lemma flux_pos (ha : Lorentz a) (ht : bil a τ τ < 0) {v : X} (hv : v ≠ 0) :
    0 < flux a v τ := by
  unfold flux
  by_cases h : bil a τ v = 0
  · rarith [h * (bil a τ v), ht * ha.perp_pos ht h hv]
  · rarith [sq_pos_of_ne_zero h, ha.cauchy ht.le v]

lemma flux_nn (ha : Lorentz a) (ht : bil a τ τ < 0) (v : X) :
    0 ≤ flux a v τ := by
  unfold flux
  rarith [sq_nonneg (bil a τ v), ha.cauchy ht.le v]

lemma flux_lower (ha : Lorentz a) (ht : bil a τ τ < 0) (v p : X) :
    -(bil a p p) * flux a v τ ≤ (-2*bil a τ p) * flux a v p := by
  let r (w : X) := bil a w w • τ - (2*bil a τ w) • w
  have id (w x : X) : bil a x (r w) = -flux a w x := by
    rw [flux, bil_sub_right, bil_smul_right, bil_smul_right]
    rarith
  have hc w : bil a (r w) (r w) ≤ 0 := by
    rw [bil_sub_self ha.isSymm, bil_smul_smul, bil_smul_smul, bil_smul_left, bil_smul_right]
    rarith [ht * sq_nonneg (bil a w w)]
  have ht' w : bil a τ (r w) ≤ 0 := (id w τ).trans_le (neg_nonpos.mpr (flux_nn ha ht w))
  have h := ha.aligned ht (hc p) (hc v) (ht' p) (ht' v)
  rw [bil_sub_left, bil_smul_left, bil_smul_left, id, id] at h
  rarith [h]

lemma flux_smul (a : M) (v p : X) (c : ℝ) :
    flux a (c • v) p = c^2 * flux a v p := by
  simp only [flux, bil_smul_left, bil_smul_right]
  rarith

variable {n : ℕ} {B : Budget}

lemma compact_bound {α E : Type} [TopologicalSpace α] [SeminormedAddGroup E]
    (hb : Budget.level n ≤ B)
    {K : Hy (Set α)} (hK : Std n K) (hc : Ev (IsCompact K))
    {x : Hy α} (hx : Ev (x ∈ K)) (f : α → E) (hf : Ev (ContinuousOn f K)) :
    ‖f x‖ ≲[B] 1 := by
  have h : Ev (∃ C, ∀ y ∈ K, ‖f y‖ ≤ C) := by
    filter_upwards [hc, hf] with i hc hf using hc.exists_bound_of_continuousOn hf
  rw [Std.ev_exists (k := n)] at h
  · obtain ⟨C, hc, h⟩ := h
    have g : Ev (‖f x‖ ≤ C) := by filter_upwards [h,hx] with i h hx using h x hx
    ugrow [hc.level_bound.mono hb, g]
  · ustd [hK]

lemma compact_gap {α : Type} [TopologicalSpace α] (hb : Budget.level n ≤ B)
    {K : Hy (Set α)} (hK : Std n K) (hc : Ev (IsCompact K))
    {x : Hy α} (hx : Ev (x ∈ K)) (f : α → ℝ)
    (hf : Ev (∀ y ∈ K, ContinuousAt f y ∧ f y ≠ 0)) :
    1 ≲[B] f x := by
  have hn : Ev (f x ≠ 0) := by filter_upwards [hf,hx] with i h hx using (h x hx).2
  have g := compact_bound hb hK hc hx (fun y => (f y)⁻¹)
    (hf.mono fun h y hy => ((h y hy).1.inv₀ (h y hy).2).continuousWithinAt)
  ugrow [g, hn]

/-- Conditions on one inverse metric value at the energy budget. -/
structure Air (B : Budget) (a : Hy M) : Prop where
  lor : Ev (Lorentz a)
  time : Ev (bil a τ τ < 0)
  bd : ‖a‖ ≲[B] 1
  coerc (v : Hy X) : ‖v‖^2 ≲[B] flux a v τ

namespace Air

lemma make (hb : Budget.level n ≤ B)
    {K : Hy (Set M)} (hK : Std n K) (hc : Ev (IsCompact K)) (hs : Ev (∀ g ∈ K, Sliced g))
    {g : Hy M} (hg : Ev (g ∈ K)) : Air B g⁻¹ := by
  have h : Ev (Sliced g) := by filter_upwards [hs,hg] with i hs hg using hs g hg
  refine ⟨h.mono fun h => h.toLorentz.inv, h.mono sliced_time,
    compact_bound hb hK hc hg (·⁻¹) (hs.mono fun h => continuousOn_id.matrix_inv
      (fun y hy => (h y hy).toLorentz.det_ne)), ?_⟩
  intro v
  by_cases hv : Ev (‖v‖ = 0)
  · ugrow [hv]
  replace hv := ev_not.mpr hv
  have b : 1 ≲[B] flux g⁻¹ (‖v‖⁻¹ • v) τ := by
    refine compact_gap hb (K := K ×ˢ Metric.sphere 0 1) (by ustd [hK])
      (hc.mono fun h => h.prod (isCompact_sphere ..))
      (x := (g, ‖v‖⁻¹ • v)) ?_
      (fun x => flux x.1⁻¹ x.2 τ) ?_
    · filter_upwards [hg,hv] with i h hv
      refine ⟨h, ?_⟩
      simp [norm_smul, hv]
    · filter_upwards [hs] with i hs
      intro x hx
      have h := hs x.1 hx.1
      have hv : x.2 ≠ 0 := by intro e; simpa [e] using hx.2
      refine ⟨?_, (flux_pos h.toLorentz.inv (sliced_time h) hv).ne'⟩
      have a := (continuous_fst.continuousAt (x := x)).matrix_inv h.toLorentz.det_ne
      have c : ContinuousAt (fun _ => τ) x := continuousAt_const
      have s := continuous_snd.continuousAt (x := x)
      exact ((continuousAt_const.mul (a.bil c s)).mul (a.bil c s)).sub
        ((a.bil c c).mul (a.bil s s))
  simp only [flux_smul] at b
  ugrow [hv,b]

variable {a : Hy M}

lemma nn (h : Air B a) (v : Hy X) : Ev (0 ≤ flux a v τ) := by
  filter_upwards [h.lor,h.time] with i ha ht using flux_nn ha ht _

end Air

lemma bil_bd {a : Hy M} (h : ‖a‖ ≲[B] 1) (v w : Hy X) :
    bil a v w ≲[B] ‖v‖ * ‖w‖ := by
  have b : Ev (|bil a v w| ≤ (Nat.cast 4 : ℝ)^2 * ‖a‖ * ‖v‖ * ‖w‖) :=
    .of_forall (abs_bil_le ..)
  ugrow [b,h]

lemma bilL {a : Hy M} (h : ‖a‖ ≲[B] 1) (p : X) (v : Hy X) :
    bil a p v ≲[B] ‖v‖ := by ugrow [bil_bd h p v]

lemma Air.flux_bd {a : Hy M} (h : Air B a) (p : X) (v : Hy X) :
    flux a v p ≲[B] ‖v‖^2 := by
  unfold flux
  ugrow [bilL h.bd τ v, bilL h.bd p v, bilL h.bd p τ, bil_bd h.bd v v]

lemma Air.width {a : Hy M} (h : Air B a) {p : Hy X} (hp : ‖p‖ ≲[B] 1)
    (gap : 1 ≲[B] bil a p p) (hn : Ev (bil a p p < 0)) (ho : Ev (bil a τ p < 0))
    (v : Hy X) :
    Ev (0 ≤ flux a v p) ∧ ‖v‖^2 ≲[B] flux a v p := by
  have b : Ev (-(bil a p p) * flux a v τ ≤ (-2*bil a τ p) * flux a v p) := by
    filter_upwards [h.lor,h.time] with i ha ht using flux_lower ha ht _ _
  ugrow [h.nn v, h.coerc v, hn, ho, gap, b, hp, bilL h.bd τ p]

/-! ### Differential identity -/

/-- Component `i` of the current. -/
def J (a : Coeff) (z : X → ℝ) (i : I) (x : X) : ℝ :=
  flux (a x) (grad z x) (ei i)

def Div (f : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, pd i (f i) x

lemma flux_components (a : M) (v p : X) :
    ∑ i, p i * flux a v (ei i) = flux a v p := by
  simp only [flux, ei, bil_single_left, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (p _) (2*_), ← mul_assoc (p _)]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact rfl

/-- Terms with one coefficient derivative. -/
def defect (a da : M) (v p : X) : ℝ :=
  2 * bil da τ v * bil a p v -
    bil da p τ * bil a v v - bil a p τ * bil da v v

lemma defect_bd {a da : Hy M} (ha : ‖a‖ ≲[B] 1) (hd : ‖da‖ ≲[B] 1)
    (v : Hy X) (p : X) : defect a da v p ≲[B] ‖v‖^2 := by
  unfold defect
  ugrow [bilL hd τ v, bilL ha p v, bilL hd p τ, bil_bd ha v v,
    bilL ha p τ, bil_bd hd v v]

lemma pd_flux {a : Coeff} {v : X → X} {x : X} (ha : DifferentiableAt ℝ a x)
    (hv : DifferentiableAt ℝ v x) (hs : (a x).IsSymm) (p : X) (i : I) :
    pd i (fun y => flux (a y) (v y) p) x =
      2 * bil (a x) τ (v x) * (bil (pd i a x) p (v x) + bil (a x) p (pd i v x))
      + defect (a x) (pd i a x) (v x) p
      + 2 * (bil (a x) τ (pd i v x) * bil (a x) p (v x)
        - bil (a x) (v x) (pd i v x) * bil (a x) p τ) := by
  have c (p : X) : DifferentiableAt ℝ (fun _ => p) x := differentiableAt_const _
  have k := differentiableAt_const (𝕜 := ℝ) (x := x) (2:ℝ)
  have s := ha.bil (c τ) hv
  have t := ha.bil (c p) hv
  have u := ha.bil (c p) (c τ)
  have w := ha.bil hv hv
  unfold flux defect
  rw [pd_fun_sub (((k.fun_mul s).fun_mul t)) (u.fun_mul w), pd_fun_mul (k.fun_mul s) t,
    pd_fun_mul k s, pd_fun_mul u w,
    pd_bil ha (c τ) hv, pd_bil ha (c p) hv,
    pd_bil ha (c p) (c τ), pd_bil ha hv hv]
  simp only [pd_const, bil_zero_left, bil_zero_right]
  rw [bil_comm hs (pd i v x) (v x)]
  rarith

lemma cancel (a : M) (H : I → X) (h : ∀ i j, H i j = H j i) (hs : a.IsSymm)
    (v : X) :
    ∑ i, (bil a τ (H i) * bil a (ei i) v -
      bil a v (H i) * bil a (ei i) τ) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp_rw [bil_eq_dot hs τ, bil_eq_dot hs v, ei, bil_single_left, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [h]
  rarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma grad_reg {z : X → E} (hz : Reg 2 z) : Reg 1 (grad z) :=
  ⟨fun x k => funext fun i => per_pd hz.p i x k, contDiff_pi.mpr fun i => hz.d.pd i le_rfl⟩

lemma balance {a : Coeff} {z : X → ℝ} {x : X} (ha : Reg 1 a) (hz : Reg 2 z)
    (hs : (a x).IsSymm) :
    Div (J a z) x =
      2 * bil (a x) τ (grad z x) * (-wave a z x) +
      ∑ i, defect (a x) (pd i a x) (grad z x) (ei i) := by
  have ha := ha.d.differentiable (by decide) x
  have hv := (grad_reg hz).d.differentiable (by decide) x
  have h (i j : I) : pd i (grad z) x j = pd i (pd j z) x := (pd_apply hv j).symm
  have hc := cancel (a x) (fun i => pd i (grad z) x)
    (by intro i j; rw [h,h]; exact pd_comm hz.d.contDiffAt i j) hs (grad z x)
  unfold Div J
  simp only [pd_flux ha hv hs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc, mul_zero, add_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum, wave_def, neg_neg]
  refine congrArg (fun y => 2 * _ * y + _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [ei, bil_single_left, Matrix.mulVec, dotProduct, h, Finset.sum_add_distrib]
  rfl

lemma J_reg {a : Coeff} {z : X → ℝ} (ha : Reg 1 a) (hz : Reg 2 z) (i : I) :
    Reg 1 (J a z i) := by
  have hv := grad_reg hz
  exact ⟨fun x n => congrArg₂ (fun x y => flux x y (ei i)) (ha.p x n) (hv.p x n),
    ((contDiff_const.mul (ha.d.bil contDiff_const hv.d)).mul
      (ha.d.bil contDiff_const hv.d)).sub
      ((ha.d.bil contDiff_const contDiff_const).mul (ha.d.bil hv.d hv.d))⟩

/-! ### Integration by parts -/

section

/-- Point on a face normal to the `i`th axis. -/
def ins (i : I) (s : ℝ) (x : V 3) : X :=
  Fin.insertNth (α := fun _ => ℝ) i s x

variable {f : I → X → ℝ}

lemma Div_cont (hf : ∀ i, ContDiff ℝ 1 (f i)) : Continuous (Div f) :=
  continuous_finsetSum _ fun i _ => ((hf i).pd (m := 0) _ le_rfl).continuous

lemma gauss (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    ∫ x, Div f x ∂tvol =
      ∑ i, ((∫ y, f i (ins i 1 y) ∂tvol) - ∫ y, f i (ins i 0 y) ∂tvol) :=
  integral_divergence_of_hasFDerivAt_off_countable' (n := 3) 0 1
    (fun _ => zero_le_one) f (fun i => fderiv ℝ (f i)) ∅ countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun _ _ i => ((hf i).differentiable (by decide) _).hasFDerivAt)
    ((Div_cont hf).continuousOn.integrableOn_compact isCompact_Icc)

lemma ins_one (i : I) (y : V 3) :
    ins i 1 y = ins i 0 y + grid (Pi.single i 1) := by
  ext j; cases j using Fin.succAboveCases i <;> simp [ins, grid]

lemma Div_sh (x y : X) :
    Div (fun i => sh y (f i)) x = Div f (x+y) := by
  simp only [Div, pd_sh]; rfl

lemma Div_reg (hf : ∀ i, Reg 1 (f i)) : Reg 0 (Div f) := by
  refine .mk0 ?_ (Div_cont fun i => (hf i).d)
  exact fun x k => Finset.sum_congr rfl (fun i _ => per_pd (hf i).p i x k)

/-- Test an arbitrary current. -/
lemma Div_test {ψ : X → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i)) (hd : ContDiff ℝ 1 ψ) (x : X) :
    Div (fun i y => ψ y * f i y) x =
      (∑ i, grad ψ x i * f i x) + ψ x * Div f x := by
  unfold Div grad
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pd_fun_mul (hd.differentiable (by decide) x) ((hf i).differentiable (by decide) x)

lemma grad_eval (j : I) (x : X) : grad (fun y : X => y j) x = ei j := by
  funext i; unfold ei grad
  rw [show pd i (fun y : X => y j) x = pd i id x j from
    pd_apply (Φ := id) differentiableAt_id j, pd_id]
  simp [Pi.single_apply, eq_comm]

/-- Test with time coordinate. -/
lemma trace_zero (hf : ∀ i, Reg 1 (f i)) :
    (∫ y, f 0 (tx 0 y) ∂tvol) = ∫ x, f 0 x + x 0 * Div f x ∂tvol := by
  have c := contDiff_apply ℝ ℝ (n := 1) (0 : I)
  have h := gauss (f := fun i x => x 0 * f i x) (fun i => c.mul (hf i).d)
  simp_rw [Div_test (fun i => (hf i).d) c, grad_eval] at h
  simp [ei, Pi.single_apply, -Finset.sum_sub_distrib] at h
  rw [h, Finset.sum_eq_single (0 : I)]
  · have e (y : V 3) : ins 0 0 y = tx 0 y := by simp [ins, tx]
    simp_rw [ins_one, (hf 0).p _ _, e]
    simp [grid]
  · intro i _ hi; simp_rw [ins_one, (hf i).p _ _]
    simp [grid, hi.symm]
  · simp

lemma trace_bound (hf : ∀ i, Reg 1 (f i)) (q : ℝ) :
    |∫ y, f 0 (tx q y) ∂tvol| ≤ ∫ x, ‖f 0 x‖ + ‖Div f x‖ ∂tvol := by
  have eq := trace_zero (fun i => (hf i).shift (tx q 0))
  simp_rw [Div_sh] at eq
  simp only [sh, ← tx_add, zero_add, add_zero] at eq
  have hp : TPer (fun x => ‖f 0 x‖ + ‖Div f x‖) := by
    intro x k; dsimp; rw [(hf 0).p, (Div_reg hf).p]
  rw [eq, ← Real.norm_eq_abs, ← hp.integral_comp_add (tx q 0)]
  have hc := (continuous_id.add continuous_const :
    Continuous (fun x : X => x + tx q 0))
  refine norm_integral_le_of_norm_le
    ((((hf 0).c.norm.add (Div_reg hf).c.norm).comp hc).continuousOn.integrableOn_compact
      isCompact_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  apply (norm_add_le ..).trans
  rw [norm_mul, Real.norm_of_nonneg (hx.1 0)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hx.2 0))

end

/-! ### Nonstandard trace estimate -/

structure AirField (B : Budget) (a : Hy Coeff) : Prop where
  tr : TR 1 a
  air (x : Hy X) : Air B (a x)
  pdBd (i : I) (x : Hy X) : ‖pd i a x‖ ≲[B] 1

lemma AirField.mono {a : Hy Coeff} (ha : AirField B a) {D : Budget} (h : B ≤ D) :
    AirField D a :=
  ⟨ha.tr, fun x => ⟨(ha.air x).lor,(ha.air x).time,(ha.air x).bd.mono h,
    fun v => ((ha.air x).coerc v).mono h⟩, fun i x => (ha.pdBd i x).mono h⟩

/-- Integrated cost of the divergence identity. -/
structure Cost (B : Budget) (a : Hy Coeff) (z : Hy (X → ℝ)) (P : Hy ℝ) : Prop where
  cf : AirField B a
  tr : TR 2 z
  current (i : I) : J a z i ≲g[B, L1 tvol] P
  div : Div (J a z) ≲g[B, L1 tvol] P

namespace Cost

variable {a : Hy Coeff} {z : Hy (X → ℝ)} {A F P : Hy ℝ}

lemma reg (h : Cost B a z P) :
    Ev (∀ i, Reg 1 (J a z i)) := by
  filter_upwards [h.cf.tr, h.tr] with i ha hz using J_reg ha hz

lemma make (ha : AirField B a) (hz : TR 2 z)
    (hd : grad z ≲g[B, L2 tvol] A)
    (hw : wave a z ≲g[B, L2 tvol] F)
    (h1 : A^2 ≲[B] P) (h2 : A*F ≲[B] P) :
    Cost B a z P := by
  have hg := hd.lsq.trans h1
  refine ⟨ha, hz, fun i => hg.ldom ?_, ?_⟩
  · intro x
    unfold J
    ugrow [(ha.air x).flux_bd (ei i) (grad z x)]
  have hu :
      (fun x => 2 * bil (a x) τ (grad z x) * (-wave a z x)) ≲g[B, L1 tvol] P := by
    refine (hd.lcs hw ?_).trans h2
    intro x
    ugrow [bilL (ha.air x).bd τ (grad z x)]
  have hv :
      (fun x => ∑ i, defect (a x) (pd i a x) (grad z x) (ei i)) ≲g[B, L1 tvol] P := by
    refine GBound.lsum (u := fun i x => defect (a x) (pd i a x) (grad z x) (ei i))
      (fun i _ => hg.ldom ?_)
    intro x
    ugrow [defect_bd (ha.air x).bd (ha.pdBd i x) (grad z x) (ei i)]
  have hs : Ev (∀ x, Lorentz (a x)) := ev_forall.mpr fun x => (ha.air x).lor
  refine (hu.ladd hv).congr ?_
  filter_upwards [ha.tr,hz,hs] with i r s t
  exact funext fun x => (balance r s (t x).isSymm).symm

lemma nn_bound {α : Type} [MeasurableSpace α] {μ : Hy (Measure α)} {f : Hy (α → ℝ)}
    (hn : Ev (∀ x, 0 ≤ f x)) (hi : Ev (Integrable f μ))
    (h : (∫ x, f x ∂μ) ≲[B] P) :
    f ≲g[B, L1 μ] P := by
  refine ⟨_, ?_, h⟩
  filter_upwards [hn,hi] with i hn hi
  simpa only [Real.norm_of_nonneg (hn _)] using
    (Gauge.ball.lof_integrable hi.norm)

lemma slice0 (h : Cost B a z P) (q : Hy ℝ) :
    (fun x => J a z 0 (tx q x)) ≲g[B, L1 tvol] P := by
  have t := ((h.current 0).lnorm.ladd h.div.lnorm).lintegral_real
  apply nn_bound
  · exact ev_forall.mpr fun x => (h.cf.air (tx q x)).nn (grad z (tx q x))
  · filter_upwards [h.reg] with i g
    exact ((g 0).c.comp ((txCLE 3).continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  · have b := h.reg.mono (fun g => trace_bound g q)
    ugrow [t,b]

lemma trace (h : Cost B a z P) (q : Hy ℝ) :
    (fun x => grad z (tx q x)) ≲g[B, L2 tvol] √|P| := by
  refine GBound.lof_sq (((h.slice0 q).ldom ?_).trans (by ugrow []))
  intro x
  unfold J
  ugrow [(h.cf.air (tx q x)).coerc (grad z (tx q x))]

end Cost

section

variable {α ι : Type} [MeasurableSpace α] [Nonempty α] {μ : Hy (Measure α)}
  [Fintype ι] {f : Hy (α → ι → E)} {p : OneTwo} {P : Hy ℝ}

lemma lget (h : f ≲g[B, L p μ] P) (i : ι) :
    (fun x => f x i) ≲g[B, L p μ] P := h.l_clm (.proj i)

lemma lpi (h : ∀ i : ι, (fun x => f x i) ≲g[B, L p μ] P) :
    f ≲g[B, L p μ] P := by
  classical
  have g : (fun x => ∑ i, Pi.single i (f x i)) ≲g[B, L p μ (E := ι → E)] P :=
    GBound.lsum (u := fun i x => Pi.single i (f x i))
      fun i _ => (h i).l_clm (ContinuousLinearMap.single ℝ (fun _ : ι => E) i)
  exact g.congr (.of_forall (funext fun x => Finset.univ_sum_single (f x)))

end

lemma trace [FiniteDimensional ℝ E]
    {a : Hy Coeff} {z : Hy (X → E)} {A F P : Hy ℝ}
    (ha : AirField B a) (hz : TR 2 z)
    (hd : grad z ≲g[B, L2 tvol] A)
    (hw : wave a z ≲g[B, L2 tvol] F)
    (h1 : A^2 ≲[B] P) (h2 : A*F ≲[B] P)
    (q : Hy ℝ) :
    (fun x => grad z (tx q x)) ≲g[B, L2 tvol] √|P| := by
  refine lpi fun i => l_dual fun L => ?_
  have e : Ev (∀ x j, grad (L ∘ z) x j = L (grad z x j)) :=
    hz.mono (fun h _ _ => pd_clm_comp L (h.d.differentiable (by decide) _))
  have d : grad (L ∘ z) ≲g[B, L2 tvol] A :=
    lpi fun j => ((lget hd j).l_clm L).congr (e.mono fun h => funext fun x => (h x j).symm)
  have w : wave a (L ∘ z) ≲g[B, L2 tvol] F :=
    (hw.l_clm L).congr (hz.mono fun h => (wave_clm h.d L).symm)
  have t := (Cost.make ha (hz.clm L) d w h1 h2).trace q
  exact (lget t i).congr (e.mono fun h => funext fun x => h _ _)

theorem makeWaveEnergyAPI : WaveEnergyAPI where
  trace := by
    intro E _ _ _ g z A F B n hb K hK hr hper hd hbnd hp hc h hw q
    have a : AirField B g⁻¹ :=
      ⟨TR.mk hper hd, fun x => Air.make hb hK
        (hr.mono fun h => h.1) (hr.mono fun h => h.2.1) (hr.mono fun h => h.2.2 x), hbnd⟩
    exact (trace (P := |A| * (|A| + |F|)) a (TR.mk hp hc) h hw
      (by ugrow []) (by ugrow []) q).trans (by ugrow [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.W.makeWaveEnergyAPI

/-! ### Testing with a cutoff -/

local notation "μ(" K ")" => volume.restrict K

omit [NormedSpace ℝ E] in
lemma expand {n : ℕ} {f : Hy (V n → E)} (hp : Ev (TPer f)) (hf : Ev (Continuous f))
    {P : Hy ℝ} {p : OneTwo} (h : f ≲g[B, L p tvol] P)
    {K : Set (V n)} (hc : IsCompact K) :
    f ≲g[B, L p μ(K)] P := by
  refine GBound.lcompact hc id (.of_forall (ae_restrict_mem hc.measurableSet)) ?_
  intro x _
  let y : V n := fun i => x i - 1/2
  let z := y + 1
  refine ⟨Icc y z, ?_, .of_forall measurableSet_Icc, ?_⟩
  · rw [← mem_interior_iff_mem_nhds]
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    intro i _
    simp only [interior_Icc]
    change x i - 1/2 < x i ∧ x i < x i - 1/2 + 1
    exact ⟨by rarith, by rarith⟩
  change f ≲g[B, L p (μ(K).restrict (Icc y z))] P
  have b : f ≲g[B, L p μ(Icc y z)] P := by
    refine .lof_pow (Cost.nn_bound (.of_forall fun _ => p.pow_nonneg (norm_nonneg _))
      (hf.mono fun g => (p.pow_continuous.comp g.norm).continuousOn.integrableOn_compact
        isCompact_Icc) ?_)
    have e := hp.mono fun g =>
      (TPer.integral_Icc (f := fun x => p.pow ‖f x‖)
        (fun x k => by dsimp; rw [g]) y)
    ugrow [h.lpow.lintegral_real, e]
  exact b.lmeasure (.of_forall (Measure.restrict_mono (subset_refl _) Measure.restrict_le_self))

lemma Div_zero {K : Set X} (hc : IsCompact K) {f : I → X → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hs : ∀ i, tsupport (f i) ⊆ K) :
    ∫ x in K, Div f x = 0 := by
  have c (i : I) := ((hf i).pd (m := 0) i le_rfl).continuous
  unfold Div
  rw [integral_finsetSum _ (fun i _ => (c i).continuousOn.integrableOn_compact hc)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h : tsupport (pd i (f i)) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (ei i)).trans (hs i)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => not_not.mp fun g => hx (h (subset_closure g)))]
  have u := (hf i).continuous.integrable_of_hasCompactSupport (μ := volume)
    (hc.of_isClosed_subset (isClosed_tsupport _) (hs i))
  have v := (c i).integrable_of_hasCompactSupport (μ := volume)
    (hc.of_isClosed_subset (isClosed_tsupport _) h)
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := ei i) (f := fun _ => 1) (g := f i) (μ := volume)
    (by simp) (by simp only [one_mul]; exact v) (by simpa using u)
    (fun _ _ => differentiableAt_const _) (fun _ _ => (hf i).differentiable (by decide) _)
  simpa using! e

/-- Zero-integral trick: subtract an arbitrary (possibly nonmeasurable)
controlled error from a zero-mean function and retain a nonnegative term. -/
lemma save {α : Type} [MeasurableSpace α] [Nonempty α]
    {μ : Hy (Measure α)} {u e : Hy (α → ℝ)} {P : Hy ℝ}
    (hi : Ev (Integrable (fun x => u x + e x) μ))
    (hz : Ev ((∫ x, u x + e x ∂μ) = 0))
    (hn : ∀ x : Hy α, Ev (0 ≤ u x)) (he : e ≲g[B, L1 μ] P) :
    u ≲g[B, L1 μ] P := by
  let f : Hy (α → ℝ) := fun x => u x + e x
  suffices h : f ≲g[B, L1 μ] P from
    (h.lsub he).congr (.of_forall (funext fun x => add_sub_cancel_right ..))
  refine GBound.lof_integral (hi.mono Integrable.norm) ?_
  have h : (fun x => ‖f x‖ - f x) ≲g[B, L1 μ] P := he.ldom (by
    intro x; unfold f; ugrow [hn x])
  have g : Ev ((∫ x, ‖f x‖ - f x ∂μ) = ∫ x, ‖f x‖ ∂μ) := by
    unfold f
    filter_upwards [hi,hz] with i hi hz
    rw [integral_sub hi.norm hi, hz, sub_zero]
  ugrow [g, h.lintegral_real]

namespace Cost

variable {a : Hy Coeff} {z : Hy (X → ℝ)} {K : Set X} {P S : Hy ℝ}

lemma test (h : Cost B a z P) (hc : IsCompact K)
    {ψ : Hy (X → ℝ)} (hd : Ev (ContDiff ℝ 1 ψ)) (hs : Ev (tsupport ψ ⊆ K))
    (hp : ∀ x : Hy X, ψ x ≲[B] S)
    {u : Hy (X → ℝ)} (hn : ∀ x : Hy X, Ev (0 ≤ u x))
    (he : (fun x => (∑ i, grad ψ x i * J a z i x) - u x) ≲g[B, L1 μ(K)] S * P) :
    u ≲g[B, L1 μ(K)] S * P := by
  have r := h.reg.mono Div_reg
  have g : (fun x => ψ x * Div (J a z) x) ≲g[B, L1 μ(K)] S*P :=
    (expand (r.mono Reg.p) (r.mono Reg.c) h.div hc).lscale (by intro x; ugrow [hp x])
  let e : Hy (X → ℝ) := fun x =>
    (∑ i, grad ψ x i * J a z i x) - u x + ψ x * Div (J a z) x
  have b : Ev (Integrable (fun x => u x + e x) μ(K) ∧ (∫ x in K, u x + e x) = 0) := by
    filter_upwards [h.reg, hd, hs] with i r hd hs
    have eq (x : X) : u x + e x = Div (fun i y => ψ y * J a z i y) x := by
      rw [Div_test (fun i => (r i).d) hd]; unfold e; rarith
    simp_rw [eq]
    have d (i) : ContDiff ℝ 1 (fun y => ψ y * J a z i y) := hd.mul (r i).d
    exact ⟨(Div_cont d).continuousOn.integrableOn_compact hc,
      Div_zero hc d (fun i => tsupport_mul_subset_left.trans hs)⟩
  exact save (b.mono fun q => q.1) (b.mono fun q => q.2) hn (he.ladd g)

end Cost

/-! ### Local time functions -/

lemma pd_rescale {n : ℕ} (f : V n → E) (hf : Differentiable ℝ f)
    (b : ℝ) (a : V n) (i : Fin n) (y : V n) :
    pd i (fun x => f (b • (x+a))) y = b • pd i f (b • (y+a)) := by
  have d := (hf _).hasFDerivAt.comp y (((hasFDerivAt_id y).add_const a).const_smul b)
  unfold pd
  exact (DFunLike.congr_fun d.fderiv _).trans (map_smul (fderiv ℝ f _) b _)

structure Bump (x : X) (r : ℝ) (χ : X → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  supp : tsupport χ ⊆ Metric.closedBall x r
  high {y} : dist y x ≤ r/2 → χ y = 1
  bd (y) : χ y ∈ Icc 0 1

lemma mkBump {r : Hy ℝ} (hr : Ev (0 < r)) (x : Hy X) :
    ∃ χ : Hy (X → ℝ), Ev (Bump x r χ) ∧
      ∀ (i : I) (y : Hy X), pd i χ y ≲ r⁻¹ := by
  let c : ContDiffBump (0 : X) := ⟨1/2, 1, by rarith, by rarith⟩
  have cd := c.contDiff (n := ⊤)
  refine ⟨fun y => c (r⁻¹ • (y + -x)), ?_, ?_⟩
  · filter_upwards [hr] with i hr
    refine ⟨cd.comp (by fun_prop), ?_, ?_,
      fun _ => ⟨c.nonneg,c.le_one⟩⟩
    · refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      change r⁻¹ • (y + -x) ∈ Function.support c at hy
      rw [c.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr] at hy
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg,c] using hy.le
    · intro y hy
      apply c.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr,
        ← sub_eq_add_neg, ← dist_eq_norm]
      exact hy.trans (by change _ ≤ _ * (1/2); rarith)
  · intro i y
    have s : HasCompactSupport (pd i c) := c.hasCompactSupport.fderiv_apply ℝ _
    have g : ContDiff ℝ 0 (pd i c) := cd.pd _ (by decide)
    obtain ⟨C, b⟩ := s.exists_bound_of_continuous g.continuous
    simp_rw [pd_rescale _ (cd.differentiable (by decide)), smul_eq_mul]
    have u : Ev (‖pd i c (r⁻¹ • (y + -x))‖ ≤ C) := .of_forall (b _)
    ugrow [u]

def ramp (s t : ℝ) : ℝ := s * Real.arctan (s⁻¹*t)
def speed (s t : ℝ) : ℝ := (1 + (s⁻¹*t)^2)⁻¹

lemma ramp_bd (s t : Hy ℝ) : ramp s t ≲[B] s := by
  have h : Ev (|Real.arctan (s⁻¹*t)| < Real.pi/2) :=
    .of_forall (abs_lt.mpr (Real.arctan_mem_Ioo _))
  unfold ramp
  ugrow [h]

lemma speed_pos (s t : ℝ) : 0 < speed s t := by unfold speed; positivity

lemma speed_gap {s t : Hy ℝ} (h : t ≲[B] s) : 1 ≲[B] speed s t := by
  unfold speed; ugrow [h]

lemma ramp_deriv {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (ramp s) (speed s x) x := by
  have d := ((Real.hasDerivAt_arctan' _).comp x ((hasDerivAt_id' x).const_mul s⁻¹)).const_mul s
  have eq : speed s x = s * (speed s x * (s⁻¹*1)) := by
    rarith [mul_inv_cancel₀ hs * speed s x]
  rw [eq]; exact d

lemma ramp_cd (s : ℝ) : ContDiff ℝ 1 (ramp s) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))

lemma ramp_cut {s : ℝ} (hs : s ≠ 0) {χ f : X → ℝ} (hc : ContDiff ℝ 1 χ)
    (hd : ∀ x ∈ tsupport χ, ContDiffAt ℝ 1 f x) :
    ContDiff ℝ 1 (fun x => χ x * ramp s (f x)) ∧
    ∀ x i, grad (fun y => χ y * ramp s (f y)) x i =
      pd i χ x * ramp s (f x) + χ x * (speed s (f x) * grad f x i) := by
  rw [contDiff_iff_contDiffAt, ← forall_and]
  intro x
  by_cases hx : x ∈ tsupport χ
  · refine ⟨hc.contDiffAt.mul ((ramp_cd s).contDiffAt.comp x (hd x hx)), ?_⟩
    have d := (ramp_deriv hs _).comp_hasFDerivAt x
      ((hd x hx).differentiableAt (by decide)).hasFDerivAt
    intro i; unfold grad
    exact (pd_fun_mul (hc.differentiable (by decide) _) d.differentiableAt).trans
      (congrArg (fun t => _ + χ x * t) (DFunLike.congr_fun d.fderiv (ei i)))
  have e := notMem_tsupport_iff_eventuallyEq.mp hx
  have eu : x ∉ tsupport (fun y => χ y * ramp s (f y)) :=
    fun g => hx (tsupport_mul_subset_left g)
  have e' := notMem_tsupport_iff_eventuallyEq.mp eu
  refine ⟨contDiffAt_const.congr_of_eventuallyEq e', ?_⟩
  intro i; unfold grad pd
  rw [e'.fderiv_eq, e.fderiv_eq, e.eq_of_nhds]
  simp

/-- Quantitative temporal differential. -/
structure Oriented (B : Budget) (a : Hy M) (p : Hy X) : Prop where
  size : ‖p‖ ≲[B] 1
  neg : Ev (bil a p p < 0)
  gap : 1 ≲[B] bil a p p
  oriented : Ev (bil a τ p < 0)

structure Patch (B : Budget) (a : Hy Coeff) (f : Hy (X → ℝ)) (x : Hy X)
    (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  gap : 1 ≲[B] δ
  cd : Ev (∀ y, dist y x ≤ δ → ContDiffAt ℝ 1 f y)
  orient (y : Hy X) : Ev (dist y x ≤ δ) → Oriented B (a y) (grad f y)

variable {a : Hy Coeff} {z f : Hy (X → ℝ)} {x : Hy X} {δ P S : Hy ℝ}

lemma Patch.lip (h : Patch B a f x δ) {y v : Hy X} (hy : Ev (dist y x ≤ δ))
    (hv : Ev (dist v x ≤ δ)) : f y - f v ≲[B] dist y v := by
  obtain ⟨C,hC,_,hc⟩ := B.uniform (fun w => dist w x ≤ δ)
    (fun w => ‖grad f w‖) (fun _ => 1) (fun w hw => (h.orient w hw).size)
  have e : Ev (|f y - f v| ≤ (Fintype.card I * C) * dist y v) := by
    filter_upwards [hc,h.cd,hy,hv] with i hc d hy hv
    simp only [abs_norm, abs_one, mul_one] at hc
    rw [dist_eq_norm]
    refine (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (d w hw).differentiableAt (by decide)) ?_ hv hy
    intro w hw
    apply (norm_fderiv_le_sum_pd _ _).trans
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => (norm_le_pi_norm (grad f w) j).trans (hc _ hw)
  ugrow [B.bound_one.mpr hC, e]

lemma Patch.width (p : Patch B a f x δ) (h : AirField B a) {y : Hy X}
    (hy : Ev (dist y x ≤ δ)) (w : Hy X) :
    Ev (0 ≤ flux (a y) w (grad f y)) ∧ ‖w‖^2 ≲[B] flux (a y) w (grad f y) :=
  let o := p.orient y hy
  (h.air y).width o.size o.gap o.neg o.oriented w

/-- Integrated energy in a time slab. The slab needn't be measurable if
testing on a smaller measurable set `A`. -/
lemma Cost.slab_local (h : Cost B a z P) (p : Patch B a f x δ)
    {K : Set X} (hc : IsCompact K) (hx : Ev (Metric.closedBall x δ ⊆ K))
    (hs : Ev (0 < S))
    {A : Hy (Set X)} (hm : Ev (MeasurableSet A))
    (ha : Ev (A ⊆ Metric.closedBall x (δ/2)))
    (hf : ∀ y : Hy X, Ev (y ∈ A) → f y ≲[B] S) :
    (fun y => ‖grad z y‖^2) ≲g[B, L1 μ(A)] S * P := by
  obtain ⟨χ,c,cd⟩ := mkBump p.pos x
  let err : Hy (I → X → ℝ) := fun i y => pd i χ y * ramp S (f y)
  let ψ : Hy (X → ℝ) := fun y => χ y * ramp S (f y)
  let α : Hy (X → ℝ) := fun y => χ y * speed S (f y)
  let u : Hy (X → ℝ) := fun y => α y * flux (a y) (grad z y) (grad f y)
  have hi : Ev (ContDiff ℝ 1 ψ ∧
      ∀ y i, grad ψ y i = err i y + α y * grad f y i) := by
    filter_upwards [c,hs,p.cd] with i c hs d
    have g := ramp_cut hs.ne' (c.cd.of_le (by decide))
      (fun y hy => d _ (c.supp hy))
    refine ⟨g.1, fun y j => (g.2 y j).trans ?_⟩
    unfold α err
    rarith
  have hu : u ≲g[B, L1 μ(K)] S * P := by
    refine h.test hc (hi.mono fun h => h.1) ?_ ?_ ?_ ?_
    · filter_upwards [c,hx] with i c hx
      exact tsupport_mul_subset_left.trans (c.supp.trans hx)
    · intro y; unfold ψ
      ugrow [c.mono (fun c => (c.bd y).1), c.mono (fun c => (c.bd y).2),
        ramp_bd (B := B) S (f y)]
    · intro y; unfold u α
      by_cases hy : Ev (dist y x ≤ δ)
      · filter_upwards [c,(p.width h.cf hy (grad z y)).1] with i c b
        exact mul_nonneg (mul_nonneg (c.bd _).1 (speed_pos ..).le) b
      · filter_upwards [c,ev_not.mpr hy] with i c b
        have e : χ y = 0 := not_not.mp (fun g => b (c.supp (subset_closure g)))
        simp [e]
    · have hv : (fun y => ∑ i, err i y * J a z i y) ≲g[B, L1 μ(K)] S * P := by
        refine GBound.lsum (u := fun i y => err i y * J a z i y) (fun i _ => ?_)
        refine (expand (h.reg.mono fun r => (r i).p) (h.reg.mono fun r => (r i).c)
          (h.current i) hc).lscale ?_
        intro y; unfold err
        ugrow [cd i y,p.gap,ramp_bd (B := B) S (f y)]
      refine hv.congr (hi.mono fun g => funext fun y => ?_)
      simp only [g.2 y,J,u,add_mul,Finset.sum_add_distrib]
      rw [← flux_components (a y) (grad z y) (grad f y), Finset.mul_sum]
      simp [mul_assoc]
  have hb : Ev (A ⊆ Metric.closedBall x δ) := by
    filter_upwards [ha,p.pos] with i ha d using ha.trans
      (Metric.closedBall_subset_closedBall (by rarith [d]))
  refine (hu.lsubset (by filter_upwards [hb,hx] with i ha hx using ha.trans hx)).ldomOn
    (· ∈ A) (hm.mono ae_restrict_mem) ?_
  intro y hy
  have d : Ev (dist y x ≤ δ) := by
    filter_upwards [hb,hy] with i hb hy using hb hy
  have e : Ev (χ y = 1) := by
    filter_upwards [c,ha,hy] with i c ha hy using c.high (ha hy)
  unfold u α
  ugrow [(p.width h.cf d (grad z y)).2,speed_gap (hf y hy),e]

/-! ### Globalization by averaging -/

open Metric

lemma vol_cube {n : ℕ} (x : V n) {l : ℝ} (hl : 0 ≤ l) :
    volume.real (closedBall x l) = (2*l)^n := by
  rw [measureReal_def, Real.volume_pi_closedBall _ hl, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The local interaction is symmetric. -/
lemma interaction {μ ν : Measure X} [SFinite μ] [SFinite ν] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) (l : ℝ) :
    Integrable (fun x => f x * ∫ y in closedBall x l, g y ∂ν) μ ∧
    (∫ x, f x * (∫ y in closedBall x l, g y ∂ν) ∂μ) =
    ∫ y, g y * (∫ x in closedBall y l, f x ∂μ) ∂ν := by
  let t := {z : X × X | dist z.2 z.1 ≤ l}
  let h := t.indicator (fun z => f z.1 * g z.2)
  have hi : Integrable h (μ.prod ν) := (hf.mul_prod hg).indicator
    (measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const)
  have e (x) : f x * (∫ y in closedBall x l, g y ∂ν) = ∫ y, h (x,y) ∂ν := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [indicator, h, t]
  simp_rw [e]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x y => h (x,y)) hi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [indicator, h, t, dist_comm, mul_comm]
abbrev room (d : ℝ) := closedBall (0 : X) d

lemma average_ball {A : Set X} {D l : ℝ} (hm : MeasurableSet A) (ha : A ⊆ room D)
    (hl : l ∈ Icc 0 1) {f : X → ℝ} (hi : Integrable f μ(A)) :
    (∫ x in A, f x) * (2*l)^4 =
    ∫ y in room (D+1), ∫ x in closedBall y l ∩ A, f x := by
  have hg : Integrable (fun _ => (1 : ℝ)) μ(room (D+1)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have g := (interaction hi hg l).2
  simp_rw [Measure.restrict_restrict measurableSet_closedBall, one_mul] at g
  rw [← g, ← integral_mul_const]
  refine setIntegral_congr_fun hm (fun x hx => ?_)
  have h : closedBall x l ⊆ room (D+1) := by
    intro y hy
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle ..
         _ ≤ 1 + D := add_le_add (le_trans hy hl.2) (ha hx)
         _ = _ := add_comm ..
  rw [inter_eq_left.mpr h, setIntegral_const, vol_cube _ hl.1,
    smul_eq_mul, mul_one]

lemma squeeze_l {a b : Hy ℝ}
    (h : ∀ l : Hy ℝ, Ev (0 < l) → l ≺[B] 1 → a * (2*l)^4 ≲[B] b) :
    a ≲[B] b := by
  by_contra hn
  change b ≺[B] a at hn
  by_cases hz : Ev (b = 0)
  · obtain ⟨c,hc⟩ := B.proper
    have g : 1 ≺[B] c := fun hh => hc (B.bound_one.mp hh)
    have k := h (|c|⁻¹) (by ugrow [g]) (by ugrow [g])
    apply hn; ugrow [g,k,hz]
  · have k := h (√(√(√|b/a|))) (by ugrow [hn,hz]) (by ugrow [hn])
    apply hn; ugrow [k,hz]

lemma spread {A : Hy (Set X)} {D : ℝ} (hm : Ev (MeasurableSet A)) (ha : Ev (A ⊆ room D))
    (hi : Ev (Integrable (fun x => ‖f x‖) μ(A)))
    (h : ∀ (y : Hy X) (l : Hy ℝ), Ev (0 < l) → l ≺[B] 1 →
      Ev ((closedBall y l ∩ A).Nonempty) →
      f ≲g[B, L1 μ(closedBall y l ∩ A)] P) :
    f ≲g[B, L1 μ(A)] P := by
  refine .lof_integral hi (squeeze_l (fun l hl hg => ?_))
  let u : Hy (X → ℝ) := fun y => ∫ x in closedBall y l ∩ A, ‖f x‖
  have b : Ev ((∫ x in A, ‖f x‖) * (2*l)^4 = ∫ y in room (D+1), u y) := by
    have he : Ev (l ≤ 1) := by ugrow [hg]
    filter_upwards [hm,ha,hl,hi,he] with i m a l i e using average_ball m a ⟨l.le,e⟩ i
  have g (y : Hy X) : ‖u y‖ ≲[B] P := by
    by_cases he : Ev ((closedBall y l ∩ A).Nonempty)
    · exact (h y l hl hg he).lnorm.lintegral
    · have hu : Ev (u y = 0) := by
        unfold u; filter_upwards [ev_not.mpr he] with i e
        rw [not_nonempty_iff_eq_empty.mp e, setIntegral_empty]
      ugrow [hu]
  have k := (GBound.lbound (μ := μ(room (D+1))) (p := .one)
    (.of_forall ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ..).measure_lt_top⟩) g).lintegral_real
  ugrow [k,b]

lemma thicken_room {A : Set X} {D t : ℝ} (h : A ⊆ room D) (ht : t ≤ 1) :
    thickening t A ⊆ room (D+1) := by
  intro y hy
  obtain ⟨x,hx,hd⟩ := mem_thickening_iff.mp hy
  exact (dist_triangle y x 0).trans ((add_le_add (hd.le.trans ht) (h hx)).trans
    (add_comm _ _).le)

variable [Zoom] {g : Hy Coeff} {A : Hy (Set X)} {R t : Hy ℝ}

lemma patch_of_time (ha : TimeSlab g R A) (hx : Ev (x ∈ A)) :
    ∃ (δ : Hy ℝ) (f : Hy (X → ℝ)), Patch poly g⁻¹ f x δ ∧ Ev (δ ≤ 1) ∧
      ∀ y : Hy X, Ev (dist y x ≤ δ) → Ev (y ∈ A) → f y ≲[poly] R := by
  obtain ⟨δ,f,hd,hg,h⟩ := ha x hx
  have le {y : Hy X} (hy : Ev (dist y x ≤ min (δ/2) 1)) :
      Ev (dist x y < δ) := by
    filter_upwards [hd,hy] with i d b
    rw [dist_comm]; exact (le_min_iff.mp b).1.trans_lt (half_lt_self d)
  have e : Ev (min (δ/2) 1 = δ/2 ∨ min (δ/2) 1 = 1) := .of_forall (min_choice ..)
  refine ⟨min (δ/2) 1, f, ⟨?_,?_,?_,?_⟩, .of_forall (min_le_right ..),
    fun y hy => (h y (le hy)).2.2.2.2.2⟩
  · ugrow [hd,e]
  · ugrow [hd,hg,e]
  · exact ev_forall.mpr fun y => ev_imp.mpr fun hy => (h y (le hy)).1
  · intro y hy
    obtain ⟨-,d,n,p,o,-⟩ := h y (le hy)
    refine ⟨d,n,p,o.mono fun h => ?_⟩
    rw [ei,bil_single_left]
    exact h

lemma Cost.slab (h : Cost poly g⁻¹ z P) (hs : TimeSlab g R A)
    {D : ℝ} (ha : Ev (A ⊆ room D))
    (hr : Ev (0 < R)) (ht : Ev (0 < t)) (hb : t ≺[poly] 1) :
    (fun y => ‖grad z y‖^2) ≲g[poly, L1 μ(thickening t A)] (R+t)*P := by
  have hle : Ev (t ≤ 1) := by ugrow [hb]
  have sub : Ev (thickening t A ⊆ room (D+1)) := by
    filter_upwards [ha,hle] with i a b using thicken_room a b
  have meas : Ev (MeasurableSet (thickening t A)) :=
    .of_forall isOpen_thickening.measurableSet
  refine spread meas sub ?_ ?_
  · filter_upwards [h.tr,sub] with i z' s
    exact (((grad_reg z').c.norm.pow 2).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall ..)).mono_set s
  intro y l hl hl' hn
  have c : Ev (∃ x ∈ A, dist y x ≤ l+t) := by
    filter_upwards [hn] with i e
    obtain ⟨v,hv,a⟩ := e
    obtain ⟨x,hx,d⟩ := mem_thickening_iff.mp a
    exact ⟨x,hx,(dist_triangle y v x).trans (add_le_add ((dist_comm ..).trans_le hv) d.le)⟩
  obtain ⟨x,c⟩ := ev_exists.mp c
  obtain ⟨hx,hd⟩ := ev_and.mp c
  obtain ⟨δ,f,p,δ1,b⟩ := patch_of_time hs hx
  have e : Ev (l + (l+t) ≤ δ / 2) := by ugrow [hl',hb,p.gap,p.pos]
  have sub2 : Ev (closedBall y l ∩ thickening t A ⊆ closedBall x (δ/2)) := by
    filter_upwards [hd,e] with i d e
    intro v hv
    exact (dist_triangle v y x).trans ((add_le_add hv.1 d).trans e)
  refine h.slab_local p (K := room (D+1)) (isCompact_closedBall ..)
    ?_ (by ugrow [hr,ht]) (meas.mono (measurableSet_closedBall.inter ·)) sub2 ?_
  · filter_upwards [δ1,ha,hx] with i g a hx
    intro v hv
    exact (dist_triangle v x 0).trans ((add_le_add (le_trans hv g) (a hx)).trans
      (add_comm ..).le)
  intro v hv
  obtain ⟨w,w'⟩ := ev_exists.mp (hv.mono fun e => mem_thickening_iff.mp e.2)
  obtain ⟨hw,d⟩ := ev_and.mp w'
  have vd : Ev (dist v x ≤ δ/2) := by filter_upwards [hv,sub2] with i e g using g e
  have wd : Ev (dist w x ≤ δ) := by
    have el : Ev (t ≤ δ/2) := by ugrow [p.pos,p.gap,hb]
    filter_upwards [vd,d,el] with i d e g
    apply (dist_triangle w v x).trans; rw [dist_comm w]; rarith [d,e,g]
  have vd' : Ev (dist v x ≤ δ) := by
    filter_upwards [p.pos,vd] with i g e using e.trans (half_lt_self g).le
  have nn : Ev (0 ≤ dist v w) := .of_forall dist_nonneg
  ugrow [p.lip vd' wd,b w wd hw,d,nn,hr,ht]

/-! ### Atomic applications -/

variable [Early] {k m : Hy ℝ} {C : ℝ}

lemma air_of_good (hg : GoodTor g) : AirField subp g⁻¹ := by
  obtain ⟨_,hd,K⟩ := hg.range
  exact ⟨hg.inv.tr 1,
    fun x => Air.make mac_subp hd (K.mono fun e => e.1)
      (K.mono fun e => e.2.1) (K.mono fun e => e.2.2 x),
    fun i x => (hg.inv.pd i).val x⟩

variable [TorAPI]

lemma cost_of_atom (hg : GoodTor g) (hC : 1 ≤ C) (hz : AtomBd g⁻¹ C k m z P) :
    Cost subp g⁻¹ z (P^2*k) := by
  have hd : grad z ≲g[subp, L2 tvol] k*P / √(k*m) :=
    lpi fun i => (tor.pdAtom hg.inv hC hz i).size
  exact Cost.make (air_of_good hg)
    ((TR.of_band hz.band).lower (by decide)) hd hz.waveSize
    (by ugrow [hz.m1,hz.k1]) (by ugrow [hz.m1,hz.k1])

variable [FiniteDimensional ℝ E] {u : Hy (X → E)}

lemma primitive (hg : GoodTor g) (hC : 1 ≤ C)
    (hu : AtomBd g⁻¹ C k m u P) (hk : Ev (2*C ≤ k)) :
    ∃ v : Hy (I → X → E), Ev (∀ x, u x = ∑ i, grad (v i) x i) ∧
      ∀ i : I, AtomBd g⁻¹ C k m (v i) (P/k) := by
  obtain ⟨v,e,hv⟩ := tor.primitive hg.inv hC (hu.smul k⁻¹) hk
  refine ⟨v, ?_, fun i => (hv i).trans (by ugrow [])⟩
  filter_upwards [e, hu.k1] with i e h
  rw [smul_smul, mul_inv_cancel₀ (one_pos.trans_le h).ne', one_smul] at e
  intro x; rw [e, Finset.sum_apply]; rfl

lemma via_current (hg : GoodTor g) (hC : 1 ≤ C)
    (hu : AtomBd g⁻¹ C k m u P) (hk : Ev (2*C ≤ k))
    {α : Type} [MeasurableSpace α] [Nonempty α] {μ : Hy (Measure α)}
    (t : Hy (α → X)) {S : Hy ℝ}
    (h : ∀ v : Hy (X → ℝ), AtomBd g⁻¹ C k m v (P/k) →
      (grad v ∘ t) ≲g[B, L2 μ] S) :
    (u ∘ t) ≲g[B, L2 μ] S := by
  refine l_dual fun L => ?_
  obtain ⟨v,e,hv⟩ := primitive hg hC (hu.clm L) hk
  have g : (fun x => ∑ i, grad (v i) (t x) i) ≲g[B, L2 μ] S :=
    GBound.lsum (u := fun i x => grad (v i) (t x) i) fun i _ =>
      lget (h _ (hv i)) i
  exact g.congr (e.mono fun h => funext fun x => (h _).symm)

lemma atom_slice (hg : GoodTor g) (hC : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P)
    (q : Hy ℝ) :
    (fun x => u (tx q x)) ≲g[subp, L2 tvol] P / √k := by
  by_cases hk : Ev (2*C ≤ k)
  · refine via_current hg hC hu hk (tx q) (fun v hv => ?_)
    exact ((cost_of_atom hg hC hv).trace q).trans (by ugrow [hu.k1])
  · refine (GBound.lbound (r := P) (.of_forall tvol_finite) (fun x => ?_)).trans
      (by ugrow [hu.k1,hk])
    ugrow [tor.sup hu.k1 hC hu.band hu.size (tx q x), hk, hu.k1, hu.m1]

lemma atom_slab (hg : GoodTor g) (hC : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u P)
    (hk : Ev (2*C ≤ k))
    (hs : TimeSlab g R A) {D : ℝ} (ha : Ev (A ⊆ room D))
    (hr : Ev (0 < R)) (ht : Ev (0 < t)) (hb : t ≺[poly] 1) :
    u ≲g[poly, L2 μ(thickening t A)] P * √((R+t)/k) := by
  refine via_current hg hC hu hk id (fun v hv => ?_)
  have h := cost_of_atom hg hC hv
  have w : Cost poly g⁻¹ v ((P/k)^2*k) :=
    ⟨h.cf.mono subp_poly, h.tr, fun i => (h.current i).mono subp_poly,
      h.div.mono subp_poly⟩
  exact GBound.lof_sq ((w.slab hs ha hr ht hb).trans (by ugrow [hu.k1,hr,ht]))

end

/-!
## Localizing wave estimates

**Average-pay**: to bound a weighted L² norm of bandlimited fields of
controlled cost, replace the squared norms in the integrand by their
averages over wavelength cubes. (Dimension descent; also works with
only some directions bandlimited.) Thus a bound with ball-average weight
density suffices, even locally with a wavelength margin.
-/

open MeasureTheory _root_.Set Micro Ultra Gauge Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "I" => Fin 4
local notation "M" => Mat 4 4

open Metric
local notation "μ(" K ")" => volume.restrict K

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {P Q : Hy ℝ} {u : Hy (X → E)}

attribute [local instance] tvol_finite qvol_prob

lemma face [CompleteSpace E] {f g : ℝ → E}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    ‖f 0‖^2 ≤ ∫ t, 2 * (‖f t‖^2 + ‖g t‖^2) ∂qvol := by
  let u (t : ℝ) := ((t-1) • g t + f t)
  have hf := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hu : Continuous u := ((continuous_id.sub continuous_const).smul hg).add hf
  have e : ∫ t, u t ∂qvol = f 0 := by
    have d (t) : HasDerivAt (fun t => (t-1) • f t) (u t) t := by
      simpa [u] using! ((hasDerivAt_id' t).sub_const 1).smul (h t)
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (hu.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at a
    rw [qvol, integral_Icc_eq_integral_Ioc, a]
    simp
  let A := ‖f 0‖
  have b := norm_integral_le_integral_norm (μ := qvol) u
  rw [e] at b
  have a :
      2*A * (∫ t, ‖u t‖ ∂qvol) - A^2 ≤
      ∫ t, 2 * (‖f t‖^2 + ‖g t‖^2) ∂qvol := by
    have c : Integrable (fun t => 2*A * ‖u t‖) qvol :=
      (continuous_const.mul hu.norm).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_const_mul, ← show (∫ _t, A^2 ∂qvol) = A^2 by simp,
      ← integral_sub c (integrable_const _)]
    refine integral_mono_ae (c.sub (integrable_const _))
      ((continuous_const.mul ((hf.norm.pow 2).add (hg.norm.pow 2))).continuousOn.integrableOn_compact isCompact_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have w : ‖u t‖ ≤ ‖g t‖ + ‖f t‖ := by
      apply (norm_add_le ..).trans
      rw [norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by rarith [ht.1],by rarith [ht.2]⟩)) le_rfl
    have hA : 0 ≤ A := norm_nonneg _
    rarith [w * hA, sq_nonneg (2 * ‖g t‖ - A), sq_nonneg (2 * ‖f t‖ - A)]
  unfold A at *
  rarith [a,b * norm_nonneg (f 0)]

lemma tvol_prob : IsProbabilityMeasure (tvol (n := n)) :=
  ⟨by simp [tvol, ← pi_univ_Icc, volume_pi_pi]⟩

def lift (J : Fin n → I) (y : V n) : X := ∑ i, y i • ei (J i)

lemma lift_cont (J : Fin n → I) : Continuous (lift J) :=
  continuous_finsetSum _ (fun _ _ => (continuous_apply _).smul continuous_const)

lemma lift_id (y : X) : lift id y = y := by
  ext j
  simp [lift, ei, Finset.sum_apply, Pi.single_apply]

lemma lift_succ (y : V 3) : lift Fin.succ y = tx 0 y := by
  ext j
  cases j using Fin.cases <;>
    simp [lift, ei, Finset.sum_apply, Pi.single_apply, eq_comm]

lemma lift_tx (J : Fin (n+1) → I) (t : ℝ) (y : V n) :
    lift J (tx t y) = t • ei (J 0) + lift (J ∘ Fin.succ) y := by
  simp only [lift, Fin.sum_univ_succ, tx_zero, tx_succ]; rfl

def avg (l : ℝ) (J : Fin n → I) (f : X → E) (x : X) : ℝ :=
  ∫ y, ‖f (x + l • lift J y)‖^2 ∂tvol

omit [NormedSpace ℝ E] in
lemma avg_nn (l : ℝ) (J : Fin n → I) (f : X → E) (x : X) :
    0 ≤ avg l J f x :=
  integral_nonneg fun _ => sq_nonneg _

omit [NormedSpace ℝ E] in
lemma avg_zero (l : ℝ) (J : Fin 0 → I) (f : X → E) (x : X) :
    avg l J f x = ‖f x‖^2 := by
  have := tvol_prob (n := 0)
  simp [avg, lift]

lemma avg_drop [CompleteSpace E] (l : ℝ) (J : Fin (n+1) → I) {f : X → E}
    (hf : ContDiff ℝ 1 f) (x : X) :
    avg l (J ∘ Fin.succ) f x ≤ 2 * (avg l J f x + avg l J (l • pd (J 0) f) x) := by
  let g := l • pd (J 0) f
  have hg : Continuous g := continuous_const.smul (hf.pd (m := 0) _ le_rfl).continuous
  let t y := x + l • lift J y
  let p y := 2 * (‖f (t y)‖^2 + ‖g (t y)‖^2)
  have c : Continuous t := continuous_const.add ((lift_cont J).const_smul l)
  have a : Integrable (fun y => ‖f (t y)‖^2) tvol :=
    ((hf.continuous.comp c).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have b : Integrable (fun y => ‖g (t y)‖^2) tvol :=
    ((hg.comp c).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have i : Integrable p tvol := (a.add b).const_mul _
  have d := (tvol_tx.integrable_comp i.aestronglyMeasurable).mpr i
  unfold avg
  rw [← integral_add a b, ← integral_const_mul,
    ← tvol_tx.integral_comp (txCLE n).toHomeomorph.measurableEmbedding p,
    integral_prod_symm (fun x => p (txCLE n x)) d]
  have c' : Continuous (fun y => x + l • lift (J ∘ Fin.succ) y) :=
    continuous_const.add ((lift_cont _).const_smul l)
  refine integral_mono
    (((hf.continuous.comp c').norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    d.integral_prod_right ?_
  intro y
  let γ s := t (tx s y)
  have hγ (s) : HasDerivAt γ (l • ei (J 0)) s := by
    unfold γ t
    simp_rw [lift_tx]
    simpa using (((((hasDerivAt_id' s).smul_const (ei (J 0))).add_const
      (lift (J ∘ Fin.succ) y)).const_smul l).const_add x)
  have e : γ 0 = x + l • lift (J ∘ Fin.succ) y := by simp [γ,t,lift_tx]
  dsimp only
  rw [← e]
  refine face (f := f ∘ γ) (g := g ∘ γ) ?_
    (hg.comp (continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt))
  intro s
  have a := (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (hγ s)
  rw [map_smul] at a
  exact a

/-- A pool of controlled fields, stable under derivative at scale `l`. -/
structure Cloud (l : Hy ℝ) (Good : Hy (X → E) → Prop) : Prop where
  cd {u : Hy (X → E)} : Good u → Ev (ContDiff ℝ 1 u)
  diff {u : Hy (X → E)} : Good u → ∀ i, Good (l • pd i u)

variable {l : Hy ℝ} {Good : Hy (X → E) → Prop}

lemma Cloud.backward [CompleteSpace E] (c : Cloud l Good)
    {μ : Hy (Measure X)} {w : Hy (X → ℝ)} (J : Fin n → I)
    (h : ∀ u : Hy (X → E), Good u →
      (fun x => w x * avg l J u x) ≲g[B, L1 μ] Q) :
    ∀ u : Hy (X → E), Good u →
      (fun x => w x * ‖u x‖^2) ≲g[B, L1 μ] Q := by
  induction n with
  | zero => simpa only [avg_zero] using h
  | succ n ih =>
    refine ih (J ∘ Fin.succ) (fun u hu => (h u hu).lpair (h _ (c.diff hu (J 0))) ?_)
    intro x
    have a : Ev (0 ≤ avg l (J ∘ Fin.succ) u x) := .of_forall (avg_nn ..)
    ugrow [a, (c.cd hu).mono fun t => avg_drop l J t x]

/-- Change from a wavelength-cube integral, to any encompassing set. -/
lemma cube {f : V n → ℝ} {l : ℝ} (hl : 0 < l)
    {x : V n} {K : Set (V n)} (hs : ∀ y ∈ Icc 0 1, x + l • y ∈ K)
    (hn : ∀ x, 0 ≤ f x) (hi : IntegrableOn f K) :
    ∫ y, f (x + l • y) ∂tvol ≤ (l^n)⁻¹ * ∫ z in K, f z := by
  unfold tvol
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => f (x + y)) _ hl,
    show Module.finrank ℝ (V n) = n by simp [V], smul_eq_mul,
    ← (measurePreserving_add_left volume x).setIntegral_image_emb
      (Homeomorph.addLeft x).measurableEmbedding f]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (.of_forall hn)
    (.of_forall ?_)) (inv_nonneg.mpr (pow_nonneg hl.le _))
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact hs y hy

lemma cube_per {f : V n → ℝ} {l : ℝ} (hl : 0 < l) (hle : l ≤ 1)
    (hp : TPer f) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (x : V n) :
    ∫ y, f (x + l • y) ∂tvol ≤ (l^n)⁻¹ * ∫ z, f z ∂tvol := by
  rw [← hp.integral_Icc x]
  refine cube hl ?_ hn (hf.continuousOn.integrableOn_compact isCompact_Icc)
  rintro y ⟨a,b⟩
  exact ⟨fun i => le_add_of_nonneg_right (mul_nonneg hl.le (a i)),
    fun i => add_le_add le_rfl ((mul_le_of_le_one_left (a i) hle).trans (b i))⟩

omit [NormedSpace ℝ E] in
lemma avg_space {f : X → E} (hp : TPer f) (hf : Continuous f)
    {l : ℝ} (hl : 0 < l) (hle : l ≤ 1) (x : X) :
    avg l Fin.succ f x ≤ (l^3)⁻¹ * ∫ y, ‖f (tx (x 0) y)‖^2 ∂tvol := by
  have e (y : V 3) : x + l • lift Fin.succ y =
      tx (x 0) (sp x + l • y) := by
    rw [lift_succ]
    ext i; cases i using Fin.cases <;> simp
    rfl
  simp_rw [avg,e]
  have c := hf.comp ((txCLE 3).continuous.comp
    ((continuous_const (y := x 0)).prodMk continuous_id))
  refine cube_per (f := fun y => ‖f (tx (x 0) y)‖^2)
    hl hle ?_ (c.norm.pow _) (fun _ => sq_nonneg _) (sp x)
  intro y j
  have a : tx (x 0) (y + grid j) =
      tx (x 0) y + grid (Fin.cons 0 j) := by
    ext i; cases i using Fin.cases <;> simp [grid]
  dsimp only; rw [a,hp]

lemma Cloud.space [CompleteSpace E] (c : Cloud l Good)
    (hl : Ev (0 < l)) (hle : Ev (l ≤ 1))
    (h : ∀ u : Hy (X → E), Good u → Ev (TPer u) ∧ ∀ q : Hy ℝ,
      (fun y => u (tx q y)) ≲g[B, L2 tvol] P)
    (hu : Good u) (x : Hy X) :
    ‖u x‖^2 ≲[B] (l^3)⁻¹ * P^2 := by
  have avgd (v : Hy (X → E)) (hv : Good v) :
      (fun y => 1 * avg l Fin.succ v y) ≲g[B, L1 (Measure.dirac x)] (l^3)⁻¹ * P^2 := by
    refine (GBound.lbound (r := (l^3)⁻¹ * P^2) (.of_forall inferInstance) ?_).trans ?_
    · intro y
      have e : Ev (avg l Fin.succ v y ≤
          (l^3)⁻¹ * ∫ z, ‖v (tx (y 0) z)‖^2 ∂tvol) := by
        filter_upwards [(h v hv).1,c.cd hv,hl,hle] with i p d l l'
        exact avg_space p d.continuous l l' _
      have n : Ev (0 ≤ avg l Fin.succ v y) := .of_forall (avg_nn ..)
      ugrow [n,e,((h v hv).2 (y 0)).lsq.lintegral_real]
    · simp [OneTwo.root]
      exact .refl _
  simpa using (c.backward (w := fun _ => 1) Fin.succ avgd u hu).lintegral_real

omit [NormedSpace ℝ E] in
lemma avg_local {l : ℝ} {x : X} {K : Set X} (hl : 0 < l)
    (hx : closedBall x l ⊆ K) {f : X → E}
    (hi : IntegrableOn (fun y => ‖f y‖^2) K) :
    avg l id f x ≤ (l^4)⁻¹ * ∫ y in closedBall x l, ‖f y‖^2 ∂μ(K) := by
  rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.mpr hx]
  simp_rw [avg,lift_id]
  refine cube (f := fun y => ‖f y‖^2) hl ?_ (fun _ => sq_nonneg _) (hi.mono_set hx)
  intro y hy
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
  exact mul_le_of_le_one_right hl.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => (Real.norm_of_nonneg (hy.1 i)).trans_le (hy.2 i))

variable {K : Hy (Set X)} {w : Hy (X → ℝ)} {D : Hy ℝ}

omit [NormedSpace ℝ E] in
lemma interaction_pay {ν : Hy (Measure X)}
    (sν : Ev (SFinite ν))
    (hw : Ev (∀ x, 0 ≤ w x)) (hi : Ev (Integrable w ν))
    (hm : ∀ x : Hy X, (∫ y in closedBall x l, w y ∂ν) ≲[B] D)
    (hj : Ev (IntegrableOn (fun y => ‖u y‖^2) K))
    (h : u ≲g[B, L2 μ(K)] Q) :
    (fun x => w x * ∫ y in closedBall x l, ‖u y‖^2 ∂μ(K)) ≲g[B, L1 ν] D * Q^2 := by
  have a := (sν.and (hi.and hj)).mono fun ⟨_,i,j⟩ => interaction i j l
  refine Cost.nn_bound (hw.mono fun hw x => mul_nonneg (hw x)
    (integral_nonneg (fun _ => sq_nonneg _))) (a.mono fun e => e.1) ?_
  have b : (fun y => ‖u y‖^2 * ∫ x in closedBall y l, w x ∂ν)
      ≲g[B, L1 μ(K)] D * Q^2 :=
    h.lsq.lscale (by intro y; ugrow [hm y])
  ugrow [a.mono (fun e => e.2), b.lintegral_real]

lemma Cloud.pay [CompleteSpace E] (c : Cloud l Good) {ν : Hy (Measure X)}
    (hl : Ev (0 < l)) (sν : Ev (SFinite ν))
    (hw : Ev (∀ x, 0 ≤ w x)) (hi : Ev (Integrable w ν))
    (hm : ∀ x : Hy X, (∫ y in closedBall x l, w y ∂ν) ≲[B] D)
    {d : Hy ℝ} (hb : Ev (K ⊆ room d))
    (hs : Ev (∀ᵐ x ∂ν, w x = 0 ∨ closedBall x l ⊆ K))
    (h : ∀ u : Hy (X → E), Good u → u ≲g[B, L2 μ(K)] Q)
    (hu : Good u) :
    (fun x => w x * ‖u x‖^2) ≲g[B, L1 ν] (l^4)⁻¹ * (D * Q^2) := by
  refine c.backward id (fun v hv => ?_) u hu
  have hj : Ev (IntegrableOn (fun y => ‖v y‖^2) K) := by
    filter_upwards [hb,c.cd hv] with i b cd
    exact ((cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall ..)).mono_set b
  refine (interaction_pay sν hw hi hm hj (h v hv)).lscaleOn _ hs ?_
  intro x hx
  have a : Ev (w x = 0 ∨ avg l id v x ≤
      (l^4)⁻¹ * ∫ y in closedBall x l, ‖v y‖^2 ∂μ(K)) := by
    filter_upwards [hx,hj,hl] with i hx j l
    exact hx.imp_right fun s => avg_local l s j
  have n : Ev (0 ≤ avg l id v x) := .of_forall (avg_nn ..)
  ugrow [n,a]

/-! ### Band class -/

lemma band_pd {f : X → E} {C k} (h : Band C k f) (i : I) :
    Band C k (pd i f) := by
  refine ⟨h.per.pd _, h.smooth.pd i (by decide), fun L j hj => h.band L ?_⟩
  let A := Complex.ofRealCLM.comp L
  have e : rayAnalyze L (pd i f) = diffOp i (rayAnalyze L f) := by
    have e : pd i (A ∘ f) = A ∘ pd i f :=
      funext fun x => pd_clm_comp A (h.smooth.differentiable (by decide) _)
    change analyze (A ∘ pd i f) = _
    rw [← e]
    exact analyze_pd (fun x j => congrArg A (h.per x j))
      (A.contDiff.comp (h.smooth.of_le (by decide))) _
  rw [e] at hj
  change Complex.I * (freq j i : ℂ) * rayAnalyze L f j ≠ 0 at hj
  exact (mul_ne_zero_iff.mp hj).2

variable [Zoom] [TorAPI] [FiniteDimensional ℝ E] {k : Hy ℝ} {C : ℝ}

def Pool (C : ℝ) (k : Hy ℝ) (B : Budget) (P : Hy ℝ) (u : Hy (X → E)) : Prop :=
  Ev (Band C k u) ∧ u ≲g[B, L2 tvol] P

lemma pool_cloud (hC : 1 ≤ C) (hk : Ev (1 ≤ k)) (hb : subp ≤ B) :
    Cloud k⁻¹ (Pool (E := E) C k B P) where
  cd h := h.1.mono fun e => e.smooth.of_le (by decide)
  diff := by
    rintro v ⟨h,R,hi,hr⟩ i
    have a := (tor.pd_l2 hk hC h ⟨R,hi,.refl _⟩ i).mono hb
    refine ⟨h.mono (fun e => (band_pd e i).smul _),
      (a.lscale (s := k⁻¹) ?_).trans (by ugrow [hk,hr])⟩
    intro x
    simp only [Pi.smul_apply,norm_smul]; ugrow []

lemma pool_sup (hC : 1 ≤ C) (hk : Ev (1 ≤ k)) (hb : subp ≤ B)
    (h : Pool C k B P u) (x : Hy X) :
    ‖u x‖ ≲[B] k^2 * P := by
  obtain ⟨h,R,i,r⟩ := h
  ugrow [tor.sup hk hC h ⟨R,i,.refl _⟩ x,r,hb]

omit [Zoom] [TorAPI] [FiniteDimensional ℝ E] in
lemma pool_room (h : Pool C k B P u) (r : ℝ) :
    u ≲g[B, L2 μ(room r)] P :=
  expand (h.1.mono Band.per) (h.1.mono Band.continuous) h.2 (isCompact_closedBall ..)

lemma local_l2 (hC : 1 ≤ C) (hb : subp ≤ B) (hk : Ev (1 ≤ k))
    (hz : Ev (Band C k u)) (h : u ≲g[B, L2 tvol] P)
    (hs : Ev (Function.support w ⊆ room 2)) (hw : Ev (Integrable w volume))
    (hm : ∀ x : Hy X, (∫ y in closedBall x k⁻¹, |w y|) ≲[B] D/k^4) :
    (∫ y, |w y| * ‖u y‖^2) ≲[B] D * P^2 := by
  refine ((pool_cloud hC hk hb).pay (by ugrow [hk]) (.of_forall inferInstance)
    (w := fun x => |w x|) (.of_forall (fun _ => abs_nonneg _)) (hw.mono Integrable.abs)
    hm (K := room 3) (d := 3) (.of_forall (fun h => h)) ?_ (fun _ g => pool_room g _) ⟨hz,h⟩).lintegral_real.trans
      (by ugrow [hk])
  filter_upwards [hs,hk] with i hs hk
  refine .of_forall fun x => ?_
  by_cases e : w x = 0
  · exact .inl (by simp [e])
  refine .inr (fun y hy => (dist_triangle y x 0).trans ?_)
  exact (add_le_add (le_trans hy (inv_le_one_of_one_le₀ hk)) (hs e)).trans (by norm_num)

/-! ### Thin sets -/

omit [Zoom] [TorAPI] in
lemma ringSet_room : ringSet ⊆ room 1 := by
  intro x hx
  rw [room, mem_closedBall, dist_zero_right]
  exact (norm_le_rad x).trans (hx.2.trans (by norm_num))

variable {A : Hy (Set X)} {d R : Hy ℝ}

omit [TorAPI] in
lemma thin_mem (hv : Thin B d R A) : Ev (A ⊆ room 1) :=
  hv.sub.mono fun h _ hx => ringSet_room (h hx)

omit [TorAPI] in
lemma thin_finite (hv : Thin B d R A) : Ev (IsFiniteMeasure μ(A)) :=
  (thin_mem hv).mono fun h => ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono h).trans_lt (isCompact_closedBall ..).measure_lt_top⟩

omit [TorAPI] in
lemma thin_pay (c : Cloud l Good) (hv : Thin B d R A)
    (hl : Ev (0 < l)) (hll : l ≺[poly] 1)
    (h : ∀ u : Hy (X → E), Good u →
      u ≲g[B, L2 μ(thickening (2*l) A)] Q)
    (hu : Good u) :
    (fun x => ‖u x‖^2) ≲g[B, L1 μ(A)]
      (min d l * min R l / l^2) * Q^2 := by
  have m (x : Hy X) : (∫ _ in closedBall x l, (1:ℝ) ∂μ(A))
      ≲[B] min d l * min R l * l^2 := by
    simp_rw [Measure.restrict_restrict measurableSet_closedBall,
      setIntegral_const,smul_eq_mul,mul_one]
    simpa only [inter_comm] using hv.localVol x l hl hll
  refine ((c.pay hl (.of_forall inferInstance)
    (w := fun _ => 1) (.of_forall fun _ => zero_le_one)
    ((thin_finite hv).mono fun _ => integrable_const _)
    m (d := 1+1) ?_ ?_ h hu).congr
    (.of_forall (funext fun x => one_mul _))).trans (by ugrow [hl])
  · have e : Ev (2*l ≤ 1) := by ugrow [hll]
    filter_upwards [thin_mem hv,e] with i sub e
    exact fun _ hy => thicken_room sub e hy
  · filter_upwards [hv.meas,hl] with i meas pos
    filter_upwards [ae_restrict_mem meas] with x hx
    exact .inr (fun y hy => mem_thickening_iff.mpr
      ⟨x,hx,lt_of_le_of_lt hy (by rarith [pos])⟩)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TorAPI] in
lemma thin_crude (hv : Thin B d R A) (h : ∀ x : Hy X, ‖u x‖ ≲[poly] P) :
    (fun x => ‖u x‖^2) ≲g[poly, L1 μ(A)] d*R * P^2 := by
  refine (GBound.lbound (r := P^2) (thin_finite hv) ?_).trans ?_
  · intro x; ugrow [h x]
  · simp only [OneTwo.root,measureReal_def,Measure.restrict_apply_univ]
    change P^2 * volume.real A ≲[poly] d*R * P^2
    ugrow [hv.vol]

omit [Zoom] [TorAPI] in
lemma mn (a b : Hy ℝ) :
    Ev (min a b = a ∨ min a b = b) ∧ Ev (min a b ≤ a) ∧ Ev (min a b ≤ b) :=
  ⟨.of_forall (min_choice ..), .of_forall (min_le_left ..), .of_forall (min_le_right ..)⟩

lemma thin_half (hC : 1 ≤ C) (hk : Ev (1 ≤ k))
    (hz : Ev (Band C k u)) (h : u ≲g[poly, L2 tvol] P / √k)
    (hv : Thin poly d R A) :
    u ≲g[poly, L2 μ(A)] P * √d := by
  obtain ⟨hd,hr,_,r⟩ := hv.sizes
  apply GBound.lof_sq
  by_cases hlow : k ≲[poly] 1
  · exact (thin_crude hv (pool_sup hC hk subp_poly ⟨hz,h⟩)).trans
      (by ugrow [hk,hd,hlow,r])
  refine (thin_pay (pool_cloud hC hk subp_poly) hv (by ugrow [hk]) (by ugrow [hlow])
    (Q := P / √k) (fun _ hu => (pool_room hu (1+1)).lsubset ?_) ⟨hz,h⟩).trans ?_
  · have e : Ev (2*k⁻¹ ≤ 1) := by ugrow [hlow]
    filter_upwards [thin_mem hv,e] with i s e using thicken_room s e
  · ugrow [mn d k⁻¹,mn R k⁻¹,hk,hd,hr]

/-! ### Atomic bounds -/

variable [Early] {m : Hy ℝ} {g : Hy Coeff}

lemma atom_cloud (hg : GoodTor g) (hC : 1 ≤ C) :
    Cloud k⁻¹ (fun u : Hy (X → E) => AtomBd g⁻¹ C k m u P) where
  cd h := h.band.mono fun e => e.smooth.of_le (by decide)
  diff h i := ((tor.pdAtom hg.inv hC h i).smul k⁻¹).trans (by ugrow [h.k1])

lemma atom_sup (hg : GoodTor g) (hC : 1 ≤ C)
    (hz : AtomBd g⁻¹ C k m u P) (x : Hy X) :
    ‖u x‖ ≲[subp] P*k := by
  have h := (atom_cloud hg hC).space (by ugrow [hz.k1])
    (hz.k1.mono inv_le_one_of_one_le₀) (fun _ hu =>
      ⟨hu.band.mono Band.per,atom_slice hg hC hu⟩) hz x
  ugrow [h,hz.k1]

lemma thin_low (hg : GoodTor g) (hC : 1 ≤ C) (hz : AtomBd g⁻¹ C k m u P)
    (hv : Thin poly d R A) (hk : k ≲[poly] 1) :
    u ≲g[poly, L2 μ(A)] P * √(R * min d k⁻¹) := by
  refine GBound.lof_sq ((thin_crude hv (fun x => (atom_sup hg hC hz x).mono subp_poly)).trans ?_)
  ugrow [hv.sizes,hk,hz.k1,mn d k⁻¹]

/-- It suffices to get the enlarged-set estimate. -/
lemma thin_high (hg : GoodTor g) (hC : 1 ≤ C) (hz : AtomBd g⁻¹ C k m u P)
    (hv : Thin B d R A) (hk : 1 ≺[poly] k)
    (h : ∀ v : Hy (X → E), AtomBd g⁻¹ C k m v P →
      v ≲g[B, L2 μ(thickening (2*k⁻¹) A)] P * √((R+2*k⁻¹)/k)) :
    u ≲g[B, L2 μ(A)] P * √(R * min d k⁻¹) := by
  refine GBound.lof_sq ((thin_pay (atom_cloud hg hC) hv (by ugrow [hz.k1]) (by ugrow [hk])
    h hz).trans ?_)
  ugrow [hv.sizes,hz.k1,mn d k⁻¹,mn R k⁻¹]

lemma slab (hg : GoodTor g) (hC : 1 ≤ C) (hz : AtomBd g⁻¹ C k m u P)
    (hv : Thin poly d R A) (hs : TimeSlab g R A) :
    u ≲g[poly, L2 μ(A)] P * √(R * min d k⁻¹) := by
  by_cases hk : k ≲[poly] 1
  · exact thin_low hg hC hz hv hk
  exact thin_high hg hC hz hv hk (fun _ hu =>
    atom_slab hg hC hu (by ugrow [hz.k1,hk]) hs (thin_mem hv) hv.sizes.2.1
      (by ugrow [hz.k1]) (by ugrow [hk]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W
