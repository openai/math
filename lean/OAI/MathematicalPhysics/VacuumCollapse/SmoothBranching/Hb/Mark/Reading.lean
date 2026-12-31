module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Calculus of the mark readings

Proof of `ReadingAPI`; see that contract and `Readings` for notation
and connection with the paper. Mostly direct calculation. In particular:

* `metric` at a gate: pull the optical property to the gate chart using
  the wave frame calculus. The chart derivative at the center is exactly
  the given frame.
* The zero spacelike rows then indeed give matching full gradients.
* On this first-order constraint set the low write coefficients vanish
  identically. For link coefficients we can substitute the target germ
  itself (with the given jet).
* Congruence, including row-localized (`Same.eval`).
* Smooth convergence: on an abstract sample, without assumptions on the source
  of a `TendsSampleAt`. To keep the same regularity in the metric rows, note
  explicitly that chart Jacobians have full-order dependence.

Along the way we note the second-order prescription on logic phases
(the `targetPhase_piece` lemma, from the formula of Hb6).

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix Code
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open Taylor

/-! ## Coordinate polynomials -/

lemma coeff_singleton {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → ℝ) → E) (i : ι) :
    coeff f {i} = pd i f 0 := by
  simp [coeff, pds]

lemma cd_linkLat (d z e) : ContDiff ℝ ∞ (linkLat d z e) :=
  contDiff_poly

lemma cd_quotient (d z a) : ContDiff ℝ ∞ (quotient d z a) :=
  contDiff_poly

lemma cd_targetLink (d tilt e) : ContDiff ℝ ∞ (targetLink d tilt e) :=
  contDiff_poly

lemma targetLink_coeff (d tilt e) {m : DKey 3} (hm : m.card ≤ d.J) :
    Taylor.coeff (targetLink d tilt e) m = Taylor.coeff (d.target e) m + tilt (.jet e m) := by
  rw [targetLink, coeff_poly, ite_eq_left (mem_through.mpr hm)]

lemma linkLat_zero (d z e) : linkLat d z e 0 = 0 := by
  rw [linkLat, ← coeff_empty (f := poly _ _), coeff_poly, ite_eq_right (by simp)]

lemma linkCoords_zero (s : Sample) (d e) : s.linkCoords d e 0 = 0 := by
  rw [Sample.linkCoords, sub_self, linkLat_zero, tx_zero_zero]

lemma quotient_zero (d z a) : quotient d z a 0 = z (.quotient a 0) := by
  rw [quotient, ← coeff_empty (f := poly _ _), coeff_poly, ite_eq_left (by simp)]

lemma cd_nonlinear (d z a) : ContDiff ℝ ∞ (nonlinear d z a) :=
  contDiff_poly

lemma nonlinear_zero (d z a) : nonlinear d z a 0 = 0 := by
  rw [nonlinear, ← coeff_empty (f := poly _ _), coeff_poly, ite_eq_right (by simp)]

lemma pd_nonlinear (d z a i) : pd i (nonlinear d z a) 0 = 0 := by
  rw [nonlinear, ← coeff_singleton, coeff_poly, ite_eq_right (by simp)]

lemma chart_write (s : Sample) (d) {a : Gate} (ha : a.kind = .write) :
    s.chart d a = fun y => s.gate a + s.frame a *ᵥ y := by
  funext y; exact ite_eq_left ha

lemma chart_logic (s : Sample) (d) {a : Gate} (ha : a.kind ≠ .write) :
    s.chart d a = fun y => s.gate a + s.frame a *ᵥ y + nonlinear d s.z a y := by
  funext y; exact ite_eq_right ha

lemma cd_chart (s : Sample) (d a) : ContDiff ℝ ∞ (s.chart d a) := by
  have h : ContDiff ℝ ∞ (fun y => s.gate a + s.frame a *ᵥ y) :=
    contDiff_const.add (contDiff_const.matrix_mulVec contDiff_id)
  by_cases hw : a.kind = .write
  · rw [chart_write _ _ hw]; exact h
  · rw [chart_logic _ _ hw]; exact h.add (cd_nonlinear ..)

lemma chart_zero (s : Sample) (d a) : s.chart d a 0 = s.gate a := by
  simp [Sample.chart, nonlinear_zero]

lemma pd_chart (s : Sample) (d a y i) : pd i (s.chart d a) y =
    (s.frame a).col i + if a.kind = .write then 0 else pd i (nonlinear d s.z a) y := by
  have h : pd i (fun x => s.gate a + s.frame a *ᵥ id x) y = (s.frame a).col i := by
    rw [pd_const_add, pd_matrix_mulVec (differentiableAt_const _) differentiableAt_id,
      pd_const, zero_mulVec, zero_add, pd_id, mulVec_single_one]
  split
  next hw => rw [add_zero, chart_write _ _ hw]; exact h
  next hw =>
    rw [chart_logic _ _ hw, pd_fun_add]
    · exact congrArg (· + _) h
    · exact (differentiableAt_const _).add
        ((differentiableAt_const _).matrix_mulVec differentiableAt_id)
    · exact (cd_nonlinear ..).differentiable (by simp) _

lemma jac_chart (s : Sample) (d a) : jacmat (s.chart d a) 0 = s.frame a := by
  ext i k
  change pd k (s.chart d a) 0 i = _
  rw [pd_chart, pd_nonlinear, ite_self, add_zero]
  rfl

/-! ## The special conformal prescription -/

def denom (b y : V 4) : ℝ :=
  1 - 2 * bil (eta 4) b y + bil (eta 4) b b * bil (eta 4) y y

lemma denom_zero (b) : denom b 0 = 1 := by simp [denom, bil_zero_right]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {b y : E → V 4} {x : E}

lemma cd_denom (hb : ContDiffAt ℝ n b x) (hy : ContDiffAt ℝ n y x) :
    ContDiffAt ℝ n (fun t => denom (b t) (y t)) x :=
  (contDiffAt_const.sub
    (contDiffAt_const.mul (contDiffAt_const.bil hb hy))).add
    ((contDiffAt_const.bil hb hb).mul (contDiffAt_const.bil hy hy))

lemma cd_special (hb : ContDiffAt ℝ n b x) (hy : ContDiffAt ℝ n y x)
    (hz : y x = 0) : ContDiffAt ℝ n (fun t => specialConformal (b t) (y t)) x :=
  ((cd_denom hb hy).inv (by simp [hz, denom_zero])).smul
    (hy.sub ((contDiffAt_const.bil hy hy).smul hb))

end

lemma cd_targetPhase (d z a) : ContDiffAt ℝ ∞ (targetPhase d z a) 0 := by
  unfold targetPhase
  apply contDiffAt_const.dotProduct
  split
  · exact contDiffAt_id
  · exact cd_special contDiffAt_const contDiffAt_id rfl

lemma targetPhase_zero (d z a) : targetPhase d z a 0 = 0 := by
  simp [targetPhase, specialConformal, bil_zero_right, -Arm.gate]

lemma pd_special (b i) : pd i (specialConformal b) 0 = Pi.single i 1 := by
  have d : DifferentiableAt ℝ (fun y => (denom b y)⁻¹) 0 :=
    ((cd_denom (n := ∞) contDiffAt_const contDiffAt_id).inv
      (by simp [denom_zero])).differentiableAt (by simp)
  have q : DifferentiableAt ℝ (fun y => bil (eta 4) (id y) (id y)) 0 :=
    (differentiableAt_const _).bil differentiableAt_id differentiableAt_id
  have h := q.fun_smul (differentiableAt_const b)
  change pd i (fun y => (denom b y)⁻¹ • (id y - bil (eta 4) (id y) (id y) • b)) 0 = _
  rw [pd_fun_smul d (differentiableAt_id.fun_sub h), pd_fun_sub differentiableAt_id h,
    pd_fun_smul q (differentiableAt_const b), pd_bil (differentiableAt_const _)
    differentiableAt_id differentiableAt_id, pd_id]
  simp [denom_zero, bil_zero_left, bil_zero_right]

lemma targetPhase_grad (d z a) : grad (targetPhase d z a) 0 = d.normal a := by
  funext i
  change pd i _ 0 = _
  unfold targetPhase
  split
  · change pd i (fun y => d.normal a ⬝ᵥ id y) 0 = _
    rw [pd_dotProduct (differentiableAt_const _) differentiableAt_id,
      pd_const, zero_dotProduct, zero_add, pd_id, dotProduct_single_one]
  · have ds : ∀ b, DifferentiableAt ℝ (specialConformal b) 0 :=
      fun _ => (cd_special (n := ∞) contDiffAt_const contDiffAt_id rfl).differentiableAt (by simp)
    rw [pd_dotProduct (differentiableAt_const _) (ds _),
      pd_const, zero_dotProduct, zero_add, pd_special, dotProduct_single_one]

/-- Extract the pure second-order term on the spatial slice. -/
lemma piece_sq {f L R : V 3 → ℝ} (hf : ContDiffAt ℝ (↑(2:ℕ)) f 0)
    (hL : IsHom 1 L) (hR : ContinuousAt R 0)
    (he : ∀ᶠ y in 𝓝 0, f y - L y = R y * (y ⬝ᵥ y)) (x) :
    piece 2 f x = R 0 * (x ⬝ᵥ x) := by
  have eq : piece 2 f = piece 2 (fun y => f y - L y) := by
    rw [piece_eq_iff]
    intro m hm
    rw [coeff_sub (hm.symm ▸ hf) hL.contDiffAt, hL.coeff_zero (by omega), sub_zero]
  rw [eq]
  apply piece_eq_of_tendsto_scale (hf.sub hL.contDiffAt)
  have h : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : V 3) = (0 : ℝ) • x from (zero_smul _ _).symm]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds)
  apply ((hR.tendsto.comp h).mul_const (x ⬝ᵥ x)).congr'
  filter_upwards [h.eventually he, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [Function.comp_apply, ht, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp

lemma target_spatial {a : Arm} (ha : a.gate.kind ≠ .write) (d z) (y : V 3)
    (r : ℝ) (hr : z (.special a.gate) = r) (hy : denom (tx r 0) (tx 0 y) ≠ 0) :
    targetPhase d z a (tx 0 y) - d.normal a ⬝ᵥ tx 0 y =
      (-r * d.normal a 0 + r^2 * targetPhase d z a (tx 0 y)) * (y ⬝ᵥ y) := by
  have h : denom (tx r 0) (tx 0 y) * targetPhase d z a (tx 0 y) =
      d.normal a ⬝ᵥ tx 0 y - (y ⬝ᵥ y) * (d.normal a 0 * r) := by
    rw [targetPhase, ite_eq_right ha, hr, ← tx_single_zero, specialConformal]
    rw [dotProduct_smul, smul_eq_mul, ← denom, mul_inv_cancel_left₀ hy, dotProduct_sub,
      dotProduct_smul, bil_eta_tx, tx_single_zero, dotProduct_single, smul_eq_mul]
    simp
  simp only [denom, bil_eta_tx, mul_zero, zero_dotProduct] at h
  linear_combination h

lemma cd_tx {n : ℕ∞ω} : ContDiffAt ℝ n (tx 0 : V 3 → V 4) 0 :=
  contDiffAt_const.tx contDiffAt_id

lemma cd_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f : V 4 → E} (hf : ContDiffAt ℝ n f 0) :
    ContDiffAt ℝ n (fun x => f (tx 0 x)) 0 :=
  ContDiffAt.comp (f := tx 0) _ (by rw [tx_zero_zero]; exact hf) cd_tx

lemma targetPhase_piece (d z) {a : Arm} (ha : a.gate.kind ≠ .write) (x) :
    Taylor.piece 2 (fun y => targetPhase d z a (tx 0 y)) x =
      -z (.special a.gate) * d.normal a 0 * (x ⬝ᵥ x) := by
  let r := z (.special a.gate)
  let R := fun y => -r * d.normal a 0 + r^2 * targetPhase d z a (tx 0 y)
  have hf := cd_spatial (cd_targetPhase d z a)
  have hR : ContinuousAt R 0 :=
    continuousAt_const.add (continuousAt_const.mul hf.continuousAt)
  have hL : IsHom 1 (fun y : V 3 => d.normal a ⬝ᵥ tx 0 y) := by
    apply IsHom.of_scale (contDiffAt_const.dotProduct cd_tx)
    intro t _ y
    rw [show tx 0 (t • y) = t • tx 0 y by simpa using tx_smul 0 y t, dotProduct_smul, pow_one]
  rw [piece_sq (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hL hR]
  · simp only [R, tx_zero_zero, targetPhase_zero, mul_zero, add_zero, r]
  have hd : ContinuousAt (fun y : V 3 => denom (tx r 0) (tx 0 y)) 0 :=
    (cd_denom (n := ∞) contDiffAt_const cd_tx).continuousAt
  exact (hd.eventually_ne (by simp [denom_zero])).mono fun y hy =>
    target_spatial ha d z y r rfl hy

/-! ## Regularity -/

lemma nat_inf {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma lower {n m : ℕ} (h : n ≤ m) : (n : ℕ∞ω) ≤ m := by exact_mod_cast h

lemma one_depth {j : Job} (hj : j.Good) : (1 : ℕ∞ω) ≤ j.depth := lower hj.depth

lemma ne_depth {j : Job} (hj : j.Good) : (j.depth : ℕ∞ω) ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (one_depth hj)).ne'

lemma regular_base {s : Sample} {j} (hj : j.Good) (h : s.Regular j) :
    s.Regular j.base where
  metric := h.metric
  cd x hx := (h.cd x hx).of_le (one_depth hj)
  time := h.time
  logic := h.logic
  tetrad := h.tetrad
  cd_U x hx := (h.cd_U x hx).of_le (one_depth hj)
  optical := h.optical
  red ht := by cases ht

section
variable {c : Circuit}

lemma at_arm {a} (h : a ∈ c.arms) : a.gate ∈ c.gates :=
  (c.mem_arms.mp h).1

lemma at_write {a} (h : a ∈ c.writes) : a ∈ c.gates :=
  (c.mem_writes.mp h).1

lemma at_logic {a} (h : a ∈ c.emitters) : a ∈ c.gates :=
  (c.mem_emitters.mp h).1

lemma into {a} (h : a ∈ c.gates) (i) : Arm.into ⟨a,i⟩ ∈ c.arms :=
  c.into_mem_arms.mpr (c.mem_terms.mpr h)

lemma gate_cord {a} (h : a ∈ c.gates) : Cord.arm (.into ⟨a,0⟩) ∈ c.cords :=
  c.arm_mem_cords.mpr (into h _)

lemma arm_socket {a} (h : a ∈ c.arms) : Socket.arm a ∈ c.sockets :=
  c.arm_mem_sockets.mpr h

lemma link_socket {e} (h : e ∈ c.links) (b) : Socket.link e b ∈ c.sockets :=
  c.link_mem_sockets.mpr h

lemma cord {x} (h : x ∈ c.sockets) : x.cord ∈ c.cords :=
  c.mem_sockets.mp h
end

lemma metric_zero {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.gates) :
    s.metric j.d a 0 = eta 4 := by
  rw [Sample.metric, physical, chart_zero, jac_chart, smul_pull, (h.tetrad _ ha).pull,
    smul_smul (Real.exp _) _ _, inv_smul_smul₀]
  exact mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (h.tetrad _ ha).scale.ne')

lemma cd_chart_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Sample} {a} {f : V 4 → E} (d : Design)
    (hf : ContDiffAt ℝ n f (s.gate a)) :
    ContDiffAt ℝ n (f ∘ s.chart d a) 0 := by
  refine ContDiffAt.comp _ ?_ ((cd_chart ..).contDiffAt.of_le nat_inf)
  rw [chart_zero]; exact hf

lemma cd_physical {g : Met} {y n} (h : ContDiffAt ℝ n g y) :
    ContDiffAt ℝ n (physical g) y :=
  (contDiffAt_const.mul (contDiffAt_apply ..)).exp.smul h

lemma cd_jac (s : Sample) (d a) : ContDiffAt ℝ ∞ (jacmat (s.chart d a)) 0 :=
  (cd_chart ..).contDiffAt.jacmat (by simp)

lemma cd_metric {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.gates) :
    ContDiffAt ℝ j.depth (s.metric j.d a) 0 :=
  (contDiffAt_const (c := (Real.exp _ * _ : ℝ)⁻¹)).smul
    ((cd_chart_comp _ (cd_physical (h.cd _ (gate_cord ha)))).pull
      ((cd_jac s _ _).of_le nat_inf))

lemma cd_phase {s : Sample} {j a} (h : s.Regular j) (ha : a ∈ j.c.arms) :
    ContDiffAt ℝ j.depth (s.phase j.d a) 0 :=
  cd_chart_comp _ (h.cd_U _ (arm_socket ha))

lemma chart_lim (s : Sample) (d a) :
    Tendsto (s.chart d a) (𝓝 0) (𝓝 (s.gate a)) := by
  rw [← chart_zero s d]
  exact (cd_chart ..).continuous.continuousAt.tendsto

lemma grad_change {n m : ℕ} {x} {u : V m → ℝ} {F : V n → V m}
    (hu : DifferentiableAt ℝ u (F x)) (hf : DifferentiableAt ℝ F x) :
    grad (u ∘ F) x = (jacmat F x)ᵀ *ᵥ grad u (F x) := by
  funext i
  symm
  rw [← dotProduct_single_one (_ *ᵥ _), transpose_mulVec_dot, jacmat_mulVec, grad_dot]
  exact (pd_comp hu hf).symm

private lemma wave {s : Sample} {j : Job} {a} (h : s.Regular j) (ha : a ∈ j.c.gates) :
    ∀ᶠ y in 𝓝 0,
      WaveFrame (s.metric j.d a y) (s.g (s.chart j.d a y)) (jacmat (s.chart j.d a) y) := by
  have cm := (cd_metric h ha).continuousAt
  let e : V 4 := Pi.single 0 1
  have neg := (cm.bil (continuousAt_const (y := e)) (continuousAt_const (y := e))).eventually
    (gt_mem_nhds (by
      dsimp only; rw [metric_zero h ha]; exact (Cone.minkowski_time_single_zero _).1))
  have pos := ((cd_jac s j.d a).continuousAt.matrix_elem 0 0).eventually
    (lt_mem_nhds (by dsimp only; rw [jac_chart]; exact (h.tetrad _ ha).time))
  have hs : Sliced (s.metric j.d a 0) := by rw [metric_zero h ha]; exact sliced_eta _
  filter_upwards [cm.eventually hs.eventually_symm, neg, pos,
    (chart_lim s j.d a).eventually (h.metric _ (gate_cord ha)).sliced_near] with y hmy hn hp hs
  refine ⟨hmy (((hs.isSymm.smul _).pull _).smul _), hs, ?_, e, ⟨hn, ?_⟩, ?_⟩
  · rw [Sample.metric, physical, smul_pull, smul_smul]
    refine ⟨_, inv_pos.mpr ?_, (inv_smul_smul₀ (ne_of_gt ?_) _).symm⟩
    all_goals
      exact mul_pos (inv_pos.mpr (mul_pos (Real.exp_pos _)
        (pow_pos (h.tetrad _ ha).scale _))) (Real.exp_pos _)
  · show 0 < e 0
    simp [e]
  · rw [show e = Pi.single 0 1 from rfl, mulVec_single_one]; exact hp

lemma optical_phase {s : Sample} {j a} (hj : j.Good) (h : s.Regular j) (ha : a ∈ j.c.arms) :
    ∀ᶠ y in 𝓝 0, Optical (s.metric j.d a.gate) (s.phase j.d a) y := by
  have l := chart_lim s j.d a.gate
  filter_upwards [wave h (at_arm ha), l.eventually (h.optical _ (arm_socket ha)),
    l.eventually ((h.cd_U _ (arm_socket ha)).eventually (by simp))] with y hw ho hd
  rw [Optical, Sample.phase, grad_change (hd.differentiableAt (ne_depth hj))
    ((cd_chart ..).differentiable (by simp) _)]
  have hm := hw.comap ⟨ho.1, ho.2⟩
  exact ⟨hm.null, hm.neg⟩

/-! ## Reading gate phases to first order -/

lemma eval_phase_zero (s : Sample) (d tilt a) :
    s.eval d tilt (.phase a 0) = s.U (.arm a) (s.gate a.gate) := by
  rw [Sample.eval, coeff_empty, tx_zero_zero, Sample.phaseError, targetPhase_zero, sub_zero,
    Sample.phase, Function.comp_apply, chart_zero]

lemma phase_zero {s : Sample} {j tilt} (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.arms) :
    s.U (.arm a) (s.gate a.gate) = 0 := by
  rw [← eval_phase_zero s j.d tilt]
  exact h _ (mem_rows.mpr ⟨ha, Nat.zero_le _⟩)

lemma pd_stem (i : Fin 3) :
    pd i (tx 0) 0 = Pi.single i.succ 1 := by
  have := pd_tx (i := i) (g := id) (a := (0 : V 3)) (differentiableAt_const 0)
    differentiableAt_id
  rwa [pd_id, pd_const, tx_single_succ] at this

lemma pd_spatial {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f 0) (i) :
    pd i (fun x => f (tx 0 x)) 0 = sp (grad f 0) i := by
  change pd i (f ∘ tx 0) 0 = _
  rw [pd_comp, pd_stem, tx_zero_zero]
  · rfl
  · rwa [tx_zero_zero]
  · exact (cd_tx (n := ∞)).differentiableAt (by simp)

lemma grad_phase {s : Sample} {j : Job} {a} (hj : j.Good)
    (h : s.Regular j) (ha : a ∈ j.c.arms) :
    grad (s.phase j.d a) 0 = (s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) := by
  rw [Sample.phase, grad_change, jac_chart, chart_zero]
  · rw [chart_zero]
    exact (h.cd_U _ (arm_socket ha)).differentiableAt (ne_depth hj)
  · exact (cd_chart ..).differentiable (by simp) _

lemma eval_phase_grad {s : Sample} {j} (hj : j.Good) (h : s.Regular j)
    {a} (ha : a ∈ j.c.arms) (tilt i) :
    s.eval j.d tilt (.phase a {i}) =
      sp ((s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate)) i - sp (j.d.normal a) i := by
  have c := cd_phase h ha
  have t := cd_targetPhase j.d s.z a
  rw [Sample.eval, coeff_singleton]
  unfold Sample.phaseError
  rw [pd_fun_sub ((cd_spatial c).differentiableAt (ne_depth hj))
      ((cd_spatial t).differentiableAt (by simp)),
    pd_spatial (c.differentiableAt (ne_depth hj)), pd_spatial (t.differentiableAt (by simp)),
    grad_phase hj h ha, targetPhase_grad]

lemma phase_low {j : Job} (hj : j.Good) (a) : 1 ≤ phaseDepth j.d j.tier a := by
  unfold phaseDepth; split
  · exact le_rfl
  · exact hj.depth

lemma phase_high {j : Job} (hj : j.Good) (a) : phaseDepth j.d j.tier a ≤ j.depth := by
  unfold phaseDepth; split
  · exact hj.depth
  · exact le_rfl

lemma wav_of {g : Met} {f y} (h : Optical g f y) : Wav (g y) (grad f y) :=
  ⟨h.1, h.2⟩

lemma wav_eq {G k l} (hg : Sliced G) (hk : Wav G k) (hl : Wav G l) (he : sp k = sp l) :
    k = l := by
  rw [hk.eq hg, he, ← hl.eq hg]

lemma wav_normal {j : Job} (hj : j.Good) {a} (ha : a ∈ j.c.arms) :
    Wav (eta 4) (j.d.normal a) := by
  obtain ⟨_, hd⟩ := hj.2
  have hn : PastNull (j.d.normal a) := hd.null _ (at_arm ha) _ (j.c.mem_arms.mp ha).2
  constructor
  · rw [inv_eta]; exact hn.2
  · rw [inv_eta, eta_mulVec_apply, ite_eq_left rfl]; exact neg_neg_of_pos hn.1

lemma phase_grad {s : Sample} {j tilt} (hj : j.Good) (hs : s.Regular j)
    (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.arms) :
    (s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) = j.d.normal a := by
  have hw := wav_of (optical_phase hj hs ha).self_of_nhds
  rw [metric_zero hs (at_arm ha), grad_phase hj hs ha] at hw
  apply wav_eq (sliced_eta _) hw (wav_normal hj ha)
  funext i
  rw [← sub_eq_zero, ← eval_phase_grad hj hs ha tilt]
  exact h _ (mem_rows.mpr ⟨ha, by simpa using phase_low hj a⟩)

/-! ## Link coordinates and phase readings -/

lemma linkCut_zero (z e) : linkCut z e 0 = linkEvent z e := by
  rw [linkCut, tx_zero_zero, add_zero]

lemma cutPhase_zero (s : Sample) (e b) :
    s.cutPhase e b 0 = s.U (.link e b) (linkEvent s.z e) := by
  rw [Sample.cutPhase, Function.comp_apply, linkCut_zero]

lemma eval_root (s : Sample) (d tilt e) :
    s.eval d tilt (.root e) = s.U (.link e .stable) (linkEvent s.z e) :=
  cutPhase_zero ..

lemma root {s : Sample} {j tilt} (h : s.ZeroRows j tilt) {e} (he : e ∈ j.c.links) :
    s.U (.link e .stable) (linkEvent s.z e) = 0 := by
  rw [← eval_root _ j.d tilt]
  exact h _ (mem_rows.mpr he)

lemma cd_cut {n : ℕ∞ω} (z e) : ContDiffAt ℝ n (linkCut z e) 0 :=
  contDiffAt_const.add cd_tx

section
variable {s : Sample} {j : Job} {e : Link}

lemma cd_cutPhase (hs : s.Regular j) (he : e ∈ j.c.links) (b) :
    ContDiffAt ℝ j.depth (s.cutPhase e b) 0 := by
  refine ContDiffAt.comp _ ?_ (cd_cut _ _)
  rw [linkCut_zero]
  exact hs.cd_U _ (link_socket he b)

lemma cd_linkCoords (hs : s.Regular j) (he : e ∈ j.c.links) :
    ContDiffAt ℝ j.depth (s.linkCoords j.d e) 0 :=
  ((cd_cutPhase hs he _).sub contDiffAt_const).tx
    ((cd_linkLat ..).contDiffAt.of_le nat_inf)

lemma grad_cutPhase (hj : j.Good) (hs : s.Regular j) (he : e ∈ j.c.links) (b) :
    grad (s.cutPhase e b) 0 = sp (grad (s.U (.link e b)) (linkEvent s.z e)) := by
  funext i
  change pd i (s.U _ ∘ linkCut s.z e) 0 = _
  rw [pd_comp, linkCut_zero]
  · unfold linkCut; rw [pd_const_add, pd_stem]
    rfl
  · rw [linkCut_zero]
    exact (hs.cd_U _ (link_socket he b)).differentiableAt (ne_depth hj)
  · exact (cd_cut (n := ∞) _ _).differentiableAt (by simp)

lemma jac_linkLat (hj : j.Good) (z e) :
    jacmat (linkLat j.d z e) 0 = Matrix.of (fun i k => z (.x e i {k})) := by
  ext i k
  change pd k (linkLat j.d z e) 0 i = _
  have h1 : 1 ≤ j.d.J := Nat.le_trans (by decide) hj.J
  rw [← coeff_singleton, linkLat, coeff_poly, ite_eq_left (by simp [h1])]
  rfl

lemma targetLink_zero (hj : j.Good) (he : e ∈ j.c.links) :
    targetLink j.d 0 e 0 = 0 := by
  obtain ⟨_, hd⟩ := hj.2
  have := targetLink_coeff j.d 0 e (m := 0) (Nat.zero_le _)
  rwa [coeff_empty, coeff_empty, (hd.target _ he).2.1, zero_add] at this

lemma grad_targetLink (hj : j.Good) (he : e ∈ j.c.links) :
    grad (targetLink j.d 0 e) 0 = 0 := by
  obtain ⟨_, hd⟩ := hj.2
  have h1 : 1 ≤ j.d.J := Nat.le_trans (by decide) hj.J
  funext i
  change pd i _ 0 = 0
  rw [← coeff_singleton, targetLink_coeff _ _ _ (by simpa using h1), Pi.zero_apply, add_zero,
    coeff_singleton, pd, (hd.target _ he).2.2]
  rfl

end

lemma tx_df {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x} {f : E → ℝ} {g : E → V n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h) :
    fderiv ℝ (fun y => tx (f y) (g y)) x h = tx (fderiv ℝ f x h) (fderiv ℝ g x h) :=
  DFunLike.congr_fun ((txCLE n).hasFDerivAt.comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv h

lemma fderiv_linkCoords {s : Sample} {j} (hj : j.Good) (hs : s.Regular j)
    {e} (he : e ∈ j.c.links) (h) :
    fderiv ℝ (s.linkCoords j.d e) 0 h =
      tx (sp (grad (s.U (.link e .stable)) (linkEvent s.z e)) ⬝ᵥ h)
        (Matrix.of (fun i k => s.z (.x e i {k})) *ᵥ h) := by
  unfold Sample.linkCoords
  rw [tx_df, fderiv_sub_const, ← grad_dot, grad_cutPhase hj hs he,
    ← jacmat_mulVec, jac_linkLat hj]
  · exact ((cd_cutPhase hs he _).differentiableAt (ne_depth hj)).sub_const _
  · exact (cd_linkLat ..).differentiable (by simp) _

lemma eval_link_zero {j : Job} (hj : j.Good) (s : Sample) {e} (he : e ∈ j.c.links) :
    s.eval j.d 0 (.link e 0) =
      s.U (.link e .unstable) (linkEvent s.z e) - s.U (.link e .stable) (linkEvent s.z e) := by
  rw [Sample.eval, coeff_empty, Sample.linkError, linkCoords_zero, targetLink_zero hj he,
    sub_zero, cutPhase_zero, cutPhase_zero]

lemma eval_link_grad {s : Sample} {j} (hj : j.Good) (h : s.Regular j)
    {e} (he : e ∈ j.c.links) (i) :
    s.eval j.d 0 (.link e {i}) =
      sp (grad (s.U (.link e .unstable)) (linkEvent s.z e)) i -
        sp (grad (s.U (.link e .stable)) (linkEvent s.z e)) i := by
  have d (b) := (cd_cutPhase h he b).differentiableAt (ne_depth hj)
  have dt := (cd_targetLink j.d 0 e).differentiable (by simp)
  have dl := (cd_linkCoords h he).differentiableAt (ne_depth hj)
  rw [Sample.eval, coeff_singleton, ← grad_cutPhase hj h he, ← grad_cutPhase hj h he]
  change pd i ((s.cutPhase _ _ - s.cutPhase _ _) - targetLink j.d 0 e ∘ _) 0 = _
  rw [pd_sub ((d _).sub (d _)) ((dt _).comp _ dl), pd_sub (d _) (d _),
    pd_comp (dt _) dl, linkCoords_zero, ← grad_dot, grad_targetLink hj he,
    zero_dotProduct, sub_zero]
  rfl

lemma link_grad {s : Sample} {j} (hj : j.Good) (hs : s.Regular j) (h : s.ZeroRows j 0)
    {e} (he : e ∈ j.c.links) :
    grad (s.U (.link e .unstable)) (linkEvent s.z e) =
      grad (s.U (.link e .stable)) (linkEvent s.z e) := by
  have w (b) := wav_of (hs.optical _ (link_socket he b)).self_of_nhds
  apply wav_eq (hs.metric _ (j.c.link_mem_cords.mpr he)).sliced (w _) (w _)
  funext i
  change sp (grad (s.U _) (linkEvent s.z e)) i = sp (grad (s.U _) (linkEvent s.z e)) i
  rw [← sub_eq_zero, ← eval_link_grad hj hs he]
  exact h _ (mem_rows.mpr ⟨he, by rw [Multiset.card_singleton]; exact hj.depth⟩)

lemma socket_zero {s : Sample} {j} (hj : j.Good) (h : s.ZeroRows j 0)
    {x} (hx : x ∈ j.c.sockets) :
    s.U x (s.event x.cord) = 0 := by
  cases x with
  | arm a => exact phase_zero h (j.c.arm_mem_sockets.mp hx)
  | link e b =>
    have he := j.c.link_mem_sockets.mp hx
    cases b with
    | stable => exact root h he
    | unstable =>
      have hz := h (.link e 0) (mem_rows.mpr ⟨he, Nat.zero_le _⟩)
      rw [eval_link_zero hj _ he, root h he, sub_zero] at hz
      exact hz

lemma depth_high {j : Job} (hj : j.Good) : j.depth ≤ j.d.J := by
  unfold Job.depth; cases j.tier
  · exact Nat.le_trans (show 1 ≤ 2 by decide) hj.J
  · exact le_rfl

lemma linkError_coeff {s : Sample} {j tilt} (hj : j.Good) (hs : s.Regular j)
    (h : s.ZeroRows j tilt) {e} (he : e ∈ j.c.links)
    {f : V 3 → ℝ} (hf : ContDiffAt ℝ j.depth f 0)
    (hf' : ∀ m : DKey 3, m.card ≤ j.depth →
      Taylor.coeff f m = Taylor.coeff (j.d.target e) m + tilt (.jet e m))
    {m : DKey 3} (hm : m.card ≤ j.depth) :
    Taylor.coeff (s.linkError j.d e f) m = 0 := by
  have ht := (cd_targetLink j.d tilt e).contDiffAt (x := 0) |>.of_le (nat_inf (n := j.depth))
  have hL := cd_linkCoords hs he
  have z := linkCoords_zero s j.d e
  have heq : cut j.depth f = cut j.depth (targetLink j.d tilt e) := by
    rw [cut_eq_iff]
    intro t hle
    rw [hf' t hle, targetLink_coeff _ _ _ (hle.trans (depth_high hj))]
  have heq' : cut j.depth (fun x => f (s.linkCoords j.d e x)) =
      cut j.depth (fun x => targetLink j.d tilt e (s.linkCoords j.d e x)) := by
    rw [cut_comp_outer hf hL z, cut_comp_outer ht hL z, heq]
  have hrow := h (.link e m) (mem_rows.mpr ⟨he, hm⟩)
  rw [Sample.eval] at hrow
  rw [← hrow]
  have hc {v : V 3 → ℝ} (hv : ContDiffAt ℝ j.depth v 0) :
      ContDiffAt ℝ m.card (fun x => v (s.linkCoords j.d e x)) 0 :=
    (ContDiffAt.comp _ (by rw [z]; exact hv) hL).of_le (lower hm)
  have hd : ContDiffAt ℝ m.card
      (fun x => s.cutPhase e .unstable x - s.cutPhase e .stable x) 0 :=
    ((cd_cutPhase hs he _).sub (cd_cutPhase hs he _)).of_le (lower hm)
  unfold Sample.linkError
  rw [coeff_sub hd (hc hf), coeff_sub hd (hc ht), cut_eq_iff.mp heq' m hm]

/-! ## Base tier -/

set_option backward.isDefEq.respectTransparency.types false in
lemma phaseDepth_base (d a) : phaseDepth d .base a = 1 := by
  simp [phaseDepth, depth]

lemma rows_base {s : Sample} {j tilt} (hj : j.Good) (h : s.ZeroRows j tilt) :
    s.ZeroRows j.base tilt := by
  intro r hr
  refine h r (mem_rows.mpr ?_)
  have ha : Row.active j.c j.d .base r := mem_rows.mp hr
  cases r with
  | rate | metric | write => cases ha.1
  | root => exact ha
  | link => exact ⟨ha.1, ha.2.trans hj.depth⟩
  | phase =>
    rw [Row.active, phaseDepth_base] at ha
    exact ⟨ha.1, ha.2.trans (phase_low hj _)⟩

lemma card_cases {α : Type*} {m : Multiset α} (h : m.card ≤ 1) :
    m = 0 ∨ ∃ a, m = {a} := by
  rw [← Multiset.card_eq_one, ← Multiset.card_eq_zero]
  omega

lemma mk_base {s : Sample} {j : Job} (hj : j.Good) (hs : s.Regular j.base)
    (h0 : ∀ x ∈ j.c.sockets, s.U x (s.event x.cord) = 0)
    (hl : ∀ e ∈ j.c.links,
      grad (s.U (.link e .unstable)) (linkEvent s.z e) =
        grad (s.U (.link e .stable)) (linkEvent s.z e))
    (hp : ∀ a ∈ j.c.arms,
      (s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) = j.d.normal a) :
    s.ZeroRows j.base 0 := by
  intro r hr
  have ha : Row.active j.c j.d .base r := mem_rows.mp hr
  cases r with
  | rate | metric | write => cases ha.1
  | root e =>
    rw [eval_root]
    exact h0 _ (link_socket ha _)
  | link e m =>
    have he := ha.1
    rcases card_cases ha.2 with rfl | ⟨i,rfl⟩
    · rw [eval_link_zero hj.base s he]
      exact sub_eq_zero.mpr ((h0 _ (link_socket he _)).trans (h0 _ (link_socket he _)).symm)
    · rw [eval_link_grad hj.base hs he, hl _ he, sub_self]
  | phase a m =>
    rw [Row.active, phaseDepth_base] at ha
    rcases card_cases ha.2 with rfl | ⟨i,rfl⟩
    · rw [eval_phase_zero]
      exact h0 _ (arm_socket ha.1)
    · rw [eval_phase_grad hj.base hs ha.1, hp a ha.1]
      exact sub_self _

/-! ## Rate and write rows -/

lemma rate {s : Sample} {j tilt} (ht : j.tier = .top) (h : s.ZeroRows j tilt) {n}
    (hn : n ∈ j.c.nodes) : s.rate n = j.d.rate n :=
  sub_eq_zero.mp (h (.rate n) (mem_rows.mpr ⟨ht, hn⟩))

/-- The constant and linear terms of the write residual vanish automatically,
regardless of the quotient. -/
lemma residual {u : Fin 4 → V 4 → ℝ} {v q : V 4 → ℝ}
    (du : ∀ i, DifferentiableAt ℝ (u i) 0)
    (dv : DifferentiableAt ℝ v 0) (dq : DifferentiableAt ℝ q 0)
    (zu : ∀ i, u i 0 = 0) (zv : v 0 = 0)
    (bal : ∑ i, sign i • grad (u i) 0 = 0) {m : DKey 4} (hm : m.card ≤ 1) :
    coeff (fun y => (∑ i, sign i * u i y) - (v y * u 0 y) - (v y ^ 2 * q y)) m = 0 := by
  rcases card_cases hm with rfl | ⟨k,rfl⟩
  · simp [zu, zv]
  have h : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun y => sign i * u i y) 0 :=
    fun _ _ => (du _).const_mul _
  have hs := DifferentiableAt.fun_sum h
  simp only [sq]
  rw [coeff_singleton, pd_fun_sub (hs.fun_sub (dv.fun_mul (du 0)))
    ((dv.fun_mul dv).fun_mul dq), pd_fun_sub hs (dv.fun_mul (du 0)), pd_fun_mul dv (du 0),
    pd_fun_mul (dv.fun_mul dv) dq, pd_fun_mul dv dv, pd_fun_sum h]
  simp [pd_const_mul, zu, zv]
  simpa [Finset.sum_apply, grad] using congrFun bal k

lemma writeError_coeff {s : Sample} {j tilt} (hj : j.Good) (ht : j.tier = .top)
    (hs : s.Regular j) (h : s.ZeroRows j tilt) {a} (ha : a ∈ j.c.writes)
    {m : DKey 4} (hm : m.card ≤ j.d.J) :
    Taylor.coeff (s.writeError j.d a) m = 0 := by
  by_cases hlo : m.card ≤ 1
  swap
  · exact h (.write a m) (mem_rows.mpr ⟨ht, ha, Nat.not_le.mp hlo, hm⟩)
  have arm := into (at_write ha)
  have hv := hs.red ht _ ha
  refine residual (u := fun i => s.phase j.d (.into ⟨a,i⟩)) (v := s.v a ∘ s.chart j.d a)
    (fun i => (cd_phase hs (arm i)).differentiableAt (ne_depth hj))
    ((cd_chart_comp _ hv.1).differentiableAt (ne_depth hj))
    ((cd_quotient ..).differentiable (by simp) _) ?_ ?_ ?_ hlo
  · intro i
    rw [Sample.phase, Function.comp_apply, chart_zero]
    exact phase_zero h (arm i)
  · rw [Function.comp_apply, chart_zero]
    exact hv.2.1
  · obtain ⟨_, hd⟩ := hj.2
    refine Eq.trans (Finset.sum_congr rfl ?_) (hd.write _ ha).balance
    intro i _
    rw [grad_phase hj hs (arm i), phase_grad hj hs h (arm i)]
    rfl

lemma cd_writeError {s : Sample} {j a} (hs : s.Regular j) (ht : j.tier = .top)
    (ha : a ∈ j.c.writes) : ContDiffAt ℝ j.depth (s.writeError j.d a) 0 := by
  have u i := cd_phase hs (into (at_write ha) i)
  have v := cd_chart_comp j.d (hs.red ht _ ha).1
  have q := ((cd_quotient j.d s.z a).contDiffAt (x := 0)).of_le (nat_inf (n := j.depth))
  exact (((ContDiffAt.sum (fun i _ => contDiffAt_const.mul (u i))).sub
    (v.mul (u 0))).sub ((v.pow 2).mul q))

/-! ## Active knobs -/

section
variable {j : Job}

lemma ak_speed {n} (h : n ∈ j.c.nodes) : Knob.speed n ∈ j.keys :=
  j.mem_keys.mpr (.inl h)

lemma ak_special {a} (h : a ∈ j.c.emitters) : Knob.special a ∈ j.keys :=
  j.mem_keys.mpr (.inl h)

lemma ak_linkTime {e} (h : e ∈ j.c.links) : Knob.linkTime e ∈ j.keys :=
  j.mem_keys.mpr (.inl h)

lemma ak_offset {n} (h : n ∈ j.c.nodes) (b) : Knob.offset n b ∈ j.keys :=
  j.mem_keys.mpr (.inr h)

lemma ak_linkPos {e} (h : e ∈ j.c.links) (i) : Knob.linkPos e i ∈ j.keys :=
  j.mem_keys.mpr (.inr h)

lemma ak_gateTime {a} (h : a ∈ j.c.gates) : Knob.gateTime a ∈ j.keys :=
  j.mem_keys.mpr (.inr h)

lemma ak_gatePos {a} (h : a ∈ j.c.emitters) (i) : Knob.gatePos a i ∈ j.keys :=
  j.mem_keys.mpr (.inr h)

lemma ak_frame {a} (h : a ∈ j.c.gates) (i k) : Knob.frame a i k ∈ j.keys :=
  j.mem_keys.mpr (.inr h)

lemma ak_initTime : Knob.initTime ∈ j.keys :=
  j.mem_keys.mpr (.inr trivial)

lemma ak_init (i k) : Knob.init i k ∈ j.keys :=
  j.mem_keys.mpr (.inr trivial)

lemma ak_x {e} (h : e ∈ j.c.links) {m : DKey 3}
    (hm : m ∈ (through _ j.d.J).filter fun t => 1 ≤ t.card) (i) : Knob.x e i m ∈ j.keys := by
  rw [Finset.mem_filter, mem_through] at hm
  exact j.mem_keys.mpr (.inr ⟨h, hm.2, hm.1⟩)

lemma ak_chart {a} (h : a ∈ j.c.emitters) {m : DKey 4}
    (hm : m ∈ (through _ (j.d.J+1)).filter fun t => 2 ≤ t.card) (i) :
    Knob.chart a i m ∈ j.keys := by
  rw [Finset.mem_filter, mem_through] at hm
  exact j.mem_keys.mpr (.inr ⟨h, hm.2, hm.1⟩)

lemma ak_quotient {a} (h : a ∈ j.c.writes) {m : DKey 4}
    (hm : m ∈ through _ (j.d.J-2)) : Knob.quotient a m ∈ j.keys :=
  j.mem_keys.mpr (.inr ⟨h, mem_through.mp hm⟩)

lemma ak_tilt {e} (h : e ∈ j.c.links) {m : DKey 3}
    (hm : m ∈ through _ j.d.J) : TiltKey.jet e m ∈ j.tilts :=
  jet_mem_tilts.mpr ⟨h, mem_through.mp hm⟩

end

def KnobEq (j : Job) (z z' : Knob → ℝ) : Prop :=
  ∀ k ∈ j.keys, ¬ k.isOffset → z k = z' k

lemma emitter {c : Circuit} {a} (ha : a ∈ c.gates) (he : a.kind ≠ .write) :
    a ∈ c.emitters :=
  c.mem_emitters.mpr ⟨ha,he⟩

namespace KnobEq
variable {j : Job} {z z' : Knob → ℝ} (H : KnobEq j z z')
include H

lemma symm : KnobEq j z' z :=
  fun _ h hn => (H _ h hn).symm

lemma trans {z''} (H' : KnobEq j z' z'') : KnobEq j z z'' :=
  fun _ h hn => (H _ h hn).trans (H' _ h hn)

lemma speed {n} (h : n ∈ j.c.nodes) : z (.speed n) = z' (.speed n) :=
  H _ (ak_speed h) id

lemma special {a} (h : a ∈ j.c.emitters) : z (.special a) = z' (.special a) :=
  H _ (ak_special h) id

lemma linkTime {e} (h : e ∈ j.c.links) : z (.linkTime e) = z' (.linkTime e) :=
  H _ (ak_linkTime h) id

lemma linkPos {e} (h : e ∈ j.c.links) (i) : z (.linkPos e i) = z' (.linkPos e i) :=
  H _ (ak_linkPos h i) id

lemma gateTime {a} (h : a ∈ j.c.gates) : z (.gateTime a) = z' (.gateTime a) :=
  H _ (ak_gateTime h) id

lemma gatePos {a} (h : a ∈ j.c.emitters) (i) : z (.gatePos a i) = z' (.gatePos a i) :=
  H _ (ak_gatePos h i) id

lemma frame {a} (h : a ∈ j.c.gates) (i k) : z (.frame a i k) = z' (.frame a i k) :=
  H _ (ak_frame h i k) id

lemma initTime : z (.initTime) = z' (.initTime) :=
  H _ ak_initTime id

lemma init (i k) : z (.init i k) = z' (.init i k) :=
  H _ (ak_init i k) id

lemma link {e} (h : e ∈ j.c.links) : linkEvent z e = linkEvent z' e := by
  unfold linkEvent; simp only [H.linkTime h, H.linkPos h]

lemma logic {a} (h : a ∈ j.c.emitters) : logicEvent z a = logicEvent z' a := by
  unfold logicEvent; simp only [H.gateTime (at_logic h), H.gatePos h]

lemma time {w} (hw : w ∈ j.c.cords) : cordTime z w = cordTime z' w := by
  cases w with
  | arm => exact H.gateTime (at_arm (j.c.arm_mem_cords.mp hw))
  | link => exact H.linkTime (j.c.link_mem_cords.mp hw)

lemma lat {e} (he : e ∈ j.c.links) : linkLat j.d z e = linkLat j.d z' e :=
  poly_congr fun _ hm => funext fun _ => H _ (ak_x he hm _) id

lemma nonlin {a} (ha : a ∈ j.c.emitters) : nonlinear j.d z a = nonlinear j.d z' a :=
  poly_congr fun _ hm => funext fun _ => H _ (ak_chart ha hm _) id

lemma quot {a} (ha : a ∈ j.c.writes) : quotient j.d z a = quotient j.d z' a :=
  poly_congr fun _ hm => H _ (ak_quotient ha hm) id

lemma target {a} (ha : a ∈ j.c.arms) : targetPhase j.d z a = targetPhase j.d z' a := by
  unfold targetPhase
  split
  · rfl
  · next hw => rw [H.special (emitter (at_arm ha) hw)]

lemma ordered (ho : Ordered j z) : Ordered j z' where
  gates _ ha := H.gateTime ha ▸ ho.gates _ ha
  ordered a ha b hb h := by rw [← H.gateTime ha, ← H.gateTime hb]; exact ho.ordered a ha b hb h
  links _ he := H.linkTime he ▸ ho.links _ he
  unique := ho.unique.congr (fun _ he => H.linkTime he)
  apart a ha e he := by rw [← H.gateTime ha, ← H.linkTime he]; exact ho.apart a ha e he

end KnobEq

/-! ## Congruence and partial congruence -/

/-- Data in common, apart from the sockets. -/
structure Same (s s' : Sample) (j : Job) : Prop where
  knob : KnobEq j s.z s'.z
  rate : ∀ p ∈ j.c.nodes, s.rate p = s'.rate p
  gate : ∀ a ∈ j.c.gates, s.gate a = s'.gate a
  scale : ∀ a ∈ j.c.gates, s.scale a = s'.scale a
  frame : ∀ a ∈ j.c.gates, s.frame a = s'.frame a
  g : ∀ a ∈ j.c.emitters, s.g =ᶠ[𝓝 (s.gate a)] s'.g
  v : j.tier = .top → ∀ a ∈ j.c.writes, s.v a =ᶠ[𝓝 (s.gate a)] s'.v a

lemma same {s s' : Sample} {j} (h : s.Agrees s' j) : Same s s' j :=
  ⟨h.knob,h.rate,h.gate,h.scale,h.frame,fun _ ha => h.g _ (gate_cord (at_logic ha)),h.v⟩

def SameAt (s s' : Sample) (x : Socket) : Prop :=
  s.U x =ᶠ[𝓝 (s.event x.cord)] s'.U x

def Uses (P : Set Socket) : Row → Prop
  | .root e => .link e .stable ∈ P
  | .link e _ => ∀ b, .link e b ∈ P
  | .phase a _ => .arm a ∈ P
  | .write a _ => ∀ i, .arm (.into ⟨a,i⟩) ∈ P
  | .rate .. | .metric .. => True

lemma cut_lim (z e) : Tendsto (linkCut z e) (𝓝 0) (𝓝 (linkEvent z e)) := by
  rw [← linkCut_zero]
  exact (cd_cut (n := ∞) _ _).continuousAt.tendsto

namespace Same
variable {s s' : Sample} {j : Job} (h : Same s s' j)
include h

lemma cut {e b} (he : e ∈ j.c.links) (hu : SameAt s s' (.link e b)) :
    s.cutPhase e b =ᶠ[𝓝 0] s'.cutPhase e b := by
  have hz : linkCut s.z e = linkCut s'.z e := by
    unfold linkCut; rw [h.knob.link he]
  rw [Sample.cutPhase, Sample.cutPhase, ← hz]
  exact (cut_lim _ _).eventually hu

lemma coords {e} (he : e ∈ j.c.links) (hu : SameAt s s' (.link e .stable)) :
    s.linkCoords j.d e =ᶠ[𝓝 0] s'.linkCoords j.d e := by
  have hc := h.cut he hu
  filter_upwards [hc] with x hx
  rw [Sample.linkCoords, Sample.linkCoords, hx, hc.eq_of_nhds, h.knob.lat he]

lemma link {e} (he : e ∈ j.c.links) (hu : ∀ b, SameAt s s' (.link e b)) (f) :
    s.linkError j.d e f =ᶠ[𝓝 0] s'.linkError j.d e f := by
  filter_upwards [h.cut he (hu .unstable), h.cut he (hu .stable), h.coords he (hu _)]
    with x ha hb hc
  rw [Sample.linkError, Sample.linkError, ha, hb, hc]

lemma chart {a} (ha : a ∈ j.c.gates) : s.chart j.d a = s'.chart j.d a := by
  unfold Sample.chart
  rw [h.gate _ ha, h.frame _ ha]
  split
  · rfl
  · next he => rw [h.knob.nonlin (emitter ha he)]

lemma phase {a} (ha : a ∈ j.c.arms) (hu : SameAt s s' (.arm a)) :
    s.phase j.d a =ᶠ[𝓝 0] s'.phase j.d a := by
  rw [Sample.phase, Sample.phase, ← h.chart (at_arm ha)]
  exact (chart_lim ..).eventually hu

lemma write (ht : j.tier = .top) {a} (ha : a ∈ j.c.writes)
    (hu : ∀ i, SameAt s s' (.arm (.into ⟨a,i⟩))) :
    s.writeError j.d a =ᶠ[𝓝 0] s'.writeError j.d a := by
  have v := (chart_lim s j.d a).eventually (h.v ht _ ha)
  have u := eventually_all.mpr fun i => h.phase (into (at_write ha) i) (hu i)
  filter_upwards [v, u] with x hv hux
  unfold Sample.writeError
  simp only [← h.chart (at_write ha), h.knob.quot ha, hv, hux]

lemma metric {a} (ha : a ∈ j.c.emitters) :
    s.metric j.d a =ᶠ[𝓝 0] s'.metric j.d a := by
  have hg := at_logic ha
  filter_upwards [(chart_lim s j.d a).eventually (h.g _ ha)] with x hx
  rw [Sample.metric, Sample.metric, h.gate _ hg, h.scale _ hg, ← h.chart hg,
    physical, physical, hx]

lemma eval {P : Set Socket} (hu : ∀ x ∈ j.c.sockets, x ∈ P → SameAt s s' x)
    {tilt tilt'} (ht : EqOn tilt tilt' ↑j.tilts) {r} (hr : r ∈ j.rows) (hp : Uses P r) :
    s.eval j.d tilt r = s'.eval j.d tilt' r := by
  have ha := mem_rows.mp hr
  cases r with
  | rate => rw [Sample.eval, Sample.eval, h.rate _ ha.2]
  | root => exact (h.cut ha (hu _ (link_socket ha _) hp)).eq_of_nhds
  | link e m =>
    have he : e ∈ j.c.links := ha.1
    have hl : targetLink j.d tilt e = targetLink j.d tilt' e :=
      poly_congr fun _ hm => congrArg (_ + ·) (ht (ak_tilt he hm))
    rw [Sample.eval, Sample.eval, hl,
      coeff_congr (h.link he (fun b => hu _ (link_socket he b) (hp b)) _)]
  | phase a m =>
    have hc := h.phase ha.1 (hu _ (arm_socket ha.1) hp)
    have l := (cd_tx (n := ∞)).continuousAt.tendsto
    rw [tx_zero_zero] at l
    refine congrFun (coeff_congr ?_) m
    filter_upwards [l.eventually hc] with x hx
    rw [Sample.phaseError, Sample.phaseError, hx, h.knob.target ha.1]
  | write a m =>
    have gate := at_write ha.2.1
    exact congrFun (coeff_congr (h.write ha.1 ha.2.1
      (fun i => hu _ (arm_socket (into gate i)) (hp i)))) m
  | metric a i k m =>
    exact congrFun (coeff_congr ((h.metric ha.2.1).mono
      (fun _ hx => congrArg (fun G => G i k) hx))) m

end Same

lemma agrees_eval {s s' : Sample} {j} (h : s.Agrees s' j) {tilt tilt'}
    (ht : EqOn tilt tilt' ↑j.tilts) {r} (hr : r ∈ j.rows) :
    s.eval j.d tilt r = s'.eval j.d tilt' r :=
  (same h).eval (P := univ) (fun x hx _ => h.U x hx) ht hr (by cases r <;> simp [Uses])

lemma agrees_event {s s' : Sample} {j} (h : s.Agrees s' j) {c} (hc : c ∈ j.c.cords) :
    s.event c = s'.event c := by
  cases c with
  | arm => exact h.gate _ (at_arm (j.c.arm_mem_cords.mp hc))
  | link => exact (same h).knob.link (j.c.link_mem_cords.mp hc)

lemma agrees_symm {s s' : Sample} {j} (h : s.Agrees s' j) : s'.Agrees s j where
  knob := (same h).knob.symm
  rate _ hn := (h.rate _ hn).symm
  gate _ ha := (h.gate _ ha).symm
  scale _ ha := (h.scale _ ha).symm
  frame _ ha := (h.frame _ ha).symm
  g _ hc := by rw [← agrees_event h hc]; exact (h.g _ hc).symm
  U _ hx := by rw [← agrees_event h (cord hx)]; exact (h.U _ hx).symm
  v ht _ ha := by rw [← h.gate _ (at_write ha)]; exact (h.v ht _ ha).symm

lemma agrees_margins {s s' : Sample} {j} (h : s.Agrees s' j) (hs : s.Margins j) : s'.Margins j where
  speed _ hn := (same h).knob.speed hn ▸ hs.speed _ hn
  ordered := (same h).knob.ordered hs.ordered
  link _ he := by
    rw [← ((same h).coords he (h.U _ (link_socket he _))).fderiv_eq]
    exact hs.link _ he
  fold ht a ha := by
    rw [← h.knob _ (ak_quotient ha (by simp)) id]
    exact hs.fold ht a ha

lemma grad_eq {n : ℕ} {f g : V n → ℝ} {x} (h : f =ᶠ[𝓝 x] g) :
    grad f x = grad g x :=
  funext fun _ => h.pd_eq

lemma agrees_regular {s s' : Sample} {j} (h : s.Agrees s' j) (hs : s.Regular j) : s'.Regular j where
  metric _ hc := by
    rw [← agrees_event h hc]
    exact (hs.metric _ hc).congr (h.g _ hc).symm
  cd _ hc := by
    rw [← agrees_event h hc]
    exact (hs.cd _ hc).congr_of_eventuallyEq (h.g _ hc).symm
  time _ ha := by rw [← h.gate _ ha, hs.time _ ha, (same h).knob.gateTime ha]
  logic _ ha := by rw [← h.gate _ (at_logic ha), hs.logic _ ha, (same h).knob.logic ha]
  tetrad a ha := by
    have e : s.g (s.gate a) = s'.g (s.gate a) := (h.g _ (gate_cord ha)).eq_of_nhds
    rw [← h.gate _ ha, ← e, ← h.frame _ ha, ← h.scale _ ha]
    exact hs.tetrad a ha
  cd_U _ hx := by
    rw [← agrees_event h (cord hx)]
    exact (hs.cd_U _ hx).congr_of_eventuallyEq (h.U _ hx).symm
  optical _ hx := by
    rw [← agrees_event h (cord hx)]
    filter_upwards [hs.optical _ hx, h.g _ (cord hx), (h.U _ hx).eventually_nhds] with y ho hg hu
    rw [Optical, ← hg, ← grad_eq hu]; exact ho
  red ht _ ha := by
    have hv := h.v ht _ ha
    rw [← h.frame _ (at_write ha), ← h.gate _ (at_write ha), ← hv.eq_of_nhds, ← grad_eq hv]
    exact ⟨(hs.red ht _ ha).1.congr_of_eventuallyEq hv.symm, (hs.red ht _ ha).2⟩

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {x : E}

/-! ## Operations on smooth families -/

section
variable {n : ℕ∞ω} {m k : ℕ}
  {v : ι → E → V k} {v₀ : E → V k}
  {t : ι → E → ℝ} {t₀ : E → ℝ}

lemma tends_tx (ht : TendsCAt n l t t₀ x) (hv : TendsCAt n l v v₀ x) :
    TendsCAt n l (fun i y => tx (t i y) (v i y)) (fun y => tx (t₀ y) (v₀ y)) x :=
  (ht.prodMk hv).post (contDiffAt_fst.tx contDiffAt_snd)

lemma tends_exp (ht : TendsCAt n l t t₀ x) :
    TendsCAt n l (fun i y => Real.exp (t i y)) (fun y => Real.exp (t₀ y)) x :=
  ht.post contDiffAt_id.exp

lemma tends_matrix {f : ι → E → Mat m k} {f₀ : E → Mat m k}
    (h : ∀ a b, TendsCAt n l (fun i y => f i y a b) (fun y => f₀ y a b) x) :
    TendsCAt n l f f₀ x := by
  change TendsCAt n l (fun i y => (f i y · ·)) (fun y => (f₀ y · ·)) x
  exact .pi (fun a => .pi (h a))

variable {f : ι → E → Mat m k} {f₀ : E → Mat m k}

lemma tends_entry (hf : TendsCAt n l f f₀ x) (a b) :
    TendsCAt n l (fun i y => f i y a b) (fun y => f₀ y a b) x :=
  hf.post (contDiffAt_id.matrix_elem a b)

lemma tends_mulVec (hf : TendsCAt n l f f₀ x) (hv : TendsCAt n l v v₀ x) :
    TendsCAt n l (fun i y => f i y *ᵥ v i y) (fun y => f₀ y *ᵥ v₀ y) x :=
  (hf.prodMk hv).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

lemma tends_pull {g : ι → E → Mat m m} {g₀ : E → Mat m m}
    (hg : TendsCAt n l g g₀ x) (hf : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => pull (g i y) (f i y)) (fun y => pull (g₀ y) (f₀ y)) x :=
  (hg.prodMk hf).post (contDiffAt_fst.pull contDiffAt_snd)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Finset (DKey k)}
  {a : ι → E → DKey k → F} {a₀ : E → DKey k → F}

lemma tends_poly (ha : ∀ r ∈ S, TendsCAt n l (fun i y => a i y r) (fun y => a₀ y r) x)
    (hv : TendsCAt n l v v₀ x) :
    TendsCAt n l (fun i y => poly S (a i y) (v i y)) (fun y => poly S (a₀ y) (v₀ y)) x :=
  TendsCAt.sum fun r hr => (hv.post (contDiff_mon r).contDiffAt).smul (ha r hr)

lemma pd_poly (c : DKey k → F) (w i) :
    pd i (poly S c) w = ∑ r ∈ S, pd i (mon r) w • c r := by
  have d (r) := (contDiff_mon r (m := ∞)).differentiable (by simp) w
  unfold poly
  rw [pd_fun_sum (fun r _ => (d r).fun_smul (differentiableAt_const (c r)))]
  exact Finset.sum_congr rfl fun r _ => pd_smul_const (d r) _

lemma tends_pd_poly (ha : ∀ r ∈ S, TendsCAt n l (fun i y => a i y r) (fun y => a₀ y r) x)
    (hv : TendsCAt n l v v₀ x) (d) :
    TendsCAt n l (fun i y => pd d (poly S (a i y)) (v i y))
      (fun y => pd d (poly S (a₀ y)) (v₀ y)) x := by
  simp only [pd_poly]
  exact TendsCAt.sum fun r hr =>
    (hv.post ((contDiff_mon r).pd d le_rfl).contDiffAt).smul (ha r hr)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma tends_fix {g : ι → E × F → G} {g₀ : E × F → G} {y}
    (hg : TendsCAt n l g g₀ (x, y)) :
    TendsCAt n l (fun i t => g i (t, y)) (fun t => g₀ (t, y)) x :=
  (tendsCAt_id.prodMk tendsCAt_fixed).andThen hg

@[elab_without_expected_type]
lemma tends_comp {b : ι → E → F} {b₀ : E → F} {g : ι → F → G} {g₀ : F → G} {p}
    (hg : TendsCAt n l g g₀ p) (hb : TendsCAt n l b b₀ x) (e : b₀ x = p) :
    TendsCAt n l (fun i y => g i (b i y)) (fun y => g₀ (b₀ y)) x :=
  hb.andThen (e.symm ▸ hg)

variable {g : ι → E × V k → F} {g₀ : E × V k → F}

lemma lower_succ {d : ℕ} : (d : ℕ∞ω) + 1 ≤ (↑(d + 1 : ℕ) : ℕ∞ω) := by
  rw [Nat.cast_add, Nat.cast_one]

lemma tends_pds {d : ℕ} (hg : TendsCAt d l g g₀ (x, 0)) {r : List (Fin k)}
    (h : m + r.length ≤ d) :
    TendsCAt m l (fun i y => pds r (fun v => g i (y.1, v)) y.2)
      (fun y => pds r (fun v => g₀ (y.1, v)) y.2) (x, 0) := by
  induction r generalizing m with
  | nil => exact hg.of_le (lower h)
  | cons j r ih =>
    rw [List.length_cons, add_comm _ 1, ← add_assoc] at h
    exact ((ih h).fderiv2 lower_succ).clm_apply (tendsCAt_fixed (c := Pi.single j 1))

lemma tends_coeff {d : ℕ} (hg : TendsCAt d l g g₀ (x, 0)) {r : DKey k} (h : m + r.card ≤ d) :
    TendsCAt m l (fun i y => coeff (fun v => g i (y, v)) r)
      (fun y => coeff (fun v => g₀ (y, v)) r) x :=
  tends_fix (tends_pds hg (r := r.toList) (by simpa using h))

end

/-! ## Sample data to readout functions -/

variable {n : ℕ} {j : Job}

section
variable {z : ι → E → Knob → ℝ} {z₀ : E → Knob → ℝ}
  (hz : ∀ k ∈ j.keys, TendsCAt n l (fun i y => z i y k) (fun y => z₀ y k) x)
include hz

lemma tends_linkEvent {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => linkEvent (z i y) e) (fun y => linkEvent (z₀ y) e) x := by
  unfold linkEvent
  exact tends_tx (hz _ (ak_linkTime he)) (.pi (fun _ => hz _ (ak_linkPos he _)))

lemma tends_logicEvent {a} (ha : a ∈ j.c.emitters) :
    TendsCAt n l (fun i y => logicEvent (z i y) a) (fun y => logicEvent (z₀ y) a) x := by
  unfold logicEvent
  exact tends_tx (hz _ (ak_gateTime (at_logic ha))) (.pi (fun _ => hz _ (ak_gatePos ha _)))

end

variable {s : ι → E → Sample} {s₀ : E → Sample}
variable (h : TendsSampleAt j n l s s₀ x)
include h

lemma tends_event {w} (hw : w ∈ j.c.cords) :
    TendsCAt n l (fun i y => (s i y).event w) (fun y => (s₀ y).event w) x := by
  cases w with
  | arm => exact h.gate _ (at_arm (j.c.arm_mem_cords.mp hw))
  | link => exact tends_linkEvent h.knob (j.c.link_mem_cords.mp hw)

lemma tends_linkLat {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => linkLat j.d (s i y.1).z e y.2)
      (fun y => linkLat j.d (s₀ y.1).z e y.2) (x, 0) := by
  unfold linkLat
  exact tends_poly
    (fun _ hm => .pi (fun _ => (h.knob _ (ak_x he hm _)).fst'))
    tendsCAt_snd

lemma tends_linkCut {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => linkCut (s i y.1).z e y.2)
      (fun y => linkCut (s₀ y.1).z e y.2) (x, 0) :=
  (tends_linkEvent h.knob he).fst'.add (tends_tx tendsCAt_fixed tendsCAt_snd)

lemma tends_cutPhase {e} (he : e ∈ j.c.links) (b) :
    TendsCAt n l (fun i y => (s i y.1).cutPhase e b y.2)
      (fun y => (s₀ y.1).cutPhase e b y.2) (x, 0) :=
  tends_comp (h.U _ (link_socket he b)) (tendsCAt_fst.prodMk (tends_linkCut h he))
    (by dsimp only; rw [linkCut_zero]; rfl)

lemma tends_linkCoords {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => (s i y.1).linkCoords j.d e y.2)
      (fun y => (s₀ y.1).linkCoords j.d e y.2) (x, 0) := by
  have c := tends_cutPhase h he .stable
  exact tends_tx (c.sub (tends_fix c).fst') (tends_linkLat h he)

variable {v : ι → E → TiltKey → ℝ} {v₀ : E → TiltKey → ℝ}

lemma tends_linkError (hv : TendsTiltsAt j n l v v₀ x) {e} (he : e ∈ j.c.links) :
    TendsCAt n l (fun i y => (s i y.1).linkError j.d e (targetLink j.d (v i y.1) e) y.2)
      (fun y => (s₀ y.1).linkError j.d e (targetLink j.d (v₀ y.1) e) y.2) (x, 0) := by
  unfold Sample.linkError targetLink
  exact ((tends_cutPhase h he _).sub (tends_cutPhase h he _)).sub
    (tends_poly (fun _ hm => tendsCAt_fixed.add (hv _ (ak_tilt he hm)).fst')
      (tends_linkCoords h he))

lemma tends_nonlinear {a} (ha : a ∈ j.c.emitters) :
    TendsCAt n l (fun i y => nonlinear j.d (s i y.1).z a y.2)
      (fun y => nonlinear j.d (s₀ y.1).z a y.2) (x, 0) := by
  unfold nonlinear
  exact tends_poly (fun _ hm => .pi (fun _ => (h.knob _ (ak_chart ha hm _)).fst')) tendsCAt_snd

lemma tends_pd_nonlinear {a} (ha : a ∈ j.c.emitters) (b) :
    TendsCAt n l (fun i y => pd b (nonlinear j.d (s i y.1).z a) y.2)
      (fun y => pd b (nonlinear j.d (s₀ y.1).z a) y.2) (x, 0) := by
  unfold nonlinear
  exact tends_pd_poly (fun _ hm => .pi (fun _ => (h.knob _ (ak_chart ha hm _)).fst'))
    tendsCAt_snd b

lemma tends_chart {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => (s i y.1).chart j.d a y.2)
      (fun y => (s₀ y.1).chart j.d a y.2) (x, 0) := by
  have t := (h.gate _ ha).fst'.add
    (tends_mulVec ((h.frame _ ha).fst' (y := (0 : V 4))) tendsCAt_snd)
  unfold Sample.chart
  split
  · exact t
  · next hw => exact t.add (tends_nonlinear h (emitter ha hw))

lemma tends_jac {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => jacmat ((s i y.1).chart j.d a) y.2)
      (fun y => jacmat ((s₀ y.1).chart j.d a) y.2) (x, 0) := by
  refine tends_matrix (fun r b => ?_)
  simp only [jacmat, of_apply, pd_chart, Pi.add_apply]
  refine ((tends_entry (h.frame _ ha) r b).fst').add ?_
  split
  · exact tendsCAt_fixed
  · next hw => exact (tends_pd_nonlinear h (emitter ha hw) b).apply r

lemma tends_metric {a} (ha : a ∈ j.c.gates) (hs : (s₀ x).scale a ≠ 0) :
    TendsCAt n l (fun i y => (s i y.1).metric j.d a y.2)
      (fun y => (s₀ y.1).metric j.d a y.2) (x, 0) := by
  have tc := tends_chart h ha
  have tg := tends_comp (h.g _ (gate_cord ha)) (tendsCAt_fst.prodMk tc)
    (by dsimp only; rw [chart_zero]; rfl)
  unfold Sample.metric physical
  refine TendsCAt.smul ?_ (tends_pull ((tends_exp
    (tendsCAt_fixed.mul (tc.apply 0))).smul tg) (tends_jac h ha))
  exact (((tends_exp (tendsCAt_fixed.mul ((h.gate _ ha).apply 0))).mul
    ((h.scale _ ha).pow _)).inv (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ hs))).fst'

lemma tends_phase {a} (ha : a ∈ j.c.arms) :
    TendsCAt n l (fun i y => (s i y.1).phase j.d a y.2)
      (fun y => (s₀ y.1).phase j.d a y.2) (x, 0) :=
  tends_comp (h.U _ (arm_socket ha)) (tendsCAt_fst.prodMk (tends_chart h (at_arm ha)))
    (by dsimp only; rw [chart_zero]; rfl)

lemma tends_quotient {a} (ha : a ∈ j.c.writes) :
    TendsCAt n l (fun i y => quotient j.d (s i y.1).z a y.2)
      (fun y => quotient j.d (s₀ y.1).z a y.2) (x, 0) := by
  unfold quotient
  exact tends_poly (fun _ hm => (h.knob _ (ak_quotient ha hm)).fst') tendsCAt_snd

lemma tends_writeError (ht : j.tier = .top) {a} (ha : a ∈ j.c.writes) :
    TendsCAt n l (fun i y => (s i y.1).writeError j.d a y.2)
      (fun y => (s₀ y.1).writeError j.d a y.2) (x, 0) := by
  have tv := tends_comp (h.v ht _ ha) (tendsCAt_fst.prodMk (tends_chart h (at_write ha)))
    (by dsimp only; rw [chart_zero])
  have u i := tends_phase h (into (at_write ha) i)
  exact ((TendsCAt.sum (fun i _ => tendsCAt_fixed.mul (u i))).sub (tv.mul (u 0))).sub
    ((tv.pow 2).mul (tends_quotient h ha))

lemma tends_targetPhase {a} (ha : a ∈ j.c.arms) :
    TendsCAt n l (fun i y => targetPhase j.d (s i y.1).z a y.2)
      (fun y => targetPhase j.d (s₀ y.1).z a y.2) (x, 0) := by
  unfold targetPhase
  split
  · exact tendsCAt_snd.post (contDiffAt_const.dotProduct contDiffAt_id)
  next hw =>
    simp only [← tx_single_zero]
    have t := h.knob _ (ak_special (emitter (at_arm ha) hw))
    exact ((t.fst' (y := (0 : V 4))).prodMk tendsCAt_snd).post
      (contDiffAt_const.dotProduct (cd_special (contDiffAt_fst.tx contDiffAt_const)
        contDiffAt_snd rfl))

lemma tends_phaseError {a} (ha : a ∈ j.c.arms) :
    TendsCAt n l (fun i y => (s i y.1).phaseError j.d a y.2)
      (fun y => (s₀ y.1).phaseError j.d a y.2) (x, 0) :=
  (tends_phase h ha).sub (tends_targetPhase h ha)

lemma tends_slice {a} (ha : a ∈ j.c.arms) :
    TendsCAt n l (fun i y => (s i y.1).phaseError j.d a (tx 0 y.2))
      (fun y => (s₀ y.1).phaseError j.d a (tx 0 y.2)) (x, 0) :=
  tends_comp (tends_phaseError h ha)
    (tendsCAt_fst.prodMk (tends_tx tendsCAt_fixed tendsCAt_snd))
    (by dsimp only; rw [tx_zero_zero])

lemma tends_eval (hj : j.Good) (hs : ∀ a ∈ j.c.gates, (s₀ x).scale a ≠ 0)
    (hv : TendsTiltsAt j n l v v₀ x) {m} (hn : m + j.depth ≤ n) {r} (hr : r ∈ j.rows) :
    TendsCAt m l (fun i y => (s i y).eval j.d (v i y) r)
      (fun y => (s₀ y).eval j.d (v₀ y) r) x := by
  have hm {d} (hd : d ≤ j.depth) : m + d ≤ n := (Nat.add_le_add_left hd m).trans hn
  have hl := lower ((Nat.le_add_right _ _).trans hn)
  have ha := mem_rows.mp hr
  cases r with
  | rate => exact ((h.rate _ ha.2).sub tendsCAt_fixed).of_le hl
  | root => exact (tends_fix (tends_cutPhase h ha _)).of_le hl
  | link => exact tends_coeff (tends_linkError h hv ha.1) (hm ha.2)
  | phase =>
    exact tends_coeff (tends_slice h ha.1) (hm (ha.2.trans (phase_high hj _)))
  | write =>
    exact tends_coeff (tends_writeError h ha.1 ha.2.1)
      (hm (ha.2.2.2.trans (Job.depth_of_top ha.1).ge))
  | metric =>
    have hg := at_logic ha.2.1
    exact tends_coeff (tends_entry (tends_metric h hg (hs _ hg)) _ _)
      (hm (ha.2.2.2.1.trans (Job.depth_of_top ha.1).ge))

omit h

/-! ## Margin conditions are open -/

lemma ev_apply {p q : ι → Prop} (hf : ∀ᶠ i in l, p i → q i)
    (hp : ∀ᶠ i in l, p i) : ∀ᶠ i in l, q i :=
  hp.mp hf

-- Applicative notation for eventually

scoped infixl:60 " ⊙ₑ " => ev_apply

lemma ev_ne {a b : ℝ} {f g : ι → ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (he : a ≠ b) :
    ∀ᶠ i in l, f i ≠ g i :=
  ((hf.sub hg).eventually_ne (sub_ne_zero.mpr he)).mono fun _ => sub_ne_zero.mp

lemma ev_ordered {z : ι → Knob → ℝ} {z₀}
    (hz : ∀ k ∈ j.keys, Tendsto (fun i => z i k) l (𝓝 (z₀ k))) (ho : Ordered j z₀) :
    ∀ᶠ i in l, Ordered j (z i) := by
  have g a ha := hz _ (ak_gateTime (a := a) ha)
  have e b hb := hz _ (ak_linkTime (e := b) hb)
  refine .of_forall (fun i => @Ordered.mk j (z i)) ⊙ₑ ?_ ⊙ₑ ?_ ⊙ₑ ?_ ⊙ₑ ?_ ⊙ₑ ?_
  · exact (eventually_all_finset _).mpr fun a ha =>
      (g a ha).eventually (isOpen_Ioo.mem_nhds (ho.gates a ha))
  · simp only [eventually_all_finset]
    intro a ha b hb
    exact eventually_all.mpr fun hlt => (g a ha).eventually_lt (g b hb) (ho.ordered a ha b hb hlt)
  · exact (eventually_all_finset _).mpr fun b hb =>
      (e b hb).eventually (isOpen_Ioo.mem_nhds (ho.links b hb))
  · simp only [InjOn, Finset.mem_coe, eventually_all_finset]
    intro a ha b hb
    by_cases he : a = b
    · exact .of_forall fun _ _ => he
    · exact (ev_ne (e a ha) (e b hb) (mt (ho.unique ha hb) he)).mono fun _ h₁ h₂ => (h₁ h₂).elim
  · simp only [eventually_all_finset]
    exact fun a ha b hb => ev_ne (g a ha) (e b hb) (ho.apart a ha b hb)

lemma ev_margin {f : ι → Sample} {f₀ : Sample}
    (hz : ∀ k ∈ j.keys, Tendsto (fun i => (f i).z k) l (𝓝 (f₀.z k)))
    (hc : ∀ e ∈ j.c.links, Tendsto (fun i => fderiv ℝ ((f i).linkCoords j.d e) 0) l
      (𝓝 (fderiv ℝ (f₀.linkCoords j.d e) 0)))
    (hm : f₀.Margins j) :
    ∀ᶠ i in l, (f i).Margins j := by
  refine .of_forall (fun i => @Sample.Margins.mk (f i) j)
    ⊙ₑ ?_ ⊙ₑ ev_ordered hz hm.ordered ⊙ₑ ?_ ⊙ₑ ?_
  · exact (eventually_all_finset _).mpr fun a ha =>
      (hz _ (ak_speed ha)).eventually (lt_mem_nhds (hm.speed a ha))
  · simp only [eventually_all_finset, ← ContinuousLinearMap.isUnit_iff_bijective]
    exact fun e he => (hc e he).eventually (Units.isOpen.mem_nhds
      (ContinuousLinearMap.isUnit_iff_bijective.mpr (hm.link e he)))
  · exact eventually_all.mpr fun ht => (eventually_all_finset _).mpr fun a ha =>
      (hz _ (ak_quotient ha (by simp))).eventually_ne (hm.fold ht a ha)

end

lemma tends {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Job} {n} {l : Filter ι} {s} {s₀ : E → Sample} {x}
    (h : TendsSampleAt j n l s s₀ x) (hj : j.Good)
    (hs : ∀ a ∈ j.c.gates, (s₀ x).scale a ≠ 0) :
    TendsReadingsAt j n l s s₀ x where
  event _ hw := tends_event h hw
  cutPhase _ he := tends_cutPhase h he
  coords _ he := tends_linkCoords h he
  chart _ ha := tends_chart h ha
  metric _ ha := tends_metric h ha (hs _ ha)
  phase _ ha := tends_phase h ha
  writeError ht _ ha := tends_writeError h ht ha
  margins hn hm := by
    have hd e he := tends_fix ((tends_linkCoords h (e := e) he).fderiv2 (m := 0)
      (by rw [zero_add]; exact lower hn))
    exact ⟨ev_margin (fun _ hk => (h.knob _ hk).contDiffAt.continuousAt.tendsto)
        (fun e he => (hd e he).contDiffAt.continuousAt.tendsto) hm,
      ev_margin (fun _ hk => (h.knob _ hk).tendsto) (fun e he => (hd e he).tendsto) hm⟩
  eval hv _ hn _ hr := tends_eval h hj hs hv hn hr

theorem makeReadingAPI : ReadingAPI where
  cd_linkLat := cd_linkLat
  cd_quotient := cd_quotient
  cd_chart := cd_chart
  cd_targetLink := cd_targetLink
  cd_targetPhase := cd_targetPhase
  linkLat_zero := linkLat_zero
  quotient_zero := quotient_zero
  linkCoords_zero := linkCoords_zero
  chart_zero := chart_zero
  jac_chart := jac_chart
  targetLink_coeff := targetLink_coeff
  targetPhase_zero := targetPhase_zero
  targetPhase_grad := targetPhase_grad
  targetPhase_piece := targetPhase_piece
  regular_base := regular_base
  metric_zero := metric_zero
  cd_metric := cd_metric
  cd_phase := cd_phase
  optical_phase := optical_phase
  eval_root := eval_root
  eval_link_zero := eval_link_zero
  eval_link_grad := eval_link_grad
  eval_phase_zero := eval_phase_zero
  eval_phase_grad := eval_phase_grad
  mk_base := mk_base
  fderiv_linkCoords := fderiv_linkCoords
  rows_base := rows_base
  rate := rate
  socket_zero := socket_zero
  root := root
  phase_zero := phase_zero
  phase_grad := phase_grad
  link_grad := link_grad
  writeError_coeff := writeError_coeff
  linkError_coeff := linkError_coeff
  agrees_event := agrees_event
  agrees_symm := agrees_symm
  agrees_eval := agrees_eval
  agrees_margins := agrees_margins
  agrees_regular := agrees_regular
  tends := tends

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Mark.makeReadingAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
