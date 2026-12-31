module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Calculus on laser lanes

Derivative and transport lemmas using only the ray core.
For a no-loss `∞` version you can just use `m = ∞` and `by simp`
for the order comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet

set_option autoImplicit false

public section

open SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

variable {n : ℕ} {f : Fleet n} {m : ℕ∞ω} {r : ℕ∞} {U : Set (V 4)}
  {x : V 4} {i : Fin n} {h : Half} {l : Label} {t : ℝ}

lemma Smooth.ne_zero (S : f.Smooth m U) : m ≠ 0 :=
  (lt_of_lt_of_le (by decide) S.order).ne'

lemma Smooth.cd_k (S : f.Smooth m U) (hr : (r : ℕ∞ω) + 1 ≤ m)
    (hl : x ∈ f.lanes) (hx : x ∈ U) : ContDiffAt ℝ r f.k x :=
  contDiffAt_pi.mpr fun a => (S.phase hl hx).pd a hr

lemma k_add (f : Fleet n) (x) (j) : f.k (x + f.step j) = f.k x := by
  have h : (fun y => f.phase (y + f.step j)) = f.phase := funext (fun y => f.phase_add y j)
  funext a
  change pd a f.phase (x + f.step j) = pd a f.phase x
  rw [pd, pd, ← fderiv_comp_add_right, h]

lemma inv_add (f : Fleet n) (x) (j) : f.inv (x + f.step j) = f.inv x + f.step j := by
  simp only [inv, label_add, Label.pack, Pi.add_apply]
  conv_rhs => rw [← tx_sp (_ + _)]
  simp [sp_add]

namespace Geometry

variable (G : f.Geometry)
include G

lemma g_det_ne (hx : x ∈ f.field) : (f.g x).det ≠ 0 :=
  (G.reg hx).sliced.det_ne

lemma nullVec_add (hx : x ∈ f.field) (j) : f.nullVec (x + f.step j) = f.nullVec x := by
  rw [nullVec, nullVec, k_add, G.per hx]

lemma velocity_add (hx : x ∈ f.field) (j) : f.velocity (x + f.step j) = f.velocity x := by
  rw [velocity, velocity, G.nullVec_add hx]

lemma volume_pos (hx : x ∈ f.field) : 0 < f.volume x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (G.g_det_ne hx))

lemma velocity_time (hx : x ∈ f.lanes) : f.velocity x 0 = 1 :=
  inv_mul_cancel₀ (G.nullVec_pos hx).ne'

variable (S : f.Smooth m U)
include S

lemma map_cd (h' : f.On i h l x) (hx : x ∈ U) :
    ContDiffAt ℝ m (f.map i) (f.inv x) := by
  rw [G.inv_eq h']
  exact S.map h' hx

lemma jac_inv (h' : f.On i h l x) (hx : x ∈ U) :
    jacmat (f.map i) (f.inv x) * jacmat f.inv x = 1 := by
  rw [← jacmat_comp ((G.map_cd S h' hx).differentiableAt S.ne_zero)
    ((S.inv h'.lanes hx).differentiableAt S.ne_zero),
    (G.germ_map_inv h').jacmat_eq, jacmat_id]

lemma jac_det_ne (h' : f.On i h l x) (hx : x ∈ U) :
    (jacmat (f.map i) (f.inv x)).det ≠ 0 := by
  intro h0
  simpa [Matrix.det_mul, h0] using congrArg Matrix.det (G.jac_inv S h' hx)

lemma map_det_ne (hp : f.Pass i h l t) (hx : f.place i l t ∈ U) :
    (jacmat (f.map i) (l.pack t)).det ≠ 0 := by
  simpa only [G.inv_eq hp.on, place_time] using G.jac_det_ne S hp.on hx

lemma denom_pos (h' : f.On i h l x) (hx : x ∈ U) :
    0 < f.volume x * f.nullVec x 0 * |(jacmat (f.map i) (f.inv x)).det| :=
  mul_pos (mul_pos (G.volume_pos h'.field) (G.nullVec_pos h'.lanes))
    (abs_pos.mpr (G.jac_det_ne S h' hx))

lemma flux_pos (h' : f.On i h l x) (hx : x ∈ U) :
    0 < f.flux i x :=
  div_pos (Real.exp_pos _) (G.denom_pos S h' hx)

lemma cd_volume (hr : (r : ℕ∞ω) ≤ m) (hx : x ∈ f.field) (hu : x ∈ U) :
    ContDiffAt ℝ r f.volume x :=
  (((S.g hu).of_le hr).matrix_det.abs (G.g_det_ne hx)).sqrt (abs_ne_zero.mpr (G.g_det_ne hx))

variable (hr : (r : ℕ∞ω) + 1 ≤ m)
include hr

lemma cd_nullVec (hl : x ∈ f.lanes) (hx : x ∈ U) :
    ContDiffAt ℝ r f.nullVec x :=
  ((((S.g hx).matrix_inv (G.g_det_ne (f.lanes_subset_field hl))).of_le
    ((le_add_of_nonneg_right zero_le_one).trans hr)).matrix_mulVec (S.cd_k hr hl hx)).neg

lemma cd_velocity (hl : x ∈ f.lanes) (hx : x ∈ U) :
    ContDiffAt ℝ r f.velocity x :=
  have h := G.cd_nullVec S hr hl hx
  ((contDiffAt_pi.mp h 0).inv (G.nullVec_pos hl).ne').smul h

lemma cd_flux (h' : f.On i h l x) (hx : x ∈ U) :
    ContDiffAt ℝ r (f.flux i) x := by
  have lo := (le_add_of_nonneg_right zero_le_one).trans hr
  refine ((contDiffAt_const.mul ((contDiffAt_apply ..).sub ?_)).exp).div
    (((G.cd_volume S lo h'.field hx).mul
      (contDiffAt_pi.mp (G.cd_nullVec S hr h'.lanes hx) 0)).mul
      ((((G.map_cd S h' hx).jacmat hr).comp x ((S.inv h'.lanes hx).of_le lo)).matrix_det.abs
        (G.jac_det_ne S h' hx))) (G.denom_pos S h' hx).ne'
  have small : |f.phase x| < f.maxT := G.label_time (label_small h'.lanes)
  exact ((G.clock_cd i _ small).of_le (WithTop.coe_le_coe.mpr le_top)).comp x
    ((S.phase h'.lanes hx).of_le lo)

lemma cd_current (h' : f.On i h l x) (hx : x ∈ U) :
    ContDiffAt ℝ r (f.current i) x :=
  ((((contDiffAt_const.mul (contDiffAt_apply ..)).exp).mul
    (G.cd_volume S ((le_add_of_nonneg_right zero_le_one).trans hr) h'.field hx)).mul
      (G.cd_flux S hr h' hx)).smul (G.cd_nullVec S hr h'.lanes hx)

end Geometry

namespace Geometry

variable (G : f.Geometry) (S : f.Smooth m U)
include G S

lemma pd_map (h' : f.On i h l x) (hx : x ∈ U) :
    pd 0 (f.map i) (f.inv x) = f.velocity x := by
  have dy : HasDerivAt l.pack (Pi.single 0 1) (x 0) := by
    rw [← tx_single_zero]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have dx := ((S.map h' hx).differentiableAt S.ne_zero).hasFDerivAt.comp_hasDerivAt _ dy
  simp_rw [Function.comp_def, map_pack] at dx
  simpa only [h'.eq, G.inv_eq h', pd] using dx.unique (G.place_deriv h'.toPass)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : V 4 → E}

lemma pd_map_comp (h' : f.On i h l x) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x) :
    pd 0 (u ∘ f.map i) (f.inv x) = fderiv ℝ u x (f.velocity x) := by
  rw [pd_comp _ ((G.map_cd S h' hx).differentiableAt S.ne_zero),
    G.pd_map S h' hx, G.map_inv h']
  rwa [G.map_inv h']

lemma fderiv_inv (h' : f.On i h l x) (hx : x ∈ U) :
    fderiv ℝ f.inv x (f.velocity x) = Pi.single 0 1 := by
  rw [← G.pd_map_comp S h' hx ((S.inv h'.lanes hx).differentiableAt S.ne_zero),
    (G.germ_inv_map h').pd_eq, pd_id]

end Geometry

/-! ## Compactness away from the past tail -/

open Ultra

lemma LocalOK.cut_after (G : f.LocalOK) (i) (h : Half) (hl : l ∈ f.labels) :
    0 < h.sign * (f.cut i h - f.clock i l.1) := by
  have small := abs_lt.mp (G.short hl)
  have mid := abs_lt.mp (G.label_time hl)
  have p : f.L < f.maxT := by unfold maxT; linarith [G.L_pos]
  cases h
  · simp only [cut, Half.sign, one_mul, sub_pos]
    exact G.clock_mono i mid ⟨by linarith [G.L_pos], p⟩ (by linarith)
  · simp only [cut, Half.sign, neg_one_mul, neg_sub, sub_pos]
    exact G.clock_mono i ⟨by linarith, by linarith [G.L_pos]⟩ mid (by linarith)

variable {l₁ : Hy Label} {x₁ : Hy (V 4)}

lemma Geometry.near_of (G : f.Geometry) (ho : Ev (f.On i h l₁ x₁))
    (hn : ¬ Near atBot (x₁ 0)) : ∃ x, Near (𝓝 x) x₁ := by
  obtain ⟨T, up⟩ := G.upper
  rw [Near, tendsto_atBot] at hn
  obtain ⟨t, low⟩ := not_forall.mp hn
  have low' : Ev (¬ x₁ 0 ≤ t) := ev_not.mpr low
  apply exists_near_of_norm_le (C := max (max (-t) T) f.radI)
  filter_upwards [ho, low'] with _ ho low
  rw [← tx_sp x₁, norm_tx]
  apply max_le_max
  · exact abs_le.mpr
      ⟨(neg_le.mpr (le_max_left ..)).trans (not_le.mp low).le, le_max_of_le_right (up ho.toPass)⟩
  · exact (norm_le_rad _).trans (le_of_lt ho.field)

/-- Fundamental exterior lanes in a core closure. At finite times
and through a fixed width, they are compact up to cutting at the
exterior boundary. In particular `smooth` applies right up to the
limit, useful to get jet bounds. -/
lemma BaseCore.std {D} (G : f.BaseCore D) (ho : Ev (f.On i h l₁ x₁))
    {w : ℝ} (hw : w < 16) (hl : Ev (f.size l₁ ≤ w))
    (hc : Ev (0 ≤ h.sign * (x₁ 0 - f.cut i h)))
    (hd : Ev (x₁ ∈ closure D))
    (hn : ¬ Near atBot (x₁ 0)) :
    ∃ l x, Near (𝓝 l) l₁ ∧ Near (𝓝 x) x₁ ∧ f.size l ≤ w ∧
      x ∈ closure D ∧ f.On i h l x := by
  obtain ⟨x, nx⟩ := G.near_of ho hn
  obtain ⟨l, small, nl⟩ := (f.compact_labels G.width_pos w).exists_near hl
  have sl : l ∈ f.labels := lt_of_le_of_lt small hw
  have dx := nx.closed isClosed_closure hd
  refine ⟨l, x, nl, nx, small, dx, ?_⟩
  refine (G.on_limit (G.subset dx) sl ?_).resolve_right fun he => ?_
  · exact (nl.prodMk nx).closed isClosed_closure (ho.mono fun h => subset_closure h)
  · have e : x 0 = f.clock i l.1 := by rw [he]; rfl
    have after := nx.closed (s := {x : V 4 | 0 ≤ h.sign * (x 0 - f.cut i h)})
      (isClosed_le continuous_const (by fun_prop)) hc
    change 0 ≤ h.sign * (x 0 - _) at after
    rw [e, ← neg_sub (f.cut i h), mul_neg] at after
    exact (G.cut_after i h sl).not_ge (neg_nonneg.mp after)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet
