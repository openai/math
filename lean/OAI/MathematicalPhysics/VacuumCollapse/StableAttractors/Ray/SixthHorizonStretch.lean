module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation

/-!
# Rescaled full tangent transfer

For a massless ray segment, we often consider the direction (projectivized)
flow. However for linear estimates it is natural instead to differentiate
the full flow and *then* rescale. Namely `stretch` is the full derivative
measured at both ends in coordinates rescaled to make the base momentum have
length one. It depends only on the direction and transforms the symplectic
form conformally. It induces the derivative of the direction flow modulo
radial vectors, and also captures the derivative of the log frequency factor.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open _root_.Filter Topology
variable {n : ℕ}

/-! ## Symplectic duality -/

/-- Identify phase space and its dual by the symplectic form. -/
def omegaDual (n : ℕ) : Phase n ≃L[ℝ] (Phase n →L[ℝ] ℝ) := /-impl-/
  let L := LinearEquiv.ofInjectiveOfFinrankEq (omegaForm (n := n)).flip
    (fun _ _ h => omega_ext (DFunLike.congr_fun h)) Subspace.dual_finrank_eq.symm
  (L.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

lemma omegaDual_apply (v w : Phase n) : omegaDual n v w = omega w v := /-impl-/ by rfl

/-- A duality estimate for a (conformally symplectic) pair of maps, using
bounds just on a subspace. Think `ker N` is Lagrangian; we only know
a bound `C` on `B` acting on this plane (or more precisely its symplectic
orthogonal). To estimate the norm `‖N (A v)‖`, pair `A v` against
a dual vector in that plane. -/
lemma omega_dual_bound (n : ℕ) :
    ∃ K > (0 : ℝ), ∀ (k C : ℝ), 0 ≤ C →
      ∀ (A B N : Phase n →L[ℝ] Phase n),
      (∀ v w, k * omega (A v) w = omega v (B w)) →
      (∀ w, (∀ v, N v = 0 → omega v w = 0) → ‖B w‖ ≤ C * ‖w‖) →
      ∀ v, k * ‖N (A v)‖ ≤ K * ‖N‖ * C * ‖v‖ := /-impl-/ by
  let E := (omegaDual n).toContinuousLinearMap
  let F := (omegaDual n).symm.toContinuousLinearMap
  obtain ⟨a, ha, ha'⟩ := E.bound
  obtain ⟨b, hb, hb'⟩ := F.bound
  refine ⟨a*b, mul_pos ha hb, ?_⟩
  intro k C hC A B N hω hB v
  obtain ⟨p, hp, hv⟩ := exists_dual_vector'' ℝ (N (A v))
  change p (N (A v)) = ‖N (A v)‖ at hv
  let w := F (p.comp N)
  have hw (x) : omega x w = p (N x) := by
    rw [← omegaDual_apply]
    exact DFunLike.congr_fun ((omegaDual n).apply_symm_apply _) x
  have hB := hB w (fun x hx => by rw [hw, hx, p.map_zero])
  have hw' : ‖w‖ ≤ b * ‖N‖ := by
    refine (hb' _).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    exact (p.opNorm_comp_le N).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  rw [← hv, ← hw, hω, ← omegaDual_apply]
  calc
    E (B w) v ≤ ‖E (B w) v‖ := le_abs_self _
    _ ≤ ‖E (B w)‖ * ‖v‖ := (E (B w)).le_opNorm v
    _ ≤ a * (C * (b * ‖N‖)) * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (ha' _).trans (mul_le_mul_of_nonneg_left
        (hB.trans (mul_le_mul_of_nonneg_left hw' hC)) ha.le)
    _ = _ := by ring

/-! ## The rescaled tangent cocycle -/

lemma continuous_dilL : Continuous (dilL (n := n)) := /-impl-/ by
  refine continuous_clm_apply.mpr fun v => ?_
  change Continuous (fun k : ℝ => (v.1, k • v.2))
  exact continuous_const.prodMk (continuous_id.smul continuous_const)

/-- Full tangent map rescaled by the initial and final frequencies. -/
@[expose] def stretch (G : X (n+1) → Mat (n+1)) (a b : ℝ) (z : Phase n) :
    Phase n →L[ℝ] Phase n :=
  (dilL (freq (flow G 0 a b z))⁻¹).comp
    ((fderiv ℝ (flow G 0 a b) z).comp (dilL (freq z)))

variable {G : X (n+1) → Mat (n+1)} {a b c : ℝ} {z : Phase n}

lemma stretch_apply (v : Phase n) :
    stretch G a b z v = dil (freq (flow G 0 a b z))⁻¹
      (fderiv ℝ (flow G 0 a b) z (dil (freq z) v)) := /-impl-/ by rfl

lemma stretch_self (hn : z.2 ≠ 0) (v : Phase n) : stretch G a a z v = v := /-impl-/ by
  rw [stretch_apply, flow_self, show flow G 0 a a = id from funext fun _ => flow_self,
    fderiv_id, ContinuousLinearMap.id_apply, ← dil_mul, inv_mul_cancel₀ (freq_pos.mpr hn).ne',
    dil_one]

namespace Flows

variable (h : Flows G 0 a b z)
include h

lemma dil_stretch (v : Phase n) :
    dil (freq (flow G 0 a b z)) (stretch G a b z v) =
      fderiv ℝ (flow G 0 a b) z (dil (freq z) v) := /-impl-/ by
  rw [stretch_apply, ← dil_mul, mul_inv_cancel₀ h.freq_pos.ne', dil_one]

lemma diff_dil {k : ℝ} (hk : 0 < k) (v : Phase n) :
    fderiv ℝ (flow G 0 a b) (dil k z) (dil k v) =
      dil k (fderiv ℝ (flow G 0 a b) z v) := /-impl-/
  fderiv_intertwines (dilEquiv hk.ne') (dilEquiv hk.ne')
    (g := flow G 0 a b) (h.eventually_fixed.mono fun _ h => h.flow_dil hk) v

lemma stretch_dil {k : ℝ} (hk : 0 < k) :
    stretch G a b (dil k z) = stretch G a b z := /-impl-/ by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [stretch_apply, h.flow_dil hk, freq_dil hk.le, freq_dil hk.le,
    dil_mul k, h.diff_dil hk, ← dil_mul,
    mul_inv_rev, inv_mul_cancel_right₀ hk.ne', stretch_apply]

lemma stretch_dir :
    stretch G a b (dir z) = stretch G a b z := /-impl-/
  h.stretch_dil (inv_pos.mpr h.freq_start)

lemma stretch_trans_full (hc : Flows G 0 b c (flow G 0 a b z)) (v : Phase n) :
    stretch G b c (flow G 0 a b z) (stretch G a b z v) = stretch G a c z v := /-impl-/ by
  have he : (fun q => flow G 0 b c (flow G 0 a b q)) =ᶠ[𝓝 z] flow G 0 a c := by
    filter_upwards [h.eventually_fixed,
      h.differentiableAt.continuousAt.eventually hc.eventually_fixed]
      with q h hc using h.flow_trans hc
  rw [stretch_apply, h.dil_stretch, h.flow_trans hc,
    ← fderiv_chain hc.differentiableAt h.differentiableAt, he.fderiv_eq, stretch_apply]

lemma stretch_trans (hc : Flows G 0 b c (dflow G a b z)) (v : Phase n) :
    stretch G b c (dflow G a b z) (stretch G a b z v) = stretch G a c z v := /-impl-/ by
  have hc' : Flows G 0 b c (flow G 0 a b z) := by
    simpa only [dflow, dil_dir] using hc.to_dil h.freq_pos
  rw [dflow, hc'.stretch_dir, h.stretch_trans_full hc']

lemma stretch_symm (v : Phase n) :
    stretch G b a (dflow G a b z) (stretch G a b z v) = v := /-impl-/ by
  rw [h.stretch_trans h.dsymm, stretch_self h.ne_start]

lemma stretch_back (v : Phase n) :
    stretch G a b z (stretch G b a (dflow G a b z) v) = v := /-impl-/ by
  simpa only [h.dflow_symm, h.stretch_dir] using h.dsymm.stretch_symm v

lemma stretch_radial :
    stretch G a b z (0, (dir z).2) = (0, (dflow G a b z).2) := /-impl-/ by
  have he := congrArg Prod.snd (dil_dir z)
  have hr : dil (freq z) (0, (dir z).2) = (0, z.2) :=
    Prod.ext rfl he
  rw [stretch_apply, hr, h.radial]
  rfl

lemma stretch_omega (v w : Phase n) :
    factor G a b z * omega (stretch G a b z v) (stretch G a b z w) = omega v w := /-impl-/ by
  apply mul_left_cancel₀ h.freq_start.ne'
  rw [factor, ← mul_assoc, mul_div_cancel₀ _ h.freq_start.ne', ← omega_dil,
    h.dil_stretch, h.dil_stretch, h.symplectic, omega_dil]

lemma stretch_adjoint (v w : Phase n) :
    factor G a b z * omega (stretch G a b z v) w =
      omega v (stretch G b a (dflow G a b z) w) := /-impl-/ by
  simpa only [h.stretch_back] using h.stretch_omega v
    (stretch G b a (dflow G a b z) w)

end Flows

/-! ## Direction and log frequency -/

lemma fderiv_dir_scaled (hn : z.2 ≠ 0) (v : Phase n) :
    fderiv ℝ dir (dir z) (dil (freq z)⁻¹ v) = fderiv ℝ dir z v := /-impl-/
  fderiv_dir_dil (inv_pos.mpr (freq_pos.mpr hn)) z v

lemma diff_log_freq (hn : z.2 ≠ 0) : DifferentiableAt ℝ (fun y => Real.log (freq y)) z := /-impl-/
  ((freq_reg hn).lower le_top).diff1.log (freq_pos.mpr hn).ne'

lemma fderiv_log_freq (hn : z.2 ≠ 0) (v : Phase n) :
    fderiv ℝ (fun y => Real.log (freq y)) z v =
      (dir z).2 ⬝ᵥ (dil (freq z)⁻¹ v).2 := /-impl-/ by
  have hd := ((freq_reg hn).lower le_top).diff1
  have hf : fderiv ℝ freq z v = z.2 ⬝ᵥ v.2 / freq z := by
    have hf := fderiv_len_comp differentiableAt_snd hn v
    rw [fderiv_snd] at hf
    exact hf
  rw [(hd.hasFDerivAt.log (freq_pos.mpr hn).ne').fderiv_apply,
    smul_apply, hf]
  simp only [dir, dil, smul_dotProduct, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

namespace Flows

variable (h : Flows G 0 a b z)
include h

/-- Read the full variation, including endpoint times, in rescaled
coordinates. `x, y` are base directions at start, end. `v₀, w` are the
phase variations at start and end, rescaled like the basepoints (so they
need **not** be tangent to the direction sphere). -/
lemma stretch_all (δa δb : ℝ) (v : Phase n) :
    let x := dir z
    let y := dflow G a b z
    let v₀ := dil (freq z)⁻¹ v
    let w := δb • rhs G 0 b y + stretch G a b z (v₀ - δa • rhs G 0 a x)
    fderiv ℝ (fun p => dflow G p.1 p.2.1 p.2.2) (a, b, z) (δa, δb, v) =
      fderiv ℝ dir y w ∧
    fderiv ℝ (fun p => Real.log (factor G p.1 p.2.1 p.2.2)) (a, b, z) (δa, δb, v) =
      y.2 ⬝ᵥ w.2 - x.2 ⬝ᵥ v₀.2 := /-impl-/ by
  intro x y v₀ w
  let F (p : ℝ × ℝ × Phase n) := flow G 0 p.1 p.2.1 p.2.2
  let p := (a, b, z)
  let u := (δa, δb, v)
  have hf : DifferentiableAt ℝ F p := h.reg.diff1
  have hw : dil (freq (F p))⁻¹ (fderiv ℝ F p u) = w := by
    have hx : dilL (freq z) (v₀ - δa • rhs G 0 a x) = v - δa • rhs G 0 a z := by
      rw [map_sub, map_smul, dilL_apply, dilL_apply, ← rhs_dil G h.freq_start,
        dil_dir z, ← dil_mul, mul_inv_cancel₀ h.freq_start.ne', dil_one]
    dsimp only [w, stretch, F, p, u]
    rw [h.fderiv_all, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx,
      ← dilL_apply, map_add, map_smul, dilL_apply _ (rhs ..),
      ← rhs_dil G (inv_pos.mpr h.freq_pos)]
    rfl
  constructor
  · have hd : DifferentiableAt ℝ dir (F p) := diff_dir h.ne_flow
    rw [← hw, show y = dir (F p) from rfl, fderiv_dir_scaled h.ne_flow]
    exact fderiv_chain hd hf u
  · let L (q : Phase n) := Real.log (freq q)
    have hd : DifferentiableAt ℝ L (F p) := diff_log_freq h.ne_flow
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
    have hd' : DifferentiableAt ℝ L p.2.2 := diff_log_freq h.ne_start
    have hj := (hd.hasFDerivAt.comp p hf.hasFDerivAt).sub (hd'.hasFDerivAt.comp p hs.snd)
    have he : (fun q => Real.log (factor G q.1 q.2.1 q.2.2)) =ᶠ[𝓝 p]
        (L ∘ F - fun q => L q.2.2) :=
      h.eventually.mono fun _ h => Real.log_div h.freq_pos.ne' h.freq_start.ne'
    rw [(hj.congr_of_eventuallyEq he).fderiv_apply]
    change fderiv ℝ L (F p) (fderiv ℝ F p u) - fderiv ℝ L z v = _
    rw [fderiv_log_freq (z := F p) h.ne_flow, fderiv_log_freq h.ne_start, hw]
    rfl

lemma log_factor_reg :
    CAt 1 (fun p => Real.log (factor G p.1 p.2.1 p.2.2)) (a, b, z) := /-impl-/
  h.factor_reg.log h.factor_pos.ne'

lemma stretch_unit (hf : freq z = 1) (v : Phase n) :
    let y := dflow G a b z
    let w := stretch G a b z v
    fderiv ℝ (dflow G a b) z v = fderiv ℝ dir y w ∧
    fderiv ℝ (fun q => Real.log (factor G a b q)) z v =
      y.2 ⬝ᵥ w.2 - z.2 ⬝ᵥ v.2 := /-impl-/ by
  have hw := h.stretch_all 0 0 v
  simp only [hf, dir_of_freq hf, inv_one, dil_one, zero_smul, zero_add, sub_zero] at hw
  exact ⟨(fderiv_right h.dreg.right.diff1 v).trans
      ((fderiv_right h.dreg.diff1 (0, v)).trans hw.1),
    (fderiv_right h.log_factor_reg.right.diff1 v).trans
      ((fderiv_right h.log_factor_reg.diff1 (0, v)).trans hw.2)⟩

lemma stretch_cont :
    ContinuousAt (fun p => stretch G p.1 p.2.1 p.2.2) (a, b, z) := /-impl-/ by
  have hf : CAt 1 (fun p => flow G 0 p.1.1 p.1.2 p.2) ((a, b), z) :=
    h.reg.comp (f := fun p => (p.1.1, p.1.2, p.2)) ((a, b), z) (by fun_prop)
  have hc : Continuous (freq (n := n)) := continuous_len.comp continuous_snd
  unfold stretch
  apply ContinuousAt.clm_comp
  · have hh := (hc.continuousAt.comp h.reg.continuousAt).inv₀ h.freq_pos.ne'
    exact continuous_dilL.continuousAt.comp hh
  apply ContinuousAt.clm_comp
  · exact (hf.fderiv_snd (l := 0) (by decide)).continuousAt.comp
      (x := (a, b, z)) (f := fun p => ((p.1, p.2.1), p.2.2)) (by fun_prop)
  · have hs : ContinuousAt (fun p => p.2.2) (a, b, z) := by fun_prop
    have hh := hc.continuousAt.comp hs
    exact continuous_dilL.continuousAt.comp hh

end Flows

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
