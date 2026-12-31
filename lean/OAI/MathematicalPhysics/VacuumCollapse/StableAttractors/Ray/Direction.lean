module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.Deriv.Shift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation

-- internal

/-!
# Dilation symmetry, direction flow and frequency cocycle

For null rays dilation of momenta commutes with evolution; a ray decomposes into unit
direction and frequency. Direction flow (position and normalized momentum) satisfies
its own ODE. The remaining scale factor is a cocycle, with log-rate depending only on
direction. The vector fields are defined on ambient phase space, and derivatives below
use no coordinates on the unit sphere.

We also differentiate through the ODE in *all three variables*, both times included.
For a C² metric we have first regularity and want a mixed second derivative with end time;
we commute this low-regularity variation by shifting end time by the auxiliary ODE time.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions
open scoped Est

open _root_.Function Set _root_.Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

/-! ## Dilation symmetry -/

section

variable {a : ℝ}

lemma H_dil_mass (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (ha : 0 ≤ a) (t : ℝ) (z : Phase n) :
    H G (a^2 • μ) t (dil a z) = a * H G μ t z := /-impl-/
  ham_dil _ _ ha z.2

lemma H_dil (G : X (n+1) → Mat (n+1)) (ha : 0 ≤ a) (t : ℝ) (z : Phase n) :
    H G 0 t (dil a z) = a * H G 0 t z := /-impl-/ by
  simpa using H_dil_mass G 0 ha t z

lemma omega_dil (a : ℝ) (z w : Phase n) : omega (dil a z) (dil a w) = a * omega z w := /-impl-/ by
  simp [omega, dil, taut, smul_dotProduct, mul_sub]

/- These hold even for nonsmooth metrics since dilation is invertible. -/

lemma rhs_dil_mass (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (ha : 0 < a) (t : ℝ) (z : Phase n) :
    rhs G (a^2 • μ) t (dil a z) = dil a (rhs G μ t z) := /-impl-/ by
  apply omega_ext
  intro v
  obtain ⟨w, rfl⟩ := (dilEquiv ha.ne').surjective v
  change omega (dil a w) _ = omega (dil a w) _
  unfold rhs
  rw [omega_dil, omega_hamil, omega_hamil]
  exact fderiv_rescale (x := z) (f := H G μ t) (g := H G (a^2 • μ) t) (c := a)
    (dilEquiv ha.ne') (Eventually.of_forall (H_dil_mass G μ ha.le t)) w

lemma rhs_dil (G : X (n+1) → Mat (n+1)) (ha : 0 < a) (t : ℝ) (z : Phase n) :
    rhs G 0 t (dil a z) = dil a (rhs G 0 t z) := /-impl-/ by
  simpa using rhs_dil_mass G 0 ha t z

lemma rate_dil (G : X (n+1) → Mat (n+1)) (ha : 0 < a) (t : ℝ) (z : Phase n) :
    rate G t (dil a z) = rate G t z := /-impl-/ by
  unfold rate
  rw [rhs_dil G ha, freq_dil ha.le]
  simp only [dil, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

lemma Good.dil_mass (h : Good G μ t z) (ha : 0 < a) :
    Good G (a^2 • μ) t (dil a z) := /-impl-/ by
  refine ⟨h.metric, h.mass.const_smul (a^2), ?_⟩
  change 0 < radicand (G (event t z)) (a^2 * μ (event t z)) (a • z.2)
  rw [radicand_dil]
  exact mul_pos (by positivity) h.rad

lemma Good.to_dil (h : Good G 0 t z) (ha : 0 < a) : Good G 0 t (Ray.dil a z) := /-impl-/ by
  simpa using h.dil_mass ha

-- begin internal

private lemma Sol.dil_mass {y : ℝ → Phase n} {I : Set ℝ} (h : Sol G μ y I) (ha : 0 < a) :
    Sol G (a^2 • μ) (fun t => dil a (y t)) I := by
  refine ⟨fun t ht => (h.good t ht).dil_mass ha, fun t ht => ?_⟩
  rw [rhs_dil_mass G μ ha]
  exact (dilL a).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)

-- end internal

lemma Flows.dil_mass (h : Flows G μ s t z) (ha : 0 < a) :
    Flows G (a^2 • μ) s t (dil a z) := /-impl-/ by
  obtain ⟨y, d, rfl⟩ := h
  exact (d.dil_mass ha).flows

lemma Flows.flow_dil_mass (h : Flows G μ s t z) (ha : 0 < a) :
    flow G (a^2 • μ) s t (dil a z) = dil a (flow G μ s t z) := /-impl-/ by
  simpa using (h.sol.dil_mass ha).flow_eq

lemma Flows.to_dil (h : Flows G 0 s t z) (ha : 0 < a) : Flows G 0 s t (dil a z) := /-impl-/ by
  simpa using h.dil_mass ha

lemma Flows.flow_dil (h : Flows G 0 s t z) (ha : 0 < a) :
    flow G 0 s t (dil a z) = dil a (flow G 0 s t z) := /-impl-/ by
  simpa using h.flow_dil_mass ha

lemma Flows.to_dir (h : Flows G 0 s t z) : Flows G 0 s t (dir z) := /-impl-/
  h.to_dil (inv_pos.mpr (freq_pos.mpr h.start.snd_ne))

lemma Flows.dflow_dil (h : Flows G 0 s t z) (ha : 0 < a) :
    dflow G s t (dil a z) = dflow G s t z := /-impl-/ by
  unfold dflow
  rw [h.flow_dil ha, dir_dil ha]

lemma Flows.factor_dil (h : Flows G 0 s t z) (ha : 0 < a) :
    factor G s t (dil a z) = factor G s t z := /-impl-/ by
  unfold factor
  rw [h.flow_dil ha, freq_dil ha.le, freq_dil ha.le, mul_div_mul_left _ _ ha.ne']

lemma Flows.dflow_dir (h : Flows G 0 s t z) :
    dflow G s t (dir z) = dflow G s t z := /-impl-/
  h.dflow_dil (inv_pos.mpr (freq_pos.mpr h.start.snd_ne))

lemma Flows.factor_dir (h : Flows G 0 s t z) :
    factor G s t (dir z) = factor G s t z := /-impl-/
  h.factor_dil (inv_pos.mpr (freq_pos.mpr h.start.snd_ne))

end

/-! ## Direction flow and frequency factor -/

/-- Right-hand side at unit frequency, keeping frequency fixed.
Applies also on any other nonzero constant-frequency surface. -/
def drhs (G : X (n+1) → Mat (n+1)) (t : ℝ) (z : Phase n) : Phase n :=
  rhs G 0 t z - rate G t z • ((0, z.2) : Phase n)

lemma drhs_dil (G : X (n+1) → Mat (n+1)) {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Phase n) :
    drhs G t (dil a z) = dil a (drhs G t z) := /-impl-/ by
  unfold drhs
  rw [rhs_dil G ha, rate_dil G ha]
  simp [dil, smul_sub, smul_comm a]

-- begin internal

private lemma rhs_null_reg {k : ℕ∞} (hg : TemporalAt (k+1) G (event t z)) (hz : z.2 ≠ 0) :
    CAt k (fun q => rhs G 0 q.1 q.2) (t, z) :=
  rhs_reg hg.temporal ((radicand_zero_pos hg.temporal).mpr hz) hg.smooth contDiffAt_const

-- end internal

lemma rate_reg {k : ℕ∞} (hg : TemporalAt (k+1) G (event t z)) (hz : z.2 ≠ 0) :
    CAt k (uncurry (rate G)) (t, z) := /-impl-/ by
  unfold uncurry rate
  est [rhs_null_reg hg hz, freq_reg hz]
  exact pow_ne_zero _ (freq_pos.mpr hz).ne'

lemma drhs_reg {k : ℕ∞} (hg : TemporalAt (k+1) G (event t z)) (hz : z.2 ≠ 0) :
    CAt k (uncurry (drhs G)) (t, z) := /-impl-/ by
  have h := rate_reg hg hz
  unfold uncurry at h
  unfold uncurry drhs
  est [rhs_null_reg hg hz]

lemma dflow_self : dflow G s s z = dir z := /-impl-/ by
  simp [dflow]

lemma factor_self (hz : z.2 ≠ 0) : factor G s s z = 1 := /-impl-/ by
  simp [factor, (freq_pos.mpr hz).ne']

section

variable (h : Flows G 0 s t z)
include h

lemma Flows.freq_pos : 0 < freq (flow G 0 s t z) := /-impl-/
  Ray.freq_pos.mpr h.good.snd_ne

lemma Flows.freq_start : 0 < freq z := /-impl-/
  Ray.freq_pos.mpr h.start.snd_ne

lemma Flows.factor_pos : 0 < factor G s t z := /-impl-/
  div_pos h.freq_pos h.freq_start

lemma Flows.freq_flow : freq (flow G 0 s t z) = factor G s t z * freq z := /-impl-/
  (div_mul_cancel₀ _ h.freq_start.ne').symm

lemma Flows.freq_dflow : freq (dflow G s t z) = 1 := /-impl-/
  freq_dir h.good.snd_ne

lemma Flows.dgood : Good G 0 t (dflow G s t z) := /-impl-/
  h.good.to_dil (inv_pos.mpr h.freq_pos)

lemma Flows.flow_eq_dil :
    flow G 0 s t z = dil (factor G s t z * freq z) (dflow G s t z) := /-impl-/ by
  rw [← h.freq_flow, dflow, dil_dir]

lemma Flows.flow_dir : flow G 0 s t (dir z) = dil (factor G s t z) (dflow G s t z) := /-impl-/ by
  rw [h.to_dir.flow_eq_dil, h.factor_dir, h.dflow_dir, freq_dir h.start.snd_ne, mul_one]

lemma Flows.dsymm : Flows G 0 t s (dflow G s t z) := /-impl-/
  h.symm.to_dir

lemma Flows.dflow_symm : dflow G t s (dflow G s t z) = dir z := /-impl-/ by
  change dflow G t s (dir _) = _
  rw [h.symm.dflow_dir, dflow, h.flow_symm]

lemma Flows.factor_symm : factor G t s (dflow G s t z) = (factor G s t z)⁻¹ := /-impl-/ by
  change factor G t s (dir _) = _
  rw [h.symm.factor_dir]
  unfold factor
  rw [h.flow_symm, inv_div]

lemma Flows.dtrans (g : Flows G 0 t u (dflow G s t z)) : Flows G 0 s u z := /-impl-/ by
  apply h.trans
  simpa [dflow, dil_dir] using g.to_dil h.freq_pos

lemma Flows.dflow_trans (g : Flows G 0 t u (dflow G s t z)) :
    dflow G t u (dflow G s t z) = dflow G s u z := /-impl-/ by
  change dflow G t u (dir _) = _
  rw [(h.change (h.dtrans g)).dflow_dir]
  unfold dflow
  rw [h.flow_change (h.dtrans g)]

lemma Flows.factor_trans (g : Flows G 0 t u (dflow G s t z)) :
    factor G t u (dflow G s t z) * factor G s t z = factor G s u z := /-impl-/ by
  change factor G t u (dir _) * _ = _
  rw [(h.change (h.dtrans g)).factor_dir]
  unfold factor
  rw [h.flow_change (h.dtrans g)]
  field_simp [h.freq_pos.ne']

lemma Flows.dchange (g : Flows G 0 s u z) : Flows G 0 t u (dflow G s t z) := /-impl-/
  (h.change g).to_dir

lemma Flows.dflow_change (g : Flows G 0 s u z) :
    dflow G t u (dflow G s t z) = dflow G s u z := /-impl-/
  h.dflow_trans (h.dchange g)

lemma Flows.factor_change (g : Flows G 0 s u z) :
    factor G t u (dflow G s t z) * factor G s t z = factor G s u z := /-impl-/
  h.factor_trans (h.dchange g)

/-! ## Derivatives -/

lemma Flows.dreg_of {k : ℕ∞}
    (hg : ∀ u ∈ uIcc s t, CAt (k+1) G (event u (flow G 0 s u z))) :
    CAt k (fun q => dflow G q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/ by
  unfold dflow
  est [h.reg_of hg (fun _ _ => contDiffAt_const), dir_reg h.good.snd_ne]

lemma Flows.factor_reg_of {k : ℕ∞}
    (hg : ∀ u ∈ uIcc s t, CAt (k+1) G (event u (flow G 0 s u z))) :
    CAt k (fun q => factor G q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/ by
  unfold factor
  est [h.reg_of hg (fun _ _ => contDiffAt_const), freq_reg h.good.snd_ne, freq_reg h.start.snd_ne]
  exact h.freq_start.ne'

lemma Flows.dreg : CAt 1 (fun q => dflow G q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.dreg_of fun _ hu => (h.mono hu).good.metric.smooth

lemma Flows.factor_reg : CAt 1 (fun q => factor G q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.factor_reg_of fun _ hu => (h.mono hu).good.metric.smooth

omit h in
lemma fderiv_dir (hz : z.2 ≠ 0) (w : Phase n) :
    fderiv ℝ dir z w = dil (freq z)⁻¹ (w -
      ((z.2 ⬝ᵥ w.2) / freq z ^ 2) • ((0, z.2) : Phase n)) := /-impl-/ by
  have d : Moves freq z w (freq z) ((z.2 ⬝ᵥ w.2) / freq z) := by unfold freq; est
  have hf := (freq_pos.mpr hz).ne'
  have e := (Moves.id z w).fst.pair ((d.inv hf).smul (Moves.id z w).snd)
  refine e.velocity.trans ?_
  refine Prod.ext (by simp [dil]) ?_
  simp only [dil, Prod.snd_sub, Prod.smul_mk]
  module

lemma Flows.deriv_freq :
    HasDerivAt (fun r => freq (flow G 0 s r z))
      (rate G t (flow G 0 s t z) * freq (flow G 0 s t z)) t := /-impl-/ by
  have d := ((Moves.of_deriv h.hasDerivAt).snd.len h.good.snd_ne).to_deriv
  unfold rate
  rw [sq, ← div_div, div_mul_cancel₀ _ h.freq_pos.ne']
  exact d

lemma Flows.deriv_dflow :
    HasDerivAt (fun r => dflow G s r z) (drhs G t (dflow G s t z)) t := /-impl-/ by
  have d := ((Moves.of_deriv h.hasDerivAt).trans
    (Moves.of_diff ((dir_reg h.good.snd_ne).diff le_top))).to_deriv
  rw [fderiv_dir h.good.snd_ne] at d
  unfold dflow dir
  rw [drhs_dil G (inv_pos.mpr h.freq_pos)]
  exact d

lemma Flows.deriv_factor :
    HasDerivAt (fun r => factor G s r z) (rate G t (dflow G s t z) * factor G s t z) t := /-impl-/ by
  unfold factor dflow dir
  rw [rate_dil G (inv_pos.mpr h.freq_pos), ← mul_div_assoc]
  exact h.deriv_freq.div_const _

lemma Flows.deriv_logFactor :
    HasDerivAt (fun r => Real.log (factor G s r z)) (rate G t (dflow G s t z)) t := /-impl-/ by
  simpa [mul_div_cancel_right₀ _ h.factor_pos.ne'] using h.deriv_factor.log h.factor_pos.ne'

lemma Flows.deriv_logFreq :
    HasDerivAt (fun r => Real.log (freq (flow G 0 s r z))) (rate G t (flow G 0 s t z)) t := /-impl-/ by
  simpa [mul_div_cancel_right₀ _ h.freq_pos.ne'] using h.deriv_freq.log h.freq_pos.ne'

end

/-! ## Identifying the flow -/

lemma primitive {f : ℝ → ℝ} (h : ContinuousOn f (uIcc s t)) :
    ∃ g : ℝ → ℝ, (∀ u ∈ uIcc s t, HasDerivWithinAt g (f u) (uIcc s t) u) ∧ g s = 0 := /-impl-/
  ⟨_, fun _ hu => h.integral_hasDerivWithinAt ordConnected_uIcc left_mem_uIcc hu, by simp⟩

/-- Segment modulo radial drift. -/
lemma flows_of_radial {y : ℝ → Phase n} {a : ℝ → ℝ}
    (hg : ∀ u ∈ uIcc s t, Good G 0 u (y u)) (hc : ContinuousOn a (uIcc s t))
    (hd : ∀ u ∈ uIcc s t, HasDerivWithinAt y (rhs G 0 u (y u) -
      a u • ((0, (y u).2) : Phase n)) (uIcc s t) u) :
    Flows G 0 s t (y s) ∧ dflow G s t (y s) = dir (y t) := /-impl-/ by
  obtain ⟨b, db, hb⟩ := primitive hc
  let k u := Real.exp (b u)
  have kp (u) : 0 < k u := Real.exp_pos _
  have d : Sol G 0 (fun u => dil (k u) (y u)) (uIcc s t) := by
    refine ⟨fun u hu => (hg u hu).to_dil (kp u), fun u hu => ?_⟩
    have dk : HasDerivWithinAt k (k u * a u) (uIcc s t) u := (db u hu).exp
    rw [rhs_dil G (kp u)]
    unfold dil
    open scoped PathEst in est [hd u hu]
    simp [smul_sub, smul_smul]
  have h : dil (k s) (y s) = y s := by simp [k, hb, dil_one]
  rw [← h]
  exact ⟨d.flows, by rw [dflow, d.flow_eq, dir_dil (kp t)]⟩

lemma dflow_eq {y : ℝ → Phase n} (hg : ∀ u ∈ uIcc s t, Good G 0 u (y u))
    (hd : ∀ u ∈ uIcc s t, HasDerivWithinAt y (drhs G u (y u)) (uIcc s t) u)
    (hs : freq (y s) = 1) :
    Flows G 0 s t (y s) ∧ dflow G s t (y s) = y t := /-impl-/ by
  have hc : ContinuousOn (fun u => rate G u (y u)) (uIcc s t) := by
    intro u hu
    have d := (rate_reg (k := 1) (hg u hu).metric (hg u hu).snd_ne).continuousAt.tendsto.comp
      (continuousWithinAt_id.prodMk (hd u hu).continuousWithinAt)
    exact d
  have f := (flows_of_radial hg hc hd).1
  have d : Ode.Sol (drhs G) y (uIcc s t) := fun u hu =>
    ⟨Ode.regular_of_contDiffAt (drhs_reg (k := 1) (hg u hu).metric (hg u hu).snd_ne)
      (by simp), hd u hu⟩
  have e := d.unique' (z := fun u => dflow G s u (y s))
    (fun u hu => (f.mono hu).deriv_dflow.hasDerivWithinAt)
    ordConnected_uIcc left_mem_uIcc (by rw [dflow_self, dir_of_freq hs])
  exact ⟨f, (e right_mem_uIcc).symm⟩

/-! ## Direction segments -/

variable {D : Set (X (n+1))}

lemma Segment.to_dil (h : Segment G s t z D) {a : ℝ} (ha : 0 < a) :
    Segment G s t (dil a z) D := /-impl-/ by
  refine ⟨h.flows.to_dil ha, fun u hu => ?_⟩
  rw [(h.flows.mono hu).flow_dil ha]
  exact h.stays u hu

lemma Segment.to_dir (h : Segment G s t z D) : Segment G s t (dir z) D := /-impl-/
  h.to_dil (inv_pos.mpr h.flows.freq_start)

lemma Segment.dsymm (h : Segment G s t z D) : Segment G t s (dflow G s t z) D := /-impl-/
  h.symm.to_dir

lemma Segment.dtrans (h : Segment G s t z D) (g : Segment G t u (dflow G s t z) D) :
    Segment G s u z D := /-impl-/ by
  apply h.trans
  simpa [dflow, dil_dir] using g.to_dil h.flows.freq_pos

lemma Segment.dchange (h : Segment G s t z D) (g : Segment G s u z D) :
    Segment G t u (dflow G s t z) D := /-impl-/
  (h.change g).to_dir

/-! ## Joint derivative evolution -/

-- begin internal

private lemma commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ × ℝ × Phase n → E}
    (hf : CAt 1 f (s, t, z)) (hg : CAt 1 g (s, t, z))
    (hd : ∀ᶠ q in 𝓝 (s, t, z), HasDerivAt (fun r => f (q.1, r, q.2.2)) (g q) q.2.1)
    (w : ℝ × ℝ × Phase n) :
    HasDerivAt (fun u => fderiv ℝ f (s, u, z) w) (fderiv ℝ g (s, t, z) w) t := by
  have d : CAt 1 (fun q => q.2 + (0, q.1, 0)) (t, s, (0 : ℝ), z) := by est
  have j (a : ℝ × ℝ × Phase n → E) (h : CAt 1 a (s, t, z)) :
      Joint 1 (fun r q => a (q + (0, r, 0))) t (s, 0, z) := by
    apply joint_of_contDiffAt
    exact CAt.chain (g := a) (by simpa [Prod.mk_add_mk]) d
  have e := Ode.hasDerivAt_fderiv (j f hf) (j g hg) (by
    filter_upwards [d.continuousAt.eventually (p := fun q =>
      HasDerivAt (fun r => f (q.1, r, q.2.2)) (g q) q.2.1) (by simpa [Prod.mk_add_mk])] with q hq
    exact hq.comp_const_add q.2.2.1 q.1)
  simp only [fderiv_comp_add_right, Prod.mk_add_mk, add_zero, zero_add] at e
  simpa using e.clm_apply (hasDerivAt_const t w)

private lemma Flows.derd (h : Flows G 0 s t z)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ × ℝ × Phase n → E} {g : ℝ × Phase n → E}
    (hf : CAt 1 f (s, t, z)) (hg : CAt 1 g (t, dflow G s t z))
    (hd : ∀ r u y, Flows G 0 r u y →
      HasDerivAt (fun v => f (r, v, y)) (g (u, dflow G r u y)) u)
    (w : ℝ × ℝ × Phase n) :
    HasDerivAt (fun u => fderiv ℝ f (s, u, z) w)
      (fderiv ℝ g (t, dflow G s t z)
        (w.2.1, fderiv ℝ (fun q => dflow G q.1 q.2.1 q.2.2) (s, t, z) w)) t := by
  have k := ((variation (fun q => q.2.1) (s, t, z) w).pair (Moves.of_diff h.dreg.diff1)).trans
    (Moves.of_diff hg.diff1)
  rw [← k.velocity]
  refine commute hf ?_ (h.eventually.mono fun _ hq => hd _ _ _ hq) w
  est [h.dreg]

-- end internal

lemma Flows.derd_dflow (h : Flows G 0 s t z) (w : ℝ × ℝ × Phase n) :
    let F (q : ℝ × ℝ × Phase n) := dflow G q.1 q.2.1 q.2.2
    HasDerivAt (fun u => fderiv ℝ F (s, u, z) w)
      (fderiv ℝ (uncurry (drhs G)) (t, dflow G s t z)
        (w.2.1, fderiv ℝ F (s, t, z) w)) t := /-impl-/
  h.derd h.dreg (drhs_reg h.dgood.metric h.dgood.snd_ne) (fun _ _ _ => Flows.deriv_dflow) w

lemma Flows.derd_logFactor (h : Flows G 0 s t z) (w : ℝ × ℝ × Phase n) :
    let F (q : ℝ × ℝ × Phase n) := dflow G q.1 q.2.1 q.2.2
    let L (q : ℝ × ℝ × Phase n) := Real.log (factor G q.1 q.2.1 q.2.2)
    HasDerivAt (fun u => fderiv ℝ L (s, u, z) w)
      (fderiv ℝ (uncurry (rate G)) (t, dflow G s t z)
        (w.2.1, fderiv ℝ F (s, t, z) w)) t := /-impl-/
  h.derd (h.factor_reg.log h.factor_pos.ne') (rate_reg h.dgood.metric h.dgood.snd_ne)
    (fun _ _ _ => Flows.deriv_logFactor) w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
