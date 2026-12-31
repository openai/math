module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Input
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll

/-!
# Cutoff from physical space to the torus

`rim` gives periodic tests or coefficients in regularity classes
`Cl`, `Joint` (with time), `Cycle` (periodic in time). Used to compare
the physical model to Fourier-side evolution (`Affine`), test the model
(`Recurrence`), and to test regularity of seam data (`Readback`).

`look` pairs this cutoff with a distribution; the cutoff is the
`cuff` in `Lab`, identically 1 on a band and supported in a collar.
Occasionally we need a wider cap (`Capped`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open MeasureTheory Torus
open scoped Matrix.Norms.Elementwise Accelerate

/-! ## Periodic regularity -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ∞}

/-- Periodic C^k function. -/
structure Cl (k : ℕ∞) (f : X 3 → E) : Prop where
  reg (x) : CAt k f x
  per : Per f

namespace Cl

variable {f : X 3 → E}

lemma lower (h : Cl k f) (hle : l ≤ k) : Cl l f :=
  ⟨fun x => (h.reg x).lower hle, h.per⟩

lemma cont (h : Cl k f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.reg x).continuousAt

lemma cd (h : Cl k f) : ContDiff ℝ k f :=
  contDiff_iff_contDiffAt.mpr h.reg

lemma diff (h : Cl 1 f) (x) : DifferentiableAt ℝ f x := (h.reg x).diff1

lemma pd (h : Cl (k+1) f) (i) : Cl k (pd i f) :=
  ⟨fun x => (h.reg x).pd i le_rfl, h.per.pd _⟩

lemma eval {ι : Type} [Fintype ι] {u : X 3 → ι → E} (h : Cl k u) (i) :
    Cl k (fun x => u x i) where
  reg x := contDiffAt_pi.mp (h.reg x) i
  per := h.per.comp (· i)

variable {a : X 3 → ℝ}

lemma complex (h : Cl k a) : Cl k (fun x => (a x : ℂ)) :=
  ⟨fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.reg x),
    h.per.comp _⟩

lemma has {m : ℕ} (h : Cl m a) : (tor 3).Has m (fcr a) := by
  obtain ⟨_, hb⟩ := h.complex.per.cBd (k := m) (by simpa using h.complex.cd)
  exact (CBdD.of_fc h.complex.per hb).has

lemma has_coeff {m : ℕ} {ψ : Probe} (h : Cl m ψ) : HH.Has m (coeff ψ) :=
  (HScale.bd_pi_finite fun i => (h.eval i).has.bd).has

lemma coeff₁ {ψ : Probe} (h : Cl 1 ψ) : HH.Has (- -1) (coeff ψ) := by
  simpa using (has_coeff (m := 1) h)

lemma coeff₂ {ψ : Probe} (h : Cl 2 ψ) : HH.Has 2 (coeff ψ) := by
  simpa using (has_coeff (m := 2) h)

lemma fcr_pd (h : Cl 1 a) (i) :
    fcr (StableAttractors.pd i a) = dp i (fcr a) :=
  fcr_pd_real h.per h.cd i

end Cl
end

lemma TorTest.cl {ψ} (h : TorTest ψ) : Cl 60 ψ :=
  ⟨fun x => h.reg x trivial, h.per⟩

lemma fcr_sum {ι : Type} [Fintype ι] {a : ι → X 3 → ℝ}
    (ha : ∀ i, Continuous (a i)) :
    fcr (fun x => ∑ i, a i x) = ∑ i, fcr (a i) := by
  simp only [fcr, Complex.ofReal_sum]
  exact fc_sum _ fun i _ => integrable_μ (Complex.continuous_ofReal.comp (ha i))

lemma fcr_add {a b : X 3 → ℝ} (ha : Continuous a) (hb : Continuous b) :
    fcr (a+b) = fcr a + fcr b := by
  simp only [fcr, Pi.add_apply, Complex.ofReal_add]
  exact fc_add (integrable_μ (Complex.continuous_ofReal.comp ha))
    (integrable_μ (Complex.continuous_ofReal.comp hb))

lemma coeff_add {φ ψ : Probe} (ha : Continuous φ) (hb : Continuous ψ) :
    coeff (φ+ψ) = coeff φ + coeff ψ :=
  funext fun i => fcr_add (continuous_pi_iff.mp ha i) (continuous_pi_iff.mp hb i)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Joint (k : ℕ∞) (f : ℝ → X 3 → E) : Prop where
  reg (p) : CAt k (Function.uncurry f) p
  per (t) : Per (f t)

lemma Joint.cl {k : ℕ∞} {f : ℝ → X 3 → E} (h : Joint k f) (t) : Cl k (f t) :=
  ⟨fun x => (h.reg (t, x)).right, h.per t⟩

/-- Periodic C^k coefficient (space and time). -/
structure Cycle (L : ℝ) (k : ℕ∞) (f : ℝ → X 3 → E) : Prop extends Joint k f where
  time : Function.Periodic f L

end

/-! ## Cutoff -/

section

open Lab

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}

/-- Apply the physical cutoff and periodicize. -/
def rim (f : X 3 → E) : X 3 → E := roll (fun x => cuff x • f x)

lemma rim_per (f : X 3 → E) : Per (rim f) := per_roll _

lemma cuff_support (f : X 3 → E) : Function.support (fun x => cuff x • f x) ⊆ Collar :=
  fun x hx => by
    by_contra h
    exact hx (show cuff x • f x = 0 by rw [cuff_zero h, zero_smul])

lemma rim_cube (f : X 3 → E) {x} (hx : x ∈ cube 3) : rim f x = cuff x • f x :=
  roll_eqOn_cube ((cuff_support f).trans (collar_ball.trans into_cube)) hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma per_ext {f g : X 3 → E} (hf : Per f) (hg : Per g) (e : EqOn f g (cube 3)) :
    f = g :=
  funext ((hf.map₂ hg (· = ·)).of_cube (fun _ hx => e hx))

lemma rim_add (f g : X 3 → E) : rim (f+g) = rim f + rim g := by
  apply per_ext (rim_per _) ((rim_per f).add (rim_per g))
  intro x hx
  simp only [Pi.add_apply, rim_cube _ hx, smul_add]

lemma rim_congr {f g : X 3 → E} (e : EqOn f g Collar) :
    rim f = rim g := by
  apply congrArg roll
  funext x
  by_cases hx : x ∈ Collar
  · rw [e hx]
  · rw [cuff_zero hx, zero_smul, zero_smul]

lemma rim_joint {f : ℝ → X 3 → E} {t : ℝ}
    (h : ∀ x ∈ Collar, CAt k (Function.uncurry f) (t, x)) (y) :
    CAt k (fun p : ℝ × X 3 => rim (f p.1) p.2) (t, y) := by
  let g (u : ℝ) (x) := cuff x • f u x
  have hg (x) : CAt k (Function.uncurry g) (t, x) := by
    by_cases hx : x ∈ Collar
    · exact ((cuff_C x).comp (t, x) contDiffAt_snd).smul (h _ hx)
    · apply (CAt.const 0).congr
      filter_upwards [continuousAt_snd.eventually (collar_closed.isOpen_compl.eventually_mem hx)]
        with p hp
      simp [Function.uncurry, g, cuff_zero hp]
  exact contDiffAt_roll collar_compact.isBounded (.of_forall fun _ => cuff_support _)
    continuousAt_snd (fun _ =>
      (hg _).comp (t, y) (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const)))

lemma rim_cl {f : X 3 → E} (h : COn k f Collar) : Cl k (rim f) where
  reg y :=
    (rim_joint (f := fun _ => f) (t := 0) (fun x hx => (h x hx).comp _ contDiffAt_snd) y).right
  per := rim_per _

lemma Cycle.rim_make {L : ℝ} {f : ℝ → X 3 → E}
    (h : ∀ t x, x ≠ 0 → CAt k (Function.uncurry f) (t, x))
    (e : ∀ t x, x ≠ 0 → f (t+L) x = f t x) :
    Cycle L k (fun t => rim (f t)) where
  reg p := rim_joint (fun x hx => h p.1 x (collar_ne hx)) p.2
  per _ := rim_per _
  time t := rim_congr fun _ hx => e t _ (collar_ne hx)

lemma band_cube : Band ⊆ cube 3 := by
  refine Subset.trans ?_ (collar_ball.trans into_cube)
  intro x hx
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

lemma rim_band (f : X 3 → E) {x} (hx : x ∈ Band) : rim f x = f x := by
  rw [rim_cube _ (band_cube hx), cuff_one hx, one_smul]

end

lemma look_add {ψ φ y} (hy : HH.Has (-1) y)
    (hp : Cl 1 (rim ψ)) (hq : Cl 1 (rim φ)) :
    look y (ψ+φ) = look y ψ + look y φ := by
  change HH.pair _ (coeff (rim _)) = _
  rw [rim_add, coeff_add hp.cont hq.cont]
  exact hy.pair_add_right hp.coeff₁ hq.coeff₁

/-! ## Capping and L² bounds -/

open Lab (Collar)

/-- Periodic C² test agreeing on the collar. -/
structure Capped (ψ p : Probe) : Prop extends Cl 2 p where
  near {x} : x ∈ Collar → p =ᶠ[𝓝 x] ψ

def capCost : ℝ := Real.sqrt (Fintype.card IdS)

lemma capCost_nonneg : 0 ≤ capCost := Real.sqrt_nonneg _

lemma cap_bd {ψ p : Probe} (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hp : Continuous p) (h : ∀ x ∈ cube 3, ‖p x‖ ≤ ‖ψ x‖) :
    HH.Bd 0 (coeff p) (capCost * size ψ) := by
  have hi (i) : (tor 3).Bd 0 (coeff p i) (size ψ) := by
    have cp : Continuous (fun x => (p x i : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pi_iff.mp hp i)
    refine (bd_fc_iff (memLp_μ cp _)).mpr (Real.sqrt_le_sqrt ?_)
    refine (integral_mono_ae (integrable_μ (cp.norm.pow 2))
      (integrable_μ (hc.norm.pow 2)) ?_).trans ?_
    · filter_upwards [ae_cube 3] with x hx
      simpa using pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans (h x hx)) 2
    · exact integral_mono_measure ((μ_le_restrict 3).trans Measure.restrict_le_self)
        (.of_forall fun _ => sq_nonneg _)
        ((hc.memLp_of_hasCompactSupport (p := 2) hs).integrable_norm_pow (by norm_num))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (show 0 ≤ size ψ from Real.sqrt_nonneg _),
    capCost] using HScale.bd_pi_finite hi

private lemma compact_scale {ψ : Probe} (h : HasCompactSupport ψ) (f : X 3 → ℝ) :
    HasCompactSupport (fun x => f x • ψ x) := by
  rw [show (fun x => f x • ψ x) = f • ψ from rfl]
  exact h.smul_left

lemma rim_bd {ψ : Probe} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    HH.Bd 0 (coeff (rim ψ)) (capCost * size ψ) := by
  have hr : Continuous (rim ψ) := by
    apply continuous_roll
    · exact compact_scale hs cuff
    · exact (continuous_iff_continuousAt.mpr (fun x =>
        (Lab.cuff_C (k := 0) x).continuousAt)).smul hc
  refine cap_bd hc hs hr (fun x hx => ?_)
  rw [rim_cube _ hx, norm_smul, cuff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

lemma FineTest.cl {ψ} (h : FineTest ψ) : Continuous ψ :=
  continuous_iff_continuousAt.mpr fun x => (h.reg x trivial).continuousAt

lemma FineTest.capped {ψ} (h : FineTest ψ) :
    ∃ p, Capped ψ p ∧ HH.Bd 0 (coeff p) (capCost * size ψ) := by
  let r (x : X 3) := 2 - 4 * len x ^ 2
  let g x := Real.smoothTransition (r x) • ψ x
  have rr : ContDiff ℝ 40 r := by
    simp only [r, len_sq]
    fun_prop
  have rg : ContDiff ℝ 40 g :=
    (Real.smoothTransition.contDiff.comp rr).smul
      (contDiff_iff_contDiffAt.mpr fun x => h.reg x trivial)
  have cg : HasCompactSupport g := compact_scale h.compact _
  have rp : Cl 40 (roll g) :=
    ⟨fun x => (contDiff_roll cg rg).contDiffAt, per_roll _⟩
  have e : EqOn (roll g) g (cube 3) := by
    refine roll_eqOn_cube (fun x hx => into_cube ?_)
    change len x ≤ 1
    by_contra! hn
    have hr : r x ≤ 0 := by unfold r; nlinarith only [hn]
    exact hx (show g x = 0 by simp [g, Real.smoothTransition.zero_of_nonpos hr])
  refine ⟨roll g, ⟨rp.lower (by decide), ?_⟩, cap_bd h.cl h.compact rp.cont ?_⟩
  · intro x hx
    have hr : 1 < r x := by unfold r; nlinarith only [hx.1, hx.2]
    filter_upwards [into_cube_nhds (Lab.collar_ball hx),
      rr.continuous.continuousAt.eventually (lt_mem_nhds hr)] with y hy hy'
    rw [e hy]
    simp [g, Real.smoothTransition.one_of_one_le (show 1 < r y from hy').le]
  · intro x hx
    rw [e hx]
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
