module

public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Entropy


open OAI.Analysis.AsymptoticField Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Passive

open Set
open scoped ContDiff FastVector FastNormed

/-- Package the parameters of one passive problem. Period L, diffusivity divisor V,
label motion F, physical velocity v, scaled viscosity c (close to 1), time interval [a,b].
K is a polynomial cap on some of the hypotheses and will give way to M in the proof. -/
structure Trial extends Room where
  K : ℝ
  L : ℝ
  V : ℝ
  F : Motion
  v : ℝ → R3 → C3
  c : ℝ → ℂ
  a : ℝ
  b : ℝ
  K_le : K ≤ M
  setup : Setup L V F v c a b q K

namespace Trial

variable (p : Trial)

open Trop (Trigger)

theorem ab : p.a ≤ p.b :=
  sub_nonneg.mp p.setup.length.1

theorem K_one : 1 ≤ p.K :=
  p.setup.frame.v_one.trans p.setup.frame.v_le

@[trop_rule] theorem K_facts : Trop.Trigger p.K (1 ≤ p.K ∧ p.K ≤ p.M) :=
  ⟨p.K_one, p.K_le⟩

@[trop_rule] theorem L_facts : Trop.Trigger p.L (0 < p.L ∧ p.L⁻¹ ≤ p.K ∧ p.L ≤ p.K) :=
  ⟨p.setup.L_pos, p.setup.L_inv, p.setup.L_le⟩

@[trop_rule] theorem V_facts : Trop.Trigger p.V (1 ≤ p.V ∧ p.V ≤ p.K) :=
  ⟨p.setup.frame.v_one, p.setup.frame.v_le⟩

@[trop_rule] theorem norm_c (t) : ‖p.c t‖ ≤ 4 := by
  pay [p.setup.viscosity t, norm_le_norm_sub_add (p.c t) 1]

theorem L_range : p.L ∈ Icc p.M⁻¹ p.M := ⟨by pay, by pay⟩

theorem dt_le {t} (ht : t ≤ p.b) : t - p.a ≤ 1 :=
  (sub_le_sub_right ht _).trans p.setup.length.2

theorem transient_one {t} (ht : t ∈ Ioo p.a p.b) : 1 ≤ transient (t - p.a) :=
  one_le_transient (sub_pos.mpr ht.1) (p.dt_le ht.2.le)

/-- Label diffusion fields. -/
def Y (t) (i : Fin 3) (x) := noise p.V p.F t x (unitVec i)

theorem per_Y (k : ℕ∞ω) (hk : k ≤ ∞) (t i) : SpatiallyPeriodic k p.L (p.Y t i) :=
  ⟨((smooth_noise_at ..).of_le hk).clm_apply contDiff_const,
    (isPer_noise _ _ p.setup.periodic t).comp fun A => A (unitVec i)⟩

theorem jet_noise {t} (ht : t ∈ Icc p.a p.b) (x) :
    JetBoundAt 2 1 1 (noise p.V p.F t) x p.K :=
  ⟨(contDiff_infty.mp (smooth_noise_at ..) _).contDiffAt, p.setup.frame.crude t ht x⟩

theorem jet_Y_of_noise {t x k σ r B}
    (h : JetBoundAt k σ r (noise p.V p.F t) x B) (i) :
    JetBoundAt k σ r (p.Y t i) x B :=
  h.map_of_le_one _ (norm_apply_unitVec_le ℝ R3 i)

theorem jet_Y {t} (ht : t ∈ Icc p.a p.b) (i x) :
    JetBoundAt 2 1 1 (p.Y t i) x p.K :=
  p.jet_Y_of_noise (p.jet_noise ht x) i

theorem norm_Y (t i x) : ‖p.Y t i x‖ ≤ ‖noise p.V p.F t x‖ :=
  norm_column_le _ i

theorem norm_fderiv_Y (t i x) :
    ‖fderiv ℝ (p.Y t i) x‖ ≤ ‖fderiv ℝ (noise p.V p.F t) x‖ := by
  unfold Y
  simpa only [norm_unitVec, one_mul, norm_iteratedFDeriv_one] using
    norm_iteratedFDeriv_clm_apply_const (x := x) (c := unitVec i)
      (smooth_noise_at p.V p.F t).contDiffAt (nat_le_infty 1)

theorem Y_eq_pullVec (t i) :
    p.Y t i = pullVec (p.F t) (fun _ => p.V⁻¹ • unitVec i) := by
  funext x
  rw [p.F.pullVec_apply, Y, noise_eq, ofRealMat_real, map_smul]
  rfl

theorem sol_Y (t i) : coordDivergence (p.Y t i) = 0 := by
  rw [p.Y_eq_pullVec, p.F.coordDivergence_pullVec t contDiff_const]
  funext
  simp [coordDivergence]

theorem complex_Y_eq_pullVec (t i) :
    (fun x => ofRealVec ℂ (p.Y t i x)) =
    pullVec (p.F t) (fun _ => p.V⁻¹ • unitVec i) := by
  funext x
  rw [p.F.pullVec_apply, Y, noise_eq, smul_apply]
  simp

/-- Weight hypotheses: a spatial multiplier, and a budget function for the
directional derivatives. We use the sharp `calm` condition for entropy,
the cruder Hessian condition for the short smoothing. -/
structure Weight (μ : R3 → ℝ) (z : ℝ → ℝ) : Prop where
  budget : Budget p.a p.b z
  transient_le : ∀ t ∈ Ioo p.a p.b, transient (t - p.a) ≤ z t
  reg : SpatiallyPeriodic 2 p.L μ
  pos : ∀ x, 0 < μ x
  crude : ∀ x, JetBoundAt 2 1 1 μ x (μ x * p.M ^ 16)
  calm : ∀ t ∈ Ioo p.a p.b, ∀ i x,
    |advect (p.Y t i) μ x| ≤ p.q ^ 4 * z t * μ x

end Trial

/-! ## Conjugation by a weight -/

section

variable {E : Type*} [NormedAddCommGroup E]

/-- Small tool for estimates with slack. -/
theorem three_sum {f : Fin 3 → E} {A : ℝ} (h : ∀ i, ‖f i‖ ≤ A / 4) :
    ‖∑ i, f i‖ ≤ A := by
  rw [Fin.sum_univ_three]
  have ha : 0 ≤ A := by
    simpa using (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp ((norm_nonneg _).trans (h 0))
  pay [ha, h 0, h 1, h 2]

section
variable [NormedSpace ℝ E] {R : Room}
local notation "q" => R.q

/-- Estimate for conjugation by weight μ; pointwise. -/
theorem GoodFlux.weight {μ z : ℝ} {u g : E} {d F : Fin 3 → E}
    {μ' : Fin 3 → ℝ}
    (h : GoodFlux (q ^ (3.75 : ℝ)) z (z / μ) u d F g)
    (hz : 1 ≤ z) (hμ : 0 < μ)
    (hd : ∀ i, |μ' i| ≤ q ^ 4 * z * μ) :
    GoodFlux (q ^ (3.5 : ℝ)) z z (μ • u)
      (fun i => μ' i • u + μ • d i) (fun i => μ • F i)
      (μ • g - ∑ i, μ' i • F i) := by
  intro A hzA huA hdA
  have hd' (i) : ‖d i‖ ≤ 2 * A / μ := by
    have hi := norm_sub_le (μ' i • u + μ • d i) (μ' i • u)
    rw [add_sub_cancel_left] at hi
    pay [hμ, hz, hzA, huA, hdA i, hd i, hi]
  obtain ⟨hF, hg⟩ := h (by pay) (by pay) hd'

  constructor
  · intro i
    dsimp only
    rw [add_comm, ← sub_sub, ← smul_sub]
    pay [hμ, hz, hzA, huA, hF i, hd i]
  · have hs : ‖∑ i, μ' i • F i‖ ≤ q ^ (3.5 : ℝ) * z * A / 2 := by
      refine three_sum fun i => ?_
      pay [hμ, hz, hzA, hd i, hF i, hd' i, norm_le_norm_sub_add (F i) (d i)]
    pay [hg, hs, hμ, hz, hzA]

/-- Conjugating by an admissible weight maintains a good flux, now with uniform floor z. -/
theorem Flux.weight {L z : ℝ} {Y : Fin 3 → R3 → R3}
    {u u' : R3 → E} {s : Set R3} {μ : R3 → ℝ}
    (h : Flux L Y (q ^ (3.75 : ℝ)) z (fun x => z / μ x) s u u')
    (hz : 1 ≤ z)
    (hu : Differentiable ℝ u)
    (hr : SpatiallyPeriodic 1 L μ) (hμ : ∀ x, 0 < μ x)
    (hd : ∀ i x, |advect (Y i) μ x| ≤ q ^ 4 * z * μ x) :
    Flux L Y (q ^ (3.5 : ℝ)) z (fun _ => z) s
      (fun x => μ x • u x) (fun x => μ x • u' x) := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨fun i x => μ x • F i x, fun i => ?_, fun x hx => ?_⟩
  · exact ⟨hr.smooth.smul (hF i).smooth, fun j x => by dsimp; rw [hr.per, (hF i).per]⟩
  · have dm := hr.smooth.differentiable one_ne_zero x
    simp only [advect_smul _ dm (hu x), advect_smul _ dm ((hF _).smooth.differentiable one_ne_zero x),
      Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [add_comm (∑ i, _), ← sub_sub, ← smul_sub]
    exact (h x hx).weight hz (hμ x) (fun i => hd i x)

end

/-! ## Stack of two fields, measuring their difference

The two fields live in the *same* flux class with the same principal part
and very small perturbations. The stack includes an amplified difference
and still belongs to such a class.
-/

variable [NormedSpace ℝ E]

/-- Pair space with ℓ² norm, so Hilbert in the Hilbert case as needed for entropy. -/
abbrev Pair (E : Type*) := WithLp 2 (E × E)

namespace FastPair
cached_group high (Pair E)
cached_action high ℝ (Pair E)
end FastPair

open scoped FastPair

/-- Stack one value together with a strongly amplified difference. -/
def stack (δ : ℝ) (u v : E) : Pair E :=
  WithLp.toLp 2 (u, (8 / δ) • (u - v))

def stackCLM (δ : ℝ) : E × E →L[ℝ] Pair E :=
  let a := ContinuousLinearMap.fst ℝ E E
  let b := ContinuousLinearMap.snd ℝ E E
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
    (a.prod ((8 / δ) • (a - b)))

namespace Stack

variable (δ : ℝ)

theorem apply (u v : E) : stackCLM δ (u, v) = stack δ u v := rfl

@[trop_rule] theorem norm_rule (u v : E) :
    Trop.Trigger ‖stack δ u v‖
      (‖stack δ u v‖ ^ 2 = ‖u‖ ^ 2 + ‖(8 / δ) • (u - v)‖ ^ 2 ∧
       ‖v‖ ≤ ‖u‖ + ‖u - v‖) :=
  ⟨WithLp.prod_norm_sq_eq_of_L2 _, by
    simpa only [sub_sub_cancel] using norm_sub_le u (u - v)⟩

theorem smul (r : ℝ) (u v : E) :
    stack δ (r • u) (r • v) = r • stack δ u v :=
  (stackCLM δ).map_smul r (u, v)

theorem sub (u v u' v' : E) :
    stack δ (u - u') (v - v') = stack δ u v - stack δ u' v' :=
  (stackCLM δ).map_sub (u, v) (u', v')

theorem sum (u v : Fin 3 → E) :
    stack δ (∑ i, u i) (∑ i, v i) = ∑ i, stack δ (u i) (v i) := by
  rw [← apply, prod_mk_sum, map_sum]
  rfl

variable {u v : R3 → E}

theorem derivative {x} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (e) :
    fderiv ℝ (fun y => stack δ (u y) (v y)) x e =
      stack δ (fderiv ℝ u x e) (fderiv ℝ v x e) := by
  change fderiv ℝ (stackCLM δ ∘ fun y => (u y, v y)) x e = _
  rw [((stackCLM δ).hasFDerivAt.comp x
    (hu.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv]
  rfl

theorem direction {x} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (Y : R3 → R3) :
    advect Y (fun y => stack δ (u y) (v y)) x = stack δ (advect Y u x) (advect Y v x) := by
  simp only [advect_eq_fderiv, derivative δ hu hv]

theorem per {k L} (hu : SpatiallyPeriodic k L u) (hv : SpatiallyPeriodic k L v) :
    SpatiallyPeriodic k L (fun x => stack δ (u x) (v x)) :=
  ⟨(stackCLM (E := E) δ).contDiff.comp (hu.smooth.prodMk hv.smooth),
    fun i x => by rw [hu.per, hv.per]⟩

end Stack

variable {R : Room}
local notation "q" => R.q

theorem GoodFlux.pair {u v g h : E} {du dv F G : Fin 3 → E} {δ z b : ℝ}
    (hu : GoodFlux (q ^ (3.875 : ℝ) * δ) z b u du F g)
    (hv : GoodFlux (q ^ (3.875 : ℝ) * δ) z b v dv G h)
    (hδ : δ ∈ Ioc 0 1) (hz : 1 ≤ z) :
    GoodFlux (q ^ (3.75 : ℝ)) z b (stack δ u v) (fun i => stack δ (du i) (dv i))
      (fun i => stack δ (F i) (G i)) (stack δ g h) := by
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  intro A hb huw hd
  have hA : 0 ≤ A := by pay [hz, huw]
  obtain ⟨hF, hg⟩ := hu hb (by pay [hz, huw]) (fun i => by pay [hd i])
  obtain ⟨hG, hh⟩ := hv (A := 2 * A) (by pay [hb, hA]) (by pay [hz, huw, hδ₀, hδ₁])
    (fun i => by pay [hd i, hδ₀, hδ₁])
  constructor
  · intro i
    dsimp only
    rw [← Stack.sub]
    pay [hF i, hG i, hA, hδ₀, hδ₁]
  · pay [hg, hh, hA, hz, hδ₀, hδ₁]

variable {L z : ℝ} {Y : Fin 3 → R3 → R3}
  {u u' v v' : R3 → E} {s : Set R3} {b : R3 → ℝ}

/-- Two equations with the *same* principal part, slight perturbations: the stack
again satisfies our flux condition. This will let us compare even for very rough inputs,
up to O(δ), if perturbations are small enough compared to δ. -/
theorem Flux.pair {δ}
    (hu : Flux L Y (q ^ (3.875 : ℝ) * δ) z b s u u')
    (hv : Flux L Y (q ^ (3.875 : ℝ) * δ) z b s v v')
    (hδ : δ ∈ Ioc 0 1) (hz : 1 ≤ z)
    (du : Differentiable ℝ u) (dv : Differentiable ℝ v) :
    Flux L Y (q ^ (3.75 : ℝ)) z b s
      (fun x => stack δ (u x) (v x)) (fun x => stack δ (u' x) (v' x)) := by
  obtain ⟨F, hF, hu⟩ := hu
  obtain ⟨G, hG, hv⟩ := hv
  refine ⟨_, fun i => Stack.per δ (hF i) (hG i), fun x hx => ?_⟩
  simp only [Stack.direction δ (du x) (dv x),
    Stack.direction δ ((hF _).smooth.differentiable one_ne_zero x)
      ((hG _).smooth.differentiable one_ne_zero x),
    ← Stack.sum, ← Stack.sub]
  exact (hu x hx).pair (hv x hx) hδ hz

theorem Flux.weaken {ε ε'}
    (h : Flux L Y ε z b s u u') (hz : 1 ≤ z) (he : ε ≤ ε') :
    Flux L Y ε' z b s u u' := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨F, hF, fun x hx A hb hu hd => ?_⟩
  obtain ⟨hf, hg⟩ := h x hx hb hu hd
  have hA : 0 ≤ A := by pay [hz, hu]
  exact ⟨fun i => (hf i).trans (mul_le_mul_of_nonneg_right he hA),
    hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (zero_le_one.trans hz)) hA)⟩

end

open scoped FastPair

namespace Trial

variable (p : Trial)

local notation "VF" => R3 → C3

section

/-! ## Slice estimates for the generator

Purely spatial calculations: divergence form, sharp flux-perturbation bounds.
Also the crude comparison of the weighted generator with componentwise
diffusion, and a residual bound on smooth templates.
-/

local notation "q" => p.q
local notation "M" => p.M

/-- Complexified diffusion fields. -/
def X (t : ℝ) (i : Fin 3) : VF := fun x => ofRealVec ℂ (p.Y t i x)

/-- Directional derivative. -/
abbrev D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t i) (f : R3 → E) := advect (p.Y t i) f

/-- Drift in labels: pullback of the relative velocity. -/
abbrev U := drift p.F p.v
/-- Spatial operator in labels, see `op_eq`. -/
abbrev op := generator p.V p.F p.v p.c

theorem op_eq (t) (f : VF) :
    p.op t f =
      p.c t • (∑ i, lieBracket (p.X t i) (lieBracket (p.X t i) f)) -
      lieBracket (p.U t) f := by
  unfold op generator X Y U
  rfl

/-- Diffusive flux. -/
def current (t) (i) (f : VF) :=
  p.c t • lieBracket (p.X t i) f

theorem per_X (t i) : SpatiallyPeriodic 2 p.L (p.X t i) :=
  let h := p.per_Y 2 (nat_le_infty 2) t i
  ⟨(ofRealVec ℂ).contDiff.comp h.smooth, h.per.comp _⟩

theorem jet_X_of_noise {t x k σ r B}
    (h : JetBoundAt k σ r (noise p.V p.F t) x B) (i) :
    JetBoundAt k σ r (p.X t i) x B :=
  (p.jet_Y_of_noise h i).map_of_le_one (ofRealVec ℂ) norm_ofRealVec_le_one

theorem norm_jac_X (t i x) :
    ‖jacobian (p.X t i) x‖ ≤ ‖fderiv ℝ (noise p.V p.F t) x‖ := by
  unfold X
  rw [jacobian_ofRealVec, norm_ofRealMat, jacobian_eq_fderiv]
  exact p.norm_fderiv_Y t i x

theorem adv_X (t i) (f : VF) (x) :
    advect (p.X t i) f x = p.D t i f x :=
  advect_ofRealVec ..

theorem bracket_X (t i) (f : VF) (x) :
    lieBracket (p.X t i) f x =
    p.D t i f x - jacobian (p.X t i) x (f x) := by
  simp only [lieBracket, adv_X]
  rw [advect_eq_jacobian]

variable {f g : VF}

theorem per_current (t i) (hf : SpatiallyPeriodic 2 p.L f) :
    SpatiallyPeriodic 1 p.L (p.current t i f) :=
  ((p.per_X t i).bil hf p.setup.L_pos (IsTrAdv.bucBil lieBracket_op) le_rfl le_rfl).smul (p.c t)

theorem op_current (t) (f : VF) :
    p.op t f = (∑ i, lieBracket (p.X t i) (p.current t i f)) -
      lieBracket (p.U t) f := by
  simp only [op_eq, current, lieBracket_op.const_smul_right_pi, Finset.smul_sum]

private theorem br_sub (Y : VF) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    lieBracket Y (f - g) = lieBracket Y f - lieBracket Y g :=
  funext fun x => lieBracket_op.sub_right_pi Y (hf x) (hg x)

theorem op_sub (t) (hf : SpatiallyPeriodic 2 p.L f) (hg : SpatiallyPeriodic 2 p.L g) :
    p.op t (f - g) = p.op t f - p.op t g := by
  have df := hf.smooth.differentiable (by decide)
  have dg := hg.smooth.differentiable (by decide)
  have he (i) : p.current t i (f - g) = p.current t i f - p.current t i g := by
    simp only [current, br_sub _ df dg, smul_sub]
  simp only [op_current, he,
    br_sub _ ((p.per_current t _ hf).smooth.differentiable one_ne_zero)
      ((p.per_current t _ hg).smooth.differentiable one_ne_zero),
    br_sub _ df dg, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]

/-- Advection coefficients in the diffusion fields basis. -/
def transport := offset p.V p.F p.v

theorem drift_repr (t x) :
    p.U t x = ∑ i, p.transport t x i • p.X t i x := by
  have h : p.U t x = ofRealMat ℂ (noise p.V p.F t x) (p.transport t x) := by
    unfold U drift transport offset
    rw [p.F.pullVec_apply, noise_eq, ofRealMat_smul, smul_apply,
      ContinuousLinearMap.map_smul_of_tower, inv_smul_smul₀ (by pay : p.V ≠ 0)]
  rw [h]
  conv_lhs => rw [← sum_unitVec (p.transport t x), map_sum]
  simp [X, Y]

/-- Even for complex velocity we can estimate the advection term with only D derivatives. -/
theorem adv_drift (t x) (f : VF) :
    advect (p.U t) f x = ∑ i, p.transport t x i • p.D t i f x := by
  simp only [← p.adv_X, advect_eq_jacobian]
  rw [p.drift_repr, map_sum]
  simp only [map_smul]

variable {t : ℝ} {x : R3}

/-! ## Flux bound -/

theorem norm_current (ht : t ∈ Ioo p.a p.b) {A}
    (hf : ‖f x‖ ≤ A) {i} (hd : ‖p.D t i f x‖ ≤ A) :
    ‖p.current t i f x‖ ≤ 8 * A := by
  rw [current, Pi.smul_apply, bracket_X]
  pay [hf, hd, p.norm_jac_X t i x, p.setup.frame.flat t (Ioo_subset_Icc_self ht) x]

/-- Low-order remainder, after subtracting the divergence. -/
theorem op_low (ht : t ∈ Ioo p.a p.b) {T A}
    (dy : ‖fderiv ℝ (noise p.V p.F t) x‖ ≤ T)
    (drift : DriftSlice p.V p.F p.v p.a t T)
    (hf₀ : transient (t - p.a) * ‖f x‖ ≤ A) (hd : ∀ i, ‖p.D t i f x‖ ≤ A) :
    ‖p.op t f x - ∑ i, p.D t i (p.current t i f) x‖ ≤ 64 * T * A := by
  have hf : ‖f x‖ ≤ A := by pay [p.transient_one ht, hf₀]
  have hb : ‖p.transport t x‖ ≤ T := by
    rw [transport, offset, norm_smul, Real.norm_of_nonneg (by pay)]
    exact drift.value _
  have hj : ‖jacobian (p.U t) x‖ * ‖f x‖ ≤ 2 * T * A := by
    have step := (norm_jacobian_le _ _).trans
      (mul_le_mul_of_nonneg_left (drift.derivative x) (by norm_num))
    change ‖jacobian (p.U t) x‖ ≤ _ at step
    pay [step, dy, hf₀, p.transient_one ht]
  have hjx : ‖∑ i, jacobian (p.X t i) x (p.current t i f x)‖ ≤ 32 * T * A := by
    refine three_sum fun i => ?_
    pay [p.norm_current ht hf (hd i), p.norm_jac_X t i x, dy, hf]
  have hd0 : ‖advect (p.U t) f x‖ ≤ 4 * T * A := by
    rw [adv_drift]
    refine three_sum fun i => ?_
    pay [hd i, hb, PiLp.norm_apply_le (p.transport t x) i]

  simp only [op_current, Pi.sub_apply, Finset.sum_apply, bracket_X, Finset.sum_sub_distrib]
  rw [sub_right_comm, sub_sub_cancel_left, lieBracket, advect_eq_jacobian f]
  pay [hjx, hd0, hj, hf, hb]

/-- Small residual after weighting. Includes floor needed in flux, also
controlled in terms of transient for smoothing. -/
def Residual (μ : R3 → ℝ) (δ t : ℝ) (f f' : VF) : Prop :=
  ∀ x, μ x * ‖f' x - p.op t f x‖ ≤ q ^ 4 * δ * transient (t - p.a)

variable {μ : R3 → ℝ} {f' : VF}

/-- Slice of an approximate solution produces a good flux. We can afford floor z/μ
in testing `GoodFlux` (μ a weight to be applied later). Sharp hypotheses in δ for comparing
very precisely on a patch; also used with δ=1 in the global estimate. -/
theorem flux (ht : t ∈ Ioo p.a p.b) {s : Set R3} {z δ : ℝ}
    (hz : transient (t - p.a) ≤ z) (hμ : ∀ x, 0 < μ x)
    (hδ : 0 ≤ δ)
    (dy : ∀ x ∈ s, ‖fderiv ℝ (noise p.V p.F t) x‖ ≤ q ^ 4 * δ)
    (hc : ‖p.c t - 1‖ ≤ q ^ 4 * δ)
    (hu : DriftBound p.V p.F p.v p.a p.b (q ^ 4 * δ))
    (hr : SpatiallyPeriodic 2 p.L f) (hs : p.Residual μ δ t f f') :
    Flux p.L (p.Y t) (q ^ (3.875 : ℝ) * δ) z (fun x => z / μ x) s f f' := by
  refine ⟨_, fun i => p.per_current t i hr, ?_⟩
  intro x hx A hzμ hf hd
  have ht1 := p.transient_one ht
  have hf' : ‖f x‖ ≤ A := by pay [ht1, hz, hf]
  constructor
  · intro i
    change ‖p.current t i f x - p.D t i f x‖ ≤ _
    rw [← one_smul ℂ (p.D t i f x), current, Pi.smul_apply, bracket_X, smul_sub,
      sub_right_comm, ← sub_smul]
    pay [hc, hδ, hd i, hf', p.norm_jac_X t i x, dy x hx]
  · have hl := p.op_low ht (dy x hx) (hu t ht) (by pay [ht1, hf, hz]) hd
    rw [← sub_add_sub_cancel (f' x) (p.op t f x)]
    pay [hl, hf', ht1, hδ, hs x, hμ x, hz, hzμ]

/-! ## Coarse discrepancy bound for smoothing

Compare weighted generator to componentwise diffusion.
-/

theorem d_c (t i) (f : VF) (x) :
    p.D t i (fun y => p.c t • f y) x = p.c t • p.D t i f x := by
  simp only [← p.adv_X]
  exact advect_const_smul_right ..

/-- Lower-order discrepancy at first order. -/
def extra (t i) (μ : R3 → ℝ) (f : VF) (x) :=
  p.D t i μ x • f x + μ x • advect f (p.X t i) x

theorem d_weight (t i) (dμ : Differentiable ℝ μ) (df : Differentiable ℝ f) :
    (fun x => p.c t • p.D t i (fun y => μ y • f y) x) =
    fun x => μ x • p.current t i f x + p.c t • p.extra t i μ f x := by
  funext x
  rw [extra, current, Pi.smul_apply, lieBracket, p.adv_X]
  rw [D, advect_smul _ (dμ x) (df x), smul_comm (μ x) (p.c t), ← smul_add, smul_sub]
  rw [add_comm (_ • f _), ← add_assoc, add_right_comm (_ - _) _ _, sub_add_cancel]

/-- Double directional diffusion on weighted values vs divergence of diffusive flux:
the discrepancy needs only one derivative of f. -/
theorem discrepancy (i) (dμ : Differentiable ℝ μ) (hf : SpatiallyPeriodic 2 p.L f)
    (de : DifferentiableAt ℝ (p.extra t i μ f) x) :
    p.c t • p.D t i (p.D t i (fun y => μ y • f y)) x -
      μ x • p.D t i (p.current t i f) x =
    p.D t i μ x • p.current t i f x + p.c t • p.D t i (p.extra t i μ f) x := by
  have dj := (p.per_current t i hf).smooth.differentiable one_ne_zero x
  rw [← d_c, d_weight _ _ _ dμ (hf.smooth.differentiable (by decide)), D,
    advect_add_right,
    advect_smul _ (dμ x) dj, ← p.d_c, ← sub_add_eq_add_sub, add_sub_cancel_right]
  · exact (dμ x).smul dj
  · exact de.const_smul (p.c t)

variable {z : ℝ → ℝ} {A : ℝ}

theorem d_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : R3 → E} (ht : t ∈ Icc p.a p.b) (i)
    {k} (hu : JetBoundAt k 1 1 u x A) (hk : 1 ≤ k := by decide) :
    ‖p.D t i u x‖ ≤ A * p.K := by
  rw [D, advect_eq_fderiv]
  pay [hu.fderiv_le zero_lt_one hk, (p.jet_Y ht i x).norm_le, hu.nonneg]

/-- Recover a jet bound before weighting from a bound after. -/
theorem jet_input {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
    (wt : p.Weight μ z) (hf : SpatiallyPeriodic 2 p.L f)
    (hA : 1 ≤ A) (h0 : ‖μ x • f x‖ ≤ 1)
    (hd : ‖fderiv ℝ (fun y => μ y • f y) x‖ ≤ A) :
    JetBoundAt 1 1 1 f x (M ^ 18 * A / μ x) := by
  refine ⟨hf.smooth.contDiffAt.of_le (by decide), ?_⟩
  have he := sub_eq_of_eq_add (fderiv_fun_smul (wt.reg.smooth.differentiable (by decide) x)
    (hf.smooth.differentiable (by decide) x))
  rw [jetNorm_one]
  pay [congrArg norm he, hd, h0, hA, wt.pos x,
    (wt.crude x).fderiv_le zero_lt_one (by decide),
    ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ μ x) (f x)]

theorem discrepancy_bound (ht : t ∈ Ioo p.a p.b) (wt : p.Weight μ z)
    (hf : SpatiallyPeriodic 2 p.L f) (hA : 1 ≤ A)
    (hj : JetBoundAt 1 1 1 f x (M ^ 18 * A / μ x)) (i) :
    ‖p.c t • p.D t i (p.D t i (fun y => μ y • f y)) x -
      μ x • p.D t i (p.current t i f) x‖ ≤ M ^ 40 * A := by
  have ht' := Ioo_subset_Icc_self ht
  have hμ := wt.pos x
  have h12 : (1 : ℕ) ≤ 2 := by decide
  have he : JetBoundAt 1 1 1 (p.extra t i μ f) x (M ^ 37 * A) := by
    have hy := (p.jet_Y ht' i x).order h12
    have ha := (hy.advect (wt.crude x) zero_lt_one).smul hj
    have hb := hj.advect (p.jet_X_of_noise (p.jet_noise ht' x) i) zero_lt_one
    refine (ha.add (((wt.crude x).order h12).smul hb)).weaken ?_
    norm_num [pdCost]
    pay [hμ, hA]
  rw [p.discrepancy i (wt.reg.smooth.differentiable (by decide)) hf
    (he.smooth.differentiableAt (by decide))]
  have hc := p.norm_current ht (by pay [hμ, hA, hj.norm_le]) (p.d_bound ht' i hj)
  pay [hμ, hA, hc, p.d_bound ht' i he, p.d_bound ht' i (wt.crude x)]

/-- Estimate for changing to componentwise diffusion (crude short smoothing). -/
theorem defect (ht : t ∈ Ioo p.a p.b) (wt : p.Weight μ z)
    (hf : SpatiallyPeriodic 2 p.L f) (hs : p.Residual μ 1 t f f')
    (h0 : ‖μ x • f x‖ ≤ 1) (hA : transient (t - p.a) ≤ A)
    (hd : ‖fderiv ℝ (fun y => μ y • f y) x‖ ≤ A) :
    ‖μ x • f' x - p.c t • (∑ i, p.D t i (p.D t i (fun y => μ y • f y)) x)‖ ≤
      M ^ 48 * A := by
  have ht' := Ioo_subset_Icc_self ht
  have ht1 := p.transient_one ht
  have ha := ht1.trans hA
  have hμ := wt.pos x
  have hj := p.jet_input wt hf ha h0 hd

  have hcorr :
      ‖μ x • (∑ i, p.D t i (p.current t i f) x) -
        p.c t • (∑ i, p.D t i (p.D t i (fun y => μ y • f y)) x)‖ ≤ M ^ 41 * A := by
    rw [norm_sub_rev, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact three_sum fun i => (p.discrepancy_bound ht wt hf ha hj i).trans (by pay [ha])

  have hlow := p.op_low ht (p.setup.frame.flat t ht' x)
    (p.setup.drift t ht) (by pay [h0, hμ, ht1, hA]) (fun i => p.d_bound ht' i hj)
  rw [← sub_add_sub_cancel _ (μ x • (∑ i, p.D t i (p.current t i f) x)), ← smul_sub,
    ← sub_add_sub_cancel (f' x) (p.op t f x)]
  pay [hcorr, hlow, hs x, hμ, ht1, hA]

/-! ## Comparison with smooth templates -/

theorem op_per (t) (hu : IsPer p.L (p.U t)) (hf : IsPer p.L f) :
    IsPer p.L (p.op t f) := by
  have br {a b : VF} (ha : IsPer p.L a) (hb : IsPer p.L b) :=
    IsPer.bil ha hb (IsTrAdv.bucBil lieBracket_op)
  rw [op_eq]
  intro j x
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    br (p.per_X t _).per (br (p.per_X t _).per hf) j x, br hu hf j x]

open Filter Topology in
theorem op_zero (t) (hf : f =ᶠ[𝓝 x] 0) :
    p.op t f x = 0 := by
  have br (a : VF) {b : VF} (hb : b =ᶠ[𝓝 x] 0) : lieBracket a b =ᶠ[𝓝 x] 0 := by
    simpa only [lieBracket_op.zero_right] using
      eventuallyEq_trAdv (hu := (EventuallyEq.refl _ a)) lieBracket_op hb
  rw [op_eq, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_eq_zero fun i _ => (br _ (br _ hf)).eq_of_nhds,
    smul_zero, (br _ hf).eq_of_nhds, Pi.zero_apply, sub_self]

/-- Operator on a gentle template: pay a linear factor of drift size and quadratic
factor of noise size (relative to template scale r). -/
theorem op_small (ht : t ∈ Ioo p.a p.b) {r σ ε}
    (hr : 0 < r) (hσ : 0 ≤ σ) (hε : 0 ≤ ε)
    (hn : JetBoundAt 2 1 r (noise p.V p.F t) x (r * σ))
    (hu : JetBoundAt 1 1 r (p.U t) x (r * ε * transient (t - p.a)))
    (hf : JetBoundAt 2 1 r f x A) :
    ‖p.op t f x‖ ≤ 8192 * (σ ^ 2 + ε) * A * transient (t - p.a) := by
  have hs :
      ‖∑ i, lieBracket (p.X t i) (lieBracket (p.X t i) f) x‖ ≤ 1024 * σ ^ 2 * A := by
    refine three_sum fun i => ?_
    have hx := p.jet_X_of_noise hn i
    refine ((hx.order (show 1 ≤ 2 by decide)).lieBracket
      (hx.lieBracket hf hr) hr).norm_le.trans ?_
    norm_num [pdCost]
    pay [hr, hσ, hf.nonneg]
  have hd := (hu.lieBracket (hf.order (by decide)) hr).norm_le
  norm_num [pdCost] at hd
  rw [op_eq, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  pay [hr, hσ, hε, hf.nonneg, p.transient_one ht, hs, hd]

end

/-! ## Time-dependent fields and equation in labels

Regularity of the paths of fields we work with; and how actual passive solutions
fit this framework, evolving by the label generator.
-/

local notation "I" => Icc p.a p.b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Suitable regularity of paths of fields, including
continuous dependence, and right continuous derivative. -/
structure Journey (f f' : ℝ → R3 → E) : Prop where
  reg : CxPer 2 p.L f I
  vel : CxRPer 0 p.L f' I
  dt : HasDtR f f' I

/-- Smooth version for differentiating the equation. -/
structure Strong (f f' : ℝ → R3 → E) : Prop where
  reg : CxPer ∞ p.L f I
  vel : CxRPer ∞ p.L f' I
  dt : HasDtR f f' I

theorem Strong.journey {p : Trial} {f f' : ℝ → R3 → E} (h : p.Strong f f') :
    p.Journey f f' :=
  ⟨h.reg.of_le (nat_le_infty 2), h.vel.of_le (nat_le_infty 0), h.dt⟩

/-- An actual solution. -/
abbrev TruePath (f : ℝ → VF) : Prop :=
  p.Strong f (fun t => p.op t (f t))

namespace Journey

variable {p} {f f' g g' : ℝ → R3 → E}

theorem const {g : R3 → E} (hg : SpatiallyPeriodic 2 p.L g) :
    p.Journey (fun _ => g) 0 :=
  ⟨hg.cxPer, .zero, .const _ _⟩

theorem sub (hf : p.Journey f f') (hg : p.Journey g g') :
    p.Journey (f - g) (f' - g') :=
  ⟨hf.reg.sub hg.reg, hf.vel.sub hg.vel p.setup.L_pos, hf.dt.sub hg.dt⟩

theorem weight (hf : p.Journey f f') {μ : R3 → ℝ} (hμ : SpatiallyPeriodic 2 p.L μ) :
    p.Journey (fun t x => μ x • f t x) (fun t x => μ x • f' t x) :=
  ⟨hμ.cxPer.bil0 hf.reg p.setup.L_pos .smul,
    (hμ.of_le (by decide)).cxRPer.bil0 hf.vel p.setup.L_pos .smul,
    fun x => (hf.dt x).map ((ContinuousLinearMap.lsmul ℝ ℝ) (μ x))⟩

theorem add (hf : p.Journey f f') (hg : p.Journey g g') :
    p.Journey (fun t x => f t x + g t x) (fun t x => f' t x + g' t x) :=
  ⟨hf.reg.add hg.reg, hf.vel.add hg.vel p.setup.L_pos, hf.dt.add hg.dt⟩

theorem map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : p.Journey f f') (T : E →L[ℝ] G) :
    p.Journey (fun t x => T (f t x)) (fun t x => T (f' t x)) :=
  ⟨hf.reg.lin0 p.setup.L_pos (.map T), hf.vel.lin0 p.setup.L_pos (.map T), hf.dt.map T⟩

theorem prod (hf : p.Journey f f') (hg : p.Journey g g') :
    p.Journey (fun t x => (f t x, g t x)) (fun t x => (f' t x, g' t x)) := by
  simpa using (hf.map (.inl ℝ E E)).add (hg.map (.inr ℝ E E))

theorem pair (hf : p.Journey f f') (hg : p.Journey g g') (δ : ℝ) :
    p.Journey (fun t x => stack δ (f t x) (g t x))
      (fun t x => stack δ (f' t x) (g' t x)) := by
  simpa only [Stack.apply] using (hf.prod hg).map (stackCLM δ)

end Journey

/-! ## Moving-frame calculation -/

/-- Complexification of frame velocity. -/
def H (t x) := ofRealVec ℂ (p.F.velocity t x)

/-- Physical velocity relative to the moving frame. -/
def rel := p.v - p.H

/-- Physical viscosity. -/
abbrev nu := viscosity p.V p.c

/-- Physical right-hand side with drift relative to frame. -/
def rhs (t) (f : VF) :=
  p.nu t • coordLaplacian f - lieBracket (p.rel t) f

theorem U_rel (t) : p.U t = pullVec (p.F t) (p.rel t) := rfl

theorem reg_H : CxRPer ∞ p.L p.H I :=
  (p.setup.periodic.cxPer_velocity.cxRPer p.setup.L_pos isCompact_Icc).lin0 p.setup.L_pos
    (.map (ofRealVec ℂ))

theorem reg_rel : CxRPer ∞ p.L p.rel I :=
  p.setup.reg.sub p.reg_H p.setup.L_pos

theorem reg_U : CxRPer ∞ p.L p.U I := by
  rw [funext p.U_rel]
  exact CxRPer.motionPull p.reg_rel p.setup.periodic le_rfl p.setup.L_pos isCompact_Icc

theorem brc_nu : BRCOn p.nu I := by
  unfold nu viscosity
  exact ⟨fun _ ht => (p.setup.cont.mono (subset_univ I) _ ht).div_const _,
    4, fun t _ => by pay⟩

theorem reg_rhs {f} (hf : CxPer ∞ p.L f I) :
    CxRPer ∞ p.L (fun t => p.rhs t (f t)) I := by
  have hL := p.setup.L_pos
  have hr := hf.cxRPer hL isCompact_Icc
  exact ((hr.lin hL (.coordLaplacian ℝ) (by decide)).smul_time p.brc_nu hL).sub
    (p.reg_rel.bil hr hL (IsTrAdv.bucBil lieBracket_op) (by simp) (by simp)) hL

/-- Physical diffusion fields (before pullback). -/
def e (i : Fin 3) : VF := fun _ => p.V⁻¹ • unitVec i

private theorem bracket_e (i) (f : VF) :
    lieBracket (p.e i) f = fun x => p.V⁻¹ • partialDeriv i f x := by
  unfold e
  rw [lieBracket_op.const_left, ← Complex.coe_smul]
  funext x
  rw [advect_smul_left, advect_unitVec, Complex.coe_smul]

theorem lap_scale (t) (f : VF) (x) :
    p.c t • (∑ i, p.V⁻¹ • p.V⁻¹ • partialDeriv i (partialDeriv i f) x) =
      p.nu t • coordLaplacian f x := by
  rw [← Finset.smul_sum, ← Finset.smul_sum, smul_smul, ← Complex.coe_smul, smul_smul]
  simp [nu, viscosity, div_eq_mul_inv, sq, coordLaplacian]

theorem lap_bracket (t) (f : VF) :
    p.nu t • coordLaplacian f =
    p.c t • (∑ i, lieBracket (p.e i) (lieBracket (p.e i) f)) := by
  funext x
  simp only [bracket_e, partialDeriv_const_smul, Pi.smul_apply, Finset.sum_apply]
  exact (p.lap_scale t f x).symm

variable {t : ℝ}

/-- Intertwine spatial operators by pullback (with drift correction). -/
theorem op_pull (ht : t ∈ I) {f} (hf : ContDiff ℝ ∞ f) :
    p.op t (pullVec (p.F t) f) = pullVec (p.F t) (p.rhs t f) := by
  have hbr {u g : VF} (hu : ContDiff ℝ 1 u) (hg : ContDiff ℝ 1 g) :=
    (p.F.pullVec_lieBracket t hu hg).symm
  have hf' := hf.of_le (nat_le_infty 1)
  have hd := hbr ((p.reg_rel.slice t ht).smooth.of_le (nat_le_infty 1)) hf'
  have hy (i) :
      lieBracket (p.X t i) (lieBracket (p.X t i) (pullVec (p.F t) f)) =
      pullVec (p.F t) (lieBracket (p.e i) (lieBracket (p.e i) f)) := by
    have he : ContDiff ℝ 1 (p.e i) := contDiff_const
    rw [show p.X t i = pullVec (p.F t) (p.e i) from p.complex_Y_eq_pullVec t i,
      hbr he hf']
    exact hbr he (contDiff_trAdv lieBracket_op contDiff_const hf (nat_le_infty 2))
  simp only [op_eq, U_rel, hd, hy, rhs, lap_bracket]
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, p.F.pullVec_apply,
    map_sub, map_smul, map_sum]

theorem rhs_eq (ht : t ∈ I) (f : VF) :
    p.rhs t f =
      (fun x => p.nu t • coordLaplacian f x - lieTwo (p.v t) f x + 0) + lieBracket (p.H t) f := by
  funext x
  have hv := (p.setup.reg.slice t ht).smooth.differentiable (by simp) x
  have hh := (p.reg_H.slice t ht).smooth.differentiable (by simp) x
  simp only [rhs, rel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, add_zero,
    lieTwo_of_coordDivergence_zero (congrFun (p.setup.sol t ht) x), lieBracket_op.sub_left_pi hv hh,
    ← sub_add]

/-- Arbitrary pullback of a passive solution follows the label equation.
The derivative of pullback contributes advection and stretching by H:
this accounts exactly for replacing v with the relative velocity in the physical RHS. -/
theorem truePath {w}
    (h : Evolves p.L p.V p.F p.v p.c p.a p.b w) :
    p.TruePath w := by
  obtain ⟨f, hf, hv, he⟩ := h
  have hw : CxPer ∞ p.L w I :=
    (CxPer.motionPull hf p.setup.periodic le_rfl).congr fun t ht => he t ht
  have ho (t) (ht : t ∈ I) : p.op t (w t) = pullVec (p.F t) (p.rhs t (f t)) := by
    rw [he t ht]
    exact p.op_pull ht (hf.slice t ht).smooth
  refine ⟨hw, ?_, ?_⟩
  · exact (CxRPer.motionPull (p.reg_rhs hf) p.setup.periodic le_rfl
      p.setup.L_pos isCompact_Icc).congr fun t ht => ho t ht
  · refine (HasDtR.motionPull hv (hf.toSpatialContDiffOn.of_le (nat_le_infty 1)) p.F).congr
      (fun t ht => he t ht) (fun t ht => ?_)
    rw [ho t ht, p.rhs_eq ht]
    rfl

/-! ## The no-spike principle -/

open Entropy
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {f f' : ℝ → R3 → G} {χ μ : R3 → ℝ} {z : ℝ → ℝ} {Y : ℝ → Fin 3 → R3 → R3}

/-- The entropy estimate with a weight μ. We conjugate the flux-form equation
by the weight, obtaining again a suitable flux-form equation. -/
theorem no_spike
    (hY : ∀ t i, SpatiallyPeriodic 1 p.L (Y t i)) (hD : ∀ t i, coordDivergence (Y t i) = 0)
    (hz : Budget p.a p.b z) (reg : SpatiallyPeriodic 2 p.L μ) (pos : ∀ x, 0 < μ x)
    (calm : ∀ t ∈ Ioo p.a p.b, ∀ i x, |advect (Y t i) μ x| ≤ p.q ^ 4 * z t * μ x)
    (hf : p.Journey f f')
    (hχ : SpatiallyPeriodic 1 p.L χ) (hc : ∀ x, χ x ∈ Icc 0 1)
    (hs : ∀ t ∈ Ioo p.a p.b, Flux p.L (Y t) (p.q ^ (3.75 : ℝ))
      (z t) (fun x => z t / μ x) (Function.support χ) (f t) (f' t))
    (hcut : ∀ t ∈ Ioo p.a p.b, ∀ x, Transition p.toRoom (p.q / 4) (z t)
      (fun i => advect (Y t i) χ x) ‖μ x • f t x‖)
    (hi : ∀ x, χ x ≠ 0 → ‖μ x • f p.a x‖ ≤ 1 - p.q / 4)
    (ht : t ∈ I)
    {x} (hd : ∀ y ∈ Metric.closedBall x ((p.M ^ 4096)⁻¹),
      ‖fderiv ℝ (fun u => μ u • f t u) y‖ ≤ p.M ^ 2048)
    (hx : ∀ y ∈ Metric.closedBall x ((p.M ^ 4096)⁻¹), χ y = 1) :
    ‖μ x • f t x‖ < 1 := by
  have hw := hf.weight reg
  refine Entropy.no_spike p.L_range ⟨le_rfl, by pay⟩ (hw.reg.of_le (by decide))
    (bound_of_cxRPer hw.vel p.setup.L_pos) hw.dt hz hχ hc ?_ hi ht hd hx
  intro s hs'
  refine Flux.slice ?_ (hz.one_le s hs') (hY s) (hD s) (hcut s hs')
  exact (hs s hs').weight (hz.one_le s hs')
    ((hf.reg.slice s (Ioo_subset_Icc_self hs')).smooth.differentiable (by decide))
    (reg.of_le (by decide)) pos (calm s hs')

end Trial

end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes
