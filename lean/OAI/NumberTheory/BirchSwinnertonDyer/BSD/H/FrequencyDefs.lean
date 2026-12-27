module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]


namespace Frequency

/-- Pushforward of a measure with zero value for maps that are not a.e.
measurable. This specifies the frequency measures for an arbitrary measurable
structure on the inner product space. -/
def mapOrZero {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) : Measure Y :=
  open scoped Classical in
  if h : AEMeasurable f μ then Measure.mapₗ (h.mk f) μ else 0

lemma mapOrZero_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (h : AEMeasurable f μ) :
    mapOrZero μ f = μ.map f := by
  rw [mapOrZero, dite_eq_left h, Measure.mapₗ_mk_apply_of_aemeasurable h]

/-- Law of a sum of independent standard Gaussians along the standard
orthonormal basis, using zero when the sum is not a.e. measurable. -/
def coordinateGaussian : Measure E :=
  mapOrZero (Measure.pi (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1))
    (fun x ↦ ∑ i, x i • stdOrthonormalBasis ℝ E i)

/-- For the Borel structure, the coordinate sum is measurable and its law is
the standard Gaussian measure on E. -/
lemma coordinateGaussian_eq : coordinateGaussian = stdGaussian E := by
  unfold coordinateGaussian stdGaussian
  apply mapOrZero_eq
  apply Continuous.aemeasurable
  fun_prop

omit [BorelSpace E] in
instance : IsFiniteMeasure (coordinateGaussian : Measure E) := by
  unfold coordinateGaussian mapOrZero
  split
  next h =>
    rw [Measure.mapₗ_mk_apply_of_aemeasurable h]
    infer_instance
  next => infer_instance

instance : IsProbabilityMeasure (coordinateGaussian : Measure E) := by
  rw [coordinateGaussian_eq]
  infer_instance

/-- Rayleigh distribution -/
def ray : Measure ℝ :=
  (volume.restrict (Set.Ioi (0:ℝ))).withDensity
    (fun r => ENNReal.ofReal (r * Real.exp (-(r^2/2))))

/-- Basic packet: Gaussian times an independent Rayleigh radius.
Every one-dimensional projection has the Laplace law of scale 1. -/
def packet : Measure E :=
  mapOrZero (ray.prod coordinateGaussian) (fun p => p.1 • p.2)

lemma packet_eq_map :
    (packet : Measure E) = (ray.prod (stdGaussian E)).map (fun p => p.1 • p.2) := by
  rw [packet, coordinateGaussian_eq, mapOrZero_eq _ _ (by fun_prop)]

end Frequency

/-- Finite-temperature frequency measure, intended for t>0. -/
def nu (t : ℝ) : Measure E :=
  (ENNReal.ofReal (2/t) • Measure.sum fun n : ℕ =>
    Frequency.mapOrZero Frequency.packet fun x => (t / (n+1 : ℝ)) • x
  ).restrict {(0:E)}ᶜ

/-- Limiting frequency measure. Written in inverse scale. -/
def Lam : Measure E :=
  (ENNReal.ofReal (Real.sqrt (2*Real.pi)) •
    Frequency.mapOrZero ((volume.restrict (Set.Ioi (0:ℝ))).prod Frequency.coordinateGaussian)
      (fun p => p.1⁻¹ • p.2)
  ).restrict {(0:E)}ᶜ

lemma Lam_eq_restrict : (Lam : Measure E) =
    (ENNReal.ofReal (Real.sqrt (2*Real.pi)) •
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (stdGaussian E)).map
        (fun p => p.1⁻¹ • p.2)).restrict {(0:E)}ᶜ := by
  rw [Lam, Frequency.coordinateGaussian_eq, Frequency.mapOrZero_eq _ _ (by fun_prop)]

/-- Gaussian width -/
def gwidth (s : Finset E) : ℝ :=
  if h : s.Nonempty then
    Real.sqrt (2*Real.pi) *
      ∫ q : E, s.sup' h (⟪·,q⟫) ∂Frequency.coordinateGaussian
  else 0

lemma gwidth_eq (s : Finset E) :
    gwidth s = if h : s.Nonempty then
      Real.sqrt (2*Real.pi) * ∫ q, s.sup' h (⟪·,q⟫) ∂stdGaussian E
    else 0 := by
  rw [gwidth, Frequency.coordinateGaussian_eq]

def adj (f : E →ₗᵢ[ℝ] F) : F →L[ℝ] E :=
  f.toContinuousLinearMap.adjoint

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

lemma inner_adj (f : E →ₗᵢ[ℝ] F) (x y) :
    ⟪x,adj f y⟫ = ⟪f x,y⟫ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

@[simp] lemma adj_apply (f : E →ₗᵢ[ℝ] F) (x) :
    adj f (f x) = x := by
  refine ext_inner_left ℝ ?_
  simp [inner_adj]

lemma Pair.eval_adj (a : Pair E) (f : E →ₗᵢ[ℝ] F) (q : F) :
    a.eval (adj f q) = (a.mapX f).eval q :=
  congrArg (· + a.2) (inner_adj _ _ _)

@[simp] lemma adj_equiv (e : E ≃ₗᵢ[ℝ] F) (y) :
    adj e.toLinearIsometry y = e.symm y :=
  DFunLike.congr_fun e.adjoint_eq_symm y

@[simp] lemma adj_plane (x : Plane) :
    adj Base.plane x = x.fst := by
  refine ext_inner_left ℝ ?_
  simp [inner_adj, WithLp.prod_inner_apply]

/-- Axis line -/
def rayIso {e : E} (he : ‖e‖ = 1) : ℝ →ₗᵢ[ℝ] E where
  toFun t := t • e
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..
  norm_map' t := by simp [norm_smul,he]

@[simp] lemma adj_rayIso {e : E} (he : ‖e‖ = 1) (q) :
    adj (rayIso he) q = ⟪e,q⟫ := by
  simpa [rayIso] using inner_adj (rayIso he) 1 q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
