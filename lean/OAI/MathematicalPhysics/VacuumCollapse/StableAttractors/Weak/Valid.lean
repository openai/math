module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Algebra and pairing rules for weak representatives

We work throughout in the finite-dimensional setting. The basic API
here is for `Valid` (test domain `D`, need not be open); the germ-local
versions are derived from this in `Germ`.

Besides testing against real scalars, we also have convergence of
pairings with operator-valued tests, by expanding along a basis (see
`opProbe_expand`). In particular can both test and operate with matrices
depending smoothly on space. We give parallel sets of rules for operator,
complex and scalar pairings, reducing to operator pairings; complex
pairings because e.g. for an oscillatory exponential it is convenient
to write scalar multiplication rather than application of an operator.
Often the reduction is definitional. Some proofs use `(term :)` to
prevent costly defeq attempts during elaboration.

Some pairing rules hold by trivial manipulation under the integral,
even without convergence; we have validity hypotheses there as well
(for a uniform API and because only then are the rules meaningful).
Local unused-variable linter suppression on those.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option linter.unusedSectionVars false -- standard finite dimensional setting throughout

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
section
variable {D S : Set E} {x : E}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FDReal Z]
variable {u v : 𝒲 (E → V)} {f : E → V} {φ : E → ℝ} {θ : E → V →L[ℝ] W}

/-! ### Convergence and linearity in tests -/

namespace Internal

def opProbe (f : E → V) (θ : E → V →L[ℝ] W) : W := ∫ y, θ y (f y)

theorem opProbe_linear (hf : COn ⊤ f D) : TestLinear D (opProbe (W := W) f) where
  add h g := integral_add (h.apply_right hf).integrable (g.apply_right hf).integrable
  smul _ r := integral_smul r _

theorem opProbe_pd (hf : COn ⊤ f D) (h : Test D θ) (i : ι) :
    opProbe (pd i f) θ = -opProbe f (pd i θ) := /-impl-/ by
  have := IsAxesVolume.haar E
  exact by_parts volume (.id ℝ (V →L[ℝ] W)) i h.compact Set.inter_subset_left
    (fun _ _ => CAt.lower h.smooth.contDiffAt le_top)
    (fun _ hy => (hf _ (h.supp hy)).lower le_top)

theorem opProbe_rank (hf : COn ⊤ f D) (hφ : Test D φ) (c : V →L[ℝ] W) :
    opProbe f (fun y => φ y • c) = c (probe f φ) := by
  unfold probe
  rw [← c.integral_comp_comm (hφ.smul_right hf).integrable]
  simp only [map_smul]
  rfl

end Internal
open Internal

section
omit [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
theorem TestLinear.pull {L : (E → W) → Z} (h : TestLinear D L)
    (c : V →L[ℝ] W) : TestLinear D (fun φ => L (fun y => c (φ y))) where
  add g g' := by
    simp only [Pi.add_apply, map_add]
    exact h.add (g.clm c) (g'.clm c)
  smul g r := by
    simp only [Pi.smul_apply, map_smul]
    exact h.smul (g.clm c) r

theorem TestLinear.limit {I : Type} {l : Filter I} [l.NeBot]
    {A : I → (E → V) → W} {L : (E → V) → W}
    (ha : ∀ i, TestLinear D (A i))
    (hl : ∀ ⦃φ⦄, Test D φ → Tendsto (A · φ) l (𝓝 (L φ))) :
    TestLinear D L where
  add g g' := tendsto_nhds_unique (hl (g.add g'))
    (((hl g).add (hl g')).congr fun i => ((ha i).add g g').symm)
  smul g r := tendsto_nhds_unique (hl (g.const_smul r))
    (((hl g).const_smul r).congr fun i => ((ha i).smul g r).symm)

theorem Test.pd_clm {ψ : E → V} (h : Test D ψ) (i : ι) (c : V →L[ℝ] W) :
    StableAttractors.pd i (fun y => c (ψ y)) = fun y => c (StableAttractors.pd i ψ y) :=
  funext fun _ => StableAttractors.pd_clm i c (h.smooth.differentiable (by simp) _)

end

theorem probe_linear (hf : COn ⊤ f D) : TestLinear D (probe f) :=
  (opProbe_linear hf).pull (ContinuousLinearMap.lsmul ℝ ℝ)

theorem probe_pd (hf : COn ⊤ f D) (hφ : Test D φ) (i : ι) :
    probe (pd i f) φ = -probe f (pd i φ) := by
  have e := opProbe_pd hf (hφ.clm (ContinuousLinearMap.lsmul ℝ ℝ)) i
  rw [hφ.pd_clm] at e
  exact e

theorem Valid.pair_linear (h : Valid D u) : TestLinear D (pair u) :=
  TestLinear.limit
    (fun n => probe_linear (@h.smooth ⟨n⟩)) (fun _ hφ => h.conv hφ)

theorem Valid.pair_tendsto (h : Valid D u) (hφ : Test D φ) :
    Tendsto (seq (probe u φ)) atTop (𝓝 (pair u φ)) :=
  h.conv hφ

namespace Internal

variable {τ : Type} [Fintype τ]

omit ι in
def coeff (b : Module.Basis τ ℝ V) (i : τ) : V →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

theorem opProbe_expand (hf : COn ⊤ f D) (h : Test D θ)
    (b : Module.Basis τ ℝ (V →L[ℝ] W)) :
    opProbe f θ = ∑ i, b i (probe f (fun y => coeff b i (θ y))) := by
  let F i y := coeff b i (θ y)
  have t i : Test D (F i) := h.clm (coeff b i)
  have s : θ = ∑ i, fun y => F i y • b i := funext fun y => by
    rw [Finset.sum_apply]
    exact (b.sum_repr _).symm
  conv => lhs; rw [s]
  rw [(opProbe_linear hf).sum fun i _ =>
    (t i).smul_right (fun _ _ => CAt.const _)]
  exact Finset.sum_congr rfl fun i _ => opProbe_rank hf (t i) _

theorem opProbe_tendsto (h : Valid D u) (hθ : Test D θ)
    (b : Module.Basis τ ℝ (V →L[ℝ] W)) :
    Tendsto (seq (opProbe u θ)) atTop
      (𝓝 (∑ i, b i (pair u (fun y => coeff b i (θ y))))) :=
  (tendsto_finsetSum _ (fun i _ => (b i).continuous.continuousAt.tendsto.comp
    (h.pair_tendsto (hθ.clm (coeff b i))))).congr fun n =>
      (opProbe_expand (@h.smooth ⟨n⟩) hθ b).symm

end Internal

/-- Representatives converge against operator-valued tests as well. -/
theorem Valid.opPair_tendsto (h : Valid D u) (hθ : Test D θ) :
    Tendsto (seq (∫ y, θ y (u y))) atTop (𝓝 (opPair u θ)) :=
  converges_of_tendsto (opProbe_tendsto h hθ (Module.finBasis ℝ _))

theorem Valid.opPair_linear (h : Valid D u) :
    TestLinear D (opPair (W := W) u) :=
  TestLinear.limit
    (fun n => opProbe_linear (@h.smooth ⟨n⟩)) (fun _ hθ => h.opPair_tendsto hθ)

theorem Valid.opPair_rank (h : Valid D u) (hφ : Test D φ) (c : V →L[ℝ] W) :
    opPair u (fun y => φ y • c) = c (pair u φ) :=
  wlim_eq ((c.continuous.continuousAt.tendsto.comp (h.pair_tendsto hφ)).congr
    fun n => (opProbe_rank (@h.smooth ⟨n⟩) hφ c).symm)

theorem opPair_eq (h : Valid D u) (g : Valid D v)
    (he : ∀ ⦃φ⦄, Test D φ → pair u φ = pair v φ)
    (hθ : Test D θ) :
    opPair u θ = opPair v θ := by
  let b := Module.finBasis ℝ (V →L[ℝ] W)
  exact (wlim_eq (opProbe_tendsto h hθ b)).trans
    ((Finset.sum_congr rfl fun i _ =>
      congrArg (b i) (he (hθ.clm (coeff b i)))).trans (wlim_eq (opProbe_tendsto g hθ b)).symm)

/-! ### Regular representatives -/

theorem valid_fixed (hf : COn ⊤ f D) : Valid D f :=
  ⟨hf, fun _ => converges_of_tendsto tendsto_const_nhds⟩

theorem Valid.zero : Valid D (fun _ => (0 : V)) :=
  valid_fixed (fun _ _ => CAt.const _)

theorem pair_fixed (f : E → V) (φ : E → ℝ) : pair f φ = probe f φ :=
  wlim_eq tendsto_const_nhds

theorem pair_zero (φ : E → ℝ) : pair (fun _ => (0 : V)) φ = 0 := by
  rw [pair_fixed]
  simp [probe]

theorem opPair_fixed (f : E → V) (θ : E → V →L[ℝ] W) :
    opPair f θ = ∫ y, θ y (f y) :=
  wlim_eq tendsto_const_nhds

/-! ### Algebra -/

theorem Valid.op (h : Valid D u) {A : E → V →L[ℝ] W} (ha : COn ⊤ A D) :
    Valid D (fun y => A y (u y)) := by
  refine ⟨fun x hx => (ha x hx).clm_apply (h.smooth x hx), fun {φ} hφ => ?_⟩
  have t := converges_of_tendsto (h.opPair_tendsto (hφ.smul_right ha))
  exact t

set_option linter.unusedVariables false in
theorem Valid.pair_op (h : Valid D u) {A : E → V →L[ℝ] W} (ha : COn ⊤ A D)
    (hφ : Test D φ) :
    pair (fun y => A y (u y)) φ = opPair u (fun y => φ y • A y) :=
  rfl

theorem Valid.clm (h : Valid D u) (c : V →L[ℝ] W) :
    Valid D (fun y => c (u y)) :=
  h.op (fun _ _ => CAt.const c)

theorem Valid.pair_clm (h : Valid D u) (c : V →L[ℝ] W)
    (hφ : Test D φ) :
    pair (fun y => c (u y)) φ = c (pair u φ) :=
  h.opPair_rank hφ c

private theorem op_add_limit (h : Valid D u) (g : Valid D v) (ht : Test D θ) :
    Tendsto (seq (opProbe (u + v) θ)) atTop (𝓝 (opPair u θ + opPair v θ)) := by
  refine ((h.opPair_tendsto ht).add (g.opPair_tendsto ht)).congr fun n => ?_
  let : Tick := ⟨n⟩
  change (∫ y, θ y (u y)) + (∫ y, θ y (v y)) = ∫ y, θ y (u y + v y)
  simp only [map_add]
  exact (integral_add (ht.apply_right h.smooth).integrable
    (ht.apply_right g.smooth).integrable).symm

private theorem add_limit (h : Valid D u) (g : Valid D v) (hφ : Test D φ) :
    Tendsto (seq (probe (u + v) φ)) atTop (𝓝 (pair u φ + pair v φ)) :=
  (op_add_limit h g (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℝ)) :)

theorem Valid.add (h : Valid D u) (g : Valid D v) :
    Valid D (u + v) :=
  ⟨fun x hx => (h.smooth x hx).add (g.smooth x hx),
    fun hφ => converges_of_tendsto (add_limit h g hφ)⟩

theorem Valid.pair_add (h : Valid D u) (g : Valid D v)
    (hφ : Test D φ) :
    pair (u + v) φ = pair u φ + pair v φ :=
  wlim_eq (add_limit h g hφ)

theorem Valid.neg (h : Valid D u) :
    Valid D (-u) :=
  h.clm (-ContinuousLinearMap.id ℝ V)

theorem Valid.pair_neg (h : Valid D u)
    (hφ : Test D φ) :
    pair (-u) φ = -pair u φ :=
  h.pair_clm (-ContinuousLinearMap.id ℝ V) hφ

theorem Valid.sub (h : Valid D u) (g : Valid D v) :
    Valid D (u - v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Valid.pair_sub (h : Valid D u) (g : Valid D v)
    (hφ : Test D φ) :
    pair (u - v) φ = pair u φ - pair v φ := by
  simp only [sub_eq_add_neg]
  rw [h.pair_add g.neg hφ, g.pair_neg hφ]

theorem Valid.smul (h : Valid D u) {a : E → ℝ} (ha : COn ⊤ a D) :
    Valid D (fun y => a y • u y) :=
  h.op (A := fun y => ContinuousLinearMap.lsmul ℝ ℝ (a y))
    (fun x hx => (ha x hx).clm _)

set_option linter.unusedVariables false in
theorem Valid.pair_smul (h : Valid D u) {a : E → ℝ} (ha : COn ⊤ a D)
    (hφ : Test D φ) :
    pair (fun y => a y • u y) φ = pair u (fun y => a y * φ y) := by
  simp only [pair, probe, ← smul_assoc, smul_eq_mul]
  simp_rw [mul_comm (φ _)]

private theorem pd_limit (h : Valid D u) (hφ : Test D φ) (i : ι) :
    Tendsto (seq (probe (pd i u) φ)) atTop (𝓝 (-pair u (pd i φ))) :=
  (h.pair_tendsto (hφ.pd i)).neg.congr fun n => (probe_pd (@h.smooth ⟨n⟩) hφ i).symm

theorem Valid.pd (h : Valid D u) (i : ι) :
    Valid D (StableAttractors.pd i u) :=
  ⟨h.smooth.pd i le_top, fun hφ => converges_of_tendsto (pd_limit h hφ i)⟩

theorem Valid.pair_pd (h : Valid D u) (i : ι)
    (hφ : Test D φ) :
    pair (StableAttractors.pd i u) φ = -pair u (StableAttractors.pd i φ) :=
  wlim_eq (pd_limit h hφ i)

/-! ### Operator pairings -/

theorem Valid.opPair_add (h : Valid D u) (g : Valid D v)
    {φ : E → V →L[ℝ] Z} (hφ : Test D φ) :
    opPair (u + v) φ = opPair u φ + opPair v φ :=
  wlim_eq (op_add_limit h g hφ)

theorem Valid.opPair_neg (h : Valid D u)
    {φ : E → V →L[ℝ] Z} (hφ : Test D φ) :
    opPair (-u) φ = -opPair u φ := by
  apply wlim_eq
  refine (h.opPair_tendsto hφ).neg.congr fun n => ?_
  simp only [seq, Pi.neg_apply, map_neg, integral_neg]

theorem Valid.opPair_sub (h : Valid D u) (g : Valid D v)
    {φ : E → V →L[ℝ] Z} (hφ : Test D φ) :
    opPair (u - v) φ = opPair u φ - opPair v φ := by
  simp only [sub_eq_add_neg]
  rw [h.opPair_add g.neg hφ, g.opPair_neg hφ]

set_option linter.unusedVariables false in
theorem Valid.opPair_clm (h : Valid D u) (c : V →L[ℝ] W)
    {φ : E → W →L[ℝ] Z} (hφ : Test D φ) :
    opPair (fun y => c (u y)) φ = opPair u (fun y => (φ y).comp c) :=
  rfl

set_option linter.unusedVariables false in
theorem Valid.opPair_smul (h : Valid D u) {a : E → ℝ} (ha : COn ⊤ a D)
    {φ : E → V →L[ℝ] Z} (hφ : Test D φ) :
    opPair (fun y => a y • u y) φ = opPair u (fun y => a y • φ y) := by
  simp only [opPair, map_smul, smul_apply]

set_option linter.unusedVariables false in
theorem Valid.opPair_op (h : Valid D u) {A : E → V →L[ℝ] W} (ha : COn ⊤ A D)
    {φ : E → W →L[ℝ] Z} (hφ : Test D φ) :
    opPair (fun y => A y (u y)) φ = opPair u (fun y => (φ y).comp (A y)) :=
  rfl

theorem Valid.opPair_pd (h : Valid D u) (i : ι)
    {φ : E → V →L[ℝ] Z} (hφ : Test D φ) :
    opPair (StableAttractors.pd i u) φ = -opPair u (StableAttractors.pd i φ) :=
  wlim_eq ((h.opPair_tendsto (hφ.pd i)).neg.congr fun n =>
    (opProbe_pd (@h.smooth ⟨n⟩) hφ i).symm)

theorem Valid.pds (h : Valid D u) (w : List ι) : Valid D (StableAttractors.pds w u) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pd i

end

/-! ### Complex pairings -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FDReal W]
variable {D : Set E} {u v : 𝒲 (E → V)} {φ : E → ℂ}

theorem Valid.cPair_tendsto (h : Valid D u) (hφ : Test D φ) :
    Tendsto (seq (∫ y, φ y • u y)) atTop (𝓝 (cPair u φ)) :=
  (h.opPair_tendsto (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ)) :)

theorem Valid.cPair_linear (h : Valid D u) : TestLinear D (cPair u) :=
  ((h.opPair_linear (W := V)).pull (ContinuousLinearMap.lsmul ℝ ℂ) :)

theorem Valid.cPair_test_smul (h : Valid D u) (hφ : Test D φ) (z : ℂ) :
    cPair u (z • φ) = z • cPair u φ := by
  apply wlim_eq
  refine ((h.cPair_tendsto hφ).const_smul z).congr fun n => ?_
  simp only [seq, Pi.smul_apply, smul_assoc, integral_smul]

theorem Valid.cPair_eq (h : Valid D u) (hφ : Test D φ) :
    cPair u φ = pair u (fun y => (φ y).re) + Complex.I • pair u (fun y => (φ y).im) := by
  apply wlim_eq
  have tr := hφ.clm Complex.reCLM
  have ti := hφ.clm Complex.imCLM
  refine ((h.pair_tendsto tr).add ((h.pair_tendsto ti).const_smul Complex.I)).congr fun n => ?_
  simp only [seq, probe]
  have hf := @h.smooth ⟨n⟩
  rw [← integral_smul, ← integral_add (tr.smul_right hf).integrable
    ((ti.smul_right hf).integrable.fun_smul Complex.I)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, ← Complex.coe_smul, ← mul_smul,
    mul_comm Complex.I, ← add_smul, Complex.re_add_im]

theorem cPair_fixed (f : E → V) (φ : E → ℂ) :
    cPair f φ = ∫ y, φ y • f y :=
  wlim_eq tendsto_const_nhds

theorem Valid.cPair_add (h : Valid D u) (g : Valid D v)
    (hφ : Test D φ) :
    cPair (u + v) φ = cPair u φ + cPair v φ :=
  (h.opPair_add g (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ)) :)

theorem Valid.cPair_neg (h : Valid D u)
    (hφ : Test D φ) :
    cPair (-u) φ = -cPair u φ :=
  (h.opPair_neg (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ)) :)

theorem Valid.cPair_sub (h : Valid D u) (g : Valid D v)
    (hφ : Test D φ) :
    cPair (u - v) φ = cPair u φ - cPair v φ :=
  (h.opPair_sub g (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ)) :)

set_option linter.unusedVariables false in
theorem Valid.cPair_smul (h : Valid D u) {a : E → ℝ} (ha : COn ⊤ a D)
    (hφ : Test D φ) :
    cPair (fun y => a y • u y) φ = cPair u (fun y => a y • φ y) := by
  simp only [cPair, smul_assoc, smul_comm (φ _)]

theorem Valid.cPair_pd (h : Valid D u) (i : ι)
    (hφ : Test D φ) :
    cPair (StableAttractors.pd i u) φ = -cPair u (StableAttractors.pd i φ) := by
  have e := h.opPair_pd i (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ))
  rw [hφ.pd_clm] at e
  exact e

theorem Valid.csmul (h : Valid D u) {a : E → ℂ} (ha : COn ⊤ a D) :
    Valid D (fun y => a y • u y) :=
  h.op (A := fun y => ContinuousLinearMap.lsmul ℝ ℂ (a y))
    (fun x hx => (ha x hx).clm _)

set_option linter.unusedVariables false in
theorem Valid.cPair_csmul (h : Valid D u) {a : E → ℂ} (ha : COn ⊤ a D) (hφ : Test D φ) :
    cPair (fun y => a y • u y) φ = cPair u (fun y => a y * φ y) := by
  simp only [cPair, mul_comm (a _), mul_smul]

theorem Valid.cPair_clm (h : Valid D u) (c : V →L[ℂ] W) (hφ : Test D φ) :
    cPair (fun y => c (u y)) φ = c (cPair u φ) := by
  let d := c.restrictScalars ℝ
  refine ((h.clm d).cPair_eq hφ).trans ?_
  rw [h.cPair_eq hφ, map_add, map_smul]
  exact congrArg₂ (· + ·)
    (h.pair_clm d (hφ.clm Complex.reCLM))
    (congrArg (Complex.I • ·) (h.pair_clm d (hφ.clm Complex.imCLM)))

end

/-! ### Locality -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {D S : Set E} {u v : 𝒲 (E → V)}

theorem probe_congr {φ : E → ℝ} {f g : E → V}
    (h : Set.EqOn f g D) (hφ : Test D φ) : probe f φ = probe g φ := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : φ y = 0
  · simp [hy]
  simp only [h (hφ.mem hy)]

theorem Valid.mono (h : Valid D u) (hs : S ⊆ D) : Valid S u :=
  ⟨fun x hx => h.smooth x (hs hx), fun hφ => h.conv (hφ.mono hs)⟩

theorem Valid.congr (h : Valid D u)
    (hg : ∀ [Tick], ∀ x ∈ D, u =ᶠ[𝓝 x] v) :
    Valid D v := by
  refine ⟨fun x hx => (h.smooth x hx).congr (hg x hx).symm, fun {φ} hφ => ?_⟩
  exact converges_of_tendsto ((h.pair_tendsto hφ).congr fun n =>
    probe_congr (fun x hx => (@hg ⟨n⟩ x hx).eq_of_nhds) hφ)

theorem pair_congr {φ : E → ℝ} (h : ∀ [Tick], Set.EqOn u v D) (hφ : Test D φ) :
    pair u φ = pair v φ :=
  congrArg (@wlim V _ _) (funext fun _ => probe_congr h hφ)

theorem valid_of_loc (h : ∀ x ∈ D, ∃ S ∈ 𝓝 x, Valid (D ∩ S) u) :
    Valid D u := by
  choose U hU hv using (fun x : D => h x x.property)
  have sm [Tick] : COn ⊤ u D :=
    fun x hx => (hv ⟨x, hx⟩).smooth x ⟨hx, mem_of_mem_nhds (hU ⟨x, hx⟩)⟩
  refine ⟨sm, fun {φ} hφ => ?_⟩
  obtain ⟨s, f, t, rfl⟩ := hφ.partition (U := U) fun x hx => ⟨_, hU ⟨x, hx⟩⟩
  exact converges_of_tendsto ((tendsto_finsetSum s fun i _ =>
    (hv i).pair_tendsto (t i)).congr fun n =>
      ((probe_linear (@sm ⟨n⟩)).sum fun i _ => (t i).mono Set.inter_subset_left).symm)

theorem WOn.valid (h : WOn u D) : Valid D u := by
  refine valid_of_loc fun x hx => ?_
  obtain ⟨S, hS, hs⟩ := h x hx
  exact ⟨S, hS, hs.mono Set.inter_subset_right⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
