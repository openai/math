module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Successive observations through escape (§8)

We can allow arbitrary finite histories, not necessarily in time order,
mixing sharp windows (position or momentum) with continuous anti-Wick tests.
Here we take limits with a countably generated filter and times depending
continuously on a parameter in a first-countable space (e.g. Euclidean
space, to vary all the times jointly).

Also included: strong limits as sharp windows vary, at fixed h.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace OAI.MathematicalPhysics.NewtonianGravity.Five
open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Sharp projections and strong convergence -/

namespace Sharp

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasureSpace X]
  {ι : Type} {l : Filter ι}

/-- A family of contractions converging strongly. -/
structure Strong (l : Filter ι) (P : ι → H →L[ℂ] H) (p : H →L[ℂ] H) : Prop where
  le (i v) : ‖P i v‖ ≤ ‖v‖
  lim {w : ι → H} {v} : Tendsto w l (𝓝 v) → Tendsto (fun i => P i (w i)) l (𝓝 (p v))

variable {P Q : ι → H →L[ℂ] H} {p q : H →L[ℂ] H}

theorem Strong.comp (hP : Strong l P p) (hQ : Strong l Q q) :
    Strong l (fun i => P i ∘L Q i) (p ∘L q) :=
  ⟨fun i v => (hP.le i _).trans (hQ.le i v), fun h => hP.lim (hQ.lim h)⟩

theorem Strong.weight (hP : Strong l P p) (ψ : Ensemble H) :
    Tendsto (fun i => ψ.weight (P i)) l (𝓝 (ψ.weight p)) :=
  tendsto_tsum_of_dominated_convergence ψ.mass_one.summable
    (fun _ => (hP.lim tendsto_const_nhds).norm.pow 2)
    (.of_forall fun i _ => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hP.le i _) 2))

theorem Strong.tendsto (hP : Strong l P 1) (ψ : Ensemble H) :
    Tendsto (fun i => ψ.weight (P i)) l (𝓝 1) := by
  rw [← (show ψ.weight (1 : H →L[ℂ] H) = 1 from ψ.mass_one.tsum_eq)]
  exact hP.weight ψ

variable (U : H ≃ₗᵢ[ℂ] Wave X) {s : Set X}

/-- For measurable windows, projection after unitary change of representation. -/
def cut (s : Set X) : H →L[ℂ] H :=
  U.symm.toLinearIsometry.toContinuousLinearMap ∘L onSet s ∘L
    U.toLinearIsometry.toContinuousLinearMap

theorem cut_apply (s : Set X) (v : H) :
    cut U s v = U.symm (onSet s (U v)) := rfl

theorem cut_norm (hs : MeasurableSet s) (v : H) :
    ‖cut U s v‖ ^ 2 = (sqLaw (U v)).real s := by
  rw [cut_apply, U.symm.norm_map, norm_onSet_sq hs]

theorem cut_compl (hs : MeasurableSet s) (v : H) :
    cut U sᶜ v = v - cut U s v := by
  rw [cut_apply, cut_apply, onSet_compl hs, map_sub, U.symm_apply_apply]

theorem cut_inner (hs : MeasurableSet s) (v w : H) :
    ⟪cut U s v, w⟫_ℂ = ⟪v, cut U s w⟫_ℂ := by
  rw [cut_apply, cut_apply, U.symm.inner_map_eq_flip, U.symm_symm,
    onSet_inner hs, U.inner_map_eq_flip]

theorem strong_cut [l.IsCountablyGenerated] {A : ι → Set X} (m : ∀ i, MeasurableSet (A i))
    (ms : MeasurableSet s) (h : ∀ᵐ x, ∀ᶠ i in l, x ∈ A i ↔ x ∈ s) :
    Strong l (fun i => cut U (A i)) (cut U s) := by
  have le (i v) : ‖cut U (A i) v‖ ≤ ‖v‖ := by
    rw [cut_apply, U.symm.norm_map]
    exact (norm_onSet_le ..).trans_eq (U.norm_map _)
  refine ⟨le, ?_⟩
  intro w v hw
  have hv : Tendsto (fun i => cut U (A i) v) l (𝓝 (cut U s v)) := by
    refine (U.symm.continuous.tendsto _).comp <|
      tendsto_mult (memLp_indicator_one ms) (.of_forall fun i => memLp_indicator_one (m i))
        (.of_forall fun _ => .of_forall (norm_indicator_one_le _)) ?_ (U v)
    exact h.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun _ hi =>
      by by_cases hxs : x ∈ s <;> simp [hi, hxs])
  refine hv.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp hw))
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact le i _

theorem exhausts_cut [l.IsCountablyGenerated] {A : ι → Set X} (m : ∀ i, MeasurableSet (A i))
    (h : ∀ x, ∀ᶠ i in l, x ∈ A i) : Strong l (fun i => cut U (A i)) 1 := by
  have e : cut U univ = 1 := by
    ext v; rw [cut_apply, onSet_univ, U.symm_apply_apply]; rfl
  rw [← e]
  exact strong_cut U m .univ (.of_forall fun x => by simpa using h x)

end Sharp

/-! ## Histories -/

/-- Continuous convergence at points of `good` (not just within `good`).
This gives uniform convergence on compact subsets of `good`. -/
def Tracks {ι T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    (l : Filter ι) (f : ι → T → Y) (g : T → Y) (good : Set T) : Prop :=
  ∀ t ∈ good, Tendsto (Function.uncurry f) (l ×ˢ 𝓝 t) (𝓝 (g t))

theorem Tracks.tendsto {ι T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    {l : Filter ι} {f : ι → T → Y} {g : T → Y} {good : Set T} (h : Tracks l f g good)
    {t : T} (hg : t ∈ good) {τ : ι → T} (ht : Tendsto τ l (𝓝 t)) :
    Tendsto (fun i => f i (τ i)) l (𝓝 (g t)) :=
  (h t hg).comp (tendsto_id.prodMk ht)

theorem Tracks.uniform {ι T Y : Type*} [TopologicalSpace T] [UniformSpace Y]
    {l : Filter ι} {f : ι → T → Y} {g : T → Y} {good : Set T} (h : Tracks l f g good)
    {I : Set T} (hc : IsCompact I) (hI : I ⊆ good) : TendstoUniformlyOn f g l I :=
  uniform_of_prod hc fun t ht =>
    (h t (hI ht)).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

/-- Whether an observation is of position or momentum. -/
inductive Axis
  | pos | mom

/-- A single observable/test in a history. -/
inductive Observation (E : Type) [TopologicalSpace E] where
  | sharp (q : Axis) (A : Set (OnePoint E)) (m : MeasurableSet A)
  | aw (a : C(K E, ℂ))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Axis.proj (q : Axis) : K E → OnePoint E :=
  match q with
  | .pos => Prod.fst
  | .mom => Prod.snd

def Axis.repr (q : Axis) (h : ℝ) : Wave E ≃ₗᵢ[ℂ] Wave E :=
  match q with
  | .pos => .refl ..
  | .mom => fourierH h

/-- Gaussian packet transform. (Our phase-space amplitudes include the
square root of the reference-measure normalization.) -/
def Packet.analysis (h : ℝ) : Wave E →L[ℂ] Wave (E × E) :=
  Packet.transform h (Packet.gaussian h)

/-- Anti-Wick operator for a bounded measurable symbol. -/
def Packet.antiWick (h : ℝ) (a : E × E → ℂ) : Wave E →L[ℂ] Wave E :=
  dag (analysis h) ∘L mult a ∘L analysis h

/-- Projection onto a measurable window in the given representation. -/
def Axis.projection (q : Axis) (h : ℝ) (A : Set E) : Wave E →L[ℂ] Wave E :=
  Sharp.cut (q.repr h) A

namespace Observation

def Sharp : Observation E → Prop
  | sharp .. => True
  | aw .. => False

/-- Off the window boundary (in the compactification). -/
def Clear : Observation E → K E → Prop
  | sharp q A _, z => q.proj z ∉ frontier A
  | aw _, _ => True

def symbol : Observation E → K E → ℂ
  | sharp q A _, z => A.indicator 1 (q.proj z)
  | aw a, z => a z

def op : Observation E → ℝ → (Wave E →L[ℂ] Wave E)
  | sharp q A _, h => q.projection h (OnePoint.some ⁻¹' A)
  | aw a, h => Packet.antiWick h (a ∘ K.emb)

/-- Heisenberg picture. -/
def atTime (D : Observation E) (S : System E) (h t : ℝ) : Wave E →L[ℂ] Wave E :=
  let U := Hamilton.evolution S.pot h t
  U.symm.toLinearIsometry.toContinuousLinearMap ∘L D.op h ∘L
    U.toLinearIsometry.toContinuousLinearMap

end Observation

/-- Finite word of observations, with a real time for each depending
continuously on a parameter in `T` (e.g. the tuple of times itself).
Write the list as in an operator product: the **rightmost** entry acts first. -/
abbrev History (E T : Type) [TopologicalSpace E] [TopologicalSpace T] :=
  List (Observation E × C(T, ℝ))

variable {T : Type} [TopologicalSpace T] (S : System E)

namespace History

def Sharp (L : History E T) : Prop := ∀ p ∈ L, p.1.Sharp

def good (μ : ProbabilityMeasure (E × E)) (L : History E T) : Set T :=
  {t | ∀ p ∈ L, ∀ᵐ z ∂μ.toMeasure,
    z ∈ S.good (p.2 t) ∧ p.1.Clear (S.F (p.2 t) z)}

/-- Heisenberg product (the manuscript's `W`). -/
def op (h : ℝ) (t : T) : History E T → (Wave E →L[ℂ] Wave E)
  | [] => .id ..
  | p :: L => p.1.atTime S h (p.2 t) ∘L op h t L

/-- Classical product along the path (the manuscript's `w`). -/
def symbol (t : T) : History E T → E × E → ℂ
  | [] => fun _ => 1
  | p :: L => fun z => p.1.symbol (S.F (p.2 t) z) * symbol t L z

/-- Joint event in the sharp case. -/
def event (t : T) (L : History E T) : Set (E × E) :=
  {z | ∀ p ∈ L, p.1.symbol (S.F (p.2 t) z) = 1}

/-- Successive measurement operator in Schrödinger picture,
including the evolution from the last test to a final time `s`. -/
def sequenceOp (h : ℝ) (t : T) : History E T → ℝ → (Wave E →L[ℂ] Wave E)
  | [], s => (Hamilton.evolution S.pot h s).toLinearIsometry.toContinuousLinearMap
  | p :: L, s =>
    (Hamilton.evolution S.pot h (s - p.2 t)).toLinearIsometry.toContinuousLinearMap ∘L
    p.1.op h ∘L sequenceOp h t L (p.2 t)

theorem weight_sequenceOp {h : ℝ} (hh : Hamilton.WellPosed S.pot h)
    (ψ : State E) (t : T) (L : History E T) (s : ℝ) :
    ψ.weight (L.sequenceOp S h t s) = ψ.weight (L.op S h t) := by
  let U := Hamilton.evolution S.pot h
  have he (v : Wave E) : L.sequenceOp S h t s v = U s (L.op S h t v) := by
    induction L generalizing s with
    | nil => rw [sequenceOp, op]; rfl
    | cons p L ih =>
      rw [sequenceOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ih, op, ContinuousLinearMap.comp_apply]
      conv_rhs =>
        rw [← sub_add_cancel s (p.2 t), hh.isEvolution.add]
      exact congrArg _ ((U (p.2 t)).apply_symm_apply _).symm
  simp_rw [Ensemble.weight, he, (U s).norm_map]

end History

open Packet

/-- Conclusions of "Successive observations". Convergence:

* for any varying parameter tending to a good one (`Tracks.tendsto`),
* uniform on any compact set of good parameters (`Tracks.uniform`),

where good just requires a.e. goodness and boundary avoidance separately
for each limiting test time.

`amplitudes` gives the squared norm error for the coherent-state amplitudes.
`overlap` includes, taking `M` empty, the product expectation;
see `Ensemble.trace` and `Ensemble.trace_product` for the trace formulations.
`probability` is the joint probability (`weight_sequenceOp`: equivalently,
this gives the sequential measurement probability for chronological times).
-/
structure Histories (T : Type) [TopologicalSpace T] {ι : Type}
    (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E) (μ : ProbabilityMeasure (E × E)) : Prop where
  amplitudes (L : History E T) :
    Tracks l (fun i t => (ψ i).weight
      (analysis (h i) ∘L L.op S (h i) t - mult (L.symbol S t) ∘L analysis (h i)))
      (fun _ => 0) (L.good S μ)
  overlap (M L : History E T) :
    Tracks l (fun i t => (ψ i).pair (M.op S (h i) t) (L.op S (h i) t))
      (fun t => ∫ z, conj (M.symbol S t z) * L.symbol S t z ∂μ)
      (M.good S μ ∩ L.good S μ)
  probability (L : History E T) (hL : L.Sharp) :
    Tracks l (fun i t => (ψ i).weight (L.op S (h i) t))
      (fun t => μ.toMeasure.real (L.event S t)) (L.good S μ)

def System.HistoryTheory : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [FirstCountableTopology T]
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)},
    Initial l h ψ μ → Histories S T l h ψ μ

end OAI.MathematicalPhysics.NewtonianGravity.Five
