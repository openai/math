module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.HistorySpec
import OAI.MathematicalPhysics.NewtonianGravity.Five.Compare
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Successive observations through escape (§8)

We use the reweighting and polarization proof. Main organization:

* Fix launch data (semiclassical parameter, states and classical probability
  satisfying initial convergence). For bounded measurable symbols converging
  continuously at almost every launch (`Moves`), define modeling by vectors
  (`Models`): their packet amplitudes match the symbol times the initial
  packet amplitudes, up to a vanishing L² error. Throughout, we lift
  operations to the purification Hilbert space.
* Compute limiting inner products and Husimi laws of models from initial
  convergence. All such symbols can be modeled: first for continuous symbols
  on the compactification by packet intertwining, then by L² density. Thus we
  use density before polarization here.
* A Heisenberg test has the form R† M R with M a multiplier and R an
  isometry (`Reading`: packet, position or momentum representation after
  evolution). For vectors v modeling a symbol, propagation computes the
  limit of ⟨Rv, M Rv⟩ (`diagonal`). Polarization computes mixed matrix elements.
  Hence if w models the product symbol, ⟨Rw, M Rv⟩ has the same limit as both
  ‖Rw‖² and ‖M Rv‖² (use also the test of absolute square). Then M Rv = Rw + o(1),
  so the pulled-back vectors model the product too (`step`).
* Iterate to get models for histories; all conclusions follow.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.History

open LP Packet
open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι : Type} {l : Filter ι} {X Y : Type}

/-! ## Bounded measurable symbols and a.e. continuous convergence -/

/-- Portmanteau with a.e. continuous convergence. -/
lemma map_tendsto [l.IsCountablyGenerated]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (h : Tendsto ν l (𝓝 μ))
    {u : ι → X → Y} {f : X → Y} (hu : ∀ i, Measurable (u i)) (hf : Measurable f)
    (ht : ∀ᵐ x ∂μ.toMeasure, Tendsto (Function.uncurry u) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun i => (ν i).map (u i)) l (𝓝 (μ.map f)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  let U n := interior {x | ∀ i ∈ s n, u i x ∈ G}
  have hm : Monotone U := fun _ _ hle =>
    interior_mono fun _ hx i hi => hx i (hs.antitone hle hi)
  have ha : f ⁻¹' G ≤ᵐ[μ.toMeasure] ⋃ n, U n := by
    filter_upwards [ht] with x hx
    intro hf
    obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp (hx (hG.mem_nhds hf))
    obtain ⟨n, hn⟩ := hs.mem_iff.mp ha
    refine mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr (mem_of_superset hb ?_)⟩
    exact fun y hy i hi => hab (show (i, y) ∈ _ from ⟨hn hi, hy⟩)
  refine (measure_mono_ae ha).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n =>
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
      (show IsOpen (U n) from isOpen_interior)).trans (liminf_le_liminf ?_)
  filter_upwards [hs.mem n] with i hi
  rw [ProbabilityMeasure.map_apply' _ (hu _).aemeasurable hG.measurableSet]
  exact measure_mono fun _ hx => interior_subset hx i hi

section

variable [MeasurableSpace X]

structure BTest (f : X → ℂ) : Prop where
  meas : Measurable f
  bdd : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B

namespace BTest

variable {f g : X → ℂ}

lemma int (hf : BTest f) {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ :=
  let ⟨B, h⟩ := hf.bdd
  Integrable.of_bound hf.meas.aestronglyMeasurable B (.of_forall h)

lemma mem (hf : BTest f) {μ : Measure X} : MemLp f ∞ μ :=
  let ⟨B, h⟩ := hf.bdd
  memLp_top_of_bound hf.meas.aestronglyMeasurable B (.of_forall h)

lemma comp [MeasurableSpace Y] (hf : BTest f) {e : Y → X} (he : Measurable e) :
    BTest (fun y => f (e y)) :=
  ⟨hf.meas.comp he, hf.bdd.imp fun _ h y => h (e y)⟩

lemma star (hf : BTest f) : BTest (fun x => conj (f x)) :=
  ⟨Complex.continuous_conj.measurable.comp hf.meas, by simpa only [Complex.norm_conj] using hf.bdd⟩

lemma mul (hf : BTest f) (hg : BTest g) : BTest (fun x => f x * g x) :=
  let ⟨_, h⟩ := hf.bdd
  let ⟨_, h'⟩ := hg.bdd
  ⟨hf.meas.mul hg.meas, _, fun x => norm_mul_le_of_le (h x) (h' x)⟩

end BTest

variable [TopologicalSpace X] {μ : ProbabilityMeasure X}

/-- Bounded and continuously convergent at almost every point. -/
structure Moves (l : Filter ι) (μ : ProbabilityMeasure X) (u : ι → X → ℂ) (f : X → ℂ) :
    Prop where
  meas (i) : Measurable (u i)
  limit : Measurable f
  bdd : ∃ B : ℝ, (∀ i x, ‖u i x‖ ≤ B) ∧ ∀ x, ‖f x‖ ≤ B
  joint : ∀ᵐ x ∂μ.toMeasure, Tendsto (Function.uncurry u) (l ×ˢ 𝓝 x) (𝓝 (f x))

namespace Moves

variable {u v : ι → X → ℂ} {f g : X → ℂ}

lemma each (h : Moves l μ u f) (i) : BTest (u i) :=
  ⟨h.meas i, h.bdd.imp fun _ hb => hb.1 i⟩

lemma final (h : Moves l μ u f) : BTest f :=
  ⟨h.limit, h.bdd.imp fun _ hb => hb.2⟩

lemma const (c : ℂ) : Moves l μ (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ => measurable_const, measurable_const, ⟨_, fun _ _ => le_rfl, fun _ => le_rfl⟩,
    .of_forall fun _ => tendsto_const_nhds⟩

lemma star (h : Moves l μ u f) :
    Moves l μ (fun i x => conj (u i x)) (fun x => conj (f x)) :=
  ⟨fun i => (h.each i).star.meas, h.final.star.meas, by simpa only [Complex.norm_conj] using h.bdd,
    h.joint.mono fun _ hx => hx.star⟩

lemma add (h : Moves l μ u f) (h' : Moves l μ v g) :
    Moves l μ (fun i x => u i x + v i x) (fun x => f x + g x) :=
  let ⟨_, hu, hf⟩ := h.bdd
  let ⟨_, hv, hg⟩ := h'.bdd
  ⟨fun i => (h.meas i).add (h'.meas i), h.limit.add h'.limit,
    ⟨_, fun i x => norm_add_le_of_le (hu i x) (hv i x), fun x => norm_add_le_of_le (hf x) (hg x)⟩,
    (h.joint.and h'.joint).mono fun _ hx => hx.1.add hx.2⟩

lemma mul (h : Moves l μ u f) (h' : Moves l μ v g) :
    Moves l μ (fun i x => u i x * v i x) (fun x => f x * g x) :=
  let ⟨_, hu, hf⟩ := h.bdd
  let ⟨_, hv, hg⟩ := h'.bdd
  ⟨fun i => (h.meas i).mul (h'.meas i), h.limit.mul h'.limit,
    ⟨_, fun i x => norm_mul_le_of_le (hu i x) (hv i x), fun x => norm_mul_le_of_le (hf x) (hg x)⟩,
    (h.joint.and h'.joint).mono fun _ hx => hx.1.mul hx.2⟩

lemma sub (h : Moves l μ u f) (h' : Moves l μ v g) :
    Moves l μ (fun i x => u i x - v i x) (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((const (-1)).mul h')

lemma fixed (hf : BTest f) (hc : ∀ᵐ x ∂μ.toMeasure, ContinuousAt f x) :
    Moves l μ (fun _ => f) f :=
  ⟨fun _ => hf.meas, hf.meas, hf.bdd.imp fun _ h => ⟨fun _ => h, h⟩,
    hc.mono fun _ hx => hx.tendsto.comp tendsto_snd⟩

lemma integral [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [l.IsCountablyGenerated]
    (h : Moves l μ u f) {ν : ι → ProbabilityMeasure X} (ht : Tendsto ν l (𝓝 μ)) :
    Tendsto (fun i => ∫ x, u i x ∂ν i) l (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨B, hu, hf⟩ := h.bdd
  let v (i) (x) : {z : ℂ // ‖z‖ ≤ B} := ⟨u i x, hu i x⟩
  let g (x) : {z : ℂ // ‖z‖ ≤ B} := ⟨f x, hf x⟩
  let b := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : {z : ℂ // ‖z‖ ≤ B} => (z : ℂ)) continuous_subtype_val B (fun z => z.property)
  have hv i : Measurable (v i) := (h.meas i).subtype_mk
  have hg : Measurable g := h.limit.subtype_mk
  have hm := map_tendsto ht hv hg (h.joint.mono fun _ hx => tendsto_subtype_rng.mpr hx)
  have he := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hm b
  simp only [ProbabilityMeasure.toMeasure_map, integral_map (hv _).aemeasurable
    b.continuous.aestronglyMeasurable,
    integral_map hg.aemeasurable b.continuous.aestronglyMeasurable]
    at he
  exact he

end Moves
end

section

variable [MeasureSpace X]

/-- Multiplication at the amplitude level. -/
def ampMul (f : X → ℂ) : LP (Wave X) →L[ℂ] LP (Wave X) := lift (mult f)

variable {f g : X → ℂ}

lemma ampMul_const (c : ℂ) (v : LP (Wave X)) : ampMul (fun _ => c) v = c • v :=
  LP.ext fun n => mult_const c (v n)

lemma ampMul_add (hf : BTest f) (hg : BTest g) (v : LP (Wave X)) :
    ampMul (fun x => f x + g x) v = ampMul f v + ampMul g v :=
  LP.ext fun n => mult_add hf.mem hg.mem (v n)

lemma ampMul_sub (hf : BTest f) (hg : BTest g) (v : LP (Wave X)) :
    ampMul (fun x => f x - g x) v = ampMul f v - ampMul g v :=
  LP.ext fun n => mult_sub hf.mem hg.mem (v n)

lemma ampMul_mul (hf : BTest f) (hg : BTest g) (v : LP (Wave X)) :
    ampMul (fun x => f x * g x) v = ampMul f (ampMul g v) :=
  LP.ext fun n => mult_mul hf.mem hg.mem (v n)

lemma ampMul_inner (hf : BTest f) (u v : LP (Wave X)) :
    ⟪ampMul f u, v⟫_ℂ = ⟪u, ampMul (fun x => conj (f x)) v⟫_ℂ :=
  (hasSum_inner ..).unique ((hasSum_inner ..).congr_fun fun _ => mult_inner hf.mem _ _)

lemma BTest.expect (hf : BTest f) (ψ : State X) :
    ⟪ψ.purify, ampMul f ψ.purify⟫_ℂ = ∫ x, f x ∂ψ.law :=
  let ⟨_, hb⟩ := hf.bdd
  (ψ.integral_eq_inner hf.meas hb).symm

end

/-! ## Hilbert space lemmas -/

section

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

lemma inner_stable {x y u v : ι → G} {a b : ℝ} {c : ℂ}
    (hx : Tendsto (fun i => ‖x i‖) l (𝓝 a)) (hy : Tendsto (fun i => ‖y i‖) l (𝓝 b))
    (hu : Tendsto (fun i => u i - x i) l (𝓝 0)) (hv : Tendsto (fun i => v i - y i) l (𝓝 0))
    (hc : Tendsto (fun i => ⟪x i, y i⟫_ℂ) l (𝓝 c)) :
    Tendsto (fun i => ⟪u i, v i⟫_ℂ) l (𝓝 c) := by
  have hx' : Tendsto (fun i => ‖u i‖) l (𝓝 a) := by
    have he : Tendsto (fun i => ‖u i‖ - ‖x i‖) l (𝓝 0) :=
      squeeze_zero_norm (fun i => abs_norm_sub_norm_le _ _) (by simpa using hu.norm)
    simpa using he.add hx
  have h₁ : Tendsto (fun i => ⟪u i - x i, y i⟫_ℂ) l (𝓝 0) :=
    squeeze_zero_norm (fun i => norm_inner_le_norm ..) (by simpa using hu.norm.mul hy)
  have h₂ : Tendsto (fun i => ⟪u i, v i - y i⟫_ℂ) l (𝓝 0) :=
    squeeze_zero_norm (fun i => norm_inner_le_norm ..) (by simpa using hx'.mul hv.norm)
  simpa [inner_sub_left, inner_sub_right] using h₂.add (h₁.add hc)

lemma norm_sq_of_inner [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {x : ι → G}
    (h : Tendsto (fun i => ⟪x i, x i⟫_ℂ) l (𝓝 (∫ z, conj (f z) * f z ∂μ))) :
    Tendsto (fun i => ‖x i‖ ^ 2) l (𝓝 (∫ z, ‖f z‖ ^ 2 ∂μ)) := by
  have he (v : G) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa only [Function.comp_def, he, Complex.conj_mul', ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.ofReal_re]
    using (Complex.continuous_re.tendsto _).comp h

end

lemma project {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : H →ₗᵢ[ℂ] G) (y : G) :
    ∃ v, ∀ w, ‖y - T v‖ ≤ ‖y - T w‖ := by
  obtain ⟨_, ⟨v, rfl⟩, he⟩ := T.toLinearMap.range.exists_norm_eq_iInf_of_complete_subspace
    T.isometry.isClosedEmbedding.isClosed_range.isComplete y
  exact ⟨v, fun w => he.trans_le (ciInf_le_of_le
    ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨_, w, rfl⟩ le_rfl)⟩

lemma close {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : ι → H} {c : ℂ}
    (hx : Tendsto (fun i => ⟪x i, x i⟫_ℂ) l (𝓝 c))
    (hy : Tendsto (fun i => ⟪y i, y i⟫_ℂ) l (𝓝 c))
    (h : Tendsto (fun i => ⟪x i, y i⟫_ℂ) l (𝓝 c)) :
    Tendsto (fun i => ‖y i - x i‖) l (𝓝 0) := by
  have he := (Complex.continuous_re.tendsto _).comp ((hx.sub (h.add h)).add hy)
  have hc : (c - (c + c) + c).re = 0 := by simp
  rw [hc] at he
  have hsq : Tendsto (fun i => ‖y i - x i‖ ^ 2) l (𝓝 0) := by
    refine he.congr fun i => ?_
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), two_mul,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (x i), ← inner_self_eq_norm_sq (𝕜 := ℂ) (y i)]
    rfl
  simpa using hsq.sqrt

lemma pull_le {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (R : H →ₗᵢ[ℂ] G) (y : LP G) (x : LP H) :
    ‖lift (dag R.toContinuousLinearMap) y - x‖ ≤ ‖y - iso R x‖ := by
  have h : ‖lift (dag R.toContinuousLinearMap)‖ ≤ 1 :=
    (norm_lift _).trans ((norm_dag _).trans_le
      R.norm_toContinuousLinearMap_le)
  have he := (lift (dag R.toContinuousLinearMap)).le_of_opNorm_le h (y - iso R x)
  rw [map_sub, iso_eq, ← lift_comp, R.adjoint_comp_self, one_mul] at he
  exact he

lemma adj_comp {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (U : H ≃ₗᵢ[ℂ] H) (C : H →ₗᵢ[ℂ] G) :
    dag (C.comp U.toLinearIsometry).toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L dag C.toContinuousLinearMap := by
  exact (ContinuousLinearMap.adjoint_comp C.toContinuousLinearMap
    U.toLinearIsometry.toContinuousLinearMap).trans
      (congrArg (· ∘L dag C.toContinuousLinearMap) U.adjoint_eq_symm)

section

/-! ## Modeling by waves -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Launch data, bundled for this proof. -/
structure Launch (l : Filter ι) where
  h : ι → ℝ
  ψ : ι → State E
  μ : ProbabilityMeasure (E × E)
  hi : Initial l h ψ μ

variable (A : Launch E l)

def Launch.phase (i : ι) : Wave E →ₗᵢ[ℂ] Wave (E × E) :=
  isometry (A.h i) (gaussian (A.h i)) (norm_gaussian _)

def Launch.T (i : ι) : LP (Wave E) →ₗᵢ[ℂ] LP (Wave (E × E)) :=
  iso (A.phase i)

def Launch.ref (u : ι → E × E → ℂ) (i : ι) : LP (Wave (E × E)) :=
  ampMul (u i) (A.T i (A.ψ i).purify)

/-- Waves `v` model the symbol family `u` at launch. -/
structure Models (u : ι → E × E → ℂ) (f : E × E → ℂ) (v : ι → LP (Wave E)) : Prop where
  moves : Moves l A.μ u f
  approx : Tendsto (fun i => A.T i (v i) - A.ref u i) l (𝓝 0)

variable {A} {u u' : ι → E × E → ℂ} {f g : E × E → ℂ} {v v' : ι → LP (Wave E)}

lemma Models.one (A : Launch E l) :
    Models A (fun _ _ => 1) (fun _ => 1) (fun i => (A.ψ i).purify) where
  moves := .const 1
  approx := by simp [Launch.ref, ampMul_const, tendsto_const_nhds]

lemma Models.add (hv : Models A u f v) (hv' : Models A u' g v') :
    Models A (fun i z => u i z + u' i z) (fun z => f z + g z) (fun i => v i + v' i) where
  moves := hv.moves.add hv'.moves
  approx := by
    simp only [map_add, Launch.ref, ampMul_add (hv.moves.each _) (hv'.moves.each _),
      add_sub_add_comm]
    simpa only [add_zero, Launch.ref] using hv.approx.add hv'.approx

lemma Models.smul (c : ℂ) (hv : Models A u f v) :
    Models A (fun i z => c * u i z) (fun z => c * f z) (fun i => c • v i) where
  moves := (Moves.const c).mul hv.moves
  approx := by
    have hc : BTest (fun _ : E × E => c) := ⟨measurable_const, _, fun _ => le_rfl⟩
    simp only [map_smul, Launch.ref, ampMul_mul hc (hv.moves.each _), ampMul_const, ← smul_sub]
    simpa only [smul_zero, Launch.ref] using hv.approx.const_smul c

variable [l.IsCountablyGenerated]

lemma ref_inner (h : Moves l A.μ u f) (h' : Moves l A.μ u' g) :
    Tendsto (fun i => ⟪A.ref u i, A.ref u' i⟫_ℂ) l (𝓝 (∫ z, conj (f z) * g z ∂A.μ)) := by
  refine ((h.star.mul h').integral A.hi.init).congr fun i => ?_
  rw [Launch.ref, Launch.ref, ampMul_inner (h.each i),
    ← ampMul_mul (h.each i).star (h'.each i)]
  exact (((h.each i).star.mul (h'.each i)).expect ((A.ψ i).map (A.phase i))).symm

lemma ref_norm (h : Moves l A.μ u f) :
    Tendsto (fun i => ‖A.ref u i‖) l (𝓝 (Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂A.μ))) := by
  simpa using (norm_sq_of_inner (ref_inner h h)).sqrt

lemma Models.tendsto_inner (hv : Models A u f v) (hv' : Models A u' g v') :
    Tendsto (fun i => ⟪v i, v' i⟫_ℂ) l (𝓝 (∫ z, conj (f z) * g z ∂A.μ)) := by
  have h := inner_stable (ref_norm hv.moves) (ref_norm hv'.moves) hv.approx hv'.approx
    (ref_inner hv.moves hv'.moves)
  simpa only [LinearIsometry.inner_map_map] using h

lemma Models.tendsto_sq (hv : Models A u f v) :
    Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 (∫ z, ‖f z‖ ^ 2 ∂A.μ)) :=
  norm_sq_of_inner (hv.tendsto_inner hv)

lemma Models.packet (hv : Models A u f v) (b : BoundedContinuousFunction (E × E) ℂ) :
    Tendsto (fun i => ⟪A.T i (v i), ampMul b (A.T i (v i))⟫_ℂ)
      l (𝓝 (∫ z, conj (f z) * (b z * f z) ∂A.μ)) := by
  have hb : BTest b := ⟨b.continuous.measurable, _, b.norm_coe_le_norm⟩
  have hu := (Moves.fixed hb (.of_forall fun _ => b.continuous.continuousAt)).mul hv.moves
  refine inner_stable (ref_norm hv.moves) (ref_norm hu) hv.approx ?_ (ref_inner hv.moves hu)
  simp only [Launch.ref, ampMul_mul hb (hv.moves.each _), ← map_sub]
  simpa only [map_zero] using! ((ampMul b).continuous.tendsto 0).comp hv.approx

/-! ## Producing models -/

omit [l.IsCountablyGenerated] in
lemma model_cont (A : Launch E l) (b : C(K E, ℂ)) :
    ∃ v, Models A (fun _ z => b (K.emb z)) (fun z => b (K.emb z)) v := by
  let f := fun z => b (K.emb z)
  have hc : Continuous f := b.continuous.comp K.continuous_emb
  have hb : BTest f := ⟨hc.measurable, _, fun _ => b.norm_coe_le_norm _⟩
  let L i := antiWick (A.h i) f
  refine ⟨fun i => lift (L i) (A.ψ i).purify,
    Moves.fixed hb (.of_forall fun _ => hc.continuousAt), ?_⟩
  let D i := mult f ∘L analysis (A.h i) - analysis (A.h i) ∘L L i
  have hd : Tendsto D l (𝓝 0) := preserve_range A.hi.small b
  refine squeeze_zero_norm ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hd)
  intro i
  have hm := norm_lift_apply_le (D i) (A.ψ i).purify
  rw [Ensemble.norm_purify, mul_one] at hm
  rw [norm_sub_rev]
  exact hm

lemma approx_cont {μ : ProbabilityMeasure (E × E)}
    (hf : BTest f) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : C(K E, ℂ), (∫ z, ‖f z - b (K.emb z)‖ ^ 2 ∂μ) ≤ ε := by
  let g := Function.extend K.emb f 0
  have he := (K.isOpenEmbedding_emb (E := E)).measurableEmbedding
  have hg z : g (K.emb z) = f z := he.injective.extend_apply ..
  have hm : MemLp g (ENNReal.ofReal 2) (Measure.map K.emb μ) := by
    rw [he.memLp_map_measure_iff, show g ∘ K.emb = f from funext hg]
    exact hf.mem.mono_exponent le_top
  obtain ⟨b, hb, -⟩ := hm.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two hε
  rw [he.integral_map] at hb
  exact ⟨b.toContinuousMap, by simpa [hg] using hb⟩

lemma model (h : Moves l A.μ u f) : ∃ v, Models A u f v := by
  -- Project the reference amplitudes onto the range and estimate the error
  -- by comparison with models for continuous symbols.
  choose v hp using fun i => project (A.T i) (A.ref u i)
  refine ⟨v, h, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨b, hb⟩ := approx_cont (μ := A.μ) h.final (pow_pos (half_pos hε) 2)
  obtain ⟨w, hw⟩ := model_cont A b
  have ht := (ref_norm (h.sub hw.moves)).add (tendsto_zero_iff_norm_tendsto_zero.mp hw.approx)
  rw [add_zero] at ht
  have hlt := ((Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (half_pos hε).le)).trans_lt
    (half_lt_self hε)
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with i hi
  rw [dist_zero_right, norm_sub_rev]
  refine (hp i (w i)).trans_lt ?_
  simp only [Launch.ref, ampMul_sub (h.each i) (hw.moves.each i)] at hi
  rw [norm_sub_rev (A.T _ _)] at hi
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt hi

end

/-! ## Reweighting by a symbol -/

lemma unit_factor {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {u : H} (hu : ‖u‖ = 1) (v : H) : ∃ w, ‖w‖ = 1 ∧ (‖v‖ : ℂ) • w = v := by
  by_cases h : v = 0
  · exact ⟨u, hu, by simp [h]⟩
  let c : ℂ := ‖v‖
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨c⁻¹ • v, ?_, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hv) _⟩
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hv]

lemma state_factor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ₀ : Ensemble H) (v : LP H) : ∃ ψ : Ensemble H, (‖v‖ : ℂ) • ψ.purify = v := by
  obtain ⟨w, hw, he⟩ := unit_factor ψ₀.norm_purify v
  exact ⟨w.state hw, he⟩

lemma reweight [MeasurableSpace X] (μ : ProbabilityMeasure X) {f : X → ℂ}
    (hf : MemLp f 2 μ) :
    ∃ ν : ProbabilityMeasure X, ν.toMeasure ≪ μ.toMeasure ∧ ∀ g : X → ℂ,
      (∫ z, conj (f z) * (g z * f z) ∂μ) =
        ↑(∫ z, ‖f z‖ ^ 2 ∂μ) * ∫ z, g z ∂ν := by
  let : MeasureSpace X := ⟨μ⟩
  let v : Wave X := hf.toLp f
  have h : ‖Lp.const 2 μ.toMeasure (1 : ℂ)‖ = 1 := by
    rw [Lp.norm_const _ _ _ two_ne_zero]; simp
  obtain ⟨w, hw, he⟩ := unit_factor h v
  refine ⟨⟨sqLaw w, isProbabilityMeasure_sqLaw hw⟩, withDensity_absolutelyContinuous ..,
    fun g => ?_⟩
  change _ = (↑(∫ z, ‖f z‖ ^ 2) : ℂ) * ∫ z, g z ∂sqLaw w
  rw [← v.norm_sq_of_ae hf.coeFn_toLp, integral_sqLaw, ← integral_const_mul]
  have hae : f =ᵐ[volume] fun z => (‖v‖ : ℂ) * w z := by
    refine EventuallyEq.trans (show v =ᵐ[volume] f from hf.coeFn_toLp).symm ?_
    conv_lhs => rw [← he]
    exact Lp.coeFn_smul ..
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [mul_comm (g z), ← mul_assoc, Complex.conj_mul', hz, norm_mul,
    Complex.norm_of_nonneg (norm_nonneg v), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_pow, Complex.ofReal_pow]

lemma factor_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasureSpace X] {ψ : Ensemble H} {v : LP H} (he : (‖v‖ : ℂ) • ψ.purify = v)
    (R : H →ₗᵢ[ℂ] Wave X) {d : X → ℂ} (hd : BTest d) :
    ⟪iso R v, ampMul d (iso R v)⟫_ℂ =
      ↑(‖v‖ ^ 2) * ∫ x, d x ∂(ψ.map R).law := by
  rw [← hd.expect, Ensemble.purify_map]
  conv_lhs => rw [← he]
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, Complex.ofReal_pow, sq]

/-! ## Polarization -/

section
open Complex

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X}

def pol (q : ℂ → ℂ) := (q 1 - q (-1) - I * q I + I * q (-I)) / 4

lemma pol_inner (T : H →L[ℂ] H) (x y : H) :
    pol (fun c => ⟪x + c • y, T (x + c • y)⟫_ℂ) = ⟪x, T y⟫_ℂ := by
  simpa only [pol, neg_smul, one_smul, ← sub_eq_add_neg,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left]
    using (inner_map_polarization' (dag T).toLinearMap x y).symm

lemma pol_scalar (d x y : ℂ) :
    pol (fun c => conj (x + c * y) * (d * (x + c * y))) = conj x * (d * y) := by
  simpa only [RCLike.inner_apply'] using! pol_inner (d • (1 : ℂ →L[ℂ] ℂ)) x y

lemma tendsto_pol {q : ι → ℂ → ℂ} {p : ℂ → X → ℂ} (hint : ∀ c, Integrable (p c) μ)
    (h : ∀ c, Tendsto (fun i => q i c) l (𝓝 (∫ z, p c z ∂μ))) :
    Tendsto (fun i => pol (q i)) l (𝓝 (∫ z, pol (fun c => p c z) ∂μ)) := by
  unfold pol
  have h₁ := (hint 1).sub' (hint (-1))
  have h₂ := (hint I).const_mul I
  rw [integral_div, integral_add (h₁.sub' h₂) ((hint _).const_mul _), integral_sub h₁ h₂,
    integral_sub (hint _) (hint _), integral_const_mul, integral_const_mul]
  exact ((((h _).sub (h _)).sub ((h _).const_mul _)).add ((h _).const_mul _)).div_const _

end

/-! ## Propagation in a representation -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [l.IsCountablyGenerated] {A : Launch E l}
  {u u' : ι → E × E → ℂ} {f g : E × E → ℂ} {v v' : ι → LP (Wave E)}

section

variable [MeasureSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.MetrizableSpace Y]

/-- Measuring after the isometry `R` to amplitudes in `X`, observed in `Y` via `k`.
`path` tells us the corresponding classical observation as a function of the launch.
`prop` requires propagation for any law absolutely continuous w.r.t. the launch law. -/
structure Reading (A : Launch E l) (X Y : Type) [MeasureSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] where
  R : ι → Wave E →ₗᵢ[ℂ] Wave X
  k : X → Y
  path : E × E → Y
  meas_k : Measurable k
  meas_path : Measurable path
  prop (ν : ProbabilityMeasure (E × E)) (ψ : ι → State E) :
    ν.toMeasure ≪ A.μ.toMeasure → Initial l A.h ψ ν →
      Tendsto (fun i => ((ψ i).map (R i)).law.map k)
        l (𝓝 (ν.map path))

namespace Reading

variable (P : Reading A X Y) {d : Y → ℂ}
  (hd : BTest d) (hc : ∀ᵐ y ∂(A.μ.map P.path).toMeasure, ContinuousAt d y)

include hd hc

lemma diagonal (hv : Models A u f v) :
    Tendsto (fun i =>
      ⟪iso (P.R i) (v i), ampMul (d ∘ P.k) (iso (P.R i) (v i))⟫_ℂ)
      l (𝓝 (∫ z, conj (f z) * (d (P.path z) * f z) ∂A.μ)) := by
  -- Normalize and pull out squared norms (n → m) on both sides.
  choose ψ he using fun i => state_factor (A.ψ i) (v i)
  let a (i) := ∫ x, d (P.k x) ∂((ψ i).map (P.R i)).law
  let n (i) : ℂ := ↑(‖v i‖ ^ 2)
  let m : ℂ := ↑(∫ z, ‖f z‖ ^ 2 ∂A.μ)
  have ht : Tendsto n l (𝓝 m) := Complex.continuous_ofReal.continuousAt.tendsto.comp hv.tendsto_sq
  obtain ⟨ν, hn, hw⟩ := reweight A.μ (hv.moves.final.mem.mono_exponent le_top)
  rw [hw (fun z => d (P.path z))]
  suffices Tendsto (fun i => n i * a i) l (𝓝 (m * ∫ z, d (P.path z) ∂ν)) from
    this.congr fun i => (factor_eq (he i) _ (hd.comp P.meas_k)).symm
  by_cases hm : m = 0
  · rw [hm] at ht
    rw [hm, zero_mul]
    refine ht.zero_mul_isBoundedUnder_le ?_
    obtain ⟨B, hb⟩ := hd.bdd
    refine ⟨B, eventually_map.mpr (.of_forall fun i => ?_)⟩
    change ‖∫ x, d (P.k x) ∂((ψ i).map (P.R i)).law‖ ≤ _
    exact (norm_integral_le_of_norm_le_const (.of_forall fun x => hb (P.k x))).trans_eq (by simp)
  -- m ≠ 0. Initial law converges to reweighted law, via packet expectations.
  have hi : Initial l A.h ψ ν := by
    refine ⟨A.hi.small, (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
      fun b => ?_⟩
    have hb : BTest b := ⟨b.continuous.measurable, _, b.norm_coe_le_norm⟩
    have hp := (hv.packet b).div ht hm
    rw [hw b, mul_div_cancel_left₀ _ hm] at hp
    refine hp.congr' ?_
    filter_upwards [ht.eventually_ne hm] with i hi
    change ⟪iso (A.phase i) (v i), ampMul b (iso (A.phase i) (v i))⟫_ℂ / n i = _
    rw [factor_eq (he i) _ hb]
    exact mul_div_cancel_left₀ _ hi
  refine ht.mul ?_
  -- Propagate; continuity assumption inherited by absolute continuity.
  have hj := P.prop ν ψ hn hi
  have hc' : ∀ᵐ y ∂(ν.map P.path).toMeasure, ContinuousAt d y :=
    hc.filter_mono (hn.map P.meas_path).ae_le
  have hit := (Moves.fixed hd hc').integral hj
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map P.meas_path.aemeasurable hd.meas.aestronglyMeasurable,
    integral_map P.meas_k.aemeasurable hd.meas.aestronglyMeasurable] at hit
  exact hit

lemma cross (hv : Models A u f v) (hv' : Models A u' g v') :
    Tendsto (fun i =>
      ⟪iso (P.R i) (v i), ampMul (d ∘ P.k) (iso (P.R i) (v' i))⟫_ℂ)
      l (𝓝 (∫ z, conj (f z) * (d (P.path z) * g z) ∂A.μ)) := by
  have h (c) := hv.add (hv'.smul c)
  have hp := tendsto_pol (fun c =>
    ((h c).moves.final.star.mul ((hd.comp P.meas_path).mul (h c).moves.final)).int)
    (fun c => P.diagonal hd hc (h c))
  simp only [map_add (iso _), map_smul (iso _), pol_inner, pol_scalar] at hp
  exact hp

lemma step (hv : Models A u f v)
    (hu : Moves l A.μ u' (fun z => d (P.path z))) :
    Models A (fun i z => u' i z * u i z) (fun z => d (P.path z) * f z)
      (fun i =>
        let R := (P.R i).toContinuousLinearMap
        lift (dag R ∘L mult (d ∘ P.k) ∘L R) (v i)) := by
  obtain ⟨w, hw⟩ := model (hu.mul hv.moves)
  let y i := ampMul (d ∘ P.k) (iso (P.R i) (v i))
  have lim : Tendsto (fun i => ‖y i - iso (P.R i) (w i)‖) l (𝓝 0) := by
    refine close ?_ ?_ (P.cross hd hc hw hv)
    · simpa only [LinearIsometry.inner_map_map] using hw.tendsto_inner hw
    · let b t := conj (d t) * d t
      have he z : conj (d (P.path z) * f z) * (d (P.path z) * f z) =
          conj (f z) * (b (P.path z) * f z) := by
            rw [map_mul, mul_comm (conj (d _)), mul_assoc, ← mul_assoc (conj (d _))]
      simp only [he]
      have hb : BTest b := hd.star.mul hd
      refine (P.diagonal hb (hc.mono fun _ hz => hz.star.mul hz) hv).congr fun i => ?_
      have hm : BTest (d ∘ P.k) := hd.comp P.meas_k
      unfold y
      rw [ampMul_inner hm, ← ampMul_mul hm.star hm]
      rfl
  have ht : Tendsto (fun i => A.T i (lift (dag (P.R i).toContinuousLinearMap) (y i) - w i))
      l (𝓝 0) := by
    refine squeeze_zero_norm ?_ lim
    intro i
    rw [LinearIsometry.norm_map]
    exact pull_le ..
  refine ⟨hw.moves, ?_⟩
  simpa only [map_sub, sub_add_sub_cancel, add_zero] using! ht.add hw.approx

end Reading
end

/-! ## Applying the argument to the three kinds of observations -/

variable {S : System E}

lemma clear_cont [TopologicalSpace X] {D : Set X} {x} (hx : x ∉ frontier D) :
    ContinuousAt (D.indicator (1 : X → ℂ)) x :=
  continuousOn_const.continuousAt_indicator hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma proj_cont (q : Axis) : Continuous (q.proj : K E → _) := by
  cases q
  · exact continuous_fst
  · exact continuous_snd

lemma sharp_btest [MeasurableSpace X] {D : Set X} (m : MeasurableSet D) :
    BTest (D.indicator 1) :=
  ⟨measurable_const.indicator m, 1, norm_indicator_one_le _⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma aw_btest (a : C(K E, ℂ)) : BTest a :=
  ⟨a.continuous.measurable, _, a.norm_coe_le_norm⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma obs_btest (D : Observation E) : BTest D.symbol := by
  cases D with
  | sharp q _ m => exact (sharp_btest m).comp (proj_cont q).measurable
  | aw a => exact aw_btest a

variable (F : S.FiniteTheory)
  (cont : ∀ t z, z ∈ S.good t → ContinuousAt (Function.uncurry S.F) (t, z))

section

variable {t : ℝ} {τ : ι → ℝ}

include cont in
omit [l.IsCountablyGenerated] in
lemma symbol_moves (ht : Tendsto τ l (𝓝 t)) (D : Observation E)
    (hg : ∀ᵐ z ∂A.μ.toMeasure, z ∈ S.good t ∧ D.Clear (S.F t z)) :
    Moves l A.μ (fun i z => D.symbol (S.F (τ i) z)) (fun z => D.symbol (S.F t z)) := by
  have hd := obs_btest D
  have hc (z) (hz : D.Clear z) : ContinuousAt D.symbol z := by
    cases D with
    | sharp q _ _ => exact (clear_cont hz).comp (proj_cont q).continuousAt
    | aw a => exact a.continuous.continuousAt
  exact ⟨fun i => hd.meas.comp (S.measurable_F _), hd.meas.comp (S.measurable_F _),
    hd.bdd.imp fun _ h => ⟨fun _ _ => h _, fun _ => h _⟩,
    hg.mono fun z hz => (hc _ hz.2).tendsto.comp
      ((cont t z hz.1).tendsto.comp ((ht.comp tendsto_fst).prodMk_nhds tendsto_snd))⟩

variable (ht : Tendsto τ l (𝓝 t)) (hg : ∀ᵐ z ∂A.μ.toMeasure, z ∈ S.good t)

def joint : Reading A (E × E) (K E) where
  R i := (A.phase i).comp (Hamilton.evolution S.pot (A.h i) (τ i)).toLinearIsometry
  k := K.emb
  path := S.F t
  meas_k := K.continuous_emb.measurable
  meas_path := S.measurable_F t
  prop _ _ hn hi := (F.tendsto hi (hg.filter_mono hn.ae_le) ht).1

def marginal (q : Axis) : Reading A E (OnePoint E) where
  R i := (q.repr (A.h i)).toLinearIsometry.comp
    (Hamilton.evolution S.pot (A.h i) (τ i)).toLinearIsometry
  k := OnePoint.some
  path := q.proj ∘ S.F t
  meas_k := OnePoint.continuous_coe.measurable
  meas_path := (proj_cont q).measurable.comp (S.measurable_F t)
  prop ν _ hn hi := by
    have hq := (proj_cont (E := E) q).measurable
    have he : (S.classical t ν).map q.proj =
        ν.map (q.proj ∘ S.F t) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map hq (S.measurable_F _)
    rw [← he]
    have h := (F.tendsto hi (hg.filter_mono hn.ae_le) ht).2
    cases q
    · exact h.1
    · exact h.2

end

include F cont in
lemma one_step (hv : Models A u f v) {τ : ι → ℝ} {t : ℝ}
    (ht : Tendsto τ l (𝓝 t)) (D : Observation E)
    (hg : ∀ᵐ z ∂A.μ.toMeasure, z ∈ S.good t ∧ D.Clear (S.F t z)) :
    Models A (fun i z => D.symbol (S.F (τ i) z) * u i z) (fun z => D.symbol (S.F t z) * f z)
      (fun i => lift (D.atTime S (A.h i) (τ i)) (v i)) := by
  have hu := symbol_moves cont ht D hg
  have hg' := hg.mono fun _ hz => hz.1
  cases D with
  | aw a =>
    let P := joint F ht hg'
    have h := P.step (aw_btest a) (.of_forall fun _ => a.continuous.continuousAt) hv hu
    dsimp only [P, joint] at h
    simp only [adj_comp] at h
    exact h
  | sharp q B m =>
    let P := marginal F ht hg' q
    have hc : ∀ᵐ y ∂(A.μ.map P.path).toMeasure, y ∉ frontier B := by
      rw [ProbabilityMeasure.toMeasure_map,
        ae_map_iff P.meas_path.aemeasurable isClosed_frontier.measurableSet.compl]
      exact hg.mono fun _ hz => hz.2
    have h := P.step (sharp_btest m) (hc.mono fun _ hy => clear_cont hy) hv hu
    dsimp only [P, marginal] at h
    have he (U : Wave E ≃ₗᵢ[ℂ] Wave E) :
        dag U.toLinearIsometry.toContinuousLinearMap =
          U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
    have he' : (B.indicator 1 : OnePoint E → ℂ) ∘ OnePoint.some =
        (OnePoint.some ⁻¹' B).indicator 1 := funext fun _ => (indicator_comp_right _).symm
    simp only [adj_comp, he, he'] at h
    exact h

/-! ## Histories -/

variable {T : Type} [TopologicalSpace T]

include F cont in
lemma history_models {τ : ι → T} {t : T}
    (ht : Tendsto τ l (𝓝 t)) (L : History E T) (hg : t ∈ L.good S A.μ) :
    Models A (fun i => L.symbol S (τ i)) (L.symbol S t)
      (fun i => lift (L.op S (A.h i) (τ i)) (A.ψ i).purify) := by
  induction L with
  | nil =>
    simp only [op, symbol]
    exact Models.one A
  | cons p L ih =>
    have h := ih fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have ht' := (p.2.continuous.tendsto _).comp ht
    simp only [op, lift_comp, symbol]
    exact one_step F cont h ht' p.1 (hg p List.mem_cons_self)

/-- History symbols are bounded measurable (so the amplitude multiplier
is covered by `mult_ae`). -/
public theorem symbol_ok (S : System E) (t : T) (L : History E T) :
    Measurable (L.symbol S t) ∧ ∃ C : ℝ, ∀ z, ‖L.symbol S t z‖ ≤ C := by
  suffices BTest (L.symbol S t) from ⟨this.meas, this.bdd⟩
  induction L with
  | nil =>
    rw [symbol]
    exact ⟨measurable_const, _, fun _ => le_rfl⟩
  | cons p L ih =>
    rw [symbol]
    exact ((obs_btest p.1).comp (S.measurable_F _)).mul ih

omit [MeasurableSpace E] [BorelSpace E] in
lemma symbol_sharp (S : System E) (t : T) (L : History E T) (h : L.Sharp) :
    L.symbol S t = (L.event S t).indicator 1 := by
  induction L with
  | nil => ext z; simp [event, symbol]
  | cons p L ih =>
    have h' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hd := h p List.mem_cons_self
    have hm : event S t (p :: L) =
        {z | p.1.symbol (S.F (p.2 t) z) = 1} ∩ event S t L := by
      ext z
      simp [event]
    rw [symbol, h', hm, inter_indicator_one]
    refine funext fun z => congrArg (· * _) ?_
    rcases p with ⟨⟨q, A, m⟩ | ⟨a⟩, τ⟩
    · by_cases hx : q.proj (S.F (τ t) z) ∈ A <;> simp [Observation.symbol, hx]
    · exact hd.elim

lemma integral_indicator_sq [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {B : Set X} (h : Measurable (B.indicator (1 : X → ℂ))) :
    (∫ z, ‖B.indicator (1 : X → ℂ) z‖ ^ 2 ∂μ) = μ.toMeasure.real B := by
  rw [← integral_indicator_one ((measurable_indicator_const_iff (1 : ℂ)).mp h)]
  simp only [← Complex.normSq_eq_norm_sq, map_indicator, Function.comp_def, Pi.one_def, map_one]

include F cont in
/-- Histories, from finite-time propagation and continuity of the classical trajectories
at good launches. -/
public theorem theory : S.HistoryTheory := by
  intro T _ _ ι l _ h ψ μ hi
  -- Use models along product filters, getting `Tracks` directly.
  let B (t : T) : Launch E (l ×ˢ 𝓝 t) :=
    ⟨h ∘ Prod.fst, ψ ∘ Prod.fst, μ, hi.small.comp tendsto_fst, hi.init.comp tendsto_fst⟩
  have hm (t : T) := history_models (A := B t) (S := S) F cont tendsto_snd
  constructor
  · intro L t hg
    have h := (hm t L hg).approx.norm.pow 2
    rw [norm_zero, zero_pow two_ne_zero] at h
    simp only [Ensemble.weight_eq, lift_sub, lift_comp]
    exact h
  · intro M L t hg
    simp only [Ensemble.pair_eq]
    exact (hm t M hg.1).tendsto_inner (hm t L hg.2)
  · intro L hL t hg
    have hx := hm t L hg
    have h := hx.tendsto_sq
    have hp := hx.moves.limit
    rw [symbol_sharp S t L hL] at h hp
    rw [integral_indicator_sq _ hp] at h
    simp only [Ensemble.weight_eq]
    exact h

end OAI.MathematicalPhysics.NewtonianGravity.Five.History
