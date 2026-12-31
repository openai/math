module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Set Filter Topology

/-! ## The system -/

section

structure Pair (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) where
  hd : 2 ≤ d
  Q : E →L[ℝ] EuclideanSpace ℝ (Fin d)
  Q_sq (y) : Q (Q.adjoint y) = y
  alpha : ℝ
  c : ℝ
  alpha_pos : 0 < alpha
  alpha_lt : alpha < 2

structure System (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  d : ℕ
  I : Type
  [finite : Fintype I]
  pair : I → Pair E d

attribute [instance] System.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

def Pair.pot (P : Pair E d) (x : E) : ℝ :=
  P.c * ‖P.Q x‖ ^ (-P.alpha)

def Pair.force (P : Pair E d) (x : E) : E :=
  (-P.alpha * P.c * ‖P.Q x‖ ^ (-P.alpha - 2)) • P.Q.adjoint (P.Q x)

namespace System

variable (S : System E)

def pot (x : E) : ℝ := ∑ i, (S.pair i).pot x

def force (x : E) : E := ∑ i, (S.pair i).force x

/-- Regular set (exclude every pair plane). -/
def reg : Set E := {x | ∀ i, (S.pair i).Q x ≠ 0}

def omega : Set (E × E) := {z | z.1 ∈ S.reg}

def field (z : E × E) : E × E := (z.2, S.force z.1)

end System

variable {n : WithTop ℕ∞}

open scoped RealInnerProductSpace

private lemma deriv_norm_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (a : ℝ) :
    HasFDerivAt (fun z : E => ‖z‖ ^ a)
      ((a * ‖x‖ ^ (a - 2)) • innerSL ℝ x) x := by
  have aux (z : E) : (‖z‖ ^ 2) ^ (a / 2) = ‖z‖ ^ a := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have h := (hasStrictFDerivAt_norm_sq x).rpow_const (p := a / 2) (by simp [hx])
  simp only [aux, ← Real.rpow_natCast_mul (norm_nonneg _)] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  push_cast at h
  ring_nf at h ⊢
  exact h.hasFDerivAt

namespace Pair

variable (P : Pair E d)

/-- Abbreviation saving the cost of synthesizing the adjoint. -/
abbrev adj : EuclideanSpace ℝ (Fin d) →L[ℝ] E := P.Q.adjoint

lemma norm_adjoint_Q (y) : ‖P.adj y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    P.Q.adjoint_inner_left, P.Q_sq]

lemma norm_Q_le (x) : ‖P.Q x‖ ≤ ‖x‖ := by
  rcases (norm_nonneg (P.Q x)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h
  rw [← real_inner_self_eq_norm_mul_norm, ← P.Q.adjoint_inner_left]
  exact (real_inner_le_norm _ _).trans (by rw [P.norm_adjoint_Q])

lemma force_mem_range (x) : P.force x ∈ P.adj.range :=
  P.adj.range.smul_mem _ ⟨_, rfl⟩

lemma inner_force_eq_zero {v} (hv : P.Q v = 0) (x) : ⟪v, P.force x⟫ = 0 := by
  rw [force, real_inner_smul_right, P.Q.adjoint_inner_right, hv, inner_zero_left, mul_zero]

lemma norm_force (x) :
    ‖P.force x‖ = P.alpha * |P.c| * ‖P.Q x‖ ^ (-P.alpha - 1) := by
  rw [force, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos P.alpha_pos,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), P.norm_adjoint_Q, mul_assoc,
    ← Real.rpow_add_one' (norm_nonneg _) (by linarith only [P.alpha_pos]),
    show -P.alpha - 2 + 1 = -P.alpha - 1 by ring]

lemma contDiffAt_pot {x} (hx : P.Q x ≠ 0) : ContDiffAt ℝ n P.pot x :=
  contDiffAt_const.mul <|
    (P.Q.contDiff.contDiffAt.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

lemma contDiffAt_force {x} (hx : P.Q x ≠ 0) : ContDiffAt ℝ n P.force x :=
  (contDiffAt_const.mul <|
    (P.Q.contDiff.contDiffAt.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).smul <|
    (P.adj.contDiff.comp P.Q.contDiff).contDiffAt

lemma fderiv_pot_apply {x} (hx : P.Q x ≠ 0) (v) :
    fderiv ℝ P.pot x v = ⟪P.force x, v⟫ := by
  have h := ((deriv_norm_pow hx (-P.alpha)).comp x P.Q.hasFDerivAt).const_mul P.c
  change HasFDerivAt P.pot _ _ at h
  rw [h.fderiv, force, real_inner_smul_left, P.Q.adjoint_inner_left]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [mul_comm _ P.c, mul_assoc, mul_assoc, mul_assoc]

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_pot : Measurable P.pot :=
  measurable_const.mul ((P.Q.continuous.norm).measurable.pow_const _)

lemma measurable_force : Measurable P.force :=
  (measurable_const.mul ((P.Q.continuous.norm).measurable.pow_const _)).smul
    (P.adj.continuous.comp P.Q.continuous).measurable

end Pair

namespace System

variable (S : System E)

lemma isOpen_reg : IsOpen S.reg := by
  unfold reg
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (S.pair i).Q.continuous continuous_const

lemma isOpen_omega : IsOpen S.omega := S.isOpen_reg.preimage continuous_fst

lemma contDiffAt_pot {x} (hx : x ∈ S.reg) : ContDiffAt ℝ n S.pot x :=
  ContDiffAt.sum fun i _ => (S.pair i).contDiffAt_pot (hx i)

lemma contDiffAt_force {x} (hx : x ∈ S.reg) : ContDiffAt ℝ n S.force x :=
  ContDiffAt.sum fun i _ => (S.pair i).contDiffAt_force (hx i)

lemma contDiffAt_field {z} (hz : z ∈ S.omega) : ContDiffAt ℝ n S.field z :=
  contDiffAt_snd.prodMk ((S.contDiffAt_force hz).comp z contDiffAt_fst)

lemma fderiv_pot_apply {x} (hx : x ∈ S.reg) (v) :
    fderiv ℝ S.pot x v = ⟪S.force x, v⟫ := by
  unfold pot force
  rw [fderiv_fun_sum, sum_apply, sum_inner]
  · exact Finset.sum_congr rfl fun i _ => (S.pair i).fderiv_pot_apply (hx i) _
  · exact fun i _ => ((S.pair i).contDiffAt_pot (hx i)).differentiableAt one_ne_zero

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_pot : Measurable S.pot :=
  Finset.measurable_fun_sum _ fun i _ => (S.pair i).measurable_pot

lemma measurable_force : Measurable S.force :=
  Finset.measurable_fun_sum _ fun i _ => (S.pair i).measurable_force

end System

/-!
## Transport tests

An observable depending on elapsed time and phase. More precisely, the tests we need are
smooth (C¹) subsolutions in the **monotone-increasing** sense, not solutions, of the
classical free-plus-force transport equation. Motion can be tested towards either end of
time. Tangency is required against a whole neighborhood of each collision plane; in
particular the force on a plane itself can harmlessly be totalized.

These include variants of the moving tests of §6 (also used here to get
the joint lower bound at *finite* times on the mass that has already
exploded). We can glue on compact tubes transported from the launches of
interest through ordinary motion (cf. the local transport in §2).
-/

/-- A bounded transport test satisfying the derivative bound and tangency used here:
close to a pair plane, the momentum derivative annihilates impulses normal to that plane.
The protected width grows linearly so even at unbounded times the compact packets fit. -/
structure IsTest (S : System E) (b : ℝ × (E × E) → ℝ) : Prop where
  smooth : ContDiff ℝ 1 b
  range : ∀ z, b z ∈ Icc 0 1
  bound : ∃ C : ℝ, ∀ t x p v, |fderiv ℝ b (t, x, p) (0, 0, v)| ≤ C * ‖v‖
  tangent : ∃ c : ℝ, 0 < c ∧
    ∀ t ≥ 0, ∀ i x p, ‖(S.pair i).Q x‖ ≤ c * (1 + t) →
      ∀ w, fderiv ℝ b (t, x, p) (0, 0, (S.pair i).Q.adjoint w) = 0

/-- Nonnegative material derivative up to elapsed time `T` (towards the end `s`). -/
def Subsolution (S : System E) (s : Side) (b : ℝ × (E × E) → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : E × E, 0 ≤ fderiv ℝ b (t, z) (1, s.time 1 • S.field z)

end

/-! ## Compactifying both factors

We separately one-point compactify each of position and momentum. -/

section

open MeasureTheory TopologicalSpace
open scoped OnePoint

variable {E : Type*}

scoped instance [TopologicalSpace E] : MeasurableSpace (OnePoint E) := borel _

scoped instance [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩

scoped instance [TopologicalSpace E] [T2Space E] [WeaklyLocallyCompactSpace E]
    [SecondCountableTopology E] : SecondCountableTopology (OnePoint E) := by
  let A := CompactExhaustion.choice E
  have hB := isBasis_countableBasis E
  let B : Set (Set (OnePoint E)) :=
    (OnePoint.some '' ·) '' countableBasis E ∪ range (fun n => (OnePoint.some '' A n)ᶜ)
  have hc : B.Countable := ((countable_countableBasis E).image _).union (countable_range _)
  refine (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology hc
  · rintro _ (⟨_, hm, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (hB.isOpen hm)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(A.isCompact n).isClosed, A.isCompact n⟩
  · intro x s hx hs
    cases x with
    | infty =>
      obtain ⟨n, hn⟩ := A.exists_superset_of_isCompact (hs.1 hx)
      refine ⟨_, .inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
      intro y hy
      cases y with
      | infty => exact hx
      | coe y =>
        exact Classical.byContradiction fun hy' => hy ⟨y, hn hy', rfl⟩
    | coe x =>
      obtain ⟨v, hv, hxv, hv'⟩ := hB.exists_subset_of_mem_open (a := x) (by exact hx) hs.2
      exact ⟨_, .inl ⟨v, hv, rfl⟩, ⟨x, hxv, rfl⟩, image_subset_iff.mpr hv'⟩

/-- Compactified phase space. -/
abbrev K (E : Type*) := OnePoint E × OnePoint E

namespace K

def emb (z : E × E) : K E := (z.1, z.2)

def star : K E := (∞, ∞)

def scaleEmb [SMul ℝ E] (a : ℝ) (z : E × E) : K E := emb (a⁻¹ • z.1, z.2)

theorem emb_ne_star (z : E × E) : emb z ≠ star :=
  fun h => OnePoint.coe_ne_infty z.1 (congrArg Prod.fst h)

variable [TopologicalSpace E]

theorem isOpenEmbedding_emb : IsOpenEmbedding (@emb E) :=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe

@[fun_prop] theorem continuous_emb : Continuous (@emb E) :=
  isOpenEmbedding_emb.continuous

@[fun_prop]
theorem continuous_scaleEmb [SMul ℝ E] [ContinuousConstSMul ℝ E] (a : ℝ) :
    Continuous (scaleEmb (E := E) a) :=
  continuous_emb.comp ((continuous_fst.const_smul _).prodMk continuous_snd)

/-- Marginal in position. -/
def fstLaw (μ : ProbabilityMeasure (K E)) : ProbabilityMeasure (OnePoint E) :=
  μ.map Prod.fst

/-- Marginal in momentum. -/
def sndLaw (μ : ProbabilityMeasure (K E)) : ProbabilityMeasure (OnePoint E) :=
  μ.map Prod.snd

section

variable [T2Space E] [WeaklyLocallyCompactSpace E] [SecondCountableTopology E]

@[fun_prop] theorem continuous_fstLaw : Continuous (fstLaw (E := E)) :=
  ProbabilityMeasure.continuous_map continuous_fst

@[fun_prop] theorem continuous_sndLaw : Continuous (sndLaw (E := E)) :=
  ProbabilityMeasure.continuous_map continuous_snd

end

variable [MeasurableSpace E] [BorelSpace E]

def onePush (μ : ProbabilityMeasure E) : ProbabilityMeasure (OnePoint E) :=
  μ.map (↑)

def oneScalePush [SMul ℝ E] [ContinuousConstSMul ℝ E] (a : ℝ)
    (μ : ProbabilityMeasure E) : ProbabilityMeasure (OnePoint E) :=
  μ.map (fun x => ↑(a⁻¹ • x))

variable [T2Space E] [WeaklyLocallyCompactSpace E] [SecondCountableTopology E]

def push (μ : ProbabilityMeasure (E × E)) : ProbabilityMeasure (K E) :=
  μ.map emb

def scalePush [SMul ℝ E] [ContinuousConstSMul ℝ E] (a : ℝ) (μ : ProbabilityMeasure (E × E)) :
    ProbabilityMeasure (K E) :=
  μ.map (scaleEmb a)

@[fun_prop] theorem continuous_push : Continuous (push (E := E)) :=
  ProbabilityMeasure.continuous_map continuous_emb

end K

scoped instance [TopologicalSpace E] [T2Space E] [WeaklyLocallyCompactSpace E] :
    UniformSpace (OnePoint E) := uniformSpaceOfCompactR1

section

variable [UniformSpace E] [T2Space E] [WeaklyLocallyCompactSpace E]

theorem K.uniformContinuous_coe : UniformContinuous (OnePoint.some : E → _) :=
  OnePoint.continuous_coe.uniformContinuous_of_tendsto_cocompact
    (OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact)

theorem K.uniformContinuous_emb : UniformContinuous (@K.emb E) :=
  (K.uniformContinuous_coe.comp uniformContinuous_fst).prodMk
    (K.uniformContinuous_coe.comp uniformContinuous_snd)

end

lemma uncoe [TopologicalSpace E] {ι : Type*} {f : Filter ι} {p : ι → E} {x : E}
    (h : Tendsto (fun i => (p i : OnePoint E)) f (𝓝 (x : OnePoint E))) :
    Tendsto p f (𝓝 x) := by
  rw [← OnePoint.comap_coe_nhds, tendsto_comap_iff]
  exact h

lemma escapes_iff [NormedAddCommGroup E] [ProperSpace E] {ι : Type*} {f : Filter ι} {p : ι → E} :
    Tendsto (fun i => (p i : OnePoint E)) f (𝓝 ∞) ↔ Tendsto (fun i => ‖p i‖) f atTop := by
  change Tendsto (OnePoint.some ∘ p) _ _ ↔ _
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  rfl

end

/-! ## Helpers -/

variable {ι T Y : Type*} {l : Filter ι} [TopologicalSpace T] [UniformSpace Y]

/-- Joint convergence with moving parameters implies uniformity on a compactum. -/
theorem uniform_of_prod {I : Set T} (hc : IsCompact I) {f : ι → T → Y} {g : T → Y}
    (h : ∀ t ∈ I, Tendsto (Function.uncurry f) (l ×ˢ 𝓝[I] t) (𝓝 (g t))) :
    TendstoUniformlyOn f g l I := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  rcases l.eq_or_neBot with rfl | hl
  · rw [bot_prod]
    exact tendsto_bot
  have hcont : Tendsto g (𝓝[I] t) (𝓝 (g t)) := by
    intro V hV
    obtain ⟨U, hu, hcl, huv⟩ := exists_mem_nhds_isClosed_subset hV
    have swap : Tendsto Prod.swap (𝓝[I] t ×ˢ l) (l ×ˢ 𝓝[I] t) :=
      tendsto_snd.prodMk tendsto_fst
    change ∀ᶠ u in 𝓝[I] t, g u ∈ V
    filter_upwards [(((h t ht).comp swap).eventually_mem hu).curry,
      self_mem_nhdsWithin] with u hu' huI
    exact huv (hcl.mem_of_tendsto
      ((h u huI).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin huI))) hu')
  exact ((hcont.comp tendsto_snd).prodMk_nhds (h t ht)).mono_right (nhds_le_uniformity _)

/-- Diagonalization over an index already equipped with Planck parameter. -/
theorem diagonal_tendsto {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (f : ℕ → ι → X) {g : ℕ → X} {x : X}
    (hf : ∀ n, Tendsto (f n) l (𝓝 (g n))) (hg : Tendsto g atTop (𝓝 x)) :
    ∃ m : ι → ℕ, Tendsto m l atTop ∧ Tendsto (fun i => f (m i) i) l (𝓝 x) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  classical
  let P i (n : ℕ) := dist (f n i) (g n) < 1 / (n + 1 : ℝ)
  let b i := ⌊(h i)⁻¹⌋₊
  have hb : Tendsto b l atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
  have hp n : ∀ᶠ i in l, P i n := Metric.tendsto_nhds.mp (hf n) _ (by positivity)
  let m i := Nat.findGreatest (P i) (b i)
  have hm : Tendsto m l atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hb.eventually (eventually_ge_atTop n), hp n] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  refine ⟨m, hm, (hg.comp hm).congr_dist ?_⟩
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
  filter_upwards [hp 0] with i hi
  rw [dist_comm]
  have : P i (m i) := Nat.findGreatest_spec (Nat.zero_le _) hi
  exact le_of_lt this

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Real in
/-- A smooth cutoff which is one around a compact set. -/
lemma exists_bump {C U : Set F} (hc : IsCompact C) (hu : IsOpen U) (h : C ⊆ U) :
    ∃ f : F → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ Function.support f ⊆ K := by
  obtain ⟨K, hk, hck, hku⟩ := exists_compact_between hc hu h
  obtain ⟨g, hs, hd, hr⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := ⊤)
  have hg (x) (hx : x ∈ C) : 0 < g x := by
    have hm : x ∈ Function.support g := hs.symm ▸ hck hx
    exact lt_of_le_of_ne (hr (mem_range_self x)).1 (Ne.symm hm)
  obtain ⟨a, ha, hcg⟩ := hc.exists_forall_le' hd.continuous.continuousOn hg
  obtain ⟨b, hb, hba⟩ := exists_between ha
  refine ⟨fun x => smoothTransition (g x / b),
    smoothTransition.contDiff.comp (hd.div_const b),
    fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, K, hk, hku, ?_⟩
  · intro x hx
    exact (hd.continuous.continuousAt.eventually
      (lt_mem_nhds (hba.trans_le (hcg x hx)))).mono fun y (hy : b < g y) =>
        smoothTransition.one_of_one_le ((one_le_div hb).mpr hy.le)
  · intro x hx
    refine interior_subset (hs ▸ (show g x ≠ 0 from ?_))
    exact fun h => hx (by simp only [h, zero_div, smoothTransition.zero])

end OAI.MathematicalPhysics.NewtonianGravity.Five
