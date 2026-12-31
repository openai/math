module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory

/-! ## Physical hypotheses -/

section

structure Setup {N : ℕ} (m : Mass (Fin N)) (d : ℕ) : Prop where
  count : 2 ≤ N
  dim : d = 2 ∨ d = 3
  pos : m.Pos
  total : m.total = 1

namespace Setup

variable {N d : ℕ} {m : Mass (Fin N)} (h : Setup m d)
include h

lemma count_pos : 0 < N := lt_of_lt_of_le (by decide) h.count

lemma dim_pos : 0 < d := by have := h.dim; omega

lemma nontrivial : Nontrivial (Fin N) := by
  rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_fin]
  exact h.count

end Setup

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `μ` has strictly positive continuous density w.r.t. the reference measure `ν`,
on the set `s`.

Used where `s` is a measurable set of full `ν` measure (such as the ordinary
domain or the regular part of a prescribed level). We use an ambient function;
off `s` its values and continuity are irrelevant (e.g., a continuous density on
the subspace can just be extended by zero).
-/
def PosDensity (μ ν : Measure X) (s : Set X) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ ContinuousOn f s ∧ (∀ x ∈ s, 0 < f x) ∧
    μ = ν.withDensity fun x => ENNReal.ofReal (f x)

namespace PosDensity

variable {μ ν : Measure X} {s : Set X} (h : PosDensity μ ν s)
include h

lemma ac : μ ≪ ν := by
  obtain ⟨_, -, -, -, rfl⟩ := h
  exact withDensity_absolutelyContinuous ..

lemma ac' (hs : ∀ᵐ x ∂ν, x ∈ s) : ν ≪ μ := by
  obtain ⟨f, hf, -, hp, rfl⟩ := h
  exact withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable
    (hs.mono fun x hx => (ENNReal.ofReal_pos.mpr (hp x hx)).ne')

lemma ae_eq (hs : ∀ᵐ x ∂ν, x ∈ s) : ae μ = ae ν :=
  le_antisymm h.ac.ae_le (h.ac' hs).ae_le

lemma mono {t : Set X} (ht : t ⊆ s) : PosDensity μ ν t := by
  obtain ⟨f, hm, hc, hp, hμ⟩ := h
  exact ⟨f, hm, hc.mono ht, fun x hx => hp x (ht hx), hμ⟩

/-- Uniform lower bound on a compact subset. -/
lemma lower_bound [T2Space X] [OpensMeasurableSpace X]
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ⊆ K, ENNReal.ofReal c * ν A ≤ μ A := by
  obtain ⟨f, -, hf, hp, rfl⟩ := h
  obtain ⟨c, hc, hcf⟩ : ∃ c, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ hx => hx.elim⟩
    obtain ⟨x, hx, hx'⟩ := hK.exists_isMinOn hne (hf.mono hsub)
    exact ⟨_, hp x (hsub hx), fun _ hy => hx' hy⟩
  refine ⟨c, hc, fun A hA => ?_⟩
  have hle : ENNReal.ofReal c • ν.restrict K ≤
      (ν.withDensity (fun x => ENNReal.ofReal (f x))).restrict K := by
    rw [← withDensity_const, restrict_withDensity hK.measurableSet]
    exact withDensity_mono ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hcf x hx))
  have := hle.trans Measure.restrict_le_self A
  rwa [Measure.smul_apply, Measure.restrict_apply' hK.measurableSet,
    Set.inter_eq_left.mpr hA] at this

end PosDensity

end

lemma PosDensity.ratio {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ ν σ : Measure Z} {K : Set Z} (h : PosDensity μ σ K) (h' : PosDensity ν σ K)
    (hk : ∀ᵐ x ∂σ, x ∈ K) :
    PosDensity μ ν K := by
  obtain ⟨f, mf, cf, pf, rfl⟩ := h
  obtain ⟨g, mg, cg, pg, rfl⟩ := h'
  refine ⟨f / g, mf.div mg, cf.div cg (fun x h => (pg x h).ne'),
    fun x h => div_pos (pf x h) (pg x h), ?_⟩
  rw [← withDensity_mul _ mg.ennreal_ofReal (mf.div mg).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hk] with x hx
  rw [Pi.mul_apply, Pi.div_apply, ← ENNReal.ofReal_mul (pg x hx).le, mul_div_cancel₀ _ (pg x hx).ne']

/-! ## Experiment hypotheses -/

section

variable {N d : ℕ} (m : Mass (Fin N))

/-- The oracle `R`: binary codes of the normalized masses (terminating at dyadics).
Query `Nat.pair i n` for symbol `n` of the `i`-th code. As throughout this formalization,
an oracle can supply naturals, not just bits; and our `realCode` gives floor (in slots 0
and 1), then fractional bits. Here each mass considered is positive and less than 1. -/
def massOracle : Oracle :=
  fun k =>
    if h : (Nat.unpair k).1 < N then
      realCode (m ⟨(Nat.unpair k).1, h⟩) (Nat.unpair k).2
    else
      0

def volumeOracle : Level d → Oracle
  | .joint E J => ojoin (massOracle m) (realCode (E * ‖J‖ ^ 2))
  | _ => massOracle m

/-- Density and computability hypotheses using reference volume at level `l`
(no prescribed integrals for `l = .lab`). -/
structure LevelExperiment (l : Level d) (μ : Measure (Phase (Fin N) d)) : Prop
    extends Setup m d where
  prob : IsProbabilityMeasure μ
  density : PosDensity μ (m.vol l) (m.locus l)
  comp : Comp (volumeOracle m l) μ

abbrev Experiment (μ : Measure (Phase (Fin N) d)) : Prop :=
  LevelExperiment m .lab μ

variable {m} {μ : Measure (Phase (Fin N) d)}

namespace LevelExperiment

variable {l : Level d} (h : LevelExperiment m l μ)
include h

lemma ae_locus : ∀ᵐ z ∂μ, z ∈ m.locus l :=
  h.density.ac.ae_le (m.ae_mem_locus l)

lemma ae_ordinary : ∀ᵐ z ∂μ, z ∈ ordinary :=
  h.ae_locus.mono fun _ hz => hz.2

lemma vol_ac : m.vol l ≪ μ :=
  h.density.ac' (m.ae_mem_locus l)

end LevelExperiment

/-- Build an experiment using density with respect to standard Lebesgue volume on phase
space (the lab reference volume is a multiple of this). -/
theorem Setup.experiment (h : Setup m d) [IsProbabilityMeasure μ]
    (hd : PosDensity μ volume ordinary) (hc : Comp (massOracle m) μ) : Experiment m μ := by
  refine ⟨h, inferInstance, ?_, hc⟩
  rw [m.vol_lab h.dim_pos, m.locus_lab]
  apply hd.ratio _ (ae_mem_ordinary _ h.dim_pos)
  refine ⟨fun _ => (m.scaling d).toReal, measurable_const, continuousOn_const,
    fun _ _ => ENNReal.toReal_pos (h.pos.scaling_pos d).ne' (m.scaling_lt_top d).ne, ?_⟩
  rw [withDensity_const, ENNReal.ofReal_toReal (m.scaling_lt_top d).ne]

/-! ## Checking the computability hypothesis -/

/-- One strict inequality on a coordinate. -/
abbrev AxisTest (N d : ℕ) := Fin N × Fin d × (ℚ ⊕ ℚ)

def checkAxis (x : Config (Fin N) d) (a : AxisTest N d) : Prop :=
  let v := x a.1 a.2.1
  Sum.elim (lower v) (upper v) a.2.2

lemma boxes_iff {o : Oracle} :
    Comp o (fun L : List (List (AxisTest N d ⊕ AxisTest N d)) =>
      lower (μ {z | ∃ l ∈ L, ∀ a ∈ l, Sum.elim (checkAxis z.1) (checkAxis z.2) a})) ↔
    Comp o μ := by
  have hv : Presents (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) := Presents.via _
  have h : Presents (checkAxis (N := N) (d := d)) :=
    (hv.trans CutRep.presents_cuts.sumElim.post.uncurry).post.uncurry
  exact (comp_measure_iff_basis (h.prodMap h).sumElim).symm

end

/-! ## Experiments with varying conserved input -/

section

variable {N d : ℕ} (m : Mass (Fin N))

/-- Levels with varying Z (not a centered joint or zero-energy centered shell). -/
def Varying : Level d → Prop
  | .joint .. => False
  | .energy E => E ≠ 0
  | _ => True

structure VariableExperiment (l : Level d) (μ : Measure (Phase (Fin N) d)) : Prop
    extends LevelExperiment m l μ where
  varying : Varying l

variable {l : Level d} {μ : Measure (Phase (Fin N) d)}

lemma Varying.volumeOracle_eq (h : Varying l) : volumeOracle m l = massOracle m := by
  cases l <;> first | rfl | cases h

variable {m}

lemma varying_of_isLab (h : l.isLab) : Varying l := by
  cases l <;> trivial

lemma VariableExperiment.comp_massOracle (h : VariableExperiment m l μ) :
    Comp (massOracle m) μ :=
  h.varying.volumeOracle_eq m ▸ h.comp

lemma Experiment.toVariableExperiment (h : Experiment m μ) : VariableExperiment m .lab μ :=
  ⟨h, trivial⟩

end

/-!
## Basic properties of the mass and level oracles

The masses are computable as reals in either oracle. Conversely, any oracle
that computes the masses also computes the mass oracle (the pointwise, **not**
uniform assertion; see §2 "Oracles and computable measures").
-/

namespace Comp

variable {N d : ℕ} {o : Oracle}

theorem massOracle_iff {m : Mass (Fin N)} :
    Comp o (massOracle m) ↔ Comp o m := by
  let f := fun i => realCode (m i)
  rw [pi_iff (f := m)]
  constructor
  · intro h i
    apply realCode_iff'.mp
    have : Comp o (fun k => massOracle m (Nat.pair i k)) := by effective
    exact this.congr fun k => by simp [massOracle, i.isLt]
  · intro h
    have : Comp o f := pi_iff.mpr fun i => realCode_iff'.mpr (h i)
    change Comp o (fun k => if h : (Nat.unpair k).1 < N then
      f ⟨(Nat.unpair k).1, h⟩ (Nat.unpair k).2 else 0)
    effective

variable (m : Mass (Fin N))

theorem masses : Comp (massOracle m) m := massOracle_iff.mp orcl

theorem volumeOracle_massOracle (l : Level d) :
    Comp (volumeOracle m l) (massOracle m) := by
  cases l <;> try exact orcl
  exact ojoin_left

theorem volumeOracle_masses (l : Level d) :
    Comp (volumeOracle m l) m := massOracle_iff.mp (volumeOracle_massOracle m l)

theorem volumeOracle_Z (E : ℝ) (J : Biv d) :
    Comp (volumeOracle m (.joint E J)) (E * ‖J‖ ^ 2) :=
  realCode_iff'.mp ojoin_right

end Comp

end OAI.MathematicalPhysics.NewtonianGravity.Four
