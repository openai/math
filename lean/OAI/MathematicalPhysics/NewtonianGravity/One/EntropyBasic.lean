module

public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Transfer
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open MeasureTheory Set Ul
open scoped Gauge ENNReal FastNormed

@[expose] section Definitions

namespace Cloud

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed reference volume on finite-dimensional spaces; no choice
of measurable-space instance is needed in the interface. -/
@[no_expose] def vol (s : Set E) : ℝ≥0∞ :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  Measure.addHaar s

def volR (s : Set E) : ℝ := (vol s).toReal

theorem vol_eq [m : MeasurableSpace E] [BorelSpace E] (s : Set E) :
    vol s = Measure.addHaar s := by
  have : m = borel E := BorelSpace.measurable_eq
  subst m
  rfl

theorem volR_eq [MeasurableSpace E] [BorelSpace E] (s : Set E) :
    volR s = Measure.addHaar.real s :=
  congrArg ENNReal.toReal (vol_eq s)

end Cloud

variable [World]

/-- An internal compact set of positive volume. -/
structure Cloud (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  box : Ul (Set E)
  compact : std IsCompact box
  positive : 0 < std Cloud.volR box

section Borel
namespace Cloud

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def SetB (s : Set X) := MeasurableSet[borel X] s

def MapB (f : X → Y) := Measurable[borel X, borel Y] f

/-- Internally Borel. -/
@[ultra] def Borel (f : Ul X → Ul Y) : Prop :=
  Internal f ∧ std MapB (pack f)

omit [World]

theorem setB_iff [MeasurableSpace X] [BorelSpace X] {s : Set X} :
    SetB s ↔ MeasurableSet s := by
  rw [SetB, ← BorelSpace.measurable_eq]

theorem mapB_iff [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} :
    MapB f ↔ Measurable f := by
  rw [MapB, ← BorelSpace.measurable_eq, ← BorelSpace.measurable_eq]

end Cloud
end Borel

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace Cloud

@[ultra] def mass (C : Cloud E) : Ul ℝ := std volR C.box

theorem pos (C : Cloud E) : 0 < C.mass := C.positive

theorem ne (C : Cloud E) : C.mass ≠ 0 := C.pos.ne'

@[ultra] def set (C : Cloud E) : Set (Ul E) := {x | x ∈ C.box}

theorem mem_set {C : Cloud E} {x : Ul E} : x ∈ C.set ↔ x ∈ C.box := Iff.rfl

end Cloud

/-- An upper bound, up to `g`, on the volume of any cloud in `s`. The cost `r`
can have either sign; only `|r|` matters. -/
def Cost (g : Gauge (Ul ℝ)) (s : Set (Ul E)) (r : Ul ℝ) : Prop :=
  ∀ C : Cloud E, C.set ⊆ s → C.mass ≼⟦g⟧ r

/-- An admissible change of coordinates for upper bounds. On `s`, a cloud's
image contains a cloud of at least its size up to `g`; thus it suffices
to give an upper bound after the change. We ask that `f` be internally
Borel (on its whole domain, not just on `s`, which can be external). -/
structure Change (g : Gauge (Ul ℝ)) (s : Set (Ul E)) (f : Ul E → Ul F) : Prop where
  borel : Cloud.Borel f
  inj : s.InjOn f
  push (C : Cloud E) : C.set ⊆ s →
    ∃ D : Cloud F, D.set ⊆ f '' C.set ∧ C.mass ≼⟦g⟧ D.mass

end Definitions

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-! Opening this scope may reduce typeclass costs in files using clouds
on product normed spaces. The point is to synthesize finite dimensionality
relative to the group and module structures *projected from normed*
structures. That's usually what's needed here; in other cases it could
be a pessimization. -/

namespace FastEntropy

abbrev Dim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FiniteDimensional ℝ E

scoped instance (priority := high) : Dim (E × F) :=
  show FiniteDimensional ℝ (E × F) from inferInstance

scoped instance (priority := high) (ι : Type) [Fintype ι] : Dim (ι → E) :=
  show FiniteDimensional ℝ (ι → E) from inferInstance

scoped instance (priority := high) : Dim ℝ :=
  show FiniteDimensional ℝ ℝ from inferInstance

end FastEntropy

open scoped FastEntropy

namespace Cloud

/-! ### Fubini charge (standard version) -/

section Standard

/-- Averaging step for the "charge" mechanism: normalize two fiber volume
functions to integral one, and find a point where the first dominates
(cross-multiplied version also handles zero or infinite integral of
the second). -/
private theorem balance {X : Type} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hp : ∫⁻ x, f x ∂μ ≠ 0) (ht : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∃ x, f x ≠ 0 ∧ g x * (∫⁻ y, f y ∂μ) ≤ f x * (∫⁻ y, g y ∂μ) := by
  by_contra! bad
  apply hp
  apply (lintegral_eq_zero_iff hf).mpr
  by_cases hs : ∫⁻ y, g y ∂μ = ∞
  · filter_upwards with x
    exact by_contra fun h => by
      have := bad x h
      rw [hs, ENNReal.mul_top h] at this
      exact not_lt_of_ge le_top this
  have small : (fun x => f x * (∫⁻ y, g y ∂μ)) ≤ᵐ[μ] fun x => g x * (∫⁻ y, f y ∂μ) := by
    filter_upwards with x
    by_cases h : f x = 0
    · rw [h, zero_mul]
      exact zero_le
    · exact (bad x h).le
  have eq := ae_eq_of_ae_le_of_lintegral_le small
    (by rw [lintegral_mul_const _ hf]; exact ENNReal.mul_ne_top ht hs)
    (hg.mul_const _).aemeasurable
    (by rw [lintegral_mul_const _ hf, lintegral_mul_const _ hg, mul_comm])
  filter_upwards [eq] with x hx
  exact by_contra fun h => (bad x h).ne hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem fiber (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] {c : Set (E × F)} (hc : IsCompact c)
    (hp : 0 < (μ.prod ν).real c) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∃ x, let d := Prod.mk x ⁻¹' c
      IsCompact d ∧ 0 < ν.real d ∧ g x * (μ.prod ν) c ≤ ν d * ∫⁻ y, g y ∂μ := by
  have ef := Measure.prod_apply (μ := μ) (ν := ν) hc.measurableSet
  obtain ⟨x, hx, h⟩ := balance μ (measurable_measure_prodMk_left hc.measurableSet) hg
    (ef ▸ (ENNReal.toReal_pos_iff.mp hp).1.ne')
    (ef ▸ hc.measure_lt_top.ne)
  rw [← ef] at h
  have hi : Isometry (Prod.mk x : F → _) := by
    refine Isometry.of_dist_eq fun a b => ?_
    change max (dist x x) (dist a b) = _
    rw [dist_self, max_eq_right dist_nonneg]
  have hd := hi.isClosedEmbedding.isCompact_preimage hc
  exact ⟨x, hd, ENNReal.toReal_pos hx hd.measure_lt_top.ne, h⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem std_slice (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] {c : Set (E × F)} (hc : IsCompact c)
    (hp : 0 < (μ.prod ν).real c) :
    ∃ p, IsCompact p ∧ (∀ x ∈ p, ∃ y, (x,y) ∈ c) ∧
      ∃ x ∈ p, ∃ d, IsCompact d ∧ 0 < ν.real d ∧ (∀ y ∈ d, (x,y) ∈ c) ∧
        (μ.prod ν).real c ≤ μ.real p * ν.real d := by
  have hP := hc.image continuous_fst
  obtain ⟨x, hd, pd, h⟩ := fiber μ ν hc hp (measurable_one.indicator hP.measurableSet)
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.mp pd).1.ne'
  have hx : x ∈ Prod.fst '' c := ⟨(x,y), hy, rfl⟩
  rw [indicator_of_mem hx, Pi.one_apply, one_mul, lintegral_indicator_one hP.measurableSet,
    mul_comm] at h
  refine ⟨_, hP, ?_, x, hx, _, hd, pd, fun _ hy => hy, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hP.measure_lt_top.ne hd.measure_lt_top.ne) h

variable [MeasurableSpace G] [BorelSpace G]

private theorem extract {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E}
    (hs : MeasurableSet s) {p q : ℝ≥0∞} (hp : 0 < p.toReal) (hq : 0 < q.toReal)
    (h : p ≤ q * μ s) :
    ∃ a, IsCompact a ∧ 0 < μ.real a ∧ (∀ x ∈ a, x ∈ s) ∧
      p.toReal ≤ q.toReal * (μ.real a * 2) := by
  rw [ENNReal.toReal_pos_iff] at hp hq
  have hr := (ENNReal.div_le_iff hq.1.ne' hq.2.ne).mpr (h.trans_eq (mul_comm ..))
  obtain ⟨a, ha, ka, pa⟩ := hs.exists_lt_isCompact ((ENNReal.half_lt_self
    (ENNReal.div_pos hp.1.ne' hq.2.ne).ne' (ENNReal.div_ne_top hp.2.ne hq.1.ne')).trans_le hr)
  have ta : μ a ≠ ∞ := ka.measure_lt_top.ne
  refine ⟨a, ka, ENNReal.toReal_pos (zero_le.trans_lt pa).ne' ta, fun _ hp => ha hp, ?_⟩
  have h₁ := (ENNReal.div_le_iff two_ne_zero (by simp)).mp pa.le
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ta (by simp)) hq.2.ne)
    ((ENNReal.div_le_iff hq.1.ne' hq.2.ne).mp h₁)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_comm _ q.toReal] at h₂
  exact h₂

private theorem std_charge
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (ξ : Measure G) [ξ.IsAddHaarMeasure] {c : Set (E × F)} {s : Set (E × G)}
    (hc : IsCompact c) (hp : 0 < (μ.prod ν).real c) (hs : MeasurableSet s) :
    ∃ x d, IsCompact d ∧ 0 < ν.real d ∧ (∀ y ∈ d, (x, y) ∈ c) ∧
      ∀ b, 0 < ξ.real b → (∀ y ∈ b, (x,y) ∈ s) →
        ∃ a, IsCompact a ∧ 0 < (μ.prod ξ).real a ∧ (∀ p ∈ a, p ∈ s) ∧
          ξ.real b * (μ.prod ν).real c ≤ ν.real d * ((μ.prod ξ).real a * 2) := by
  obtain ⟨x, hd, pd, h⟩ := fiber μ ν hc hp (measurable_measure_prodMk_left (ν := ξ) hs)
  rw [← Measure.prod_apply hs] at h
  let d := Prod.mk x ⁻¹' c
  refine ⟨x, d, hd, pd, fun _ hy => hy, ?_⟩
  intro b pb hb
  simp only [measureReal_def (μ := ξ), measureReal_def (μ := μ.prod ν), ← ENNReal.toReal_mul]
  exact extract hs (by rw [ENNReal.toReal_mul]; exact mul_pos pb hp) pd
    ((mul_le_mul_left (measure_mono (fun y hy => hb y hy)) _).trans h)

end Standard

/-! ### Volume and cloud basics -/

lemma volR_nonneg (s : Set E) : 0 ≤ volR s := ENNReal.toReal_nonneg

lemma vol_lt_top {s : Set E} (h : IsCompact s) : vol s < ∞ := by
  borelize E
  rw [vol_eq]
  exact h.measure_lt_top

lemma vol_mono {s t : Set E} (h : s ⊆ t) : vol s ≤ vol t := by
  borelize E
  rw [vol_eq, vol_eq]
  exact measure_mono h

lemma volR_mono {s t : Set E} (h : s ⊆ t) (ht : IsCompact t) :
    volR s ≤ volR t :=
  ENNReal.toReal_mono (vol_lt_top ht).ne (vol_mono h)

lemma nonempty_of_pos {s : Set E} (h : 0 < volR s) : s.Nonempty := by
  borelize E
  rw [volR_eq] at h
  exact nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.mp h).1.ne'

lemma measure_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ ∀ s, μ s = c * vol s := by
  refine ⟨μ.addHaarScalarFactor Measure.addHaar,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure .., fun s => ?_⟩
  conv_lhs => rw [μ.isAddLeftInvariant_eq_smul Measure.addHaar]
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, vol_eq]

variable [World]

theorem measureReal_asymp [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (s : Ul (Set E)) :
    std μ.real s ≍⟦⊥⟧ std volR s := by
  obtain ⟨c, hc, he⟩ := measure_eq μ
  have hpos : 0 < std (c : ℝ) := by
    transfer
    exact hc
  have : std μ.real s = std (c : ℝ) * std volR s := by
    transfer
    rw [measureReal_def, he, ENNReal.toReal_mul, ENNReal.coe_toReal, volR]
  trop [this, hpos]

theorem measureReal_pos [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (s : Ul (Set E)) :
    0 < std μ.real s ↔ 0 < std volR s := by
  have h₁ : 0 ≤ std μ.real s := by transfer; exact measureReal_nonneg
  have h₂ : 0 ≤ std volR s := by transfer; exact volR_nonneg _
  trop [measureReal_asymp μ s, h₁, h₂]

theorem nonempty (C : Cloud E) : C.set.Nonempty := by
  change ∃ x, x ∈ C.box
  transfer [C.positive]
  exact nonempty_of_pos

theorem mass_mono {C D : Cloud E} (h : C.set ⊆ D.set) : C.mass ≤ D.mass := by
  change ∀ ⦃x⦄, x ∈ C.box → x ∈ D.box at h
  transfer [h, D.compact]
  exact volR_mono

/-- Large internally Borel sets contain large clouds. -/
theorem of_lt_vol {s : Ul (Set E)} (hs : std SetB s)
    {b : Ul ℝ} (hb : 0 ≤ b) (h : std ENNReal.ofReal b < std vol s) :
    ∃ C : Cloud E, (∀ x ∈ C.set, x ∈ s) ∧ b < C.mass := by
  have : ∃ c, std IsCompact c ∧ (∀ x ∈ c, x ∈ s) ∧ b < std volR c := by
    borelize E
    transfer [hb, hs, h]
    rw [setB_iff, vol_eq]
    intro hb hs h
    obtain ⟨c, hsub, hc, hp⟩ := hs.exists_lt_isCompact h
    refine ⟨c, hc, fun _ hx => hsub hx, ?_⟩
    rw [volR_eq]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hb hc.measure_lt_top.ne).mp hp
  obtain ⟨c, hc, hs, hp⟩ := this
  exact ⟨⟨c, hc, hb.trans_lt hp⟩, hs, hp⟩

/-! ### Slice and charge -/

/-- Fubini principle for clouds. -/
theorem slice (C : Cloud (E × F)) :
    ∃ P : Cloud E, (∀ x ∈ P.set, ∃ y, pair x y ∈ C.set) ∧
      ∃ x ∈ P.set, ∃ D : Cloud F, (∀ y ∈ D.set, pair x y ∈ C.set) ∧
        C.mass ≼⟦⊥⟧ P.mass * D.mass := by
  borelize E F
  let μ : Measure E := Measure.addHaar
  let ν : Measure F := Measure.addHaar
  have hp := (measureReal_pos (μ.prod ν) C.box).mpr C.positive
  have : ∃ p, std IsCompact p ∧ (∀ x ∈ p, ∃ y, pair x y ∈ C.box) ∧
      ∃ x ∈ p, ∃ d, std IsCompact d ∧ 0 < std ν.real d ∧
        (∀ y ∈ d, pair x y ∈ C.box) ∧
        std (μ.prod ν).real C.box ≤ std μ.real p * std ν.real d := by
    transfer [C.compact, hp]
    exact std_slice μ ν
  obtain ⟨p, kp, proj, x, hx, d, kd, pd, hs, h⟩ := this
  have pp : 0 < std μ.real p := by trop [hp, pd, h]
  refine ⟨⟨p, kp, (measureReal_pos μ _).mp pp⟩, proj, x, hx,
    ⟨d, kd, (measureReal_pos ν _).mp pd⟩, hs, ?_⟩
  change std volR C.box ≼⟦⊥⟧ std volR p * std volR d
  trop [hp, h, measureReal_asymp (μ.prod ν) C.box,
    measureReal_asymp μ p, measureReal_asymp ν d]

/-- Relative version of slicing. Finds a fiber of the cloud where
another set's fiber is not too large. Since stated via clouds throughout,
this applies even when the other set might have infinite volume. -/
theorem charge_fiber (C : Cloud (E × F)) {s : Ul (Set (E × G))}
    (hs : std SetB s) :
    ∃ x, ∃ D : Cloud F, (∀ y ∈ D.set, pair x y ∈ C.set) ∧
      ∀ B : Cloud G, (∀ y ∈ B.set, pair x y ∈ s) →
        ∃ A : Cloud (E × G), (∀ p ∈ A.set, p ∈ s) ∧
          C.mass * B.mass ≼⟦⊥⟧ D.mass * A.mass := by
  borelize E F G
  let μ : Measure E := Measure.addHaar
  let ν : Measure F := Measure.addHaar
  let ξ : Measure G := Measure.addHaar
  have hp := (measureReal_pos (μ.prod ν) C.box).mpr C.positive
  have : ∃ x d, std IsCompact d ∧ 0 < std ν.real d ∧
      (∀ y ∈ d, pair x y ∈ C.box) ∧
      ∀ b, 0 < std ξ.real b → (∀ y ∈ b, pair x y ∈ s) →
        ∃ a, std IsCompact a ∧ 0 < std (μ.prod ξ).real a ∧ (∀ p ∈ a, p ∈ s) ∧
          std ξ.real b * std (μ.prod ν).real C.box ≤
            std ν.real d * (std (μ.prod ξ).real a * 2) := by
    transfer [C.compact, hp, hs]
    rw [setB_iff]
    exact std_charge μ ν ξ
  obtain ⟨x, d, kd, pd, hd, hf⟩ := this
  refine ⟨x, ⟨d, kd, (measureReal_pos ν _).mp pd⟩, hd, fun B hB => ?_⟩
  have pb := (measureReal_pos ξ B.box).mpr B.positive
  obtain ⟨a, ka, pa, ha, h⟩ := hf B.box pb hB
  refine ⟨⟨a, ka, (measureReal_pos (μ.prod ξ) _).mp pa⟩, ha, ?_⟩
  change std volR C.box * std volR B.box ≼⟦⊥⟧ std volR d * std volR a
  trop [hp, pb, h, measureReal_asymp (μ.prod ν) C.box,
    measureReal_asymp ξ B.box, measureReal_asymp ν d, measureReal_asymp (μ.prod ξ) a]

variable {g : Gauge (Ul ℝ)}

/-- Charging: the masses of two sets don't in general control their
individual fiber volumes, but let us compare them at a well-chosen
base point. In particular if every fiber of the first set can be pushed
into the corresponding fiber of the second with volume distortion control,
we can control its total volume by the other's, by `charge_fiber`.
Here volume and distortion control are understood via clouds. -/
theorem charge (C : Cloud (E × F)) {s : Ul (Set (E × G))} (hs : std SetB s)
    {r : Ul ℝ} (h : Cost g {p | p ∈ s} r) :
    ∃ x, ∃ D : Cloud F, (∀ y ∈ D.set, pair x y ∈ C.set) ∧
      Cost g {y | pair x y ∈ s} (D.mass * r / C.mass) := by
  obtain ⟨x, D, hD, hb⟩ := C.charge_fiber hs
  refine ⟨x, D, hD, fun B hs => ?_⟩
  obtain ⟨A, hA, hB⟩ := hb B (fun _ hy => hs hy)
  trop [C.pos, hB, h A (fun x => hA x)]

/-! ### Diameter cost -/

lemma pow_mono {x y : Ul ℝ} (h : x ≼⟦g⟧ y) (n : ℕ) :
    x ^ n ≼⟦g⟧ y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

open Module

/-- Price a cloud via a radius around any center; also convenient for
extracting a witness without pre-selecting the radius. -/
theorem reach (C : Cloud E) (x : Ul E) :
    ∃ y ∈ C.set, (∀ z ∈ C.set, un (z - x) ≤ un (y - x)) ∧
      C.mass ≼⟦⊥⟧ un (y - x) ^ finrank ℝ E := by
  obtain ⟨z, hz⟩ := C.nonempty
  have : ∃ y ∈ C.box, ∀ z ∈ C.box, un (z - x) ≤ un (y - x) := by
    transfer [C.compact, mem_set.mp hz]
    exact fun hc hz => hc.exists_isMaxOn ⟨_, hz⟩
      (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨y, hy, h⟩ := this
  refine ⟨y, hy, h, ?_⟩
  have : C.mass ≤ un (y - x) ^ finrank ℝ E * std (volR (Metric.ball (0 : E) 1)) := by
    borelize E
    transfer [h]
    rw [volR_eq, volR_eq]
    intro h
    rw [← Measure.addHaar_real_closedBall _ _ (norm_nonneg _)]
    exact measureReal_mono (fun z hz => Metric.mem_closedBall.mpr
      ((dist_eq_norm ..).trans_le (h z hz))) (isCompact_closedBall ..).measure_lt_top.ne
  trop [this, C.pos]

end Cloud

open Module
variable [World] {g : Gauge (Ul ℝ)}
variable {s t : Set (Ul E)} {a b : Ul ℝ}

namespace Cost

theorem empty : Cost g (∅ : Set (Ul E)) a :=
  fun C h => (C.nonempty.not_subset_empty h).elim

theorem mono (h : Cost g s a) (h' : a ≼⟦g⟧ b) : Cost g s b :=
  fun C hc => (h C hc).trans h'

theorem subset (h : Cost g s a) (h' : t ⊆ s) : Cost g t a :=
  fun C hc => h C (hc.trans h')

theorem of_nonempty (h : s.Nonempty → Cost g s a) : Cost g s a :=
  fun C hc => h (C.nonempty.mono hc) C hc

theorem of_volR {u : Ul (Set E)} (hu : std IsCompact u) :
    Cost g {x | x ∈ u} (std Cloud.volR u) := by
  intro C hc
  change ∀ ⦃x⦄, x ∈ C.box → x ∈ u at hc
  have : C.mass ≤ std Cloud.volR u := by
    transfer [hc, hu]
    exact Cloud.volR_mono
  trop [this, C.pos]

theorem of_cloud (C : Cloud E) : Cost g C.set C.mass := of_volR C.compact

theorem ball (x : Ul E) (h : ∀ y ∈ s, un (y - x) ≼⟦g⟧ a) :
    Cost g s (a ^ finrank ℝ E) := by
  intro C hc
  obtain ⟨y, hy, _, hr⟩ := C.reach x
  trop [hr, Cloud.pow_mono (h y (hc hy)) (finrank ℝ E)]

theorem norm (h : ∀ x ∈ s, un x ≼⟦g⟧ a) :
    Cost g s (a ^ finrank ℝ E) := by
  refine ball 0 ?_
  simpa only [sub_zero] using h

theorem diam (h : ∀ x ∈ s, ∀ y ∈ s, un (x - y) ≼⟦g⟧ a) :
    Cost g s (a ^ finrank ℝ E) := by
  refine of_nonempty ?_
  rintro ⟨x, hx⟩
  exact ball x fun y hy => h y hy x hx

theorem dim_zero (h : finrank ℝ E = 0) : Cost g s 1 := by
  intro C _
  obtain ⟨y, _, _, hr⟩ := C.reach 0
  rw [h, pow_zero] at hr
  trop [hr]

theorem prod {u : Set (Ul (E × F))}
    (h : Cost g (fst '' u) a)
    (h' : ∀ x ∈ fst '' u, Cost g {y | pair x y ∈ u} b) :
    Cost g u (a * b) := by
  intro C hc
  obtain ⟨P, hp, x, hx, D, hd, hs⟩ := C.slice
  have hs' : P.set ⊆ fst '' u := by
    intro p h
    obtain ⟨y, hy⟩ := hp p h
    exact ⟨_, hc hy, fst_pair _ _⟩
  trop [h P hs', h' x (hs' hx) D (fun y hy => hc (hd y hy)), hs]

theorem change {f : Ul E → Ul F} (h : Change g s f)
    (h' : Cost g (f '' s) a) : Cost g s a := by
  intro C hc
  obtain ⟨D, hd, hm⟩ := h.push C hc
  exact hm.trans (h' D (hd.trans (image_mono hc)))

end Cost

/-! ### Changes of coordinates -/

open Cloud

namespace Cloud.Borel

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem comp {f : Ul X → Ul Y} {k : Ul Y → Ul Z}
    (hk : Borel k) (hf : Borel f) : Borel (fun x => k (f x)) := by
  obtain ⟨f, rfl⟩ := hf.1
  obtain ⟨k, rfl⟩ := hk.1
  transfer [hk.2, hf.2]
  exact fun hk hf => ⟨trivial, Measurable.comp hk hf⟩

theorem std_continuous {f : X → Y} (h : Continuous f) :
    Borel (fun x => std f x) := by
  transfer
  borelize X Y
  exact ⟨trivial, h.measurable⟩

theorem id : Borel (fun x : Ul X => x) := by
  transfer
  exact ⟨trivial, measurable_id⟩

theorem fst : Borel (fun x : Ul (X × Y) => x.fst) :=
  std_continuous continuous_fst

theorem snd : Borel (fun x : Ul (X × Y) => x.snd) :=
  std_continuous continuous_snd

theorem pair [SecondCountableTopology Z] {f : Ul X → Ul Y} {k : Ul X → Ul Z}
    (hf : Borel f) (hk : Borel k) : Borel (fun x => pair (f x) (k x)) := by
  obtain ⟨f, rfl⟩ := hf.1
  obtain ⟨k, rfl⟩ := hk.1
  transfer [hf.2, hk.2]
  borelize X Y Z
  simp only [mapB_iff]
  exact fun hf hk => ⟨trivial, hf.prodMk hk⟩

theorem const (y : Ul Y) : Borel (fun _ : Ul X => y) := by
  transfer
  exact ⟨trivial, measurable_const⟩

theorem image_of_inj {f : Ul E → Ul F} (h : Borel f)
    (C : Cloud E) (hi : C.set.InjOn f) :
    ∃ d, std SetB d ∧ {y | y ∈ d} = f '' C.set := by
  obtain ⟨f, rfl⟩ := h.1
  change ∀ ⦃x⦄, x ∈ C.box → ∀ ⦃y⦄, y ∈ C.box → f x = f y → x = y at hi
  simp only [Set.ext_iff, mem_ofPred_eq, mem_image, Cloud.mem_set]
  transfer [C.compact, h.2, hi]
  borelize E F
  simp only [mapB_iff, setB_iff]
  exact fun hc hm hi =>
    ⟨_, hc.measurableSet.image_of_measurable_injOn hm hi, fun _ => Iff.rfl⟩

end Cloud.Borel

theorem Cloud.pair_inj {X Y : Type} {x x' : Ul X} {y y' : Ul Y} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  transfer
  exact Prod.mk.injEq .. |>.to_iff

@[elab_as_elim]
theorem Cloud.pair_cases {X Y : Type} {motive : Ul (X × Y) → Prop}
    (z : Ul (X × Y)) (h : ∀ x y, motive (pair x y)) : motive z :=
  pair_fst_snd z ▸ h z.fst z.snd

variable {f : Ul E → Ul F}

namespace Change

theorem subset (h : Change g s f) (ht : t ⊆ s) : Change g t f :=
  ⟨h.borel, h.inj.mono ht, fun C hc => h.push C (hc.trans ht)⟩

theorem trans (h : Change g s f) {k : Ul F → Ul G} (h' : Change g (f '' s) k) :
    Change g s (fun x => k (f x)) := by
  refine ⟨h'.borel.comp h.borel, h'.inj.comp h.inj (mapsTo_image ..), fun C hc => ?_⟩
  obtain ⟨D, hd, m⟩ := h.push C hc
  rw [← image_image]
  obtain ⟨A, ha, n⟩ := h'.push D (hd.trans (image_mono hc))
  exact ⟨A, ha.trans (image_mono hd), m.trans n⟩

theorem congr (h : Change g s f) {k : Ul E → Ul F}
    (hk : ∀ x, f x = k x) : Change g s k :=
  (funext hk : f = k) ▸ h

/-- Change in the second coordinate, possibly dependent on the first. -/
theorem triangular {u : Set (Ul (E × F))} {k : Ul E → Ul F → Ul G}
    (hb : Borel (fun z : Ul (E × F) => k z.fst z.snd))
    (h : ∀ x ∈ fst '' u, Change g {y | pair x y ∈ u} (k x)) :
    Change g u (fun z => pair z.fst (k z.fst z.snd)) := by
  have mem {x y} (h : pair x y ∈ u) : x ∈ fst '' u := ⟨_, h, fst_pair _ _⟩
  have hi : u.InjOn (fun z => pair z.fst (k z.fst z.snd)) := by
    intro z hz z' hz' he
    cases z using pair_cases
    cases z' using pair_cases
    simp only [fst_pair, snd_pair, pair_inj] at he ⊢
    obtain ⟨rfl, he⟩ := he
    exact ⟨rfl, (h _ (mem hz)).inj hz hz' he⟩
  have hk := Borel.fst.pair hb
  refine ⟨hk, hi, fun C hc => ?_⟩
  obtain ⟨d, bd, e⟩ := hk.image_of_inj C (hi.mono hc)
  obtain ⟨x, D, hd, hB⟩ := C.charge_fiber bd
  obtain ⟨y, hy⟩ := D.nonempty
  obtain ⟨B, hb', mb⟩ := (h x (mem (hc (hd y hy)))).push D (fun _ hy => hc (hd _ hy))
  have bf (z) (hz : z ∈ B.set) : pair x z ∈ d := by
    obtain ⟨y, hy, rfl⟩ := hb' hz
    exact e.ge ⟨_, hd y hy, by simp only [fst_pair, snd_pair]⟩
  obtain ⟨A, ha, ma⟩ := hB B bf
  exact ⟨A, fun z hz => e.le (ha z hz), by trop [mb, ma, B.pos]⟩

end Change

namespace Cloud

omit [World] in
private theorem std_lower
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (hd : finrank ℝ E = finrank ℝ F)
    {c : Set E} (hc : IsCompact c) (hp : 0 < μH[finrank ℝ E].real c)
    {f : E → F} {k : ℝ} (hk : 0 < k) (hm : MapB f)
    (hl : ∀ x ∈ c, ∀ y ∈ c, ‖x - y‖ ≤ k * ‖f x - f y‖) :
    ∃ d, IsCompact d ∧ 0 < μH[finrank ℝ F].real d ∧
      (∀ y ∈ d, ∃ x ∈ c, f x = y) ∧
      μH[finrank ℝ E].real c ≤ μH[finrank ℝ F].real d * 2 * k ^ finrank ℝ E := by
  have hi : c.InjOn f := by
    intro x hx y hy h
    have := hl x hx y hy
    rwa [h, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
  let K : NNReal := ⟨k, hk.le⟩
  have hLip : LipschitzOnWith K (Function.invFunOn f c) (f '' c) := by
    refine .of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy, dist_eq_norm, dist_eq_norm]
    exact hl x hx y hy
  have hb := hLip.hausdorffMeasure_image_le (d := finrank ℝ E) (Nat.cast_nonneg _)
  rw [hi.leftInvOn_invFunOn.image_image, ENNReal.rpow_natCast] at hb
  have ek : ((K : ℝ≥0∞) ^ finrank ℝ E).toReal = k ^ finrank ℝ E := by
    rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
    rfl
  have pk : 0 < ((K : ℝ≥0∞) ^ finrank ℝ E).toReal := ek.symm ▸ pow_pos hk _
  have hs := hc.measurableSet.image_of_measurable_injOn (mapB_iff.mp hm) hi
  nth_rw 3 [hd] at hb
  obtain ⟨a, ka, pa, ha, h⟩ := Cloud.extract hs hp pk hb
  rw [ek, mul_comm] at h
  exact ⟨a, ka, pa, ha, h⟩

theorem push_lower (hd : finrank ℝ E = finrank ℝ F)
    (C : Cloud E) {k : Ul ℝ} (hk : 0 < k) (hb : Borel f)
    (hl : ∀ x ∈ C.set, ∀ y ∈ C.set, un (x - y) ≤ k * un (f x - f y)) :
    ∃ D : Cloud F, D.set ⊆ f '' C.set ∧
      C.mass ≼⟦⊥⟧ D.mass * k ^ finrank ℝ E := by
  borelize E F
  let μ : Measure E := μH[finrank ℝ E]
  let ν : Measure F := μH[finrank ℝ F]
  have hp := (measureReal_pos μ C.box).mpr C.positive
  have : ∃ d, std IsCompact d ∧ 0 < std ν.real d ∧
      (∀ y ∈ d, ∃ x ∈ C.box, f x = y) ∧
      std μ.real C.box ≤ std ν.real d * 2 * k ^ finrank ℝ E := by
    obtain ⟨f, rfl⟩ := hb.1
    simp only [Cloud.mem_set] at hl
    transfer [C.compact, hp, hk, hb.2, hl]
    exact fun hc hp hk => std_lower hd hc hp hk
  obtain ⟨d, kd, pd, hs, h⟩ := this
  refine ⟨⟨d, kd, (measureReal_pos ν _).mp pd⟩, fun y => hs y, ?_⟩
  change std volR C.box ≼⟦⊥⟧ std volR d * _
  trop [hp, h, measureReal_asymp μ C.box, measureReal_asymp ν d]

/-- Going from a gauge bound on an internal set of numbers to an explicit
upper bound of the same order. -/
theorem uniform {w : Ul ℝ} (hw : 1 ≺⟦g⟧ w)
    {u : Ul (Set ℝ)} (h : ∀ x ∈ u, x ≼⟦g⟧ 1) :
    ∃ k, 0 < k ∧ k ≼⟦g⟧ 1 ∧ ∀ x ∈ u, x ≤ k := by
  by_cases hn : ∃ x, x ∈ u
  · have hb (x) (hx : x ∈ u) : x ≤ |w| := by trop [h x hx, hw]
    have : ∃ x ∈ u, ∀ y ∈ u, y ≤ x + 1 := by
      transfer [hn, hb]
      intro hn hb
      obtain ⟨x, hx, hz⟩ := exists_lt_of_lt_csSup hn (sub_one_lt _)
      exact ⟨x, hx, fun y hy =>
        (le_csSup ⟨_, fun _ => hb _⟩ hy).trans (sub_lt_iff_lt_add.mp hz).le⟩
    obtain ⟨x, hx, hg⟩ := this
    exact ⟨max (x+1) 1, by trop, by trop [h x hx], fun y hy => le_max_of_le_left (hg y hy)⟩
  · exact ⟨1, zero_lt_one, by rfl, fun x hx => (hn ⟨x, hx⟩).elim⟩

end Cloud

namespace Change

private theorem lower_aux (hd : finrank ℝ E = finrank ℝ F)
    (hb : Borel f) (hi : s.InjOn f)
    (h : ∀ C : Cloud E, C.set ⊆ s → ∃ k, 0 < k ∧ k ≼⟦g⟧ 1 ∧
      ∀ x ∈ C.set, ∀ y ∈ C.set, un (x - y) ≤ k * un (f x - f y)) :
    Change g s f := by
  refine ⟨hb, hi, fun C hc => ?_⟩
  obtain ⟨k, hk, hkg, hl⟩ := h C hc
  obtain ⟨D, hd, hm⟩ := C.push_lower hd hk hb hl
  refine ⟨D, hd, ?_⟩
  have := pow_mono hkg (finrank ℝ E)
  rw [one_pow] at this
  trop [this, hm]

/-- A Borel map in equal dimensions that doesn't decrease distance
(up to gauge) doesn't decrease volume either. This version takes
an explicit uniform Lipschitz constant on the inverse. -/
theorem lower (hd : finrank ℝ E = finrank ℝ F) (hb : Borel f)
    {k : Ul ℝ} (hk : 0 < k) (hk' : k ≼⟦g⟧ 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, un (x - y) ≤ k * un (f x - f y)) :
    Change g s f := by
  refine lower_aux hd hb ?_ (fun _ hc =>
    ⟨k, hk, hk', fun _ hx _ hy => h _ (hc hx) _ (hc hy)⟩)
  intro x hx y hy he
  have := h x hx y hy
  rw [he, sub_self] at this
  exact sub_eq_zero.mp (un_eq_zero.mp (by trop [this]))

/-- The same with pointwise order bounds. Here the gauge must be proper
(i.e. the order bound must really impose an upper bound). -/
theorem of_lower (hd : finrank ℝ E = finrank ℝ F) (hb : Borel f)
    {w : Ul ℝ} (hw : 1 ≺⟦g⟧ w)
    (h : ∀ x ∈ s, ∀ y ∈ s, un (x - y) ≼⟦g⟧ un (f x - f y)) :
    Change g s f := by
  refine lower_aux hd hb ?_ ?_
  · intro x hx y hy he
    have := h x hx y hy
    rw [he, sub_self] at this
    exact sub_eq_zero.mp (un_eq_zero.mp (by trop [this]))
  intro C hc
  obtain ⟨f, rfl⟩ := hb.1
  let u := Ul.set fun r => ∃ x ∈ C.box, ∃ y ∈ C.box,
    r = un (x - y) / un (f x - f y)
  have mem (r) : r ∈ u ↔ ∃ x ∈ C.box, ∃ y ∈ C.box,
      r = un (x - y) / un (f x - f y) := by unfold u; transfer; rfl
  have hu (r) (hr : r ∈ u) : r ≼⟦g⟧ 1 := by
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem r).mp hr
    trop [h x (hc hx) y (hc hy)]
  obtain ⟨k, hk, hk', hs⟩ := uniform hw hu
  exact ⟨k, hk, hk', fun x hx y hy => by
    trop [hk, h x (hc hx) y (hc hy), hs _ ((mem _).mpr ⟨x, hx, y, hy, rfl⟩)]⟩

theorem id : Change g s (fun x => x) :=
  ⟨Borel.id, fun _ _ _ _ h => h, fun C _ => ⟨C, fun x hx => ⟨x, hx, rfl⟩, by rfl⟩⟩

theorem isometry (hd : finrank ℝ E = finrank ℝ F) (hb : Borel f)
    (h : ∀ x y, un (f x - f y) = un (x - y)) : Change g s f :=
  lower hd hb zero_lt_one (by rfl) (fun x _ y _ => by rw [h, one_mul])

theorem translate (a : Ul E) : Change g s (fun x => x + a) :=
  isometry rfl (by
    transfer
    borelize E
    exact ⟨trivial, (continuous_id.add continuous_const).measurable⟩)
    (fun _ _ => by rw [add_sub_add_right_eq_sub])

theorem sub_const (a : Ul E) : Change g s (fun x => x - a) :=
  (translate (-a)).congr (fun _ => (sub_eq_add_neg ..).symm)

/-- A fixed linear equivalence. -/
theorem linear (e : E ≃ₗ[ℝ] F) : Change g s (fun x => std (fun z => e z) x) := by
  obtain ⟨k, hk⟩ : ∃ k, AntilipschitzWith k e := ⟨_, e.toContinuousLinearEquiv.antilipschitz⟩
  have hp : 0 < std ((k : ℝ) + 1) := by transfer; positivity
  refine lower e.finrank_eq (Borel.std_continuous e.toContinuousLinearEquiv.continuous)
    hp (by trop) (fun x _ y _ => ?_)
  transfer
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (hk.le_mul_dist ..).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

theorem linearMap (hd : finrank ℝ E = finrank ℝ F)
    (f : E →ₗ[ℝ] F) (hi : Function.Injective f) :
    Change g s (fun x => std (fun z => f z) x) :=
  linear (LinearEquiv.ofBijective f
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩)

theorem swap {s : Set (Ul (E × F))} :
    Change g s (fun z => pair z.snd z.fst) :=
  (linear (LinearEquiv.prodComm ℝ E F)).congr (by transfer; intro; rfl)

theorem assoc {s : Set (Ul ((E × F) × G))} :
    Change g s (fun z => pair z.fst.fst (pair z.fst.snd z.snd)) :=
  (linear (LinearEquiv.prodAssoc ℝ E F G)).congr (by transfer; intro; rfl)

theorem unassoc {s : Set (Ul (E × F × G))} :
    Change g s (fun z => pair (pair z.fst z.snd.fst) z.snd.snd) :=
  (linear (LinearEquiv.prodAssoc ℝ E F G).symm).congr (by transfer; intro; rfl)

theorem on_snd {u : Set (Ul (E × F))} {k : Ul F → Ul G}
    (h : Change g (snd '' u) k) :
    Change g u (fun z => pair z.fst (k z.snd)) :=
  triangular (h.borel.comp Borel.snd) (fun _ _ => h.subset fun _ hy => ⟨_, hy, snd_pair _ _⟩)

theorem on_fst {u : Set (Ul (E × F))} {k : Ul E → Ul G}
    (h : Change g (fst '' u) k) :
    Change g u (fun z => pair (k z.fst) z.snd) := by
  refine (swap.trans ((on_snd (h.subset ?_)).trans swap)).congr ?_
  · rw [image_image]
    simp only [snd_pair]
    exact subset_rfl
  · intro z
    simp only [fst_pair, snd_pair]

theorem prod {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : Set (Ul (E × F))} {k : Ul E → Ul G} {l : Ul F → Ul H}
    (h : Change g (fst '' u) k) (h' : Change g (snd '' u) l) :
    Change g u (fun z => pair (k z.fst) (l z.snd)) := by
  refine (h.on_fst.trans (on_snd (h'.subset ?_))).congr ?_
  · rw [image_image]
    simp only [snd_pair]
    exact subset_rfl
  · intro z
    simp only [fst_pair, snd_pair]

theorem shear {u : Set (Ul (E × F))} {k : Ul E → Ul F} (h : Borel k) :
    Change g u (fun z => pair z.fst (z.snd + k z.fst)) := by
  refine triangular ?_ fun x _ => translate (k x)
  obtain ⟨k, rfl⟩ := h.1
  transfer [h.2]
  borelize E F
  rw [mapB_iff, mapB_iff]
  exact fun hm => ⟨trivial, measurable_snd.add (hm.comp measurable_fst)⟩

theorem triangular_left {u : Set (Ul (E × F))} {k : Ul E → Ul F → Ul G}
    (hb : Borel (fun z : Ul (E × F) => k z.fst z.snd))
    (h : ∀ y ∈ snd '' u, Change g {x | pair x y ∈ u} (fun x => k x y)) :
    Change g u (fun z => pair (k z.fst z.snd) z.snd) := by
  refine (swap.trans ((triangular (k := fun y x => k x y) ?_ ?_).trans swap)).congr ?_
  · simpa only [fst_pair, snd_pair] using hb.comp (Borel.snd.pair Borel.fst)
  · rw [image_image]
    simp only [fst_pair]
    intro y hy
    refine (h y hy).subset fun x ⟨z, hz, e⟩ => ?_
    obtain ⟨rfl, rfl⟩ := pair_inj.mp e
    simpa only [mem_ofPred_eq, pair_fst_snd]
  · intro z
    simp only [fst_pair, snd_pair]

end Change
end OAI.MathematicalPhysics.NewtonianGravity.One
