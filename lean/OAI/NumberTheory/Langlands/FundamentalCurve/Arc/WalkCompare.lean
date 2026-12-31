module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-!
# Comparing predicates by simulation

Predicates in a Walk are identified, up to null sets, with the
corresponding families of predicates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
variable {j : Arc S T Ω} {w : NNReal} {a b d : Ω → ℝ} {X Y : C}


namespace Walk

variable [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → WinRead S}
variable (W : j.Walk μ w a b p)
variable {x x' : S.pred (X ⊗ₒ T w)}
variable {y y' : ∀ z, (p z).pred X}
variable (h : W.rel x y) (h' : W.rel x' y')

include h h'

theorem integrable_gap : Integrable (fun z => gap (y z) (y' z)) μ :=
  (W.integrable h).sub (W.integrable (W.inf h h'))

theorem gap_eq :
    gap x x' = j.mult * ∫ z, gap (y z) (y' z) ∂μ := by
  unfold gap
  rw [W.rank h, W.rank (W.inf h h'), integral_sub (W.integrable h)
    (W.integrable (W.inf h h')), add_sub_add_right_eq_sub, mul_sub]

theorem integrable_dist : Integrable (fun z => dist (y z) (y' z)) μ := by
  simp only [dist_eq_rdist, rdist]
  exact (W.integrable_gap h h').add (W.integrable_gap h' h)

theorem dist_eq :
    dist x x' = j.mult * ∫ z, dist (y z) (y' z) ∂μ := by
  simp only [dist_eq_rdist, rdist]
  rw [W.gap_eq h h', W.gap_eq h' h, integral_add
    (W.integrable_gap h h') (W.integrable_gap h' h), mul_add]

theorem le_of_ae (hle : ∀ᵐ z ∂μ, y z ≤ y' z) : x ≤ x' := by
  rw [← gap_eq_zero, W.gap_eq h h',
    integral_eq_zero_of_ae (hle.mono fun _ hz => gap_eq_zero.mpr hz), mul_zero]

theorem eq_of_ae (he : ∀ᵐ z ∂μ, y z = y' z) : x = x' :=
  (W.le_of_ae h h' (he.mono fun _ hz => hz.le)).antisymm
    (W.le_of_ae h' h (he.mono fun _ hz => hz.ge))

theorem le_iff (hp : 0 < j.mult) : x ≤ x' ↔ ∀ᵐ z ∂μ, y z ≤ y' z := by
  rw [← gap_eq_zero, W.gap_eq h h', mul_eq_zero, or_iff_right hp.ne',
    integral_eq_zero_iff_of_nonneg (fun _ => gap_nonneg ..) (W.integrable_gap h h')]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => gap_eq_zero)

theorem eq_iff (hp : 0 < j.mult) : x = x' ↔ ∀ᵐ z ∂μ, y z = y' z := by
  rw [le_antisymm_iff, W.le_iff h h' hp, W.le_iff h' h hp, ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => le_antisymm_iff.symm)

end Walk

/-- Date selecting a sector: a on sector, b elsewhere. -/
def mask (a b : Ω → ℝ) (E : Set Ω) : Ω → ℝ :=
  open Classical in E.piecewise a b

/-- The cut of a sector in a grade. -/
def shard (j : Arc S T Ω) (w : NNReal) (a b : Ω → ℝ) (E : Set Ω) (X : C) :
    S.pred (X ⊗ₒ T w) :=
  j.den w (mask a b E) X

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Earlier.mask (ha : Earlier a b) (hb : Measurable b)
    {E : Set Ω} (hE : MeasurableSet E) :
    a ≤ mask a b E ∧ Earlier (mask a b E) b := by
  classical
  have h1 : a ≤ Arc.mask a b E := by
    intro z
    by_cases hz : z ∈ E
    · simp [Arc.mask, hz]
    · simpa [Arc.mask, hz] using ha.le z
  exact ⟨h1, ha.nonneg.trans h1, ha.measurable.piecewise hE hb, fun z => by
    by_cases hz : z ∈ E
    · simpa [Arc.mask, hz] using ha.le z
    · simp [Arc.mask, hz]⟩

namespace Walk

variable {p : Ω → WinRead S} (W : j.Walk μ w a b p)
variable (ha : Earlier a b) (hb : j.Packet μ w b)
include ha hb

theorem shard_rel {E : Set Ω} (hE : MeasurableSet E) (X : C) :
    ∃ y, W.rel (j.shard w a b E X) y ∧
      ∀ᵐ z ∂μ, (z ∈ E → y z = ⊤) ∧ (z ∉ E → y z = ⊥) := by
  classical
  obtain ⟨h1,h2⟩ := ha.mask hb.measurable hE
  refine ⟨_,W.mark X h1 h2,?_⟩
  have top := (W.eq_iff (W.mark X le_rfl ha) (W.top X) hb.mult_pos).mp rfl
  have bot := (W.eq_iff (W.mark X ha.le hb.self) (W.bot X) hb.mult_pos).mp rfl
  filter_upwards [top,bot] with z ht hb'
  exact ⟨fun hz => by simpa [mask,hz] using ht, fun hz => by simpa [mask,hz] using hb'⟩

theorem shard_split {x : S.pred (X ⊗ₒ T w)} {y} (h : W.rel x y)
    {E : Set Ω} (hE : MeasurableSet E) :
    x ⊓ j.shard w a b E X ⊔ x ⊓ j.shard w a b Eᶜ X = x := by
  obtain ⟨_,hA,eA⟩ := W.shard_rel ha hb hE X
  obtain ⟨_,hB,eB⟩ := W.shard_rel ha hb hE.compl X
  apply W.eq_of_ae (W.sup (W.inf h hA) (W.inf h hB)) h
  filter_upwards [eA,eB] with z a b
  by_cases hz : z ∈ E
  · simp [a.1 hz, b.2 (by simpa using hz)]
  · simp [a.2 hz, b.1 hz]

theorem shard_rank {x : S.pred (X ⊗ₒ T w)} {y} (h : W.rel x y)
    {E : Set Ω} (hE : MeasurableSet E) :
    rk (x ⊓ j.shard w a b E X) =
      j.mult * (∫ z in E, rk (y z) ∂μ) + rk (j.den w b X) := by
  obtain ⟨_,hA,eA⟩ := W.shard_rel ha hb hE X
  rw [W.rank (W.inf h hA), ← integral_indicator hE]
  congr 2
  apply integral_congr_ae
  filter_upwards [eA] with z a
  by_cases hz : z ∈ E
  · simp [hz, a.1 hz]
  · simp [hz, a.2 hz]

end Walk
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
