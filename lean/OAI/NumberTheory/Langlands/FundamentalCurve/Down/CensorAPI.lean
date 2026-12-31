module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rent
public import Mathlib.Topology.Algebra.Field
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Folios
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API
import Mathlib.Tactic.LinearCombination

/-! Localize to a label point via averages on shrinking events. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open Filter Set MeasureTheory
open scoped Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    {μ : Measure Ω} {u : Ω → Y}

/-- A sequence of events localizing a label `u`. -/
structure Pinch (μ : Measure Ω) (u : Ω → Y) (y : Y) (E : ℕ → Set Ω) : Prop where
  meas (n) : MeasurableSet (E n)
  pos (n) : 0 < μ.real (E n)
  loc (s) : s ∈ 𝓝 y → ∀ᶠ n in atTop, E n ⊆ u ⁻¹' s

variable [IsFiniteMeasure μ]

variable [MeasurableSpace Y] [OpensMeasurableSpace Y]

theorem ae_pinch [SecondCountableTopology Y] (h : Measurable u) :
    ∀ᵐ x ∂μ, ∃ E, Pinch μ u (u x) E := by
  apply ae_of_ae_map h.aemeasurable (p := fun y => ∃ E, Pinch μ u y E)
  have hi : ∀ᵐ y ∂(μ.map u), y ∈ (μ.map u).support := Measure.support_mem_ae
  filter_upwards [hi] with y hy
  obtain ⟨s, hs, b⟩ := (nhds_basis_opens y).exists_antitone_subbasis
  refine ⟨fun n => u ⁻¹' s n, ⟨fun n => h (hs n).2.measurableSet, fun n => ?_, ?_⟩⟩
  · have e := (Measure.mem_support_iff_forall y).mp hy (s n) (b.mem n)
    rw [Measure.map_apply h (hs n).2.measurableSet] at e
    exact ENNReal.toReal_pos e.ne' (measure_ne_top _ _)
  intro t ht
  obtain ⟨n, hn⟩ := b.mem_iff.mp ht
  exact eventually_atTop.2 ⟨n, fun _ hi => preimage_mono ((b.antitone hi).trans hn)⟩

namespace Pinch

variable {E : ℕ → Set Ω} {y : Y} (p : Pinch μ u y E) (h : Measurable u)
include p h

theorem integrable {f : Y → ℝ} (hf : Continuous f) :
    ∀ᶠ n in atTop, IntegrableOn (f ∘ u) (E n) μ := by
  obtain ⟨c, hc⟩ := exists_gt ‖f y‖
  filter_upwards [p.loc _ (hf.norm.continuousAt (gt_mem_nhds hc))] with n hn
  apply (integrable_const c).mono' (hf.measurable.comp h).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (p.meas n)] with x hx using le_of_lt (hn hx)

theorem mean {f : Y → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (∫ x in E n, f (u x) ∂μ) / μ.real (E n)) atTop (𝓝 (f y)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, ha', hb⟩ := exists_between ha
    filter_upwards [p.integrable h hf, p.loc _ (hf.continuousAt (lt_mem_nhds hb))]
      with n hn loc
    apply ha'.trans_le
    rw [le_div_iff₀ (p.pos n), mul_comm]
    have e := setIntegral_mono_on (integrable_const b) hn (p.meas n)
      (fun _ hx => le_of_lt (loc hx))
    simpa [setIntegral_const] using e
  · intro a ha
    obtain ⟨b, hb, ha'⟩ := exists_between ha
    filter_upwards [p.integrable h hf, p.loc _ (hf.continuousAt (gt_mem_nhds hb))]
      with n hn loc
    apply lt_of_le_of_lt _ ha'
    rw [div_le_iff₀ (p.pos n), mul_comm]
    have e := setIntegral_mono_on hn (integrable_const b) (p.meas n)
      (fun _ hx => le_of_lt (loc hx))
    simpa [setIntegral_const] using e

end Pinch
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Pointwise Euler consequence from funded lists. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open Filter
open scoped ENNReal Topology

variable {J : Type}

/-- Rebate: cross coefficient applied to grade means (via polarization
with `z`, the probe for the sum of the two vectors). -/
def bonus (β : ℝ) (a b z : J) (p : Parcel J) : ℝ :=
  β * p.size * (((p.due z - p.due a - p.due b) / 2) / p.size) ^ 2

/-- Cost and degree of magnified parcel sequence fit the value in the limit. -/
structure Focus (mass : ℕ → ℝ) (p : ℕ → Parcel J) (a : J) (v : ℝ) : Prop where
  scale (n) : (p n).size = mass n
  due : Tendsto (fun n => (p n).due a / mass n) atTop (𝓝 v)
  finite : ∀ᶠ n in atTop, (p n).cost a ≠ ∞
  cost : Tendsto (fun n => ((p n).cost a).toReal / mass n) atTop (𝓝 (v ^ 2))

variable {W : Type} {mass : ℕ → ℝ} (pos : ∀ n, 0 < mass n)
    {p : W → ℕ → Parcel J} {a b z : J} {A B C : W → ℝ}
    (x : ∀ w, Focus mass (p w) a (A w)) (y : ∀ w, Focus mass (p w) b (B w))
    (g : ∀ w, Focus mass (p w) z (A w + B w + 2 * C w))

include x

private theorem cost_list (ws : List W) :
    let c := fun n => costs (ws.map fun w => p w n) a
    (∀ᶠ n in atTop, c n ≠ ∞) ∧
      Tendsto (fun n => (c n).toReal / mass n) atTop (𝓝 (ws.map fun w => A w ^ 2).sum) := by
  dsimp only
  induction ws with
  | nil => simp [costs]
  | cons w ws ih =>
    obtain ⟨fin, lim⟩ := ih
    simp only [List.map_cons, List.sum_cons, costs]
    refine ⟨?_, ?_⟩
    · filter_upwards [fin, (x w).finite] with _ d e using ENNReal.add_ne_top.mpr ⟨e, d⟩
    apply ((x w).cost.add lim).congr'
    filter_upwards [fin, (x w).finite] with n d e
    rw [← add_div, ← ENNReal.toReal_add e d]
    rfl

include pos y g

private theorem bonus_list (β) (ws : List W) :
    Tendsto (fun n => (((ws.map fun w => p w n).map (bonus β a b z)).sum) / mass n)
      atTop (𝓝 (ws.map fun w => β * C w ^ 2).sum) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    simp_rw [add_div]
    refine Tendsto.add ?_ ih
    have k := (((g w).due.sub (x w).due).sub (y w).due).div_const 2
    rw [show (A w + B w + 2 * C w - A w - B w) / 2 = C w by ring] at k
    apply ((k.pow 2).const_mul β).congr
    intro n
    unfold bonus
    rw [(x w).scale]
    have := (pos n).ne'
    field_simp

theorem funding_slope {detect : J} {D : W → ℝ} {curve : ℝ → J} {ws : List W} {β : ℝ}
    (detects : ∀ w, Focus mass (p w) detect (D w))
    (path : ∀ t ∈ Set.Ioo 0 1, ∀ w, Focus mass (p w) (curve t) (A w + t * B w))
    (fund : ∀ n, Funded (ws.map fun w => p w n) detect a curve (bonus β a b z)) :
    0 ≤ (ws.map fun w => A w * B w - β * C w ^ 2).sum := by
  let f (t : ℝ) := 2 * (ws.map fun w => A w * B w - β * C w ^ 2).sum
    + t * (ws.map fun w => B w ^ 2).sum
  suffices h : 0 ≤ f 0 by unfold f at h; linarith
  apply ge_of_tendsto (show Tendsto f (𝓝[>] 0) (𝓝 (f 0)) from
    ((show Continuous f by unfold f; fun_prop).continuousWithinAt))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply nonneg_of_mul_nonneg_right _ ht.1
  have h := le_of_tendsto_of_tendsto
    ((cost_list x ws).2.add ((bonus_list pos x y g β ws).const_mul (2*t)))
    (cost_list (path t ht) ws).2
    (by
      filter_upwards [(cost_list detects ws).1] with n hn
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right ((fund n hn).2 t ht).2 (pos n).le)
  convert sub_nonneg.mpr h using 1
  unfold f
  clear fund h f
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Interface to pointwise Gram rank upper bound at a pinched label. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open ED RankUpper MeasureTheory

def ShowsAt {J Ω Y L : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω] [TopologicalSpace Y]
    (μ : Measure Ω) (cell : Set Ω → L) (d : J → L → ℝ) (u : Ω → Y)
    (y : Y) (j : J) (r : ℝ) : Prop :=
  ∃ f : Y → ℝ, Continuous f ∧ f y = r ∧ Rated μ cell (d j) (f ∘ u)

/-- If a cloth has the model properties, pays on columns,
and shows score values at a pinched label (detect, a, b,
polarizing z, curve a+t b), then a Gram rank bound holds. -/
class CensorAPI [Division] : Prop where
  rank [Division.Laws]
      {G : Ac.{0}} [Abel G] [Measured G] {J : Type}
      {S : Atelier G J} [S.Tame] {s : Pigment G} (h : S.Tints s)
      {ι : Type} [Fintype ι] {A : Diagram (ι × Fin 2) G}
      (F : Cloth S A) (sketch : Sketches (gallery s) A)
      {β : ℝ} {detect a b z : J} {curve : ℝ → J}
      (pay : ∀ c, S.Pays (S.col c (F.m 0)) detect a curve (bonus β a b z))
      {Ω Y : Type} [MeasurableSpace Ω] [TopologicalSpace Y]
      [MeasurableSpace Y] [OpensMeasurableSpace Y]
      {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → Y} (hu : Measurable u)
      {y : Y} {E} (pin : Pinch μ u y E)
      (cell : Set Ω → F.Pool) (bot : ∀ W, cell ∅ W = ⊥)
      {X Y' B : Width (ι × Fin 2) →ₗ[ℚ] ℝ} {M : Matrix ι ι ℂ}
      (scores : Scores X Y' B M)
      (seen : ∀ W,
        let p := ShowsAt μ (fun e => cell e W) (S.fees (F.m W)) u y
        (∃ r, p detect r) ∧ p a (X W) ∧ p b (Y' W) ∧ p z (X W + Y' W + 2 * B W) ∧
          ∀ t ∈ Set.Ioo (0:ℝ) 1, p (curve t) (X W + t * Y' W)) :
    M.rank * β ≤ 2

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
