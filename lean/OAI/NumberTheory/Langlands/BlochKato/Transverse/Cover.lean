module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Book
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Balance
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Choice
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Strike
import Mathlib.MeasureTheory.Function.L2Space

/-!
Finite mesh canopy. Select strict polygons via a dense sequence for near-optimal
integrated prices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

variable {R : Radar F} {M : F.Model} {C : FlagChain F.Generic n} {p : Nat.Primes}

def Panel.fromStrikes (d : SimpleFunc (PhasePair G p) (Strike m)) : Panel G m p where
  shape := d.map Subtype.val
  pos z := (d z).property

public theorem has_panel : Nonempty (Panel G m p) :=
  ⟨Panel.fromStrikes (.const _ (Strike.base m))⟩

namespace Basin
variable {b : Basin F p}

local notation "μ" => legMeasure G p
local notation "V" => fun z s => (b.spread R M C s z)
local notation "D" => fun z => ‖b.roof R M C z‖ ^ 2

namespace Measured
variable (h : b.Measured R M C)
include h

lemma positive : ∀ᵐ z ∂μ, ∀ s, 0 ≤ V z s :=
  h.displacement.mono fun _ a s => (a s).nonneg

lemma meas_roof : AEStronglyMeasurable (b.roof R M C) μ := by
  unfold Basin.roof
  apply Curve.continuous_canopy.comp_aestronglyMeasurable
  apply AEMeasurable.aestronglyMeasurable
  exact AEMeasurable.of_eval fun s => (h.spread s).aemeasurable.sqrt

lemma int_sq : Integrable D μ := by
  have i := integrable_finsetSum Finset.univ fun s _ => (h.spread s).div_const s.val
  apply i.mono' ((continuous_id'.pow 2).comp_aestronglyMeasurable h.meas_roof.norm)
  filter_upwards [h.positive] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Strike.upper hz

lemma mem_roof : MemLp (b.roof R M C) 2 μ :=
  (memLp_two_iff_integrable_sq_norm h.meas_roof).mpr h.int_sq

lemma peek_le (s) : b.peek R M C s ≤ ∫ z, D z ∂μ :=
  integral_mono_ae ((h.spread s).div_const s.val) h.int_sq <|
    h.positive.mono fun _ hz => Strike.vertex hz s

lemma bid_le (A) :
    (∫ z, b.variance R M C A z ∂μ) ≤ ∫ z, D z ∂μ :=
  integral_mono_ae (h.variance A) h.int_sq <|
    h.positive.mono fun z hz =>
      (Strike.lub hz).1 ⟨⟨A.shape z, A.pos z⟩, rfl⟩

lemma approach :
    ∃ a : ℕ → Panel G b.m p, Tendsto (fun k => ∫ z, b.variance R M C (a k) z ∂μ)
      atTop (𝓝 (∫ z, D z ∂μ)) := by
  let : Nonempty (Strike b.m) := ⟨Strike.base _⟩
  obtain ⟨d,hd⟩ := select_payoffs (fun z => Strike.bid (V z))
    (fun _ => Strike.cont _)
    (fun t => (h.variance (Panel.fromStrikes t)).aemeasurable)
    (h.positive.mono fun _ hz => ⟨Strike.lub hz, Strike.nonneg hz⟩)
    h.int_sq
  exact ⟨fun k => Panel.fromStrikes (d k), hd⟩

end Measured
end Basin

public theorem coverage (h : Fair R M) : Coverage R M := by
  intro S b lev cost opt n C hc
  have bound A := h.bound lev (opt A) hc
  have m := (bound (fun _ => Classical.choice has_panel)).measured
  choose a ha using fun p => (m p).approach
  have limit : Tendsto (fun k => b.variance R M C (fun p => a p k)) atTop
      (𝓝 (b.claim R M C)) :=
    tendsto_finsetSum _ fun p _ => ha p
  refine ⟨m, fun p => (m p).mem_roof, ⟨?_,?_⟩, fun s =>
    Finset.sum_le_sum fun p _ => (m p).peek_le (s p), ?_⟩
  · rintro _ ⟨A,rfl⟩
    exact Finset.sum_le_sum fun p _ => (m p).bid_le (A p)
  · intro g hg
    exact le_of_tendsto' limit fun k => hg (Set.mem_range_self _)
  · exact le_of_tendsto' (tendsto_const_nhds.add limit) fun k => (bound _).energy

end OAI.NumberTheory.Langlands.BlochKato.Transverse
