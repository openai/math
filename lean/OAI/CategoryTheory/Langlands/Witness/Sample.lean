module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.Meter.Joint
import OAI.NumberTheory.Langlands.MeterTensor
import OAI.NumberTheory.Langlands.Meter.Finite
import Mathlib.Probability.Kernel.Representation
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Sampling in wire systems

If batteries have coherent tails, and there is a wire of mass
one half, realize arbitrary laws on standard Borel spaces via
an atomless tape of bits.
-/

open MeasureTheory

namespace OAI.CategoryTheory.Langlands.Witness

open NumberTheory.Langlands

section
open unitInterval Set Filter Topology

theorem uniform (μ : Measure I) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ f : I → I, Measurable f ∧ μ.map f = volume := by
  let f (x : I) : I := ⟨μ.real (Iic x), measureReal_nonneg, measureReal_le_one⟩
  have hm : Monotone f := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have hc : Continuous f := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x => ?_) _
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
        measurableSet_Iic (fun _ => measurableSet_Iic) ?_)
    have ha : ∀ᵐ y ∂μ, y ≠ x := by simp [ae_iff]
    filter_upwards [ha] with y hy
    rcases hy.lt_or_gt with h|h
    · filter_upwards [le_mem_nhds h] with z hz using iff_of_true hz h.le
    · filter_upwards [gt_mem_nhds h] with z hz using iff_of_false hz.not_ge h.not_ge
  refine ⟨f, hc.measurable, Measure.ext_of_Iic _ _ fun a => ?_⟩
  have hb : f ⊥ = ⊥ := Subtype.ext (by change μ.real (Iic ⊥) = 0; simp [measureReal_def])
  have ht : f ⊤ = ⊤ := Subtype.ext (by change μ.real (Iic ⊤) = 1; simp)
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc bot_le (b := ⊤) hc.continuousOn
    (show a ∈ Icc _ _ from ⟨hb.trans_le bot_le, le_top.trans_eq ht.symm⟩)
  have hk : IsCompact (f ⁻¹' Iic a) := (isClosed_Iic.preimage hc).isCompact
  obtain ⟨x, hx, hmax⟩ := hk.exists_isGreatest ⟨y, hy.le⟩
  have he : f x = a := le_antisymm hx (hy.ge.trans (hm (hmax hy.le)))
  have hs : f ⁻¹' Iic a = Iic x := le_antisymm hmax (fun _ h => (hm h).trans he.le)
  rw [Measure.map_apply hc.measurable measurableSet_Iic, hs, volume_Iic, ← he]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Realize any standard Borel probability on any atomless one. -/
public theorem realize {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] :
    ∃ f : X → Y, Measurable f ∧ μ.map f = ν := by
  let g : X → I := sigmoid ∘ embeddingReal X
  have hg : MeasurableEmbedding g := measurableEmbedding_sigmoid_comp_embeddingReal X
  have : IsProbabilityMeasure (μ.map g) := inferInstance
  have : NullSingletonClass (μ.map g) := by
    constructor
    intro x
    rw [hg.map_apply]
    exact ((countable_singleton x).preimage hg.injective).measure_zero _
  have := ν.nonempty_of_neZero
  obtain ⟨f, hf, hf'⟩ := uniform (μ.map g)
  obtain ⟨h, hh, hh'⟩ := ν.exists_measurable_map_eq
  refine ⟨_, hh.comp (hf.comp hg.measurable), ?_⟩
  rw [← Measure.map_map hh (hf.comp hg.measurable), ← Measure.map_map hf hg.measurable, hf', hh']

end

open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

theorem fair {A : C} (hA : S.mass A = 1 / 2) :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X Bool, ∀ b, rk (m.cell {b}) = 1 / 2 := by
  let p : S.pred (bip A A) := S.prod ⊤ ⊥
  let q : S.pred (bip A A) := S.prod ⊥ ⊤
  have hc : IsCompl p q :=
    ⟨disjoint_iff.mpr (by simp [p, q, S.prod_inf_prod, S.prod_bot_bot]),
     codisjoint_iff.mpr (by simp [p, q, S.prod_sup_prod, S.prod_top_top])⟩
  have hp : rk p = 1 / 2 := by
    rw [S.rk_eq, show p = S.map bip.inl ⊤ from S.prod_bot _, S.len.map_inl]
    exact hA
  have hq : rk q = 1 / 2 := by
    rw [S.rk_eq, show q = S.map bip.inr ⊤ from S.bot_prod _, S.len.map_inr]
    exact hA
  refine ⟨_, ?_, Meter.bit p q hc, ?_⟩
  · have h := rk_sup_add_rk_inf p q
    rwa [hc.sup_eq_top, hc.inf_eq_bot, S.rk_top, S.rk_bot, hp, hq, add_zero, add_halves] at h
  · rintro (_ | _) <;> simp [hp, hq]

section
variable {X : C} {B : ℕ → C} (e : ∀ i, IsoA (X ⊗ₒ B (i+1)) (B i)) (m : S.Label X Bool)

noncomputable def bits (i : ℕ) : ℕ → S.Label (B i) Bool
  | 0 => (m.cyl _).iso (e i)
  | n+1 => ((bits (i+1) n).lcyl _).iso (e i)

variable [S.Independent]

theorem bits_commute (i j k) : (bits e m i j).Commute (bits e m i k) := by
  have h0 i k : (bits e m i 0).Commute (bits e m i (k+1)) :=
    (m.commute_onLeft_onRight (bits e m (i+1) k) (S.pair _ _)).push (S.rankIso (e i))
  induction j generalizing i k with
  | zero =>
    cases k with
    | zero => exact Meter.commute_self _
    | succ k => exact h0 i k
  | succ j ih =>
    cases k with
    | zero => exact (h0 i j).symm
    | succ k =>
      exact ((ih (i+1) k).push (S.rankLCyl X)).push (S.rankIso (e i))

theorem rk_prefix (hB : ∀ i, S.mass (B i) = 1)
    (hm : ∀ b, rk (m.cell {b}) = 1 / 2)
    (i n : ℕ) (f : ℕ → Bool) :
    rk ((Finset.range n).inf fun j => (bits e m i j).cell {f j}) = (1 / 2)^n := by
  induction n generalizing i f with
  | zero => simp [hB]
  | succ n ih =>
    let p j := (bits e m (i+1) j).cell {f (j+1)}
    let q := (Finset.range n).inf p
    let x := m.cell {f 0}
    let r := S.rankIso (e i)
    have eq : ((Finset.range (n+1)).inf fun j => (bits e m i j).cell {f j}) =
        r (S.rankCyl _ x ⊓ S.rankLCyl _ q) := by
      rw [Finset.range_add_one', Finset.inf_insert, Finset.inf_map, map_inf]
      unfold q
      rw [map_finset_inf, map_finset_inf]
      rfl
    rw [eq, RankHom.rk_apply, show r.scale = 1 from rfl, one_mul]
    change rk (S.ten.rect x q) = _
    rw [S.rk_rect, show rk q = _ from ih (i+1) (fun j => f (j+1)),
      show rk x = _ from hm _, pow_succ']

end

variable [S.Independent] [S.Complete]

/-- Realize any standard Borel probability on a mass-one wire. -/
public theorem sample (tails : Transverse.Tails S.mass) (half : ∃ A, S.mass A = 1/2)
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X Y, m.measure = ν := by
  obtain ⟨A, hA⟩ := half
  obtain ⟨D, hD, m, hm⟩ := fair hA
  obtain ⟨B, hB, he⟩ := tails _ (fun _ => hD)
  let e i := (he i).some.symm
  let k : S.Label (B 0) (ℕ → Bool) :=
    Meter.pi (bits e m 0) (bits_commute e m 0)
  have : IsProbabilityMeasure k.measure := ⟨by simp [k.measure_univ, hB]⟩
  have : NullSingletonClass k.measure := by
    constructor
    intro f
    rw [k.measure_apply (measurableSet_singleton f), S.rk_bot, sub_zero,
      ENNReal.ofReal_eq_zero]
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)) fun n => ?_
    rw [← rk_prefix e m hB hm 0 n f]
    refine rk_mono (Finset.le_inf fun j _ => ?_)
    have h : k.Read (bits e m 0 j) (· j) := Meter.pi_read ..
    rw [h.cell_eq (measurableSet_singleton _)]
    exact k.cell_mono (measurableSet_singleton _)
      (h.measurable (measurableSet_singleton _)) (Set.singleton_subset_iff.mpr rfl)
  obtain ⟨g, hg, hg'⟩ := realize k.measure ν
  exact ⟨_, hB 0, k.map g hg, hg'⟩

end OAI.CategoryTheory.Langlands.Witness
