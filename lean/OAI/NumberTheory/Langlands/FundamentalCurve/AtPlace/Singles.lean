module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.WaveSum
public import OAI.NumberTheory.Langlands.IdeleClass.Single
public import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MulHaarFinite

/-!
# Arch small-time Picard images
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} (P : Prolong K ι v)

def Tiny (t : Multiplicative ℝ) : Prop := t.toAdd ∈ Ioo 0 (Real.log 2)

lemma not_tiny : ¬ Tiny 1 := fun h => lt_irrefl _ h.1

variable (K) in
class SmallSingles : Prop where
  hits {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : Place F} (P : Prolong K ι v) (d : P.D) (h : Tiny (P.time d)) :
    ∃ w : InfinitePlace F, pic P d ∈ range (IdeleClass.single w)

variable (K) in
class Singles : Prop where
  hits {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : Place F} (P : Prolong K ι v) (d : P.D) :
    pic P d ∈ range (IdeleClass.single v)

omit [HasPicard K] in
lemma extend_P : ∃ Q : ∀ w : Place F, Prolong K ι w, Q v = P := by
  classical
  exact ⟨update (Prolong.std K ι) v P, update_self ..⟩

lemma not_tiny_single (v : FinPlace F) (x : v.Compˣ) :
    ¬ Tiny (IdeleClass.time F (IdeleClass.single v x)) := by
  rw [IdeleClass.time_single,Tiny,localTime_na]
  rintro ⟨hl,hu⟩
  have hq : (2:ℝ) ≤ resCard v.Comp := by exact_mod_cast (show 2 ≤ resCard v.Comp from one_lt_resCard _)
  have hlog := Real.log_pos (lt_of_lt_of_le (by norm_num) hq)
  have h : (1:ℝ) ≤ ordInt (x.val) := by
    have : 0 < ordInt (x.val) := by exact_mod_cast pos_of_mul_pos_left hl hlog.le
    exact_mod_cast (show 1 ≤ ordInt (x.val) by omega)
  exact hu.not_ge ((Real.log_le_log (by norm_num) hq).trans (le_mul_of_one_le_left hlog.le h))

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Picard K] [WaveSum K]

theorem smallSingles (B : ∀ F : Type, ∀ [Field F] [NumberField F], BorelSpace (IdeleClass F)) :
    SmallSingles K where
  hits {F _ _ ι v} P d hd := by
    have := B F
    let H : Set (IdeleClass F) := ⋃ w : InfinitePlace F, range (IdeleClass.single w)
    have hc : IsClosed H := isClosed_iUnion_of_finite
      (fun w => (IdeleClass.single_isClosedEmbedding w.toPlace).isClosed_range)
    rw [← mem_iUnion]
    by_contra hn
    let s := {x | Tiny (IdeleClass.time F x)} \ H
    have op : IsOpen s := ((isOpen_Ioo.preimage
      (show Continuous (fun x => (IdeleClass.time F x).toAdd) from
        map_continuous (IdeleClass.time F))).sdiff hc)
    have ho : 1 ∉ s := fun h => not_tiny (by simpa using h.1)
    have he (w : Place F) : IdeleClass.single w ⁻¹' s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      cases w with
      | finite u => exact fun x hx => not_tiny_single u x hx.1
      | infinite u => exact fun x hx => hx.2 (mem_iUnion.mpr ⟨u, x, rfl⟩)
    have hne : d ≠ 1 := by
      rintro rfl; rw [map_one] at hd; exact not_tiny hd
    have hmem : pic P d ∈ s := ⟨by simpa only [mem_ofPred, time_pic], hn⟩
    have hpos : 0 < symmWave P (pic P ⁻¹' s) :=
      (Measure.mem_support_iff_forall d).mp (support_symmWave P hne) _
        ((op.preimage (map_continuous (pic P))).mem_nhds hmem)
    obtain ⟨Q,hQ⟩ := extend_P P
    have hsum := WaveSum.formula Q op.measurableSet ho
    simp only [he,measure_empty,tsum_zero,ENNReal.tsum_eq_zero] at hsum
    specialize hsum v
    rw [hQ] at hsum
    exact hpos.ne' hsum

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
