module

public import Mathlib.Topology.GDelta.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Warm
public import OAI.NumberTheory.Langlands.Cyc.Point
import OAI.NumberTheory.Langlands.Cyc.Sample
import OAI.NumberTheory.Langlands.BLine.Scale.Residual
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.RankedLimit

/-! Residually exact meet ranks, from a limit along the base samples. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

open CategoryTheory.Langlands
open Filter Topology Cyc BLine
open scoped Ac

section

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [GenericSeed]
variable {A : FB C} (x y : Sb (gen C A))

lemma ink_ge {d} (hd : 0 ≤ d) :
    d * rk (x ⊓ y) ≤ rk (genRed d x ⊓ genRed d y) := by
  have h := rk_mono (le_inf (genRed_mono d (inf_le_left (a := x) (b := y)))
    (genRed_mono d inf_le_right))
  rwa [rk_genRed, max_eq_left hd] at h

lemma tendsto_ink :
    Tendsto (fun d => rk (genRed d x ⊓ genRed d y) / d) atTop (𝓝 (rk (x ⊓ y))) := by
  have h := (tendsto_gap_genRed x y).const_sub (rk x)
  rw [gap, sub_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [gap, rk_genRed, max_eq_left hd.le, sub_div, mul_div_cancel_left₀ _ hd.ne',
    sub_sub_cancel]

end

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime] {X : N}

theorem Warm.rank_residual {f : Film p S F} (hf : f.Warm)
    (x : S.pred X) (y : Sb (gen C (F X))) (hj : f.Jump x) {a : ℝ}
    (h : Tendsto (fun k => rk (f.genCut (base p k) x ⊓ y)) atTop (𝓝 a)) :
    ∀ᶠ z : Pt p in residual (Pt p), rk (f.genCut z x ⊓ y) = a := by
  have hall z (hz : Good z) : a ≤ rk (f.genCut z x ⊓ y) := by
    refine le_of_forall_lt_imp_le_of_dense (fun b hb => hf.sustain x y hj b (fun A => ?_) _ hz)
    obtain ⟨k,hk,hv⟩ := ((h.eventually (le_mem_nhds hb)).and
      ((tendsto_v_base p).eventually (eventually_gt_atTop A))).exists
    exact ⟨_,good_base p k,hv,hk⟩
  suffices ∀ᶠ z : Pt p in residual (Pt p), -a ≤ -rk (f.genCut z x ⊓ y) by
    filter_upwards [this] with z hz
    exact le_antisymm (neg_le_neg_iff.mp hz) (hall _ z.prop)
  have he : (scale p).band 0 = punct p := band_zero
  apply (scale p).residual_high Good (by simp [he, pt_mem_punct]) (fun z t => -f.ink x y z t)
  · intro b hb w hw hpos
    rw [he] at hb
    obtain ⟨u,hu,ho,hb'⟩ := mem_nhds_iff.mp
      (inter_mem ((isOpen_punct p).mem_nhds hb)
        (inter_mem hw.eventually (hw.continuousAt.eventually (le_mem_nhds hpos))))
    exact hf.wpsh x y ho (fun _ h => (hu h).1) (d := w) (fun _ h => (hu h).2.1)
      (fun _ h => (hu h).2.1.extend_pt ▸ (hu h).2.2) _ hb'
  · intro t _
    let := RankMetric.topologicalLattice (Sb (win t (F X)))
    exact (continuous_rk.comp (((hf.cont x t).domRestrict).inf continuous_const)).neg
  · exact ⟨0, fun _ _ _ _ => by rw [zero_mul]; exact neg_nonpos.mpr (rk_nonneg _)⟩
  · intro z t ht
    rw [neg_mul, neg_le_neg_iff, mul_comm]
    exact ink_ge _ _ ht.le
  · intro c hc
    obtain ⟨k,hk⟩ := (h.neg.eventually (lt_mem_nhds hc)).exists
    refine ⟨_,good_base p k, ?_⟩
    have hw := (tendsto_ink (f.genCut (base p k) x) y).neg
    obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hw.eventually (lt_mem_nhds hk))).exists
    exact ⟨t,ht,(lt_div_iff₀ ht).mp (by rw [neg_div]; exact ht')⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
