module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Live
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Bandfare
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

/-!
# Finite survival

Assemble slot inequalities via directness and send the error to zero.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Reel MeasureTheory Topology Filter

namespace Drum.Good
variable {W : Coh} [W.Here] [DrumAPI]

lemma sum_live {D : Drum W} (h : D.Good) {n : ℕ} {B : Fin n → Box} {w c : ℝ}
    (sep : Pairwise fun i j => (B i).band.Disj (B j).band)
    (total : (∑ i, (B i).mass) = w)
    (small : ∀ i, (B i).mass ≤ w)
    (H : Strip W) (A : Box) (s : Finset Test) (hc : 0 ≤ c) :
    ∑ i, (∫ t in (0:ℝ)..c, D.live H A (B i) w s t) ≤
      ∫ t in (0:ℝ)..c, len (D.tape.alive H (D.ink A) A.mass w s t) := by
  rw [← intervalIntegral.integral_finsetSum (fun i _ => D.live_int H A (B i) w s)]
  apply intervalIntegral.integral_mono_on hc
  · simpa only [← Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ (a := 0) (b := c)
        (fun i _ => D.live_int H A (B i) w s))
  · exact (D.tape.len_alive_anti ..).intervalIntegrable
  intro t _
  let X := D.tape.alive H (D.ink A) A.mass w s t
  let Y i := (D.ev (B i) w).map ((D.ev (B i) w).comap X)
  calc
    _ = ∑ i, len (Y i) :=
      Finset.sum_congr rfl (fun i _ => ((h.mono_ev (small i)).len_map (by wt)).symm)
    _ ≤ len X := by
      rw [← (h.direct_ev sep total).len_sup (A := Y) (fun i => Arr.map_le_im ..)]
      exact len_mono (Finset.sup_le (fun i _ =>
        (Arr.map_le_iff_le_comap (by wt)).mpr le_rfl))

end Drum.Good

public theorem finiteSurvival [BackAPI] [BackLocal] [DrumAPI] :
    FiniteSurvival where
  survives {W _ D} h {H μ N} hn _ free stops fuel A := by
    intro w hw s valid
    have hw' : 0 < w := by linarith
    have tune : Tendsto (fun δ => D.ρ * w * (μ - δ)) (𝓝[>] 0) (𝓝 (D.ρ * w * μ)) := by
      have c : Continuous (fun δ => D.ρ * w * (μ - δ)) := by fun_prop
      simpa only [ContinuousWithinAt, sub_zero] using
        c.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    apply le_of_tendsto tune
    filter_upwards [self_mem_nhdsWithin] with δ hd
    obtain ⟨n,B,sep,total,each⟩ := h.schedule logDensity_pWeight A hw' hd
      (∑ τ ∈ s with τ.cost < N+2, D.toll H A τ)
    apply le_trans _ (h.sum_live sep total (fun i => (each i).1.trans (by linarith))
      H A s (by linarith))
    conv_lhs => rw [← total, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,f⟩ := fuel (B i) w hw'.le
    obtain ⟨tiny,fare,cheap⟩ := each i
    exact h.slot_income hn hw free stops tiny fare f s valid cheap

end OAI.NumberTheory.BSD.RADCOM.C14
