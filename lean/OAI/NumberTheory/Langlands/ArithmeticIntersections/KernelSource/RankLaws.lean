module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-! Basic rank and metric rules. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource.RankLaws

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G} (hk : k.RankLaws)
variable {w : ℝ} {f g : Profile G}

include hk

lemma mult_pos : 0 < k.mult := hk.source.mult_pos

lemma ker_antitone (hw : 0 ≤ w) : Antitone (k.ker w) :=
  fun _ _ h => inf_eq_right.mp (by rw [← hk.ker_sup hw, sup_eq_right.mpr h])

lemma rk_ker_of_le (hf : f.mass ≤ w) :
    rk (k.ker w f) = k.mult * (w - f.mass) := by
  rw [hk.rk_ker (f.mass_nonneg.trans hf), max_eq_left (sub_nonneg.mpr hf)]

lemma gap_ker_le (hw : 0 ≤ w) (f g : Profile G) :
    gap (k.ker w f) (k.ker w g) ≤ k.mult * (g - f).mass := by
  rw [gap, inf_comm, ← hk.ker_sup hw, hk.rk_ker hw, hk.rk_ker hw, ← mul_sub,
    Profile.mass_sup]
  refine mul_le_mul_of_nonneg_left ?_ hk.mult_pos.le
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith only [le_max_left (w - ((g-f).mass + f.mass)) 0]
  · exact add_nonneg (Profile.mass_nonneg _) (le_max_right ..)

lemma ker_le_of_ae (hw : 0 ≤ w) (h : f.toFun ≤ᵐ[kappa G] g.toFun) :
    k.ker w g ≤ k.ker w f := by
  apply gap_nonpos.mp
  simpa only [(Profile.mass_sub_eq_zero_iff ..).mpr h, mul_zero] using hk.gap_ker_le hw g f

lemma ker_congr_ae (hw : 0 ≤ w) (h : f.toFun =ᵐ[kappa G] g.toFun) :
    k.ker w f = k.ker w g :=
  le_antisymm (hk.ker_le_of_ae hw h.symm.le) (hk.ker_le_of_ae hw h.le)

lemma dist_ker_le (hw : 0 ≤ w) (f g : Profile G) :
    dist (k.ker w f) (k.ker w g) ≤ k.mult * dist f g := by
  rw [dist_eq_rdist, rdist, dist_comm f g, Profile.dist_eq_mass_sub_add, mul_add]
  exact add_le_add (hk.gap_ker_le hw ..) (hk.gap_ker_le hw ..)

lemma lipschitz_ker (hw : 0 ≤ w) : LipschitzWith ⟨k.mult,hk.mult_pos.le⟩ (k.ker w) :=
  LipschitzWith.of_dist_le_mul (hk.dist_ker_le hw)

lemma continuous_ker (hw : 0 ≤ w) : Continuous (k.ker w) :=
  (hk.lipschitz_ker hw).continuous

lemma rk_top (hw : 0 ≤ w) : rk (⊤ : (k.T w).Cut) = k.mult * w :=
  (Sb.rk_top _).trans (hk.source.rank hw)

lemma ker_zero (hw : 0 ≤ w) : k.ker w 0 = ⊤ :=
  eq_of_le_of_rk_ge le_top (by
    rw [hk.rk_top hw, hk.rk_ker hw, Profile.mass_zero, sub_zero, max_eq_left hw])

lemma ker_bot (hw : 0 ≤ w) (hf : w ≤ f.mass) : k.ker w f = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by
    rw [Sb.rk_bot, hk.rk_ker hw, max_eq_right (sub_nonpos.mpr hf), mul_zero])).symm

lemma ker_eq_bot (hw : 0 ≤ w) : k.ker w f = ⊥ ↔ w ≤ f.mass := by
  refine ⟨fun h => ?_, hk.ker_bot hw⟩
  by_contra! hf
  have hp := hk.rk_ker_of_le hf.le
  rw [h, Sb.rk_bot] at hp
  exact (mul_pos hk.mult_pos (sub_pos.mpr hf)).ne hp

lemma ker_inf (h : (f ⊔ g).mass ≤ w) : k.ker w (f ⊓ g) = k.ker w f ⊔ k.ker w g := by
  have hw := (f ⊔ g).mass_nonneg.trans h
  apply Eq.symm
  apply eq_of_le_of_rk_ge (sup_le (hk.ker_antitone hw inf_le_left)
    (hk.ker_antitone hw inf_le_right))
  have hf := (Profile.mass_le_mass le_sup_left).trans h
  have hg := (Profile.mass_le_mass le_sup_right).trans h
  apply le_of_add_le_add_right (a := rk (k.ker w f ⊓ k.ker w g))
  rw [rk_sup_add_rk_inf, ← hk.ker_sup hw, hk.rk_ker_of_le h,
    hk.rk_ker_of_le ((Profile.mass_le_mass inf_le_left).trans hf),
    hk.rk_ker_of_le hf, hk.rk_ker_of_le hg, ← mul_add, ← mul_add]
  exact le_of_eq (congrArg _ (by linarith only [f.mass_sup_add_mass_inf g]))

lemma codim_ker_le (hw : 0 ≤ w) (f : Profile G) :
    k.mult * w - rk (k.ker w f) ≤ k.mult * f.mass := by
  rw [hk.rk_ker hw, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_comm.mpr (le_max_left ..)) hk.mult_pos.le

lemma mult_height (hw : 0 ≤ w) (f : Profile G) :
    ENNReal.ofReal k.mult * k.height w f = (k.T w).height (k.ker w f) := by
  rw [k.height_of_nonneg hw, Arith.Bundle.height]
  exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hk.mult_pos).ne'
    ENNReal.ofReal_ne_top

lemma d_ker (hw : 0 ≤ w) (f : Profile G) :
    (k.T w).d (k.ker w f) = -((↑k.mult : EReal) * ↑(k.height w f)) := by
  rw [← (hk.source.neutral hw).neg_height, ← hk.mult_height hw, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left hk.mult_pos.le]

lemma height_ne_top (hw : 0 ≤ w) :
    k.height w f ≠ ⊤ ↔ (k.T w).d (k.ker w f) ≠ ⊥ := by
  rw [← Arith.Bundle.height_ne_top_iff, ← hk.mult_height hw]
  simp [ENNReal.mul_eq_top, not_le.mpr hk.mult_pos]

lemma height_eq_zero_of_le_mass (hf : w ≤ f.mass) : k.height w f = 0 := by
  rcases lt_or_ge w 0 with h|h
  · exact k.height_of_neg h _
  · rw [k.height_of_nonneg h, hk.ker_bot h hf, Arith.Bundle.d_bot]
    simp

lemma height_congr_ae (w : ℝ) (h : f.toFun =ᵐ[kappa G] g.toFun) :
    k.height w f = k.height w g := by
  rcases lt_or_ge w 0 with hw|hw
  · rw [k.height_of_neg hw, k.height_of_neg hw]
  · rw [k.height_of_nonneg hw, k.height_of_nonneg hw, hk.ker_congr_ae hw h]

lemma height_zero (w : ℝ) : k.height w 0 = 0 := by
  rcases lt_or_ge w 0 with hw|hw
  · exact k.height_of_neg hw _
  have hn := hk.source.neutral hw
  have ht : (k.T w).d ⊤ = 0 := le_antisymm (hn.nonpos _) (by
    simpa only [hn.deg, EReal.coe_zero] using (k.T w).deg_le_d_top)
  rw [k.height_of_nonneg hw, hk.ker_zero hw, ht]
  simp

lemma lsc_height [Arith.Coherent R] (w : ℝ) : LowerSemicontinuous (k.height w) := by
  rcases lt_or_ge w 0 with hw|hw
  · rw [show k.height w = (fun _ => 0) from funext (k.height_of_neg hw)]
    exact lowerSemicontinuous_const
  intro f c h
  have crit (g : Profile G) : c < k.height w g ↔
      (k.T w).d (k.ker w g) < -(↑(c * ENNReal.ofReal k.mult) : EReal) := by
    rw [k.height_of_nonneg hw,
      ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.mpr hk.mult_pos).ne')
        (.inl ENNReal.ofReal_ne_top),
      ← EReal.coe_ennreal_lt_coe_ennreal_iff,
      EReal.coe_toENNReal (EReal.neg_nonneg.mpr ((hk.source.neutral hw).nonpos _)),
      ← EReal.neg_lt_neg_iff, neg_neg]
  exact ((hk.continuous_ker hw |>.tendsto f).eventually
    (Arith.Coherent.usc (k.T w) _ _ ((crit f).mp h))).mono fun g => (crit g).mpr

end KernelSource.RankLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections
