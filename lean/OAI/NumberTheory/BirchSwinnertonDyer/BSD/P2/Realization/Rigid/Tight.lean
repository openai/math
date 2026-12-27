module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Fragment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Visibility
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Orbit

/-!
# Rigidity via masks and rounding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol P3.Support P3.Precision
open scoped ENNReal
variable (R : Realization)

variable {U V : R.W.arch.Space}

theorem visible [R.World] (u : PathStable U) (ne : U ≠ ⊤)
    (hf : Fixed R.axis R.archAction.spacePerm ∅ U) :
    ∃ k : ℝ≥0∞, k ≠ ∞ ∧
      ∀ {t S}, Fragment R t S → h S ⊥ ≤ k * h S U.part := by
  have ul : U.dim < 1 := by
    have h := Ban.Space.dim_strictMono R.W.finite (lt_top_iff_ne_top.mpr ne)
    rwa [Ban.Space.dim_top,show R.W.arch.dim = 1 from R.W_dim] at h
  have hn := ENNReal.ofReal_pos.mpr (sub_pos.mpr ul)
  refine ⟨_,ENNReal.inv_ne_top.mpr hn.ne',?_⟩
  intro _ S s
  obtain ⟨A,hA,rfl⟩ := s.transfer
  obtain ⟨B,b⟩ := (exact_iff A).mp hA
  have h := visibility u hf B
  rw [b.entropy,b.image,h_image] at h
  rw [h_image_bot,h_image,integers u]
  rwa [← ENNReal.mul_le_mul_iff_right hn.ne' ENNReal.ofReal_ne_top,
    ← mul_assoc, ENNReal.mul_inv_cancel hn.ne' ENNReal.ofReal_ne_top, one_mul]

private theorem pad_cost (le : U ≤ V) {r : ℝ} (hr : 0 ≤ r) :
    h (coins V r) U.part + h (coins U r) ⊥ ≤ h (coins V (r+r)) ⊥ := by
  have f : coins U r ≤ coins V r := inf_le_inf le_rfl
    (inf_le_inf (Ban.Space.part_le_part.mpr le) le_rfl)
  have g : coins U r ≤ U.part := inf_le_of_right_le inf_le_left
  refine (add_le_add (h_anti_right _ g) le_rfl).trans
    ((h_add_le_sub ..).trans (h_mono_left ((Part.sub_mono le_rfl f).trans ?_) _))
  refine le_inf ((Part.sub_mono inf_le_left inf_le_left).trans_eq
    ((Part.IsGroup.top.image _).sub_self)) (le_inf ?_ ?_)
  · have q : coins V r ≤ V.part := inf_le_of_right_le inf_le_left
    exact (Part.sub_mono q q).trans_eq V.sub.isGroup_part.sub_self
  · have q : coins V r ≤ R.W.arch.ball r := inf_le_of_right_le inf_le_right
    refine (Part.sub_mono q q).trans ?_
    rw [sub_eq_add_neg,R.W.arch.gauge.neg_ball]
    exact R.W.arch.gauge.add_ball hr hr

open Real

theorem padding (u : PathStable U) (v : PathStable V) (le : U ≤ V) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ {S}, Fragment R t S →
        h S U.part ≤ h S V.part + ENNReal.ofReal ((V.dim-U.dim)*t) + c := by
  refine ⟨ENNReal.ofReal (V.dim * log 201), ENNReal.ofReal_ne_top, ?_⟩
  intro t ht S s
  rw [add_assoc]
  let r := 100*exp t
  have p : S ⊓ V.part ≤ coins V r := by
    refine le_inf (inf_le_of_left_le ?_) (le_inf inf_le_right (inf_le_of_left_le s.bound))
    obtain ⟨_,_,rfl⟩ := s.transfer
    exact Part.image_mono _ le_top
  refine (h_triangle_inf ..).trans (add_le_add le_rfl ((h_mono_left p _).trans ?_))
  have f := pad_cost R le (show 0 ≤ r by unfold r; positivity)
  rw [count u,count v] at f
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (f.trans ?_)
  refine le_trans ?_ (add_le_add ENNReal.ofReal_add_le le_rfl)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [show (V.dim - U.dim)*t + V.dim * log 201 =
    V.dim * (t+log 201) - U.dim*t by ring, sub_add_eq_add_sub, add_sub_assoc]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (width v).nonneg)
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (width u).nonneg))
  · exact (rate ht (by unfold r; linarith [exp_pos t]) (by unfold r; linarith)).2
  · exact (rate ht (by unfold r; linarith [exp_pos t])
      (by unfold r; linarith [exp_pos t])).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
