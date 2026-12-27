module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Calibrate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


open Filter Real
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb
namespace Lat

variable {P : Probe.{0}} [P.Saturated] {ι : Type} [Fintype ι]

lemma normalized_pi {X : ι → Lat P}
    (hX : ∀ i, integralOrigin (X i).incl = (X i).arch.ballOrigin) :
    integralOrigin (Lat.pi X).incl = (Lat.pi X).arch.ballOrigin := by
  rw [← sub_eq_zero]
  have z : (0:ℝ) = ∑ i, (integralOrigin (X i).incl - (X i).arch.ballOrigin) := by simp [hX]
  rw [z]
  refine tendsto_nhds_unique ((Lat.pi X).isForm.tendsto_count _)
    ((tendsto_finsetSum _ (fun i _ => (X i).isForm.tendsto_count _)).congr ?_)
  intro n
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Ban.dim_pi (fun i => (X i).finite)]
  congr 1
  symm
  let B i := ((X i).arch.ball n).preimage (X i).incl
  have eq : ((Lat.pi X).arch.ball n).preimage (Lat.pi X).incl = Part.pi B := by
    ext U x; rw [Part.pi_apply]; exact Ban.pi_ball (fun i => (X i).arch) n ((Lat.pi X).incl x)
  rw [eq,← Part.bot_eq_zero]
  change (Probe.h (Part.pi B) ⊥).toReal = _
  rw [← Part.pi_bot,h_pi_finite,ENNReal.toReal_sum]
  · rfl
  · exact fun i _ => (X i).isForm.count_ne_top _ n

variable {X Y : Lat P}

lemma volAt_integral (f : X ≅ Y) (ih : f.hom.Integral) (ii : f.inv.Integral)
    (A : X.arch.obj.Part) :
    volAt (integralOrigin Y.incl) (A.image f.hom.arch.hom)
      = volAt (integralOrigin X.incl) A := by
  have : IsIso (f.hom.disc ih) := by
    refine ⟨f.inv.disc ii, ?_, ?_⟩
    · rw [← comp_disc]
      simp
    · rw [← comp_disc]
      simp
  rw [X.finite.lc.volAt_image _ (integralOrigin X.incl),
    (IsForm.iff_isLCForm.mp X.isForm).1.logDet _ _ (Hom.disc_incl ih).symm]
  simp

theorem invert_cost (f : X ≅ Y) (ih : f.hom.Integral) (ii : f.inv.Integral)
    (nx : integralOrigin X.incl = X.arch.ballOrigin)
    (ny : integralOrigin Y.incl = Y.arch.ballOrigin)
    (cost : ∀ t, ocost f.inv.arch t ≤
      ENNReal.ofReal (Y.dim * log (1 + exp (-t)))) (t : ℝ) :
    ocost f.hom.arch t ≤ ENNReal.ofReal (2*Y.dim * log (1 + exp (-t/2))) := by
  let M := exp (-t)
  let S := exp (-t/2)
  let A := X.arch.ball M
  let T := (Y.arch.ball 1).image f.inv.arch.hom
  have ym : 0 ≤ Y.dim := dim_nonneg _
  have hm : 0 < M := exp_pos _
  have hs : 0 < S := exp_pos _
  have hms : 0 < M+S := add_pos hm hs
  have tv : volAt X.arch.ballOrigin T = 0 := by
    rw [show T = (Y.arch.ball 1).image f.symm.hom.arch.hom from rfl,
      ← nx, volAt_integral f.symm ii ih, ny, Y.finite.ball_norm]
  have tgt : ocost f.hom.arch t = h A T := by
    rw [Ban.ocost_scaled _ _ hm,show exp t * M = 1 by rw [← exp_add]; simp,
      ← h_image_of_mono _ _ f.inv.arch.hom, ← Part.image_comp]
    simp [← Ban.comp_hom,← comp_arch,A,T]
  have cap : h (A-T) (X.arch.ball (M+S)) ≤
      ENNReal.ofReal (Y.dim * log (1 + exp (-(-t/2)))) := by
    apply le_trans _ (cost (-t/2))
    rw [Ban.ocost_eq]
    have k := h_sub_sub_le A T A (X.arch.ball S)
    rw [h_self,zero_add] at k
    refine le_trans (h_anti_right _ ?_) k
    rw [sub_eq_add_neg,X.arch.gauge.neg_ball]
    exact X.arch.gauge.add_ball hm.le hs.le
  rw [tgt, ← EReal.coe_ennreal_le_coe_ennreal_iff]
  have hp := X.finite.lc.pad_sub_volAt X.arch.ballOrigin A T
  rw [tv,add_zero] at hp
  refine (hp.trans (volAt_le _ (.inl (X.finite.finiteVol hms).ne_bot))).trans ?_
  apply le_trans (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr cap) le_rfl)
  have hd : X.arch.dim = Y.dim := Ban.dim_iso ((archFunctor P).mapIso f)
  rw [X.finite.volAt_ball hms,hd,EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg ym (log_nonneg (by simp [exp_nonneg] : 1 ≤ 1 + exp (-(-t/2))))),
    ← EReal.coe_add,EReal.coe_ennreal_ofReal,EReal.coe_le_coe_iff]
  apply le_max_of_le_left
  have comm : (1 + exp (-(-t/2))) * (M+S) = (1+S)^2 := by
    rw [exp_neg,show M = S*S by dsimp [M,S]; rw [← exp_add]; congr 1; ring]
    change (1+S⁻¹)*_ = _
    field_simp; ring
  rw [← mul_add, ← log_mul (by positivity) hms.ne',comm,log_pow]
  push_cast
  exact le_of_eq (by dsimp [S]; ring)

end Lat
end BSD.P3.Vol

namespace BSD.P2.Realization
open P3.Vol Probe

variable (R : Realization)

theorem integral_origin (D : R.Rect) :
    integralOrigin (R.V D).incl = (R.V D).arch.ballOrigin :=
  Stone.Privacy.normalized_up (R.q_le_rect D) (R.rect_width D)

theorem reassemble {ι : Type} [Fintype ι] (D : R.Rect) (E : ι → R.Rect)
    (f : Lat.pi (fun i => R.V (E i)) ≅ R.V D) (ih : f.hom.Integral) (ii : f.inv.Integral)
    (cost : ∀ t, ocost f.inv.arch t ≤
      ENNReal.ofReal (D.volume * log (1 + exp (-t)))) (t : ℝ) :
    ocost f.hom.arch t ≤ ENNReal.ofReal (2 * D.volume * log (1 + exp (-t/2))) := by
  rw [← R.vol_volume, ← R.V_dim] at *
  exact Lat.invert_cost f ih ii
    (Lat.normalized_pi fun i => R.integral_origin (E i))
    (R.integral_origin D) cost t

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
