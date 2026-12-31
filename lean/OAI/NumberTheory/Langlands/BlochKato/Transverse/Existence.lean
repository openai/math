module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.TariffLower
import OAI.NumberTheory.Langlands.BlochKato.Centering
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Centered
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Affine spectral intercept on a cell

Paper 9 X2. The analytic affine lemma of the Age score applies to
the regular remainder. We use contact coverage and the ledger to get
the distant one-sided bound it needs.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam Model Age Filter Topology
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {M : F.Model} {x y : F.Generic}

private noncomputable def remain (M : F.Model) (x y : F.Generic) (d : B.D) : ℝ :=
  (twist d M).euler x y - polar (M.chargesOn x y) (B.D.deg d) -
    (rk y - rk x) * B.form d

local notation "L" => remain M x y

private lemma at_zero : L 0 = M.euler x y := by simp [remain,polar]

private lemma mixed (d e p) :
    L (p + e + d) - L (p + e) - (L (p + d) - L p) =
      ((twist p M).euler x y + (twist (p + e + d) M).euler x y -
        ((twist (p + e) M).euler x y + (twist (p + d) M).euler x y)) -
        (rk y - rk x) * B.cross d e := by
  simp only [remain,B.form_add,map_add,LinearMap.add_apply,B.cross_comm e d,
    polar, Pi.add_apply]
  ring

variable (resp : F.Responses) (hm : M.Admissible) (hc : F.Cell x y)
include resp hm hc

private lemma cont {f g} (h : B.score.Converges f g) :
    Tendsto (fun n => L (B.rel (f n))) atTop (𝓝 (L (B.rel g))) := by
  unfold remain
  simp_rw [polar, B.deg_rel, Surface.moment_h, Surface.moment_v,B.form_rel]
  exact ((resp.continuous hm hc h).sub ((h.tendsto_V.const_mul _).add
    (h.tendsto_H.const_mul _))).sub
    (((h.tendsto_H.mul h.tendsto_V).sub h.tendsto_Q).const_mul _)

variable [F.Sound] [RRAPI]

private lemma pr (d) (p : B.D.pr) : L (p+d) = L d := by
  rw [remain,remain,twist_add, euler_pr (resp.twist hm d).finite hc,
    F.rr.chargesOn_twist M hc, B.form_add, B.form_pr, B.cross_eq_polar,
    B.cls_pr, inner_zero_left,map_add]
  simp only [polar,quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma same {d e} (h : B.cls d = B.cls e) : L d = L e := by
  rw [← sub_add_cancel d e]
  exact pr resp hm hc e ⟨d - e, B.cls_eq_zero.mp (by rw [map_sub,h,sub_self])⟩

variable [AxisAPI]

private lemma bounded : ∃ C, ∀ d, ‖B.cls d‖ = 1 → L d ≤ C := by
  obtain ⟨c,h⟩ := M.bound_center hc
  refine ⟨c - (rk y - rk x) * (0 - 1^2/2),fun d hd => ?_⟩
  obtain ⟨p,hp⟩ := B.D.pr_deg (-B.D.deg d)
  have he : B.D.deg (p + d) = 0 := by rw [map_add,hp,neg_add_cancel]
  rw [← pr resp hm hc d p,remain, B.form_eq, he, map_add, B.cls_pr, zero_add, hd,
      show polar (M.chargesOn x y) 0 = 0 by simp [polar], sub_zero, show quad 0 = 0 by simp [quad]]
  exact tsub_le_tsub_right (h _ he (resp.twist hm _).finite) _

private lemma represent (hd : DenseRange B.score.vec)
    (l : Age G →ₗ[ℝ] ℝ) (hl : ∀ f, L (B.rel f) = L 0 + l f) :
    ∃ v, M.SpectralOn x y v := by
  obtain ⟨C,h⟩ := bounded resp hm hc
  have upper (f) : l f ≤ (C - L 0) * ‖B.score.vec f‖ := by
    by_cases hf : B.score.vec f = 0
    · have t := hl f
      rw [same resp hm hc (e := 0) (by rw [B.cls_rel,hf,map_zero])] at t
      rw [hf,norm_zero,mul_zero]
      linarith only [t]
    have hp := norm_pos_iff.mpr hf
    have e := h (B.rel (‖B.score.vec f‖⁻¹ • f)) (by
      rw [B.cls_rel,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne'])
    rw [hl,map_smul,smul_eq_mul,mul_comm _ (l f), ← div_eq_mul_inv] at e
    exact (div_le_iff₀ hp).mp (by linarith only [e])
  have both f : ‖l f‖ ≤ (C - L 0) * ‖B.score.vec f‖ := by
    rw [Real.norm_eq_abs,abs_le', ← map_neg]
    exact ⟨upper f,by simpa only [map_neg,norm_neg] using upper (-f)⟩
  refine ⟨-((InnerProductSpace.toDual ℝ _).symm (l.extendOfNorm B.score.vec)), fun d => ?_⟩
  have e := hl (B.age d)
  rw [same resp hm hc (e := d) (by rw [B.cls_rel, B.cls_eq]), at_zero,
    remain, euler, euler] at e
  rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, B.cls_eq,
    LinearMap.extendOfNorm_eq hd ⟨_,both⟩]
  linarith only [e]

variable [SecondCountableTopology G] [BasicAPI] {R : Radar F}

lemma spectral_exists (jet : R.JetLaws) (hs : B.score.Sound) (hk : B.goodᶜ.Finite) :
    ∃ v, M.SpectralOn x y v := by
  refine (hs.affine (fun f => L (B.rel f)) (fun f g h => ?_)
    (fun _ _ => cont resp hm hc) spanLen span_pos ?_).elim fun l hl =>
      represent resp hm hc hs.dense l (by simpa only [map_zero] using hl)
  · exact same resp hm hc (by rw [B.cls_rel, B.cls_rel, map_add,h.vec,add_zero])
  intro a f hn hi
  have hf : Short a f := ⟨hn,hi⟩
  obtain ⟨C,hC⟩ := ledger hs.distant hk (covers jet resp) hf
  refine ⟨(rk y - rk x) * C, fun b far g hp hw q => ?_⟩
  have hg : Remote a b g := ⟨⟨hp,hw⟩,far⟩
  obtain ⟨s,c⟩ := hC b g hg
  have k := tariff_euler jet resp.toAdmFacts
    (resp.twist hm (B.rel q + B.rel g + B.rel f)) hc hf hg s
  let d := B.rel f
  let e := B.rel g
  let p := B.rel q
  rw [← twist_add, ← twist_add, ← twist_add, show -(d+e)+(p+e+d) = p by abel,
    show -d+(p+e+d) = p+e by abel, show -e+(p+e+d) = p+d by abel] at k
  rw [map_add,map_add,map_add]
  have m := mixed (M := M) (x := x) (y := y) (B.rel f) (B.rel g) (B.rel q)
  rw [B.cross_rel] at m
  linarith only [k,m,mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (rk_mono hc.le))]

end OAI.NumberTheory.Langlands.BlochKato.Transverse
