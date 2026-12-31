module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Patch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactWarp
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Reverse mixed erosion

The high-translate step in §20 (slit coordinates), before taking any limits
in the boxes/coefficients.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Set _root_.MeasureTheory _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

lemma GoodContact.fee_adj {D : Set (TimeGroup G)} {μ} (h : GoodContact D μ) (A : Profile G) :
    A.adjoint.fee μ = A.fee μ := by
  let f (z : TimeGroup G) := ENNReal.ofReal (A z⁻¹)
  have hf : Measurable f := (A.measurable.comp measurable_inv).ennreal_ofReal
  calc A.adjoint.fee μ = ∫⁻ z, f z ∂(μ.map (·⁻¹)) := by
        rw [h.inv,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
        refine lintegral_congr fun z => ?_
        rw [A.adjoint_apply,scale_inv,ENNReal.ofReal_mul (inv_pos.mpr (scale_pos z)).le]
        rfl
    _ = _ := by simp [lintegral_map hf measurable_inv, f, Profile.fee]

namespace FundamentalCurve.Contact

lemma Erodes.turn {f g u : Profile G} (h : Erodes f u g) (d : TimeGroup G) :
    Erodes (f.right d) ((u.adjoint.right d).adjoint) g := by
  intro a z
  have hd := scale_pos d
  have hz := scale_pos z
  have ha := scale_pos a
  rw [Profile.right_apply,Profile.adjoint_apply,Profile.right_apply,Profile.adjoint_apply,
    mul_inv_rev,inv_inv,inv_inv,scale_mul,scale_inv,
    show z.scale⁻¹ * (d.scale * z.scale * u (d*z)) = d.scale * u (d*z) by field_simp]
  intro h1 h2
  have i := h _ _ h1 ((mul_pos_iff_of_pos_left hd).mp h2)
  rw [scale_mul,scale_inv,mul_assoc,inv_mul_cancel_left] at i
  rw [show d.scale * u (d*z) / a.scale = u (d*z) / (a.scale*d.scale⁻¹) by field_simp]
  exact i

end FundamentalCurve.Contact

namespace FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level Contact
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L) (k : ℝ) {w : ℝ≥0} {t : ℝ}

lemma tendsto_high (w : ℝ≥0) (t : ℝ) (f : Profile L.K) :
    Tendsto (fun d : stab L.K m.χ => (m.χ.read t).sp ((m.hl k).kernel w (f.right d)))
      (highTime _) (𝓝 ((m.χ.read t).sp (m.χ.residue ((m.hl k).kernel w f)))) := by
  simp_rw [← m.kernel_right]
  have tan := (drift m.χ).tan
  refine WinRead.Warp.tendsto_sp (r := fun d => scale d.val) ?_ ?_
    (tan.matches' _) ?_ (tan.good t)
  · exact Real.tendsto_exp_atTop.comp tau_high
  · intro d
    simpa only [show d.val • m.χ = m.χ from d.property] using m.χ.warp d
  · intro d
    exact L.mem_constants.mp (tan.mem _) d

/-- Reverse of mixed erosion. Translate the first packet and translate the
*adjoint* of the eroding profile. Fee sees the fibre-integral of the adjoint. -/
lemma reverse_erode {f g u : Profile L.K} (h : Erodes f u g)
    (hf : f.mass ≤ w) (hg : g.mass ≤ w)
    (ht : 0 < t) (hu : t ≤ u.adjoint.fiber m.χ m.χ) :
    (m.χ.read t).sp ((m.hl k).kernel w g) ≤
      (m.χ.read t).sp (m.χ.residue ((m.hl k).kernel w f)) := by
  have : OrderClosedTopology ((m.χ.read t).pred ((m.hl k).wire w)) := RankMetric.orderClosedTopology _
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (m.tendsto_high k w t f)
  apply (m.χ.high_contact.frequently_le_fee_right u.adjoint).mono
  intro d hd
  apply m.erode k (h.turn d) (by simpa) hg ht
  rw [m.χ.good_contact.fee_adj]
  rw [Profile.fiber_self] at hu
  exact (ENNReal.ofReal_le_ofReal hu).trans hd

lemma patch_reverse {A F Y : Light L.K} (e : Sector m.μ) (h : A.Clears F Y)
    (hf : (m.patch e A).mass ≤ w) (hg : (m.patch e F).mass ≤ w)
    (ht : 0 < t) (hu : t ≤ m.site.toll Y.back) :
    (m.χ.read t).sp ((m.hl k).kernel w (m.patch e F)) ≤
      (m.χ.read t).sp (m.χ.residue ((m.hl k).kernel w (m.patch e A))) := by
  let D : Set L.Z := m.site.D
  refine m.reverse_erode k (u := Y.pr.restrict (s := D) m.site.D.isClosed'.measurableSet)
    ?_ hf hg ht (hu.trans_eq ?_)
  · intro a y
    rw [patch_eq,Profile.coe_restrict]
    split
    · rename_i ha
      by_cases d : y ∈ D
      · have mem : (a*y) • m.χ ∈ e.area := by
          rwa [mul_smul,show y • m.χ = m.χ from d]
        rw [indicator_of_mem d,patch_eq,ite_eq_left mem]
        exact fun p q => (h _ (subset_closure p.ne') _ (subset_closure q.ne')).le
      · simp [d]
    · simp
  · rw [Site.toll,m.fee_vol,Profile.fiber_self,Profile.fiber_self]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [Profile.adjoint_apply,Profile.coe_restrict,
      indicator_of_mem (show z.val⁻¹ ∈ D from m.site.D.inv_mem z.property)]
    exact Y.back_apply _

end Shoot
end FundamentalCurve.ContactBox
end OAI.NumberTheory.Langlands
