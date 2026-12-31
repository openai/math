module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Candle
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates

/-!
# Double-sector zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open Analysis.Langlands

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


open Set TimeGroup _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped Pointwise

lemma fiber_pair (A : Light L.K) :
    ContinuousAt (fun z : L.Z × L.Z => A.pr.fiber (z.1 • m.χ) (z.2 • m.χ)) (1,1) := by
  simp_rw [← A.pr.fiber_right _ m.χ.hasPeriod_stab,Profile.fiber_smul]
  obtain ⟨U,hU,hz⟩ := exists_compact_mem_nhds (1 : L.Z)
  let K := (Subtype.val : stab L.K m.χ → _) ⁻¹' (U⁻¹ * tsupport A * U)
  have hc : IsClosed (stab L.K m.χ : Set L.Z) := (stab L.K m.χ).isClosed'
  have hK : IsCompact K := hc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    ((hU.inv.mul A.pr.hasCompactSupport).mul hU)
  obtain ⟨C,hC⟩ := A.pr.bdd
  apply continuousAt_of_dominated (bound := K.indicator fun _ => C)
  · exact .of_forall fun z => ((A.pr.right z.1).integrable_coset ..).1
  · filter_upwards [prod_mem_nhds hz hz] with z hz
    apply Eventually.of_forall; intro d
    change ‖A (z.2 * d * z.1⁻¹)‖ ≤ _
    by_cases hd : d ∈ K
    · rw [indicator_of_mem hd]; exact hC _
    · have : A (z.2 * d * z.1⁻¹) = 0 := by
        by_contra hn
        exact hd ⟨_,⟨_,inv_mem_inv.mpr hz.2,_, subset_tsupport _ hn,rfl⟩,_,hz.1,by simp [mul_assoc]⟩
      simp [this,hd]
  · exact (IsSignal.indicator_const C hK.measurableSet hK.closure).integrable
  · exact .of_forall fun d => (A.continuous.comp
      ((continuous_snd.mul continuous_const).mul continuous_fst.inv)).continuousAt

namespace Zoom
variable {m} {e d : ℕ → Sector m.μ} (h : m.Zoom e)
include h

lemma fiber_both (k : m.Zoom d) (F : Light L.K) (x y : ℕ → L.CompactPt)
    (hx : ∀ n, x n ∈ (e n).area) (hy : ∀ n, y n ∈ (d n).area) :
    Tendsto (fun n => F.pr.fiber (x n) (y n)) atTop (𝓝 (m.site.toll F)) := by
  obtain ⟨a,p,r⟩ := h.lift x hx
  obtain ⟨b,q,s⟩ := k.lift y hy
  have t := (m.fiber_pair F).tendsto.comp (p.prodMk_nhds q)
  simp only [one_smul] at t
  rw [Site.toll,m.fee_vol]
  simp_rw [r,s]
  exact t

omit h in
lemma by_mean (f : ℕ → L.CompactPt → ℝ) {u : ℕ → ℝ} {a}
    (eq : ∀ n, IntegrableOn (f n) (e n).area m.μ ∧
      ∫ x in (e n).area, f n x ∂m.μ = (e n).σ * u n)
    (pt : ∀ x : ℕ → L.CompactPt, (∀ n, x n ∈ (e n).area) →
      Tendsto (fun n => f n (x n)) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  have bd (S : Set ℝ) (hS : S ∈ 𝓝 a) :
      ∀ᶠ n in atTop, ∀ x ∈ (e n).area, f n x ∈ S :=
    Reel.choose_bound _ (fun n => m.sector_nonempty (e n)) _ fun x hx => pt x hx hS
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨b,p,q⟩ := exists_between hc
    filter_upwards [bd _ (Ici_mem_nhds q)] with n hn
    have t := setIntegral_mono_on (integrable_const b) (eq n).1 (e n).meas hn
    rw [setIntegral_const,smul_eq_mul,(eq n).2] at t
    exact p.trans_le (le_of_mul_le_mul_left t (e n).pos)
  · intro c hc
    obtain ⟨b,q,p⟩ := exists_between hc
    filter_upwards [bd _ (Iic_mem_nhds q)] with n hn
    have t := setIntegral_mono_on (eq n).1 (integrable_const b) (e n).meas hn
    rw [setIntegral_const,smul_eq_mul,(eq n).2] at t
    exact lt_of_le_of_lt (le_of_mul_le_mul_left t (e n).pos) p

lemma active (n) : OnReel (e n) := m.onReel_iff.mpr (h.on n)

lemma patches (k : m.Zoom d) (F : Light L.K) (x : ℕ → L.CompactPt) (hx : ∀ n, x n ∈ (d n).area) :
    Tendsto (fun n => (patchAt (e n) (x n) F).mass / (e n).σ) atTop (𝓝 (m.site.toll F)) := by
  refine by_mean (e := e) (fun n => F.pr.fiber (x n)) (fun n => ?_)
    (fun y hy => k.fiber_both h F x y hx hy)
  rw [mul_div_cancel₀ _ (show (e n).σ ≠ 0 from (e n).pos.ne')]
  have i := (x n).integrable_fiber F.pr
  have r := (x n).integral_fiber (patchAt (e n) (x n) F)
  rw [k.active n _ (hx n)] at i r
  rw [← r, patchAt,Profile.fiber_restrict _ _ (e n).meas,integral_indicator (e n).meas]
  exact ⟨i.restrict,rfl⟩

variable {I C : Type} [Finite I] [Finite C]


variable [B.R.Ambient]

omit h

lemma blaze {d : ℕ → I → Sector m.μ} (k : ∀ i, m.Zoom (fun n => d n i)) (w : Shape I) (v : Magazine C) {i j : I} (ne : i ≠ j)
    {F} (hf : m.site.Covers (w i) (w j) F) :
    Tendsto (fun n => rk (m.blaze ⟨w,v,d n⟩ ne F)) atTop (𝓝 (m.site.toll F / w i)) := by
  refine by_mean (fun n x => rk (m.glint ⟨w,v,d n⟩ ne F x))
    (fun n => (m.blaze_pan _ _ (fun i => (k i).active n) hf).mean) (fun x hx => ?_)
  exact (((k i).patches (k j) F x hx).div_const (w i)).congr fun n =>
    (m.glint_rank _ (fun i => (k i).active n) _ ((k j).active n _ (hx n)) hf).symm

end Zoom
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
