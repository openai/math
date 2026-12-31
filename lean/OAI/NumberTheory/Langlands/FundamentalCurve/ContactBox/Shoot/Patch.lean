module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Zoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Sampler
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates

/-!
# Cutting a light to the sector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open Set TimeGroup _root_.MeasureTheory _root_.Filter _root_.Topology

variable (e : Sector m.μ)

def patch (F : Light L.K) : Profile L.K :=
  F.pr.restrict (e.meas.preimage (show Measurable (fun a : L.Z => a • m.χ) by fun_prop))

variable {A F Y : Light L.K}

open Classical in
lemma patch_eq (F) (a) :
    m.patch e F a = if a • m.χ ∈ e.area then F a else 0 := rfl

lemma patch_add (A F) : m.patch e (A + F) = m.patch e A + m.patch e F := by
  ext a
  change m.patch e _ a = _ + _
  rw [patch_eq,patch_eq,patch_eq]; split <;> simp

lemma patch_mono (h : A ≤ F) : m.patch e A ≤ m.patch e F := by
  intro
  rw [patch_eq,patch_eq]
  split
  · exact h _
  · exact le_rfl

lemma patch_mass (F) :
    (m.patch e F).mass = ∫ x in e.area, F.pr.fiber m.χ x ∂m.μ := by
  rw [← m.χ.integral_fiber,patch,Profile.fiber_restrict _ _ e.meas,
    integral_indicator e.meas]

lemma second_patch (h : A.Clears F Y) :
    SecondRect (m.patch e Y) A.pr F.pr := by
  intro a y
  rw [patch_eq]; split
  · exact fun p q => (h _ (subset_closure q.ne') _ (subset_closure p.ne')).le
  · simp

lemma first_patch (h : A.Clears F Y.back) :
    FirstRect (m.patch e Y) F.pr A.pr := by
  intro a y
  rw [patch_eq]; split
  · intro p q
    have i : Y.back y⁻¹ = scale y * Y y := by rw [Light.back_apply,inv_inv]
    have hp : 0 < Y.back y⁻¹ := i.symm ▸ mul_pos (scale_pos _) p
    have t := h _ (subset_closure q.ne') _ (subset_closure hp.ne')
    rw [i,scale_mul,mul_comm (scale a),
      mul_div_mul_left _ _ (scale_pos y).ne',mul_inv_cancel_right] at t
    exact t.le
  · simp

lemma press_patch (hy : Y.Away) (h : A.Clears F Y) :
    ∃ u, Contact.Erodes (m.patch e A) u (m.patch e F) ∧
      u.fee (L.contact m.χ) = ENNReal.ofReal (m.site.depth Y) := by
  let D : Set L.Z := m.site.D
  refine ⟨Y.pr.restrict (s := D) m.site.D.isClosed'.measurableSet,?_,?_⟩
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
  · rw [← m.fee_depth hy]
    exact lintegral_congr_ae ((show ∀ᵐ y ∂(L.contact m.χ), y ∈ D from
      m.χ.good_contact.ae_mem).mono fun y d => congrArg ENNReal.ofReal (indicator_of_mem d _))

lemma Zoom.tendsto {m : Shoot L} {e : ℕ → Sector m.μ} (h : m.Zoom e)
    (F : Light L.K) :
    Tendsto (fun n => (m.patch (e n) F).mass / (e n).σ) atTop (𝓝 (m.site.toll F)) := by
  let g := F.pr.fiber m.χ
  rw [Site.toll,m.fee_vol]
  apply (tendsto_order.2 _)
  have bd (S : Set ℝ) (hS : S ∈ 𝓝 (g m.χ)) :
      ∀ᶠ n in atTop, ∀ x ∈ (e n).area, g x ∈ S := by
    apply Reel.choose_bound _ (fun n => m.sector_nonempty (e n))
    intro x hx
    obtain ⟨z,a,b⟩ := h.lift x hx
    have t := ((F.pr.fiber_smul_continuous m.χ F.continuous).tendsto _).comp a
    rw [one_smul] at t
    exact (t.congr fun n => congrArg g (b n).symm) hS
  have int := m.χ.integrable_fiber F.pr
  constructor
  · intro a ha
    obtain ⟨b,p,q⟩ := exists_between ha
    filter_upwards [bd _ (Ici_mem_nhds q)] with n hn
    rw [m.patch_mass]
    refine p.trans_le ((le_div_iff₀' (e n).pos).mpr ?_)
    have t : ∫ x in (e n).area, b ∂m.μ ≤ ∫ x in (e n).area, g x ∂m.μ :=
      setIntegral_mono_on (integrable_const b) int.restrict (e n).meas hn
    rwa [setIntegral_const,smul_eq_mul] at t
  · intro a ha
    obtain ⟨b,q,p⟩ := exists_between ha
    filter_upwards [bd _ (Iic_mem_nhds q)] with n hn
    rw [m.patch_mass]
    refine lt_of_le_of_lt ((div_le_iff₀' (e n).pos).mpr ?_) p
    have t : ∫ x in (e n).area, g x ∂m.μ ≤ ∫ x in (e n).area, b ∂m.μ :=
      setIntegral_mono_on int.restrict (integrable_const b) (e n).meas hn
    rwa [setIntegral_const,smul_eq_mul] at t

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
