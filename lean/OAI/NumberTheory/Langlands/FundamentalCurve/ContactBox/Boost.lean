module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Site
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Kernels
import OAI.NumberTheory.Langlands.Profile.Continuous
import Mathlib.Topology.TietzeExtension

/-!
# Choosing the slit height to contain a box
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter Function Set _root_.MeasureTheory _root_.Topology TimeGroup

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]

namespace Light

variable (F : Light K) {c : ℝ}

/-- Vertical scaling (clipped to nonnegative multiplier). -/
def boost (c : ℝ) : Light K :=
  ⟨c.toNNReal • F.pr, continuous_const.mul F.continuous⟩

lemma boost_apply' (c) (z) : F.boost c z = max c 0 * F z := by
  rw [← Real.coe_toNNReal']; rfl

lemma boost_apply (h : 0 ≤ c) (z) : F.boost c z = c * F z := by
  rw [boost_apply',max_eq_left h]

lemma boost_tsupport (c) : tsupport (F.boost c) ⊆ tsupport F :=
  closure_mono (fun z hz => right_ne_zero_of_mul (by rwa [← F.boost_apply' c]))

lemma boost_mono : Monotone F.boost := fun a b h z => by
  change F.boost a z ≤ F.boost b z
  rw [boost_apply',boost_apply']
  exact mul_le_mul_of_nonneg_right (max_le_max h le_rfl) (F.nonneg z)

lemma boost_nat (n : ℕ) : F.boost n = n • F := by
  ext; rw [boost_apply _ (by positivity),nsmul_apply]

lemma boost_back [Group K] [IsTopologicalGroup K] [BorelSpace K] (c) :
    (F.boost c).back = F.back.boost c := by
  ext; rw [back_apply,boost_apply',boost_apply',back_apply]; ring

end Light

namespace Site

variable [Group K] (S : Site K)

lemma toll_boost (F : Light K) {c : ℝ} (h : 0 ≤ c) :
    S.toll (F.boost c) = c * S.toll F := by
  simp_rw [toll,Light.boost_apply _ h,integral_const_mul]

variable [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [SecondCountableTopology K]

def Standard : Prop := ∀ F : Light K, S.toll F = ∫ z : S.D, F z ∂beta _

namespace Standard

variable {S} (h : S.Standard) {F : Light K}
include h

lemma back (F : Light K) : S.toll F.back = ∫ z : S.D, scale z.val * F z ∂beta _ := by
  rw [h]
  simp_rw [Light.back_apply]
  exact integral_inv_eq_self (fun z : S.D => scale z.val * F z) _

lemma toll_pos (hp : ∃ z : S.D, 0 < F z) : 0 < S.toll F := by
  obtain ⟨z,hz⟩ := hp
  rw [h]
  exact integral_pos_of_integrable_nonneg_nonzero (by fun_prop)
    (by simpa using F.pr.integrable_coset S.D 1) (fun _ => F.nonneg _) (x := z) hz.ne'

lemma back_pos (hp : 0 < S.toll F) : 0 < S.toll F.back := by
  obtain ⟨z,hz⟩ : ∃ z : S.D, 0 < F z := by
    by_contra! hn
    exact hp.not_ge ((h F).le.trans (integral_nonpos hn))
  refine h.toll_pos ⟨z⁻¹,?_⟩
  change 0 < F.back z.val⁻¹
  rw [Light.back_apply,inv_inv]
  exact mul_pos (scale_pos _) hz

variable [T2Space K]

private lemma bump (V : Set (TimeGroup K)) (hv : V ∈ 𝓝 1) :
    ∃ Y : Light K, tsupport Y ⊆ V ∧ S.toll Y.back = 1 := by
  obtain ⟨v,hv,o,one⟩ := mem_nhds_iff.mp hv
  obtain ⟨f,hc,hf,_,e⟩ := Profile.exists_bump isCompact_singleton o
    (singleton_subset_iff.mpr one) 1
  let G : Light K := ⟨f,hc⟩
  have hp : 0 < S.toll G.back :=
    h.back_pos (h.toll_pos ⟨1, show 0 < f 1 by rw [e 1 rfl]; simp⟩)
  exact ⟨G.boost (S.toll G.back)⁻¹, (G.boost_tsupport _).trans (hf.trans hv), by
    rw [Light.boost_back,toll_boost _ _ (by positivity),inv_mul_cancel₀ hp.ne']⟩

lemma exists_clearance (hp : 0 < S.toll F) {r : ℝ} (hr : (S.toll F)⁻¹ < r) :
    ∃ C, (0 : ℝ) < C ∧ ∀ s t : ℝ, 0 < s → 0 < t →
      ∃ A Y : Light K, s < S.toll A ∧ t ≤ S.toll Y.back ∧
        A.Clears (F.boost (r*s + C*t)) Y := by
  have rp := (inv_pos.mpr hp).trans hr
  obtain ⟨G,hG,under⟩ : ∃ G : Light K, 1 < S.toll G ∧ G.Under (F.boost r) := by
    have p : 1 < S.toll (F.boost r) := by
      rwa [toll_boost _ _ rp.le,← div_lt_iff₀ hp,one_div]
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < S.toll ((F.boost r).trim t) :=
      (Light.integral_trim (S.vol_int _)).eventually (lt_mem_nhds p)
    obtain ⟨t,pt,ht⟩ := (ev.and eventually_mem_nhdsWithin).exists
    exact ⟨_,pt,(F.boost r).trim_under ht⟩
  have ev : ∀ᶠ b in 𝓝 1, ∀ a ∈ tsupport G, G a < r * F (a*b) := by
    apply tube G.compact (p := fun b a => G a < r * F (a*b))
       (isOpen_lt (by fun_prop) (by fun_prop))
    simpa only [Light.Under,mul_one,← Light.boost_apply _ rp.le] using under
  obtain ⟨Y,hY,y⟩ := h.bump _ ev
  let P := (tsupport G) ×ˢ (tsupport Y)
  have pos (p) (hp : p ∈ P) : 0 < F (p.1*p.2) :=
    (mul_pos_iff_of_pos_left rp).mp ((G.nonneg p.1).trans_lt (hY hp.2 p.1 hp.1))
  have hc : ContinuousOn (fun p => Y p.2 / scale p.1 / F (p.1*p.2)) P :=
    ((by fun_prop : ContinuousOn (fun p => Y p.2) P).div
      (by fun_prop) (fun _ _ => (scale_pos _).ne')).div
      (by fun_prop) (fun p hp => (pos p hp).ne')
  obtain ⟨C,hC⟩ := (G.compact.prod Y.compact).exists_bound_of_continuousOn hc
  let D := max C 1
  have dp : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨D,dp,fun s t hs ht => ⟨G.boost s,Y.boost t,
    by rw [toll_boost _ _ hs.le]; exact lt_mul_of_one_lt_right hs hG,
    by rw [Light.boost_back,toll_boost _ _ ht.le,y,mul_one],?_⟩⟩
  intro a ha b hb
  have hP : (a,b) ∈ P := ⟨G.boost_tsupport s ha, Y.boost_tsupport t hb⟩
  have bnd : Y b / scale a ≤ D * F (a*b) :=
    (div_le_iff₀ (pos _ hP)).mp ((le_trans (le_abs_self _) (hC _ hP)).trans (le_max_left ..))
  rw [G.boost_apply hs.le, Y.boost_apply ht.le, F.boost_apply (by positivity),
    mul_div_assoc, show (r*s + D*t)*F (a*b) = s*(r * F (a*b)) + t*(D * F (a*b)) by ring]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hY hP.2 a hP.1) hs)
    (mul_le_mul_of_nonneg_left bnd ht.le)

end Standard

/-- Thus the chart results about restrictions of Lights cover all
continuous compactly supported nonnegative functions on D. -/
lemma extend [T2Space K] {f : S.D → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) :
    ∃ F : Light K, ∀ z : S.D, F z = f z := by
  obtain ⟨g,e⟩ := (ContinuousMap.mk f hf).exists_restrict_eq S.D.isClosed'
  obtain ⟨b,hb,_,_,one⟩ := Profile.exists_bump
    (hc.image continuous_subtype_val) isOpen_univ (subset_univ _) 1
  let w := fun z => b z * max (g z) 0
  have hw : Continuous w := hb.mul (by fun_prop)
  have hwc : HasCompactSupport w := b.hasCompactSupport.mul_right
  refine ⟨⟨⟨w,.of_continuous hw hwc,fun z => mul_nonneg (b.nonneg z) (le_max_right ..)⟩,hw⟩,?_⟩
  intro z
  change b z * max (g z) 0 = _
  rw [show g z = f z from DFunLike.congr_fun e z, max_eq_left (hp z)]
  by_cases hz : f z = 0
  · rw [hz,mul_zero]
  · rw [one z ⟨z,subset_tsupport _ hz,rfl⟩]; simp

end Site

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
