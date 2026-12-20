module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave

/-!
# Packets with prescribed mixed entry and small cost parameters

One wave suffices. Its interval should be long and (for the small-comass
version) lie sufficiently far left. Here we can simply fix its right
endpoint.
-/

public section

open Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Wave

lemma support_profile_subset (w : Wave) (G : QGroup) :
    (w.profile G).support ⊆ Z.t ⁻¹' w.I :=
  fun _ hz => by_contra fun h => hz (w.profile_of_notMem h)

lemma exists_small_right (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ w : Wave, w.q = q ∧ w.b = 8 * ‖q‖ ∧ w.δ < ε ∧ w.mass < ε ∧ w.left = a := by
  let b := 8 * ‖q‖
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨L,hL⟩ := exists_gt
    (max 1 (max ((b/ε)^2) (2 * Real.exp (-a/2) * b / ε)))
  rw [max_lt_iff, max_lt_iff] at hL
  let w : Wave := ⟨q,b,a,a+L,le_rfl,by linarith⟩
  have hLpos : 0 < L := by linarith
  have hLw : w.L = L := by simp [Wave.L, w]
  refine ⟨w,rfl,rfl,?_,?_,rfl⟩
  · rw [δ, hLw, div_lt_iff₀ (Real.sqrt_pos.mpr hLpos)]
    exact (div_lt_iff₀' hε).mp (Real.lt_sqrt_of_sq_lt hL.2.1)
  · rw [mass, hLw, div_lt_iff₀ hLpos]
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀' hε).mp hL.2.2)
    exact mul_le_mul_of_nonneg_right (by
      change 2 * (Real.exp (-a/2) - _) ≤ _
      linarith [Real.exp_pos (-w.right/2)]) hb

lemma exists_small_left (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ w : Wave, w.q = q ∧ w.b = 8 * ‖q‖ ∧ w.δ < ε ∧ w.comass < ε ∧ w.right = a := by
  obtain ⟨w,hq,hb,hd,hm,ha⟩ := exists_small_right (star q) hε (-a)
  exact ⟨star w, by simp [hq,hb,hd,hm,ha]⟩

end Wave

namespace Packet

lemma exists_small_left (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Iio a := by
  obtain ⟨w,hq,hb,hd,hm,rfl⟩ := Wave.exists_small_left q hε a
  refine ⟨w.packet, ?_⟩
  simpa [hq,hb,hd,hm] using
    (w.support_profile_subset G).trans (preimage_mono Ioo_subset_Iio_self)

lemma exists_small_right (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.mass < ε ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Ioi a := by
  obtain ⟨w,hq,hb,hd,hm,rfl⟩ := Wave.exists_small_right q hε a
  refine ⟨w.packet, ?_⟩
  simpa [hq,hb,hd,hm] using
    (w.support_profile_subset G).trans (preimage_mono Ioo_subset_Ioi_self)

lemma exists_small (q : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε := by
  obtain ⟨w,hq,hb,hd,hm,_⟩ := Wave.exists_small_left q hε 0
  exact ⟨w.packet, by simp [hq,hb,hd,hm]⟩

lemma exists_small_disjoint (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε)
    (P : Profile G) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε ∧
      Disjoint (p.profile G).support P.support := by
  obtain ⟨a,ha⟩ := (P.isCompact_closure_support.image Z.continuous_t).bddBelow
  obtain ⟨p,hq,hb,hd,hm,hs⟩ := exists_small_left G q hε a
  exact ⟨p,hq,hb,hd,hm, disjoint_left.mpr fun z hz hz' =>
    not_lt_of_ge (ha ⟨z,subset_closure hz',rfl⟩) (hs hz)⟩

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
