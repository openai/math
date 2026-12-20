module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Gauges

/-!
# Common score

The unary gauges on events with localized readings are close to a
single Lipschitz, positively homogeneous score.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ} {S : FrameSet a I}

namespace Gauges.Sound

private def costs (g : Gauges S Z) (s : Z → ℍ) (R : ℝ) (v : QCol (Fin a)) : Set ℝ :=
  {c | ∃ (ρ : Setting Z) (J : Set S.Fine), g.Thick J ∧ ∃ x δ, 0 ≤ δ ∧
    (∀ l ∈ J, ‖S.read (ρ.val s) l x - v‖ ≤ δ) ∧ c = g.unary ρ J x + R * δ}

variable {g : Gauges S Z} {R : ℝ}
variable (hg : g.Sound s) (hR : g.FineBound s R)

include hg in
private lemma nonempty_costs (R) (v) : (costs g s R v).Nonempty := by
  exact ⟨_,.lhs,_,hg.full,0,‖v‖,norm_nonneg _, fun _ _ => by simp, rfl⟩

include hR

private lemma lower (v) : 0 ∈ lowerBounds (costs g s R v) := by
  rintro _ ⟨ρ,J,-,x,δ,hδ,-,rfl⟩
  exact add_nonneg (apply_nonneg _ _) (mul_nonneg hR.nonneg hδ)

private lemma upper {ρ : Setting Z} {J} (hJ : g.Thick J) {x v δ}
    (hδ : 0 ≤ δ) (h : ∀ l ∈ J, ‖S.read (ρ.val s) l x - v‖ ≤ δ) :
    sInf (costs g s R v) ≤ g.unary ρ J x + R * δ :=
  csInf_le ⟨_,lower hR v⟩ ⟨_,_,hJ,x,δ,hδ,h,rfl⟩

include hg

private lemma lip (v w : QCol (Fin a)) :
    sInf (costs g s R v) - sInf (costs g s R w) ≤ R * dist v w := by
  rw [sub_le_comm]
  refine le_csInf (hg.nonempty_costs _ _) ?_
  rintro _ ⟨ρ,J,hJ,x,δ,hδ,h,rfl⟩
  rw [sub_le_iff_le_add, add_assoc, ← mul_add]
  refine upper hR hJ (add_nonneg hδ dist_nonneg) fun l hl => ?_
  rw [← dist_eq_norm, dist_comm v]
  exact (dist_triangle _ w v).trans (add_le_add (by simpa [dist_eq_norm] using h l hl) le_rfl)

private lemma scale {r : ℝ} (hr : 0 < r) (v : QCol (Fin a)) :
    sInf (costs g s R (r • v)) ≤ r * sInf (costs g s R v) := by
  rw [← inv_mul_le_iff₀ hr]
  refine le_csInf (hg.nonempty_costs _ _) ?_
  rintro _ ⟨ρ,J,hJ,x,δ,hδ,h,rfl⟩
  rw [inv_mul_le_iff₀ hr, mul_add, mul_left_comm r R]
  rw [show r * g.unary ρ J x = g.unary ρ J (r • x) by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le]]
  refine upper hR hJ (mul_nonneg hr.le hδ) fun l hl => ?_
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (h l hl) hr.le

public lemma exists_score : ∃ σ, g.Score s R σ := by
  refine ⟨fun v => sInf (costs g s R v), ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.continuous (K := ⟨R,hR.nonneg⟩) (.of_dist_le_mul ?_)
    intro v w
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hg.lip hR v w, by rw [dist_comm]; exact hg.lip hR w v⟩
  · intro v
    exact le_csInf (hg.nonempty_costs _ v) fun _ h => lower hR v h
  · intro r hr v
    refine le_antisymm (hg.scale hR hr v) ?_
    have h := hg.scale hR (inv_pos.mpr hr) (r • v)
    rwa [inv_smul_smul₀ hr.ne', le_inv_mul_iff₀ hr] at h
  intro ρ J hJ x v δ hδ h
  refine abs_sub_le_iff.mpr ⟨?_, sub_le_iff_le_add'.mpr (upper hR hJ hδ h)⟩
  rw [sub_le_comm]
  refine le_csInf (hg.nonempty_costs _ v) ?_
  rintro _ ⟨τ,K,hK,y,δ',hδ',h',rfl⟩
  rw [sub_le_iff_le_add', add_left_comm, ← mul_add, add_comm (g.unary τ K y)]
  have z := map_add_le_add (g.pair ρ τ (J ×ˢ K)) (x,-y) (0,y)
  rw [Prod.mk_add_mk, add_zero, neg_add_cancel, hg.left ρ τ hJ hK,
    hg.right ρ τ hJ hK] at z
  refine z.trans (add_le_add (hR.bound _ _ hJ hK _ _ (add_nonneg hδ hδ') ?_) le_rfl)
  intro l hl k hk
  rw [map_neg, ← sub_eq_add_neg, ← sub_sub_sub_cancel_right _ _ v]
  exact (norm_sub_le ..).trans (add_le_add (h l hl) (h' k hk))

end Gauges.Sound
end OAI.NumberTheory.BSD.RADCOM.C12
