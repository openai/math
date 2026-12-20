module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Cuts
public import OAI.NumberTheory.EllipticRank.Apex.Prism.API
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum
variable {γ : Type} {a : ℝ} {c w : Mom ι} {b : γ} {s t : Mom ι → ℝ}

lemma Spot.rect_good (ha : 0 < a) (h : ∀ p ∈ rect c w, a < p none)
    (cs : Continuous s) (ct : Continuous t) :
    Spot.Good ⟨rect c w,b,s,t⟩ := by
  refine ⟨rect_compact ..,?_,cs,ct⟩
  change Cell (interior (rect c w))
  rw [← inter_eq_self_of_subset_right (s := {p : Mom ι | a < p none})
    (show interior (rect c w) ⊆ _ from fun p hp => h p (interior_subset hp)),
    show interior (rect c w) = ⋂ k, {p | |p k - c k| < w k/2} by
      ext; simp [rect_interior]]
  exact (Cell.away ha).iInter fun k =>
    (Cell.away ha).ribbon (coord k) _ _ (fun hp => ha.asymm hp)

/-- Earn nearly density bound times volume. -/
lemma Spot.rect_money {R q : ℝ}
    (ha : 0 < a) (h : ∀ p ∈ rect c w, a < p none)
    (hw : ∀ k, 0 < w k)
    (hq : 0 < q) (hr : 0 < R) (hrad : ∀ p ∈ rect c w, radius p ≤ R) :
    Spot.Offers ⟨rect c w,b,s,t⟩ ((1-q) * dens ι R * ∏ k, w k) := by
  change _ < Λ (Space ι) (mom ι ⁻¹' interior (rect c w))
  rw [lambda_set isOpen_interior.measurableSet
    (fun hp => ha.asymm (h 0 (interior_subset hp)))]
  have cv : Convex ℝ (rect c w) := by
    rw [rect_Icc]
    exact convex_Icc _ _
  have d := dens_pos ι hr
  have v : 0 < ∏ k, w k := Finset.prod_pos fun _ _ => hw _
  calc
    _ < ENNReal.ofReal (dens ι R * ∏ k, w k) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos d v)).mpr
        (mul_lt_mul_of_pos_right ((mul_lt_iff_lt_one_left d).mpr (by linarith)) v)
    _ = ∫⁻ _ in interior (rect c w), ENNReal.ofReal (dens ι R) := by
      rw [setLIntegral_const, measure_interior_of_null_frontier (cv.addHaar_frontier _),
        ENNReal.ofReal_mul d.le, ← volume_rect c w (fun _ => (hw _).le),
        ofReal_measureReal (rect_compact c w).measure_lt_top.ne]
    _ ≤ _ := setLIntegral_mono' isOpen_interior.measurableSet fun p hp =>
      ENNReal.ofReal_le_ofReal (dens_antitone _
        ((ha.trans (h p (interior_subset hp))).trans_le
          ((le_abs_self _).trans (abs_le_radius p none)))
        (hrad p (interior_subset hp)))

end OAI.NumberTheory.EllipticRank.Apex
