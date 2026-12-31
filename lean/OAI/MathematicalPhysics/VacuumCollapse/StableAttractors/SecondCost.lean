module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport

-- internal

/-!
# Testing global costs

Shared for profile changes, in particular in the foundry and the remote corrections.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
  {k m : ℕ} {f : ℋ (E → F)} {r : ℋ ℝ}

/-- Check uniform bounds by probing the support. -/
lemma Ev.cBd (h : ∀ x : ℋ E, Ev (CAt k f x)) (hr : Ev (0 ≤ r))
    (hb : ∀ w : List ι, w.length ≤ k → ∀ x : ℋ E, Ev (x ∈ tsupport f) →
      Ev (‖pds w f x‖ ≤ r)) : Ev (CBd k f r) := /-impl-/ by
  have hg : Ev (∀ x, CAt k f x) := Ev.forall_iff.mpr h
  have : Ev (∀ w : List ι, w.length ≤ k → ∀ x ∈ tsupport f, ‖pds w f x‖ ≤ r) :=
    Ev.forall_words (fun w hw => Ev.forall_imp.mpr (hb w hw))
  evt [hg, hr, this] with hg hr hb
  refine ⟨contDiff_iff_contDiffAt.mpr hg, fun w hw x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hb w hw x hx
  · rwa [pds_eq_zero_of_notMem_tsupport w hx, norm_zero]

/-- At carrier K, amplitude K^(-m): cheap in every order below m. -/
lemma CBd.tender {K : Scale}
    (hc : ∀ y : ℋ E, K.g.Sym ⊤ f y (fun _ => K.val) ((K.val^m)⁻¹)) (hl : k < m) :
    ∃ r : ℋ ℝ, Cv r (0 : ℝ) ∧ Ev (CBd k f r) := /-impl-/ by
  refine ⟨K.val ^ (-0.5 : ℝ), (K.pow_mag _).bd.cv_of_neg (by norm_num), ?_⟩
  refine Ev.cBd (fun y => (hc y).uc k le_top) (.all (Real.rpow_nonneg K.pos.le _)) ?_
  intro w hw y _
  have hb := (hc y).bound w le_top
  simp only [List.map_const', List.prod_replicate] at hb
  dominance only [hb, hw, hl]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
