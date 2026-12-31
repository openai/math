module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.KitSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.AtBase
public import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs

/-!
# Arithmetic check with BKF kit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep BKF _root_.Matrix

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) {K : Kit p I} (W : K.Wing)

def BKF.Kit.Wing.arcs : Arcs p I K.Pos where
  ρ := ρ
  D g := W.cocycle (pointGal p g)

variable [PeriodRings]

/-- Arithmetic requirements on the global representation, independent
of wing. Will verify on geometric representations of negative weight. -/
structure Flutters (X : FRep ℚ_[p] (AbsGal ℚ)) : Prop where
  deRham : (X.loc (pSpot p)).DRAdmissible (pointGal p)
  crisp : (X.loc (pSpot p)).DCrisFixed (pointGal p) = ⊥
  finite : FiniteDimensional ℚ_[p] (X.selmerOver p ∅)
  vanishes (v : FinPlace ℚ) : (X.loc v).h0 = 0

variable {b : ClosureHom ℚ ℚ_[p]}

omit [PeriodRings] in
lemma realizes_pRep {τ : Gp p →* Matrix I I ℤ_[p]}
    (hρ : ∀ g, ρ (b.galMap g) = τ g) :
    Realizes τ ((pRep ρ).galRes b) (pRepB ρ) := by
  intro g
  rw [← hρ]
  exact pRep_matrix ρ _

theorem BKF.Kit.Wing.arcs_on (h : Flutters (pRep ρ)) (hb : AtBase b)
    (hρ : ∀ g, ρ (b.galMap g) = K.ρ g)
    (r : W.Relevant) :
    (W.arcs ρ).On where
  finite := h.finite
  vanishes := h.vanishes
  columns t := by
    obtain ⟨e,he,hsel,hinj⟩ := r _ _ (realizes_pRep ρ hρ) (hb.fixed _ h.crisp)
    obtain ⟨y, hy, ysel, yker⟩ := hb.column _ _ (hsel t)
    refine ⟨y, fun g => ?_, ysel, fun hh => hinj ((yker hh).trans (map_zero _).symm)⟩
    rw [hy]
    have eq (x : pRep ρ) : (pRepB ρ).equivFun x = x := by
      change (Pi.basisFun _ _).equivFun _ = _
      simp
    exact (eq _).symm.trans (he _ _)

end OAI.NumberTheory.Langlands.BlochKato.TP
