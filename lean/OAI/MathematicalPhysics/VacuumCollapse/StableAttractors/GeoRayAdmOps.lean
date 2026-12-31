module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Operations on admissible metrics

For applying the ray estimates with a transformed metric: matrix and
inverse bounds for time-preserving pullbacks, and scaling by a
unit-size conformal factor. Also compactness and stability.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {P : Gauge} {n : ℕ} {g : ℋ (Mat (n+1))}

namespace Gauge.Adm
open scoped Dominance EvRW

/-- Control after a time-preserving change of frame bounded in both directions. -/
lemma pull (h : P.Adm g) {A : ℋ (Mat (n+1))}
    (ha : Ev (A.det ≠ 0 ∧ A 0 = dtCov))
    (f : P.Dom A 1) (b : P.Dom A.inv 1) : P.Adm (g.pull A) := /-impl-/ by
  refine ⟨(ha.and h.temporal).mono (fun u => u.2.pull_time u.1.1 u.1.2), ?_⟩
  simp only [temporalSize, Mat.inv_pull]
  evrw [ha.mono fun u => Mat.lapse_pull_time g u.1 u.2]
  refine Dom.add ?_ h.lapse
  simpa only [mul_one] using (h.bd.pull f).norm.add (h.inv.pull b.tp).norm

/-- In particular, under a time-preserving chart with unit derivative bounds both ways. -/
lemma pull_jac (h : P.Adm g) {φ ψ : ℋ (X (n+1) → X (n+1))} {x : ℋ (X (n+1))}
    (a : P.Drift 1 φ x 1 1) (b : P.Drift 1 ψ (φ x) 1 1)
    (hl : Ev (Function.LeftInverse ψ φ)) (ht : Ev (∀ y, φ y 0 = y 0)) :
    P.Adm (g.pull (jac φ x)) := /-impl-/ by
  have left : Ev ((jac ψ (φ x)).mm (jac φ x) = Mat.one _) := by
    evt [hl, a.uc.diff le_rfl, b.uc.diff le_rfl] with l da db
    rw [← jac_comp db da, l.id, jac_id]
  let T := (Mat.clmEquiv (d := n+1) (e := n+1)).symm.toContinuousLinearMap
  refine h.pull ?_ ((a.d1_one le_rfl).clm T) ?_
  · evt [left, ht, a.uc.diff le_rfl] with m t d
    exact ⟨Mat.det_ne_of_left_inv m, jac_time_row d (.of_forall t)⟩
  · exact ((b.d1_one le_rfl).clm T).congr
      (left.mono fun m => (Mat.inv_eq_left_inv m).symm)

/-- Positive unit-size scaling preserves the gauge bounds. -/
lemma smul (h : P.Adm g) {c : ℋ ℝ} (pos : Ev (0 < c))
    (bd : P.Dom c 1) (lo : P.Dom (1 : ℋ ℝ) c) :
    P.Adm (c • g) := /-impl-/ by
  refine ⟨(h.temporal.and pos).mono (fun u => u.1.smul u.2), ?_⟩
  have sq : P.Dom (Real.sqrt c) 1 := by dominance only [bd, pos]
  have i : P.Dom c⁻¹ 1 := by dominance only [lo]
  simp only [temporalSize, Mat.inv_smul]
  evrw [pos.mono fun p => Mat.lapse_smul p g]
  simpa only [mul_one] using ((bd.smul h.bd).norm.add (i.smul h.inv).norm).add (sq.mul h.lapse)

end Gauge.Adm

/-- Temporal matrix sequences admissible in ordinary gauge admit temporal limits. -/
lemma exists_temporal_cv (ht : Ev (Temporal g)) (hs : ordinary.Dom (temporalSize g) 1) :
    ∃ g₀, Temporal g₀ ∧ Cv g g₀ := /-impl-/ by
  obtain ⟨C, hC⟩ := hs
  have hc : Ev (g ∈ {g : Mat (n+1) | Temporal g ∧ temporalSize g ≤ C}) := by
    evt [ht, hC] with t h
    exact ⟨t, (le_abs_self _).trans (by simpa using h)⟩
  obtain ⟨g₀, t, h⟩ := exists_cv_mem (isCompact_temporal n C) hc
  exact ⟨g₀, t.1, h⟩

/-- Conversely, symmetry and a temporal limit suffice. -/
lemma Cv.adm {g₀ : Mat (n+1)} (cv : Cv g g₀) (t : Temporal g₀) (sym : Ev g.Symm) :
    P.Adm g := /-impl-/
  ⟨sym.mp (cv.eventually t.eventually), (cv.post t.temporalSize_cont).dom.of_ordinary⟩

/-- Limits of ordinary-admissible sequences are temporal. -/
lemma Cv.temporal {g₀ : Mat (n+1)} (cv : Cv g g₀) (a : ordinary.Adm g) :
    Temporal g₀ := /-impl-/ by
  obtain ⟨_, t, c⟩ := exists_temporal_cv a.temporal a.size
  exact tendsto_nhds_unique c cv ▸ t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
