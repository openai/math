module

public import OAI.NumberTheory.BSD.AG.Metric.TurnPt
public import OAI.NumberTheory.BSD.AuxCurve
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
## The Gaussian unit in square torus coordinates
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits RankCircuits.EC ShaFiniteness
open Transcendence.MixedTate.Elliptic

@[simp] public lemma turnPt_eq_zero (P : Pt) : turnPt P = 0 ↔ P = 0 := by
  rw [← norm_eq_zero, norm_turnPt, norm_eq_zero]

open UpperHalfPlane in
private lemma scaleI :
    LatticeScale (stdPair I) (stdPair I) Complex.I := by
  have h := std_scale ModularGroup.S I
  have hs : ModularGroup.S • I = I := by
    ext
    rw [modular_S_smul]
    simp
  rwa [hs, ModularGroup.denom_S, coe_I] at h

private lemma coord (z : Z) :
    auxCurve.T.coord (Z.mk (-Z.v z) (Z.u z)) = Complex.I * auxCurve.T.coord z := by
  simp [Theta.coord_def, auxCurve_tau]
  linear_combination -(Z.v z : ℂ) * Complex.I_sq

public lemma x_turnPt (P : Pt) : auxCurve.T.x (turnPt P) = -auxCurve.T.x P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  rw [turnPt_pr, Theta.x_coord, Theta.x_coord, coord, auxCurve_tau, scaleI.X, Complex.I_sq]
  ring

public lemma y_turnPt (P : Pt) : auxCurve.T.y (turnPt P) = Complex.I * auxCurve.T.y P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  rw [turnPt_pr, Theta.y_coord, Theta.y_coord, coord, auxCurve_tau, scaleI.Y,
    pow_succ Complex.I 2, Complex.I_sq, div_eq_mul_inv _ (-1 * Complex.I)]
  simp; ring

public lemma auto_turnPt {g : AutC} (h : g Complex.I = Complex.I) (P : Pt) :
    auxCurve.auto g (turnPt P) = turnPt (auxCurve.auto g P) := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  apply auxCurve.T.xy_inj <;> simp [hne, x_turnPt, y_turnPt, h]

public lemma auto_turnPt_neg {g : AutC} (h : g Complex.I = -Complex.I) (P : Pt) :
    auxCurve.auto g (turnPt P) = -turnPt (auxCurve.auto g P) := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  apply auxCurve.T.xy_inj <;> simp [hne, x_turnPt, y_turnPt, h]

public lemma turnPt_defined {F : Amb} (h : Complex.I ∈ F) {P : Pt} (hP : P ∈ Defined auxCurve F) :
    turnPt P ∈ Defined auxCurve F := by
  rw [mem_defined] at hP ⊢
  rw [x_turnPt, y_turnPt]
  exact ⟨F.neg_mem hP.1, F.mul_mem h hP.2⟩

end OAI.NumberTheory.BSD
