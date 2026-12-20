module

public import OAI.NumberTheory.BSD.Curve
import OAI.NumberTheory.RankCircuits.EC.MetricExists

/-!
## The auxiliary elliptic curve

Our fixed M has equation y² = x³ − x. We choose periods in the
shape (τ,1) = (i,1), and trivial extra gauge in the theta model.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits.EC UpperHalfPlane

namespace OAI.NumberTheory.BSD
namespace AuxCurve

open Transcendence.MixedTate.Elliptic

private lemma g₃_I : (stdPair I).g₃ = 0 := by
  have h := (std_scale ModularGroup.S I).g₃
  have hs : ModularGroup.S • I = I := by
    ext
    rw [modular_S_smul]
    simp
  rw [hs, ModularGroup.denom_S, coe_I, show Complex.I ^ 6 = -1 by
    rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num] at h
  linear_combination h / 2

private lemma square_theta :
    ∃ T, Fits T (-1) 0 ∧ T.tau = I ∧ ∀ P Q, T.gauge P Q = 1 := by
  have h := disc_ne (stdPair I)
  have j : invariant (stdPair I).g₂ (stdPair I).g₃ = invariant 4 0 := by
    unfold invariant
    rw [div_eq_div_iff h (by norm_num [disc])]
    rw [g₃_I]
    unfold disc
    ring
  obtain ⟨s, hs, h₂, h₃⟩ := scale_of_invariant h (by norm_num [disc]) j
  let T : Theta := ⟨I, s, hs, default⟩
  refine ⟨T, ⟨?_, ?_⟩, rfl, fun _ _ => rfl⟩
  · rw [Theta.A, T.scale.g₂]
    change -((stdPair I).g₂ / s^4) / 4 = _
    rw [← h₂]
    norm_num
  · rw [Theta.B, T.scale.g₃]
    change -((stdPair I).g₃ / s^6) / 4 = _
    rw [← h₃]
    norm_num

private lemma square_geo :
    ∃ E : Geo, E.a = -1 ∧ E.b = 0 ∧ E.T.tau = I ∧ ∀ P Q, E.T.gauge P Q = 1 := by
  obtain ⟨T, fit, ht, hg⟩ := square_theta
  obtain ⟨E, h⟩ := fit.model.exists_geo
  exact ⟨E, by rw [h]; exact ⟨rfl, rfl, ht, hg⟩⟩

/-- Hidden body to limit reduction footprint. -/
public def raw : { E : Geo // E.a = -1 ∧ E.b = 0 ∧ E.T.tau = I ∧ ∀ P Q, E.T.gauge P Q = 1 } :=
  ⟨square_geo.choose, square_geo.choose_spec⟩

end AuxCurve

@[expose] public def auxCurve : Geo :=
  let E := AuxCurve.raw.val
  have ha : E.a = -1 := AuxCurve.raw.property.1
  have hb : E.b = 0 := AuxCurve.raw.property.2.1
  { E with
    a := -1
    b := 0
    g2 := by rw [← ha]; exact E.g2
    g3 := by rw [← hb]; exact E.g3
    disc := by decide
    coeff := by rw [← ha, ← hb]; exact E.coeff
    x_exact := by
      intro p e P hp h
      apply E.x_exact e P hp
      refine h.imp_left ?_
      unfold Model.Good
      rw [ha, hb]
      exact id
  }

public theorem auxCurve_a : auxCurve.a = -1 := rfl

public theorem auxCurve_b : auxCurve.b = 0 := rfl

public theorem auxCurve_tau : auxCurve.T.tau = I :=
  AuxCurve.raw.property.2.2.1

public theorem auxCurve_gauge (P Q : Pt) : auxCurve.T.gauge P Q = 1 :=
  AuxCurve.raw.property.2.2.2 P Q

end OAI.NumberTheory.BSD
