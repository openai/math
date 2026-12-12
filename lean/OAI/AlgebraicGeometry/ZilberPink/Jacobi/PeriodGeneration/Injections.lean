module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.BoundaryPeriods
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.TateLine
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Pullback

/-!
# The two injections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink AG PurePeriod Period
open scoped Matrix.Norms.Operator

variable [DomainLaws] [PureDomainLaws] [HodgeRealization]
  {s : System} {J : PointedDomain} {S B : Flank s}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
  {r : Scene E sng k} {c : IntegralCoordinates sng.toScore} {t : Tune r c}
  (a : BoundaryPeriods r c t)

open Purity Arith.Local

private lemma action (x u) :
    (a.V.fiber x).action u = c.T.rep (J.h (a.f x) u⁻¹) := by
  rw [a.fiber]
  exact sng.sound_action ..

lemma unit : ∃ f : (Panel.tate _ _ 0).Map a.V, f.Mono := by
  have := B.hp.lights.nonempty
  let q := (1 : Matrix B.P.n B.P.n r.X.A)
  refine inject _ _ _ c.unit_Q c.unit_ne (t.out *ᵥ q.vec) ?_ ?_ ?_
  · intro x y w
    rw [a.tr,c.fixed,zpow_zero,one_smul]
  · intro x u
    rw [action,c.fixed]
    simp [hodgeChar]
  · intro x
    have e : _ = _ := funext ((r.X.H.eval x).map_mulVec t.out q.vec)
    change _ ∘ _ = t.out.map (r.X.H.loc x) *ᵥ (q.map (r.X.H.eval x)).vec at e
    rw [show q = 1 from rfl,t.out_eq,Matrix.map_one _ (map_zero _) (map_one _)] at e
    rw [e,a.period,neg_zero,zpow_zero,one_smul]
    exact (songAt a x).unit_vector _ _ (good a x)

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] in
-- cf. Groups.RSys.Invariants.glTens_dual_vec (other order).
private lemma endvec {n : Type} [Fintype n] [DecidableEq n] (g : GL n ℂ)
    (A C : Matrix n n ℂ) (z : ℂ) (h : g.val * A * g⁻¹.val = z • C) :
    (glTens (g,glDual g)).val *ᵥ Aᵀ.vec = z • Cᵀ.vec := by
  rw [glTens_val,kronecker_mulVec_vec,glDual_val,
    ← transpose_mul,← transpose_mul,← mul_assoc,h]
  rfl

private lemma period (x) :
    c.N * (a.V.P x).val =
      tatePeriod • ((a.V.P x).val * t.residue.map (r.X.H.loc x)) := by
  rw [a.period,t.residue_eq]
  exact (songAt a x).pitch _ _ (good a x)

lemma encore (ne : sng.n ≠ 1) :
    ∃ f : (Panel.tate _ _ 1).Map (a.V.tensor a.V.dual), f.Mono := by
  refine inject _ _ c.Nᵀ.vec ?_ ?_ t.residueᵀ.vec ?_ ?_ ?_
  · intro σ h
    exact congrArg (fun A => Aᵀ.vec) (sng.flow_Q c.T σ h)
  · simpa using c.N_ne ne
  · intro x y w
    change (GeneralLinearGroup.map _ (glTens (a.V.tr _ _ w,glDual (a.V.tr x y w)))).val *ᵥ _ = _
    rw [map_glTens,map_glDual,zpow_one]
    apply endvec
    change (dyad _).val * _ * (dyad _)⁻¹.val = _
    rw [a.tr]
    have e := sng.flow_scale c.T (a.g x y w)
    rw [a.scale x y w ne] at e
    exact e
  · intro x u
    rw [Panel.tensor_toRail,Panel.dual_toRail,HodgeSystem.tensor_fiber,HodgeSystem.dual_fiber,
      MHS.tens_action,MHS.dual_action, action]
    apply endvec
    rw [RateQuotient.N,sng.flow_scale,sng.m_h ne]
    simp [hodgeChar]
  · intro x
    rw [Panel.tensor_P,Panel.dual_P]
    apply endvec _ (t.residue.map (r.X.H.loc x))
    rw [_root_.zpow_neg,zpow_one,eq_inv_smul_iff₀ tatePeriod_ne_zero, ← Matrix.smul_mul,
      ← period, mul_assoc,Units.mul_inv,mul_one]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
