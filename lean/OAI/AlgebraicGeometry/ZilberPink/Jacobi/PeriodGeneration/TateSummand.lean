module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Purity

/-!
# Adding Tate

To certify the augmented panel, augment the representation by
the multiplier character.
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

variable {a} {H : Hall} {n : FI} {f : Pass H r.X.H} {V : Panel 2 H n}
open QGrp Purity Arith.Local

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] in
lemma tate_act (x : H.Mark) (b : ℤ) (u : HT) :
    (((Panel.tate 2 H b).fiber x).action u).val = hodgeChar (-b,-b) u • 1 :=
  MHS.step_action ..

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] in
lemma tate_tr (x y : H.Mark) (b : ℤ) (w) :
    dyad ((Panel.tate 2 H b).tr x y w) =
      GeneralLinearGroup.scalar Unit
        ((Units.map (stdEmbInt 2).toMonoidHom (H.chi 2 w)) ^ b) := by
  change GeneralLinearGroup.map _ (GeneralLinearGroup.map _
    (GeneralLinearGroup.scalar Unit (H.chi 2 w ^ b))) = _
  rw [GeneralLinearGroup.map_scalar,GeneralLinearGroup.map_scalar, ← map_zpow]
  rfl

-- As Domains.QTorus.ofChar (avoid importing for dependencies).
def line (sng : JacobiPresentation s J S B) : J.P.Rep Unit where
  hom := ((gl1.symm : ℂˣ ≃* GL Unit ℂ).toMonoidHom.comp sng.m).codRestrict _ (fun _ => trivial)
  regular := (regular_gl1_symm.comp sng.m_reg).subtype_mk _
  gal σ g := by
    refine Subtype.ext (Units.ext (Matrix.ext (fun _ _ => ?_)))
    change (sng.m (J.P.gal σ g)).val = _
    rw [sng.m_gal]
    rfl

def TateExtension.plus (D : TateExtension a f V) (ne : sng.n ≠ 1) :
    TateExtension (n := FI.of (n ⊕ Unit)) a f (V.sum (Panel.tate 2 H 1)) where
  R := (taut _).comp (D.R.join (line sng))
  faith _ _ e := D.faith <| Subtype.ext <|
    (Prod.mk.inj (glSum_injective (congrArg Subtype.val e))).1
  acts x u := by
    let z := a.f (f.lift x)
    change ((V.fiber x).sum _).action _ =
      glSum (D.R.rep _, gl1.symm (sng.m (J.h z u⁻¹)))
    rw [MHS.sum_action,D.acts,sng.m_h ne]
    refine congrArg glSum (Prod.ext rfl (Units.ext ?_))
    simp only [tate_act]
    ext ⟨⟩ ⟨⟩
    rw [gl1_symm_val]
    simp [hodgeChar]
  tr x y w := by
    change GeneralLinearGroup.map _ (glSum (V.tr x y w,_)) =
      glSum (D.R.rep _,gl1.symm (sng.m _))
    rw [map_glSum]
    refine congrArg glSum (Prod.ext (D.tr _ _ _) ?_)
    change dyad ((Panel.tate _ _ 1).tr _ _ w) = _
    rw [tate_tr,zpow_one,gl1_symm_eq_scalar,← f.chi_sendLift]
    exact congrArg _ (Units.ext (a.scale _ _ _ ne).symm)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
