module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.EngineAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Licensed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToMarket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.AsymBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Render
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch

/-!
# Licensing from clearing, transfer and sensor comparison certificates
-/


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open Regulator Wide Arith
open scoped PrimeCentral

variable [VerticalSystem] [TestAPI]

set_option backward.isDefEq.respectTransparency.types false in
private theorem licensed {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {N : Type} [Nontrivial N] {X : Roster B N} {S : Station X}
    {R : Regulator S.samples} [R.Law]
    (h : Clearing S R) (e : Engine R) : Licensed S R.market where
  dil x hx := (h.background x hx).dil
  compatible x y hZ hx hy hk :=
    let hl := h.link x y hZ hx hy hk
    ⟨hl.left.dil, hl.right.dil, fun E γ _ => hl.compare E γ⟩
  price := h.price
  widen := e.widen
  settle x _ he y t hx hle := {
    regular _ := Filter.Eventually.of_forall fun _ => by
      rw [← S.play_one]
      exact (h.background x hx).dil.regular zero_le_one
    asym _ := by
      apply asym_of_draw_shift
      rw [Account.standard_rate, ← S.render_shift]
      intro p
      apply h.settle y
      · exact IntegralAt.of_integral hx p
      have eq (c : ℝ) : X.generic.ofTrial ((x.shift c).paint 0) =
          (X.generic.ofTrial (x.paint 0)).shift c := by
        rw [Scene.ofTrial_eq,Scene.ofTrial_eq]
        exact X.generic.token_shift (x.paint 0).legal c
      rwa [eq,Probe.shift_le_iff,EReal.coe_neg,neg_neg]
  }

public theorem launch [ClearingTheorem] [Registrar] [EngineAPI] :
    LicenseTheorem where
  license S := by
    obtain ⟨R,hl,h⟩ := ClearingTheorem.clearing S
    have tr := Registrar.transfer h.toFundingRule
    have e : Engine R := EngineAPI.engine (X := S.framed) (R := R) tr
    exact ⟨_, e.law, licensed h e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
