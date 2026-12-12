module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingSeed
public import OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeDiscrepancy
import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingCorrection
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

/-- A seed with sufficiently strong parameters would violate the one-target
obstruction, via gluing. -/
public theorem noSeed_of_noJetAgreement (no : Obstruction.NoJetAgreement) : NoSeed := by
  rintro A c κ H hA hc _ hκ hH ⟨S⟩
  let B := exp^[9] (A + c)
  let K := exp^[21] B
  have towerEq : exp^[60] (A + c) = exp^[30] K := by
    rw [show 60 = 30 + (21 + 9) from rfl, Function.iterate_add_apply,
      Function.iterate_add_apply]
  rw [towerEq] at hκ hH
  have h : A ≤ A + c := le_add_of_nonneg_right (zero_le_one.trans hc)
  have e : exp (A + c) ≤ B := tower (by decide : 1 ≤ 9) _
  have hB : 10 ^ 10 ≤ B := ((hA.trans h).trans (le_exp _)).trans e
  have setup : Preparation.Setup A (exp^[3] A) κ H c B K := {
    hB := hB
    hK := (Real.exp_monotone.iterate 20) (show B ^ 3 ≤ exp B by scl only [hB])
    hH := hH
    hA := hA
    hD := le_rfl
    hκ := hκ
    sep := ((Real.exp_monotone.iterate 5) h).trans (tower (by decide : 5 ≤ 9) _)
    hc := hc
    hc' := by scl only [hA, hc, e]
  }
  obtain ⟨a⟩ := augment setup S
  obtain ⟨g⟩ := nonempty_jetAgreement setup.toScale a
  exact no g

end OAI.NumberTheory.EffectiveVojta.Jacobian
