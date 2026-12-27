module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Rose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Restricted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Potential

/-! # Circle calibration at the Ports interface -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec _root_.CategoryTheory CategoryTheory Common

section Id

open Ports P3 Vol Depth Fold Dyad

/-- Torsion on lanes for the identity projector. -/
private lemma restricted_id (C : Context) {Q : Paired.Pair (EntCat (Ban ℂ C.R.P.up)) ℤ}
    (hq : P8.Retract.Input (𝟙 Q)) (ha : Acyclic (Relative.centerPair Q)) :
    Restricted (promote (dock C) Q) (fun _ => 𝟙 _) (τ (Relative.centerPair Q)) := by
  have L := P8.Retract.root hq
  rw [← L.center_id ha]
  exact RestrictedBridge.main C L (L.center_ac ha)

end Id

open Rose

public theorem roseImpl (B : Basin) :
    Ports.Rose (machine B) compass (B.degree (GS.Gm ℚ)) := by
  intro S hs
  have h := calibrated B hs
  have hv : Real.pi / 4 * ∏ p ∈ S, (1 - (ZMod.χ₄ p.val : ℝ) / p.val) = V S := by
    rw [V_eq]
    unfold euler
    push_cast
    rfl
  rw [hv]
  constructor
  · change Ports.Near _ (promote (dock B.toContext) (sheet B hs)).potential _
    rw [potential_eq _ _ h.series.strict]
    exact near_iff.mpr h.limit
  · rw [← h.torsion]
    have hq : P8.Retract.Input (𝟙 (sheet B hs)) :=
      P8.Retract.input_id B hs _
    exact restricted_id B.toContext hq h.acyclic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
