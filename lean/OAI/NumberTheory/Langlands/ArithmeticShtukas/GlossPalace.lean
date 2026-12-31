module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SuitableInk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.WithJointClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.LatticeModifications.Spine

/-!
# Deploying particular editions

See P4, start.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith Mixed BX Suite LatticeModifications
variable {F : Type} [Field F] [NumberField F]
variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]

/-- Install on any such joint choice; HEqs over the other equalities.
The ink compatibility here matters: we can thus prescribe it for
the mixers when extending the palace (watch/Olympus). -/
public theorem palace_inked (S : FieldSetup F)
    {B : Base} [B.Valid] {P C u} {D : Edition B P C u} {x : Raw B P}
    (hd : D.Valid) (hx : x.Valid) (hj : Marking.Joint (x.marking ⊔ editionMark D)) :
    ∃ (W : Palace S) (_ : W.Excellent) (d : Edition W.B W.P C u) (y : Raw W.B W.P),
      W.B = B ∧ W.P = P ∧ HEq d D ∧ HEq y x ∧
        W.f.house = d.physical ∧ (∀ p, W.center p = (y.archive p).central) ∧
        W.f.SuitableInk (y.marking ⊔ editionMark d) := by
  have := haveGroupingKit
  obtain ⟨_, f, hf, e, sound⟩ := Festival.withEdition hd hx hj
  let m := x.marking ⊔ editionMark D
  have ofe : f.SuitableInk m := by
    refine ⟨_, _, _, hx.spindle, hx.flow, hx.archive, x.flow_le.trans le_sup_left, ?_, sound,
      hj, hj.mono (sup_le (x.archive_le.trans le_sup_left) le_rfl)⟩
    change f.house.marking ≤ m
    rw [e]; exact le_sup_right.trans (le_sup_left.trans le_sup_right)
  let V : Vestibule S := ⟨B, P, _, _, f, fun p => (x.archive p).central⟩
  have : V.B.Valid := inferInstanceAs B.Valid
  -- Expose the vestibule of the resulting palace.
  obtain ⟨⟨⟨v, _, _⟩, _, _, _, _, _, _, _⟩, hv, h⟩ := V.extend hf
  change v = V at hv
  subst v
  exact ⟨_, h, D, x, rfl, rfl, HEq.rfl, HEq.rfl, e, fun _ => rfl, ofe⟩

/-- Thus `Tour.Valid.le_sat`: the saturation defining the mixer really includes
the raw generators from this marking, in this very deployment. -/
public theorem palace_tour {S : FieldSetup F} (W : Palace S) [W.Excellent]
    (m : Marking W.B) (hm : W.f.SuitableInk m) (p e) :
    letI := W.center p
    ((W.root p e).s.tour m).Valid := by
  let := W.center p
  have := Festival.voucherAPI
  have := W.headliner.lift
  obtain ⟨_, _, _, _, _, ar, _, hf, sound, joint, hj⟩ := hm
  exact (Festival.VoucherAPI.issue W.f _ (W.headliner.screen.reg (Set.mem_univ _))
    ar hf sound joint hj).1

end OAI.NumberTheory.Langlands.ArithmeticShtukas
