module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

-- internal

/-!
# Equation in the cap-only case

Repeated feedback with only cap channels: frozen data differ from
the base data only by a force; same for variations. Identities on
the reduced residual and its linearization. In particular in
`linF`, all nonlocality in the perturbation field `u` is isolated
in the cap term. (The other coefficient still has the data frozen
at `g`, of course.)
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly

set_option autoImplicit false

open ER
variable {s : Settings} (h : CapOnly s) (t P : ℝ)

include h

local notation "L" => (s.repeated t P)

theorem ia : (L).ia = 0 := by
  unfold Settings.repeated
  simp only [Settings.auxCh, h.gauge, h.scale, List.map_nil]
  rfl

theorem ic : (L).ic = 0 := by
  change responseRep t P s.constraint = 0
  rw [h.constraint]
  rfl

variable (g u : TenF) (x : X 4)

theorem freeze : ((L).freeze g) =
    { s.base with f := s.base.f + (L).cap g } := by
  unfold Law.freeze Law.pre
  rw [h.ia, h.ic]
  have he : (L).ilog = 0 := rfl
  simp only [he, Pi.zero_apply, mul_zero, Real.exp_zero, mul_one, add_zero, sub_zero]
  rfl

theorem varFreeze : ((L).varFreeze g u) =
    { (0 : Frozen) with f := (L).cap u } := by
  unfold Law.varFreeze Law.varPre
  rw [h.ia, h.ic]
  have he : (L).ilog = 0 := rfl
  simp only [he, Pi.zero_apply, mul_zero, sub_zero]
  rfl

theorem F :
    (L).F g x = s.base.F g x - accel (g x) ((L).cap g x) := /-impl-/ by
  unfold Law.F Frozen.F
  rw [h.freeze]
  dsimp only [Pi.add_apply]
  rw [Raw.reduced_add_f, smul_add, smul_smul]
  unfold accel normalizer Raw.stressToF
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem linF :
    (L).linF g u x = ((L).freeze g).linF g u x - accel (g x) ((L).cap u x) := /-impl-/ by
  have he : ((L).varFreeze g u).input u x =
      (0 : Frozen).input u x + Inp.mk 0 0 0 (Data.mk 0 0 0 ((L).cap u x)) := by
    rw [h.varFreeze]
    funext i
    cases i with
    | data i =>
      cases i with
      | f _ => exact (zero_add _).symm
      | _ => exact (add_zero _).symm
    | _ => exact (add_zero _).symm
  unfold Law.linF Frozen.linF Frozen.varF
  dsimp only
  rw [he, (Inp.linF_linear ..).map_add, Inp.linF_f]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly
