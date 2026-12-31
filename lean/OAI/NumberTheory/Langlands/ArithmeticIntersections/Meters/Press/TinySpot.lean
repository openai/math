module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.TinySky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatLook

/-!
# Canonical node samples and spot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith Measurements _root_.Filter _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]


namespace Press
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {p : E}
variable (d : Press B)

theorem spot_measurable {f : (B.prime p).Eval → ℝ} (hf : Continuous f) :
    Measurable[Tiny.mist (d.raw E).V (fun _ => d.c.drizzle p)] (fun e => f (d.spot e)) := by
  refine Tiny.mist_obs _ _ ?_ (.of_forall fun _ => d.c.pitch_measurable p hf)
  intro x
  refine ((hf.tendsto _).comp (d.spot_lim ((d.raw E).V.cls x))).congr' ?_
  exact (UFrame.Germ.rep_cls x).mono fun _ => congrArg (fun i : d.c.Sky p => f (d.c.harp i).pitch)

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
