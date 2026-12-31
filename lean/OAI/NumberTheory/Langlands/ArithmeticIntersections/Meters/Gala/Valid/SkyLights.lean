module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rounding.StackDefault

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights

/-!
# All weights directly in chamber lamps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

open Digit Physical


variable [CueAPI] [PacketAPI] [PeriodAPI] [Digit.RowAPI]

lemma Valid.lights (hg : g.Valid s T a) (hv : S.Domain V) :
    Lights S V := by
  intro w hw
  have := Rounding.stack
  let i : g.d.c.Sky p := Classical.ofNonempty
  let u : BX.Basis := Classical.ofNonempty
  let v : PosReal := ⟨w,hw⟩
  obtain ⟨n,eq⟩ := (Physical.primary u v).exists
  let P := Physical.panel (tuned u v) 1 v n
  have rd := hg.venue.booth.press.ready
  obtain ⟨c⟩ := CueAPI.cues rd hg.host hv n i
  let j := g.d.lit 0 n i
  have k : j.Shines := rd.shines ..
  have meter : (j.w.displayModel P j.k).Valid w := by
    rw [← show P.gain = w from eq]
    exact k.scans.display_valid P
  refine ⟨{ C := j.L.cat, T := j.S, pure := k.pure, convolution := k.conv,
            meter := _, valid := meter, g := c.gens, renders := c.renders _ _ _,
            joint := c.joint, gaussian := ?_ }⟩
  intro D _ X Y hx hy
  have z (U : DShell p D) : delta (P.factor * 0) U = U := by
    rw [mul_zero]
    exact (physical p D).delta_zero U

  rw [← z X,← z Y]
  exact k.scans.display_gauss P D (by rw [z]; exact stony_iff.mpr hx)
    (by rw [z]; exact stony_iff.mpr hy)

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

