module
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Hold
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Setlist
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material

/-!
# Local rays from physical material

Assembly of the calibrated crossing calculations with the ray palette
and anchor and model laws.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT C02 Enlarge
open OAI.NumberTheory.HeckeWeil.AR

variable [Records] [Material] [StrikeAPI] [DisplAPI.{1}] [ProductDisplAPI.{1}]

omit [Material] in
private lemma hold {F : NF} {M : Tape.WeightPlan} {S : Finset Nat.Primes}
    {C : ℝ} {τ : Type} {Δ : Stamp.Decor τ}
    (q : Setlist F M S C Δ) (a : q.Beat) :
    LongHold q.buoy (q.concert.U.meter q.grammar a) (q.rhythm.rate a.i) := by
  change AnchorLaws (W := (q.bell a).finalMeter) (Mark.lift (tapeRecode M))
    (q.buoy.atRoom (q.room a)) _
  rw [q.buoy_room]
  exact (q.bell a).hold

public theorem play : LocalRays where
  play c G g _ _ dir r :=
    let q : Setlist .. := ⟨c, G, g, dir, r⟩
    ⟨q.buoy, hold q, q.repertoire⟩

end OAI.NumberTheory.BSD.RADCOM.Rays
