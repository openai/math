module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Beacon
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PassiveSeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-!
# Sending out the sensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable [Arith.HaveSun] [E.R.Full] {s : Mixed.Spindle E.R} {N : Sky finiteKit E.R}
variable (g : GLift N) (W : World C k B E r ⟨s,g.regs 1⟩) [HaveMarker]
variable {Y Z : ALab finiteKit}

attribute [local instance] World.good

open Meters
variable (H : Heat W.Ext) {T : PlaceTower} (M : Sky.Screen E N (Physical.script T))

open Passive

def squad (ℓ : Nat.Primes) (L : ℝ) : W.Fleet H :=
  fun p Y => W.file H p (decal g W p)
    (sensor (Physical.model (M.prime p)) ℓ k (dial C p L) Y)

variable {g W H M} {L : ℝ} [g.Good] [StabilizeAPI]
variable (hl : W.Lit g H)
include hl

theorem reads_squad (p : Nat.Primes) (y : Mark.Place Y.lab) (z : Mark.Place Z.lab)
    (d : Disjoint y.wires z.wires) :
    ((W.atmosphere H p).eval y (squad g W H M ℓ L p Y)).ref.pt =
      (W.marker.land (y.prod z d)).sys _
        (W.mega.m.loc rfl (seat g M p ℓ k (dial C p L) Y Z)) :=
  file_padded (decal_OK p hl) y z d _

variable [EmHeatTheorem] [SensorAPI] [Digit.API]

theorem ok_squad (hm : M.Valid Set.univ Physical.rate 1)
    (hk : 0 < k) (hL : 0 < L) (p : Nat.Primes) :
    FamilyOK p ℓ k (L / airFactor C) (squad g W H M ℓ L p) := by
  have : N.Blue := g.blue
  have valid := Physical.valid (hm.good_prime (Set.mem_univ p)) one_pos (hm.rate_loc _)
  have ok := SensorAPI.ok (ℓ := ℓ.val) _ valid hk (dial_pos (C := C) hL p)
  have e := (file_resound (decal_OK p hl)).family_ok ok
  rw [show (atmosphereScale p : ℝ) * dial C p L = L / airFactor C by
    unfold dial
    change (logPrime p)⁻¹ * _ = _
    rw [mul_comm _ (logPrime p),inv_mul_cancel_left₀ (logPrime_pos p).ne']] at e
  exact e

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
