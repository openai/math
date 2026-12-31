module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirCast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Spool.ReelLine

/-!
# Digit wave on a register
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit Filter

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {D : ALab finiteKit} {r : Range} {Z : Type}
variable (xs : List (Note p D Z r))
variable [VerticalSystem] {N : Type} [Nontrivial N]
variable (e : Epoch p N) (P : Spool)

def send (v : ℕ → Z) := P.reel D.lab (draft xs e v)

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {e}

def receive (w : Stand L e) (k : w.film.price.Recovery) (z) :=
  P.emit D.lab w k (draft xs e (fun _ => z))

variable [PacketAPI] [PeriodAPI] [PPower p D]

variable (e)
open Epoch
theorem moderate (hr : r.Octave p) : ∃ M, ∀ v,
    e.Tame norming (send xs e P v) ∧ ∃ d ≤ M,
      e.Curve norming (send xs e P v) e.blank d ∧
      e.Curve norming e.blank (send xs e P v) d := by
  obtain ⟨C,hC⟩ := mild xs e hr
  refine ⟨P.rate*C,fun v => ?_⟩
  obtain ⟨x,d,u,a,b⟩ := hC v
  rw [← P.blank_reel D.lab]
  exact ⟨P.tame_reel D.lab x,_,mul_le_mul_of_nonneg_left u P.nonneg,
    P.curve_reel _ a,P.curve_reel _ b⟩

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
