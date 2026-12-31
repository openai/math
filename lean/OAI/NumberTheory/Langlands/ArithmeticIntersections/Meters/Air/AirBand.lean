module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirInfo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirWave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintChorus

/-!
# Steady states
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit BLine Filter
open scoped Topology

variable {p : Nat.Primes} {D : ALab finiteKit} {r : Range}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable (xs : List (Note p D (Tilt p (Cp p)) r))

variable [VerticalSystem] {N : Type} [Nontrivial N]
variable (e : Epoch p N) (P : Spool) (hv : V ⊆ S.region)

structure Moves (S : Study Gr) (V : Set (BLine Gr)) : Prop where
  octave : r.Octave p
  reg : ∀ x ∈ xs, Analytic S V x
  cost : ∃ b, ∀ z, (physical p D).cost (lattice xs z) = b

open Epoch VerticalSystem Glint Cuts

omit [VerticalSystem] [Nontrivial N] in
private lemma reel_same (X : Lab finiteKit) (a b : e.Clip (fun _ => X))
    (s) (h : a s = b s) :
    P.reel X a s = P.reel X b s := by
  unfold Spool.reel
  rw [belt_eq,belt_eq,h]

lemma tune (v : ℕ → Gr) (s) : send xs e P v s = send xs e P (fun _ => v s) s := by
  apply reel_same
  have d w : draft xs e w s = (e.c s).packet e.ap 0 (packet xs (w s)) := rfl
  rw [d,d]

include hv
lemma still [TestAPI] (h : Moves xs S V) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, send xs e P (fun _ => y) = send xs e P (fun _ => z) := by
  filter_upwards [packet_quiet (N := N) xs h.reg hv hz] with y hy
  exact congrArg (P.reel D.lab) (funext fun _ => hy _ _)

variable [PacketAPI] [PeriodAPI] [PPower p D] [ObserveAPI] [Literal.Helpers]

lemma band (h : Moves xs S V) (s) {R} (k : Compatible (e.c s) R) :
    Band R S V (fun z => send xs e P (fun _ => z) s) := by
  obtain ⟨b,hb⟩ := h.cost
  have paid z : Paid (e.c s) ((e.c s).packet e.ap 0 (packet xs z)) b := by
    rw [← hb z]
    exact packet_paid _ _ (valid xs h.octave z) ((window xs).choose_spec z)
  unfold send Spool.reel belt
  refine Band.pull ?_ k.law _
  refine bandCrowd k.law fun _ => bandCrowd k.law fun _ => ?_
  exact ⟨info e.ap hv k xs h.reg,fun z => (paid z).clear,
    fun z => (paid z).price.trans (paid 0).price.symm⟩

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
