module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze

/-!
# Mirrored pulse sponsorship
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Supply PIT
open scoped Ac

open Place

variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {x : Rise l y I}

namespace Arena
variable {D ι : Type} {a : Arena x t s U f D ι} {Y : I → Tokens}

namespace Trail

variable (k : a.Trail) (c : Pulse a.engine Y) (b : Pulse k.engine (Y ∘ Sigma.fst))

def PulseEcho : Prop :=
  ∀ᶠ i in U.f, (k.twins i).fleet.Echo (a.j.level i)
    (Pulse.car c i ()) (fun j => Pulse.car b ⟨i, j⟩ ())

def pulsePlay : k.Play (Pulse.motion c) where
  act i _ _ e := fun j => (Pulse.motion b ⟨i, j⟩).act () e

lemma pulse_mirror (h : k.PulseEcho c b) :
    (k.pulsePlay c b).Mirrors := by
  filter_upwards [h] with i echo
  intro v w _
  by_cases e : v 0 = w 0
  · simp only [pulsePlay, Hop.walk, Pulse.motion, dite_eq_left e]
    exact ((k.twins i).fleet.echo_id _ _).regrade _
  by_cases g : w 0 = true
  · simp only [pulsePlay, Hop.walk, Pulse.motion, dite_eq_right e, dite_eq_left g]
    exact echo.regrade _
  · simp only [pulsePlay, Hop.walk, Pulse.motion, dite_eq_right e, dite_eq_right g]
    exact (k.twins i).fleet.echo_zero ..

end Trail

variable [AddCommGroup D]

/-- For Pulse approval on D it suffices to echo just the issuing cars
with an approved pulse along each trail. -/
theorem Sponsor.pulses (sponsor : a.Sponsor)
    {c : Pulse a.engine Y} {fee} (old : a.old.Pulses U fee c)
    (echo : ∀ k : a.Trail, ∃ b, k.PulseEcho c b ∧
      k.edict.motion (x.repeatFee fee) (Pulse.motion b)) :
    (a.edict a.beta).Pulses U fee c := by
  have g : a.beta.allows fee (Pulse.motion c) := by
    refine sponsor.backs (fun k => ?_)
    obtain ⟨b, h, d⟩ := echo k
    exact ⟨k.pulsePlay c b, k.pulse_mirror _ _ h, d⟩
  exact fun q eq => ⟨old q eq, fun e σ => (g e σ).congr (eq.mono fun _ => Eq.symm)⟩

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
