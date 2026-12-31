module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeTone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlowProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story.Cube.Recode

/-!
# Order-one and box atoms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]
variable [VerticalSystem] [TestAPI] [Pricing]
variable (e : Epoch p N)

theorem reading (x : Reading) (ι : ℕ → x.F →+* Cp p) :
    Tone e (fun s => x.radio (ι s)) x.a x.b 1 :=
  tone e (x.beam .sharp ι)

open Story _root_.NumberField Module

variable {J : Type} [Fintype J]
variable {E : Finset Nat.Primes}
variable (x : Cube) (ι : ℕ → x.F →+* Cp p)
variable (hx : x.Valid E) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ E)
include hx hp

theorem box : Tone e (fun s => x.radio (ι s)) x.a x.b x.q :=
  tone e (x.beam ι hx hp)

theorem box_basis (b : Basis J ℤ (𝓞 x.F)) :
    Tone e (fun s => x.relay b (ι s)) x.a x.b x.q :=
  tone e ({x.beam ι hx hp with
    read := fun s => x.relay b (ι s)
    wt := fun _ => rfl
    ok := fun _ => x.relay_ok _ _
    valid := fun _ => x.board_ok b _ hx.a_pos (hx.dvd _ hp)} : Beam p x.lab Unit)

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
