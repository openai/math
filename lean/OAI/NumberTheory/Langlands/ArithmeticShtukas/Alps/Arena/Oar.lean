module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drum.Rotor

/-! EP pulse earnings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}

variable [VelocityKit.{0}]
namespace Arena

variable (a : Arena x t s U f D ι) [AddCommGroup D]

abbrev rotorFilm (e : Bool) (σ : x.Orbit) :=
  ((x.pose a.v (x.ep e σ)).reel a.j U a.rd).film

def Fires {Y} (pulse : Pulse a.engine Y) (fee) :=
  ∀ k : a.Trail, Drum.Fires a.office a.sleeve (a.rotorFilm k.e k.spin)
    pulse a.old.st a.j.factor a.old.head fee

variable {a}

theorem Fires.allows {Y} {pulse : Pulse a.engine Y} {fee}
    (h : a.Fires pulse fee)
    (ok : a.Ground) (valid : a.old.head.Valid a.old.st.F)
    (legal : ∀ᶠ i in U.f, (a.sleeve.ink i).Legal (Pulse.car pulse i (a.office.mask i)))
    (q) (eq : ∀ᶠ i in U.f, q i = Pulse.motion pulse i) :
    a.beta.allows fee q := by
  intro e σ
  obtain ⟨k,rfl,rfl⟩ := ok.has e σ
  have earned := (h k).earns legal (fun _ => (a.j.pos _).le)
    (fun i => ((k.twins i).fleet.D.socket (a.j.level i)).fit)
    (fun i => (k.twins i).fleet.D.rich (a.j.level i)) valid
  exact earned.congr (eq.mono fun _ => Eq.symm)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
