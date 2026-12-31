module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Parrot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Drawing
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Beat

/-!
# Flying in a legacy estate

Apply the joint line of drums, and the beat for echoing payments,
to every trail of the arena. This yields beacon kites.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Hangar
open scoped Ac

private theorem alllegs
    {I : Type} {M : Machine I} {A B : Stamp M} {k : Kite M A B}
    {P Q : ∀ {x y}, Tape M x y → Prop}
    (h : k.Rig P) (g : ∀ {x y} {f : Tape M x y}, P f → Q f) :
    k.Rig Q :=
  ⟨g h.1,g h.2.1,g h.2.2.1,g h.2.2.2⟩

private theorem group
    {I : Type} {M : Machine I} {A B : Stamp M} {k : Kite M A B}
    {T : Type} {P : ∀ {x y}, Tape M x y → T → Prop}
    (h : ∀ t, k.Rig (fun f => P f t)) :
    k.Rig (fun f => ∀ t, P f t) :=
  ⟨fun t => (h t).1,fun t => (h t).2.1,fun t => (h t).2.2.1,fun t => (h t).2.2.2⟩

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g₀ : Foundry B S} {s : g₀.Shop}
variable {f : Face} {D ι : Type}
variable [AddCommGroup D] {a : Arena x t s U f D ι}

open Luft

abbrev runway (a : Arena x t s U f D ι) := line a.rd

abbrev Trail.harbor (c : a.Trail) :=
  ports a.rd c.raw

variable [VelocityKit.{0}]
variable (pod : m.toPodium.Charter s) (h : a.Estate) (c : a.Trail)
include h

lemma windSame :
    Align (x.cabin.constV I) a.old.st c.edict.st where
  bind := rfl
  kit := .of_forall fun j => congrArg Tray.kit (h.status.tray_ep (h.ok c.seen) j)
  unit := h.status.charge (h.ok c.seen)
  face := rfl
  pad := le_rfl
  gate u := u

include pod

lemma beat (i : I) (w) :
    Drum.Pulse (probe (c.twins i) w)
      (a.runway.trim i) (c.harbor.cuts i) (a.old.st.K i) :=
  pulse (c.twins i) w (a.r.tray i).kit
    (airy (a.rd.jD i) (((t.charter _ pod).key _).shiny.toReady)
      (h.status.sound i) rfl)
    (fun j => airy (c.raw.jA i j) (pod.key _).shiny.toReady
      ((h.ok c.seen).sound _) (h.status.tray_ep (h.ok c.seen) _))

variable {b d : Stamp a.engine} {u v : Batch a.engine.N} {f₀ : Tape a.engine u v}

section

variable {c}
variable {g : Tape c.engine (c.fledgling u) (c.fledgling v)}
variable (e : c.harbor.Companion a.old.st b d c.edict.st c.office.lamp f₀ g)
include e

lemma sings :
    ∀ᶠ i in U.f, ∀ w, (c.twins i).fleet.EchoM w (f₀.val i) (fun j => g.val ⟨i,j⟩) :=
  e.follows.mono (fun i hi w => hi _ (beat pod h c i w))

lemma visible (β : a.Ballot) :
    Hangar.Clear (a.edict β) (Hangar.steady f₀) :=
  (sings pod h e).mono (fun i hi _ => (hi (Cloud.normalize (a.H i))).clean)

lemma jumps {q z} (k : Draftable a.old.st z q) (l : b.Fits a.old.st q) (r : d.Fits a.old.st q) :
    c.Wingbeat (wing f₀ q) (wing g (c.fledgling q)) where
  echo := (sings pod h e).mono (fun i hi w _ _ => echo_wr (hi w) (q i))
  iso := (Tape.neutral_iff_air ..).mp (e.stable k l r)

end

open Kite Kite.Draw
variable [Trace] [Crosswind] [OpenWater]

public theorem ascent : a.Flies := by
  intro β r hr b d hab
  obtain ⟨x₁, l, k⟩ := hab.both
  have w : Line.Wind a.old.st b d r x₁ := ⟨hr,h.key.aboard.stock,l,k⟩
  have j := Luft.full a.v pod a.rd
  have n (c : a.Trail) := c.harbor.ride j w (windSame h c) (h.ep c).aboard
  refine ⟨a.runway.craft a.old.st b d r, ?_, ?_, ?_⟩
  · exact Luft.sepia (c := a.edict β) h.key.fluent l k (a.runway.coherent j w)
  · obtain ⟨c,-⟩ := h.toGround.has true (fun _ _ => (1 : ℤ_[p]ˣ))
    refine alllegs (n c) ?_
    rintro _ _ _ ⟨_,e⟩
    exact visible pod h e β
  · intro z q hz l r
    refine group (fun c => alllegs (n c) ?_)
    rintro _ _ _ ⟨_,e⟩
    exact ⟨_,jumps pod h e hz l r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
