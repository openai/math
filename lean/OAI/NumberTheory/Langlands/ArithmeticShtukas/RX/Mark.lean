module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
public import OAI.NumberTheory.Langlands.Cabin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Arm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Order

/-!
One-angle marks and the readings at which we test them. A menu arm here
always refines to a particular cabin; its validity is insensitive to
unseen points of that cabin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open Filter Display

/-- Marked end and width at one angle. -/
structure Mark (p : Nat.Primes) where
  a : Band (chart p)
  z : a.End
  w : {x : ℝ // 0 < x}
  h : ℝ

variable {p : Nat.Primes} (n : Mark p)

/-- A point at this end, allowing spin. -/
def Mark.Orbit (x : n.a.End) : Prop :=
  ∃ g, (chart p).rot g n.z.1 = x.1

lemma Mark.orbit_self : n.Orbit n.z :=
  ⟨1, (chart p).rot_one _⟩

lemma Mark.orbit_rotate {I} (x : n.a.Ends I) (g) (i) (h : n.Orbit (x i)) :
    n.Orbit (n.a.rotate x g i) := by
  rcases h with ⟨t, ht⟩
  exact ⟨g i * t, by rw [DiskChart.rot_mul, ht]; rfl⟩

variable [Serre.Available.{0}] [Brew]
variable {L : Type} {B : Cloud} {V : UFrame L}
variable (S : Slots B (chart p) V)

/-- Core reading is from an endpoint (not a slot). -/
def Endpoint {S : Slots B (chart p) V} {a : Band (chart p)} {I} {U : UFrame I}
    (b : Arm S a U) : Prop := ∃ z, b = .ep z

/-- Allowed readings: cabin-almost always over the given end; for a slot,
thickness at most `h` cabin-almost always too. -/
structure Mark.Allows {S : Slots B (chart p) V} {I} {U : UFrame I}
    (b : Arm S n.a U) : Prop where
  orbit : ∀ᶠ i in U.f, n.Orbit (b.z i)
  cap : ¬ Endpoint b → ∀ᶠ i in U.f, b.t i ≤ n.h

lemma Mark.allows_ep {I} {U : UFrame I} (x : n.a.Ends I)
    (h : ∀ᶠ i in U.f, n.Orbit (x i)) :
    n.Allows (Arm.ep (S := S) (U := U) x) where
  orbit := h
  cap ne := (ne ⟨_,rfl⟩).elim

/-- A particular allowed reading. -/
structure Look (S : Slots B (chart p) V) (n : Mark p) where
  cabin : Cabin
  arm : Arm S n.a cabin.V
  allowed : n.Allows arm

namespace Look

variable {S n}

abbrev End (b : Look S n) : Prop := Endpoint b.arm

lemma exists_end (C : Cabin) : ∃ b : Look S n, b.End ∧ b.cabin = C :=
  ⟨⟨C, .ep (fun _ => n.z), n.allows_ep S _ (Eventually.of_forall (fun _ => n.orbit_self))⟩,
    ⟨_,rfl⟩, rfl⟩

instance : Nonempty {b : Look S n // b.End} := by
  obtain ⟨b,e,_⟩ := exists_end (S := S) (n := n) Classical.ofNonempty
  exact ⟨⟨b,e⟩⟩

instance : Nonempty (Look S n) := by
  obtain ⟨b,_,_⟩ := exists_end (S := S) (n := n) Classical.ofNonempty
  exact ⟨b⟩

def spin (b : Look S n) (g : b.cabin.J → (chart p).Spin) : Look S n where
  cabin := b.cabin
  arm := .ep (n.a.rotate b.arm.z g)
  allowed := n.allows_ep S _ (b.allowed.orbit.mono (n.orbit_rotate _ g))

end Look

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
