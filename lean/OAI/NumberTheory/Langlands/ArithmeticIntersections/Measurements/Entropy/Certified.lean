module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Gem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Warm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll

/-!
# K packets

Concrete packet structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Thin _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

structure Leaf where
  P : Palette
  o : Pole
  C : Cone
  m : ℕ
  a : ℝ
  b : ℝ
  N : ℕ

variable [VerticalSystem] {V : Venue} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

namespace Leaf
variable (r : Leaf)

structure Writes (s : Raster V L) (y : L → 𝓞 r.P.F) : Prop where
  box : r.P.Box y r.N
  typed (w : View V) : w.Typed s r.o r.C (info y)
  tag (w : View V) : w.Tag s r.P r.o r.a r.b r.m y

end Leaf

end Desk

namespace Literal

open Filter NumberField Thin Desk

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}

/-- Raster at port, at resolution ρ. -/
def Bundle.page (u : Bundle V) (ρ : u.file.A.C → ℕ) : Raster V u.file.L :=
  fun σ => (u.file.pad ρ σ).vert (-u.port.y (σ ∘ ρ))

/-- At port: n lanes of specification r. Does not include readiness. -/
def Bundle.Registers (u : Bundle V) (r : Leaf) (n : ℕ) : Prop :=
  ∃ y : Fin n → u.file.L → 𝓞 r.P.F,
    u.port.code = ⨆ i, info (y i) ∧
    ∀ ρ, u.file.A.Realizes ρ → ∀ i, r.Writes (u.page ρ) (y i)

open scoped Classical in
/-- K packet for a specification. -/
structure Packet (V : Venue) (P : File V → Prop) (rigid : Bool) (r : Leaf) where
  u : Bundle V
  n : ℕ
  e : ℝ
  pos : 0 < n
  legal : Generated P u.file
  resp : u.file.Response u.port r.o e
  back : u.file.Back rigid (u.file.q - {u.port}) u.port r.o
  registers : u.Registers r n

def Packet.report {P rigid r} (x : Packet V P rigid r) (h : Bundle V → ℝ) : Ridge.Report :=
  ⟨x.e / (x.n * r.C.arch), h x.u / (x.n * r.C.arch)⟩

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
