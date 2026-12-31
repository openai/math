module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Rank
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
Supporting assays at rank: try split donors with clocks displaced
by one additive offset per high leg. Geometry only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable (S : Finset Nat.Primes)

/-- Kernel Road suitable for a parlor: each color after the offset
lands strictly in the reduced range, room for a recut at -1. -/
structure Beach (x : Parlor g) (r : Road g K (loose g)) : Prop where
  prime : r.d.p ∉ S
  split : g.frob r.d.F = 1
  kernel (a) : g.frob (r.pre a) = 1
  margin (a) : a ∈ x.shape →
    ∃ c, Tendsto (fun i => g.clock.shift (g.lag (loose g) r.pre) (x.col a i))
        mainU.f (𝓝 c) ∧
      g.d.Range g.clock (r.d.P - 1) c

variable {S} {x : Parlor g} {r : Road g K (loose g)}

lemma Beach.eligible (hx : Allowed x) (h : Beach S x r) :
    (r.excursion _).Eligible S mainU x.toRamp where
  nonempty := hx.nonempty
  all a ha := by
    obtain ⟨c,l,m⟩ := h.margin a ha
    exact ⟨c,l,m.mono (sub_le_self _ zero_le_one)⟩
  ok := {
    prime := h.prime
    stabilizes := by simp [Road.excursion]
    kernel := .of_forall fun _ => by simp [Road.excursion, Excursion.curr, h.kernel]
    lim := ⟨_, tendsto_const_nhds⟩
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
