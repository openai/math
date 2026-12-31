module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Licensed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-!
Populating the entry graph.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Supply Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

structure Haven (G : GGov g L) (D : Depot L) : Prop where
  open_pad {x} : Allowed x → ∃ i, OpenPad G x i
  allowed {n} {x : Parlor g} : Starry n x → Allowed x
  each {n x y i j} : Starry n x → Starry n y → OpenPad G x i →
    OpenPad G y j → x ≤ y → ∃ f, Enters G D x y i j f

theorem haven [Theme.GrowLaw] (sun : w.Sunny) (p : Premiere w) :
    Haven (rankVenue p) w.D :=
  let d := sun.gen p.hS (loose g)
  let hi := d.gUp
  { open_pad := by
      intro x hx
      have h := foyer hi hx hx.nonempty le_rfl
      have m : fixedBand.time mainTempo := ⟨p.m.speed ▸ p.m.full.in_time, rfl⟩
      have l := h.landing le_rfl m 0
      exact ⟨_, hx, board_fits h l, rfl⟩
    allowed v := ⟨v.eligible, _, v.slots⟩
    each vx vy i j le :=
      ⟨_, enters_full sun.law.toBasicLaw hi (licensed (d.gRad _))
        ⟨vx, i.apt⟩ ⟨vy, j.apt⟩ le i.time.2 j.time.2⟩ }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
