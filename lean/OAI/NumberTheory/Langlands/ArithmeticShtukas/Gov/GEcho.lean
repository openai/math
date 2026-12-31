module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Motor
public import OAI.NumberTheory.Langlands.LatticeModifications.Reunion
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
# Echo pad on a fixed Spark
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Gov

abbrev gEcho (G : GGov g L) (b : U.Branch V) (i : G.Pad U) : G.Pad V :=
  i.piece b.base (i.tempo.roll b)

omit [Serre.Available] in
lemma gEcho_apt {p : Spark g} {i : G.Pad U} (hi : G.GApt (p.ramp I) i) (b : U.Branch V) :
    G.GApt (p.ramp J) (G.gEcho b i) := by
  have ti : i.tempo.Valid := hi.in_time
  have cs : i.card.Sync b.base (G.gEcho b i).card := ⟨ti.sync_roll b, rfl, rfl⟩
  have ok := (Theme.Patch.ok_reindex b.reindex (Deck.sync_singleton cs)).mp hi.works
  exact Theme.Patch.fits (A := G.gPatch (p.ramp J)) (β := ⊤) (i := G.gEcho b i)
    hi.pal (ti.play _) ok

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
