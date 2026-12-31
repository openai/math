module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Level
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Downwind

/-!
# Beam-off readings via cyclic states
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}


section
variable (b : s.Tables) (r : Q.RHitch R) (f : Q.film.Fountain D)
    (turns : States Q.scope roots)

/-- The absolute formula exposed for customers. -/
def beam
    (v : Vista g K) (l : Fold g.d.Leg) (m : Multiplier)
    (X : Col → g.clock.Color) (c : Face) (i : R.Pad mainU)
    (Y : (R.hub D c i).C.Obj) : turns.orbit.V →ₗ[ℂ] ℂ :=
  salary b turns v.r l X c
    (((level r m f).pot v i (ray d l l X) (leeward b l X c)).stamp Y)

end

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
