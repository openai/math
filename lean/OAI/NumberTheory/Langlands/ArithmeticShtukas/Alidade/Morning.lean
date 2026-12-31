module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Level
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Hours

/-!
# Morning assembly interface
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

namespace Alidade

class Morning : Prop where
  rise {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    {d : Donor K} {Q : Service g.setup L d.p}
    [Serre.Available.{0}] {r : Q.RHitch R}
    {o} {src : Q.film.Fountain (bareDepot L o)} {q border} :
    Primed r q → Hours (bareDepot L o) R q → src.Annual border →
    ∀ m n, Dawn r border src m n (level r m src)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
