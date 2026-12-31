module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Stables

/-!
Primary validity inputs from the horizontal pulse analysis.
Separately, tip transfer will use choir invariance under jogs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

structure Author : Prop extends t.Located where
  fertile {I : Type} {U : UFrame I} {c : County g K I} {x} :
    c.Mild U x → t.Fertile U c x
  supple {I : Type} {U : UFrame I} {c : County g K I} {x} :
    c.Mild U x → ∀ (w : c.Port) (k : w.d.p ∉ g.S₀),
      Supple (actual (t.o ⟨w.d,k⟩) (t.lands w k x)) U x.shape

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
