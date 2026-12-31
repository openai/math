module

public import OAI.NumberTheory.Langlands.BlochKato.Embedded
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica

/-!
# Meet-before-projection closure interface

Paper 9 SW D4.D9. At the replica stage, deduce full arithmetic payment
from mixed tanks at stage, using projected meets and the insertion bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN Section

class Kit.LeastAPI : Prop where
  permit {H : Type} [Group H] [TopologicalSpace H] [GalCompact H]
    {C : Reel H} {k : ℕ} {B : Surface (C.G k)} {ℓ : Nat.Primes}
    {D : ℕ → C.Encoder ℓ} {r : ℕ → ℝ}
    {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) (ins : K.engine.Insertion (C.stencil k))
    (pos : ∀ N, 0 < r N) (tanks : K.engine.Tanks D r) (d : PosReal) :
    (K.engine.repl d).Permit D r ∧ (K.engine.repl d).AxisFresh


end OAI.NumberTheory.Langlands.BlochKato
