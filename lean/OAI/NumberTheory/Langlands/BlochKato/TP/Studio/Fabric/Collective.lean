module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Collectives

Systems of ambient subcomplexes of a fabric, restricting compatibly
with lattice operations and scalars. Work relative to a `parent` subcomplex
which need not be the whole ambient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R D : Type} [Ring R] [PartialOrder D]

structure Collective (F : Fabric R D) (S : Type) [Ring S] where
  act : S →+* F.A.End
  parent : F.A.Sub
  elig : F.A.Sub → Prop

namespace Collective

variable {F : Fabric R D} {S : Type} [Ring S]

structure OK (C : F.Collective S) : Prop where
  goes (s) : F.Goes F (C.act s)
  cover (d) : F.w d ≤ C.parent
  bot : C.elig ⊥
  root : C.elig C.parent
  le {p} : C.elig p → p ≤ C.parent
  inf {p q} : C.elig p → C.elig q → C.elig (p ⊓ q)
  sup {p q} : C.elig p → C.elig q → C.elig (p ⊔ q)
  map (s) {p} : C.elig p → C.elig (p.map (C.act s))
  comap (s) {p} : C.elig p → C.elig (C.parent ⊓ p.comap (C.act s))
  split {p q} : C.elig p → C.elig q → ∀ d, F.w d ⊓ (p ⊔ q) =
      F.w d ⊓ p ⊔ F.w d ⊓ q
  strict (s) {p} : C.elig p → ∀ d, F.w d ⊓ p.map (C.act s) =
      (F.w d ⊓ p).map (C.act s)

end Collective
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
