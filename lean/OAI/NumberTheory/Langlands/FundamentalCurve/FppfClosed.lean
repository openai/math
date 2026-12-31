module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- On every principal localization of `R`, each positive finite free cover has a section. -/
def FppfClosed.{u} (R : Type u) [CommRing R] : Prop :=
  ∀ (x : R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away x S]
    (T : Type u) [CommRing T] [Algebra S T] (n : ℕ),
    Module.Basis (Fin (n+1)) S T → Nonempty (T →ₐ[S] S)

end OAI.NumberTheory.Langlands.FundamentalCurve
