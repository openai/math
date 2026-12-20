module
public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.Canon.Stage

/-!
# Accompanying a stage

For paired book and stage ambients.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.C02

/-- The register arithmetic of a pages structure, on any unit-volume label,
can be paired with that of some register of S. -/
def Accompanies {K : NF} {s : HeckeWeil.Ent.Scale} (S : HeckeWeil.G.Stage K.wt)
    (P : FullPages s K) : Prop :=
  ∀ A : HeckeWeil.Ent.Reg s, A.rate = 1 →
    ∃ B : S.F, Nonempty (C04.Pair (P.ca A) (S.ca B))

end OAI.NumberTheory.BSD.C02
