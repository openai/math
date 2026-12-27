module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- An ambient split semiabelian variety over `k` for `G/K`, exhibiting `G` as
the kernel of `π; e`. In the Weil restriction construction providing existence,
`e` is **complementary** to the distinguished projection. -/
structure Ambient (G : GS K) where
  T : GS k
  A : AV k
  Y : GS k
  [split : T.IsSplitTorus]
  [semi : Y.IsSplitSemiAV]
  i : T ⟶ Y
  π : Y ⟶ A.toGS
  smoothExact : SmoothExact i π
  e : A.toGS.bc (algebraMap k K) ⟶ A.toGS.bc (algebraMap k K)
  idem : e ≫ e = e
  u : G ⟶ Y.bc (algebraMap k K)
  injective {S : Type} [CommRing S] (a : K →+* S) : Function.Injective (u.app a)
  exact {S : Type} [CommRing S] (a : K →+* S) :
    Function.Exact (u.app a) ((π.bc (algebraMap k K) ≫ e).app a)

attribute [instance] Ambient.split Ambient.semi

variable {k} {G : GS K}

def Ambient.IsUniversal (a : Ambient k G) : Prop :=
  ∀ {Y : GS k} [Y.IsSplitSemiAV] (f : G ⟶ Y.bc (algebraMap k K)),
    ∃! g : a.Y ⟶ Y, a.u ≫ g.bc _ = f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
