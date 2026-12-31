module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Settled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute

/-!
# Low settlement criteria for horizontal cases

`RCharter` and `GCharter` are the consensus requirements on the bare
arithmetic-agenda recipes (prior to the requirements on their emissions
and compatibility).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

/-- One-way agenda change needed for recutting. -/
inductive AbsPlan.Tip : AbsPlan g K → AbsPlan g K → Prop
  | rotate (v : Vista g K) (d l r) (h : Fold.Rotate l r) :
      Tip (v.cut d l) (v.cut d r)
  | left (v : Vista g K) (d l r) (h : Fold.Wall l r) :
      Tip (v.wall d l r) (v.cut d l)
  | right (v : Vista g K) (d l r) (h : Fold.Wall l r) :
      Tip (v.wall d l r) (v.cut d r)

namespace Bureau

variable {W : Type} {s : Script}

/-- Changing only the agenda parameter preserves the given stations. -/
def Lets (B : Bureau g W s) (U : UFrame I)
    (d e : District g W I) (x : Ramp g.clock I) : Prop :=
  ∀ ⦃D : Deck U⦄ ⦃m⦄, D.Under x.shape →
    (B.patch d x).OK D m → (B.patch e x).OK D m

/-- Regular settlement criteria. -/
structure RCharter (B : Bureau g (Acre g K) s) : Prop where
  settled {I : Type} (U : UFrame I) (c : County g K I) :
    c.OK U → B.Settled U c.district
  /-- Can drop commitments even if not eligible, e.g. at a sample.
  In practice ensured by yearwise restriction of all agenda tests. -/
  drop {I : Type} {U : UFrame I} {d e : District g (Acre g K) I}
      (h : ∀ᶠ j in U.f, (d.page j).DropsTo (e.page j)) (x) :
    B.Lets U d e x
  /-- Use the same station for two orientations. -/
  tip {I : Type} {U : UFrame I} {p q : AbsPlan g K} {x} (h : p.Tip q)
      (hp : (County.absolute p).Eligible U x)
      (hq : (County.absolute q).Eligible U x) :
    B.Lets U (County.absolute p).district (County.absolute q).district x

/-- Generic settlement criteria, at a fixed stage and subtotal. -/
structure GCharter (B : Bureau g Unit s) (a : Stage g.d.N) : Prop where
  settled {I : Type} (U : UFrame I) :
    B.Settled U (g.district a I)

end Bureau
end OAI.NumberTheory.Langlands.ArithmeticShtukas
