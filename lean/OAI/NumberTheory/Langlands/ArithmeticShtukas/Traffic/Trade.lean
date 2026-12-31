module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Trivial
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds

/-!
# Horizontal traffic laws

Here: year-level, independent of arithmetic campaigning.

* Branch-wise weave and flight shifts qualify.
* Triangles (for flights just precompose by principal weave).
* Repeating with no motion is trivial.
* Principal weaves are compatible with sampling.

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

namespace Traffic

structure Trade (u : Traffic R G s) (S : Finset Nat.Primes) : Prop where
  woven {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) {h} :
    g.Weave s V h → (u.weave b h).Ignited (G.coupon I) (G.coupon J)
  flying {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {h} :
    g.Flyable S s b h → (u.fly b h).Ignited (G.coupon I) (R.coupon J)
  splice {I J M : Type} {U : UFrame I} {V : UFrame J} {W : UFrame M}
      {b : U.Branch V} {c : V.Branch W} {p h h'} :
    g.Weave s V p → g.Weave s W h → g.Weave s W h' →
    g.WindNear s (b.trans c) ((p ∘ c.base) * h) h' →
    (u.weave b p).Chains (u.weave c h) (u.weave (b.trans c) h')
  taxi {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {p h h'} :
    g.Weave s U p → g.Flyable S s b h → g.Flyable S s b h' →
    g.WindNear s b ((p ∘ b.base) * h) h' →
    (u.weave (.id U) p).Chains (u.fly b h) (u.fly b h')
  rest {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) :
    (u.weave b 1).Trivial
  tight {I : Type} (U : UFrame I) :
    ∀ᶠ i in U.f, ∀ w a d,
      ((u.weave (.id U) 1).coil i).reel.rel w a d → a = d i
  sample {I J : Type} {U : UFrame I} {V : UFrame J} (f : J → I)
      {p} :
    g.Weave s U p → g.Weave s V (p ∘ f) →
    (u.weave (.id U) p).Feeds f f (u.weave (.id V) (p ∘ f))

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
