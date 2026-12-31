module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress

/-!
# Patches after ingress through actual years

Era growth: Cheers (incl. Age, and positive-volume fluidity via
`Hallway.Bloom.fluid`) on eligible horizontal appointments. With
passive charters this yields RUp, GUp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

structure Grow : Prop where
  regular {I : Type} {U : UFrame I} {c : County g W.T.K I} {x} {D : Deck U} :
    c.Eligible U x → D.Under x.shape →
    W.hall.Bloom W.rdress D (W.Rgov.rPatch c x) (settlementSchedule c.r x)
  generic {S : Finset Nat.Primes} {s} {I : Type} {U : UFrame I} {x} {D : Deck U} :
    g.S₀ ⊆ S → g.Variegated s U x → D.Under x.shape →
    W.hall.Bloom (W.gdress S s) D ((W.G S s).gPatch x) (settlementSchedule 0 x)

variable {I : Type} (U : UFrame I) (S : Finset Nat.Primes) (s : Stage g.d.N)

lemma rExact : W.Rgov.Exact (W.bg.fuel g.setup) Acre.r :=
  fun _ _ _ => rfl

lemma gExact : (W.G S s).Exact (W.bg.fuel g.setup) 0 :=
  fun _ _ _ => rfl

lemma rFuel (c : County g W.T.K I) (x) :
    (W.Rgov.rPatch c x).Fueled U (W.bg.fuel g.setup) (settlementSchedule c.r x) :=
  Eventually.of_forall fun i => W.rExact (c.acre i) x.shape (x.colors i)

lemma gFuel (x) :
    ((W.G S s).gPatch x).Fueled U (W.bg.fuel g.setup) (settlementSchedule 0 x) :=
  Eventually.of_forall fun i => W.gExact S s () x.shape (x.colors i)

variable {S s W}

lemma Grow.rUp (h : W.Grow) (chart : W.Rgov.bureau.RCharter) :
    RUp W.Rgov (W.bg.fuel g.setup) where
  exact := W.rExact
  charter := chart
  mature _ c ok := fun _ _ _ hx u a _ t k =>
    (h.regular (c := c) ⟨hx, ok⟩ u).lights a k t

lemma Grow.gUp (h : W.Grow) (ss : g.S₀ ⊆ S) (chart : (W.G S s).bureau.GCharter s) :
    GUp (W.G S s) (W.bg.fuel g.setup) s where
  exact := W.gExact S s
  charter := chart
  mature _ := fun _ _ _ hx u a _ t k =>
    (h.generic ss hx u).lights a k t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
