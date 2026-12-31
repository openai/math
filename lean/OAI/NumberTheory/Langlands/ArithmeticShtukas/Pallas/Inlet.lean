module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Tide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind

/-!
# Two straight-lane profiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open FundamentalCurve LatticeModifications Supply WireSys Filter Nub

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g)

/-- Mission at a disk coast after each year. -/
abbrev canoe {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V)
    {s : Stage g.d.N} (y : s.Packet) (k : J → s.Packet → ℤ) (z : J → Cyc.Pt d.p)
    (X : J → Col → g.clock.Color) :
    Mission.Run (fun _ : I => W.parquet S s)
      (W.o d hd) (W.scope d hd) (fun _ => g.slot (W.scope d hd)) :=
  fun i => {
    I := J
    U := b.over i
    terrain := fun j => g.coast _ y (k j) (z j) (X j)
    crossing := (W.mic d hd S hs).r.tides b y k z i
  }

open Excursion Hall

structure Inlet : Prop where
  coast {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {s : Stage g.d.N} {y : s.Packet} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p}
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {X : J → Col → g.clock.Color} :
    SoundOver b y k z →
    (straight g s I d).Eligible S U x →
    (∀ᶠ j in V.f, X j = x.colors (b.base j)) →
    Lane W U (straight g s I d) hd hs (Emb.id _).spec x (W.canoe hd hs b y k z X)
  pair {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {I : Type} {U : UFrame I} {s : Stage g.d.N} (h : s.size < g.d.N)
    (μ : (W.parquet S (s.next h)).Spec (W.parquet S s))
    (hμ : ∀ j {X} (t : (W.T.levelLock S).unary.pred X),
      μ.sp ((W.T.levelLock S).axis j t) =
        (W.T.levelLock S).axis (Option.map s.merge j) t)
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} :
    (straight g s I d).Eligible S U x →
    (straight g (s.next h) I d).Eligible S U x →
    ∃ r, Lane W U (straight g s I d) hd hs (Emb.id _).spec x r ∧
      Lane W U (straight g (s.next h) I d) hd hs μ x r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
