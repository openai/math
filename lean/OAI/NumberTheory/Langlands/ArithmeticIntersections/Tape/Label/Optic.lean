module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.See

/-!
# Laws for Koszul observation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

structure Optic (l : t.Label G) (F : Filter (Profile G)) : Prop
    extends l.RubyLaws F 1, l.source.Vision F where
  pair_bound {p q : Nat.Primes} {u v z : ℝ} {X Y : R.C} {S T : Sb X} {g : Mor S.obj Y}
    {D : Sb (bip ((t.T u).obj ⊗ₒ X) ((t.T v).obj ⊗ₒ X))}
    (hp : p ∈ t.uses) (hq : q ∈ t.uses) (ne : p ≠ q)
    (hu : 0 < u) (hv : 0 < v) (huz : u ≤ z) (hvz : v ≤ z)
    (hg : S.incl.push g.ker = T) (hn : NeutralObj D.obj)
    (h1 : l.source.Obs F u S (bip.fst.push D))
    (h2 : l.source.Obs F v S (bip.snd.push D))
    (h3 : l.source.Obs F z T ((deltaPair (t.radT p u z) (t.radT q v z) X).push D)) :
    R.rk D.obj ≤ t.mult *
      (R.capacity (u + v - z) Y + R.capacity u T.obj + R.capacity v T.obj)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
