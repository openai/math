module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Poster

/-! # Era sample receipt -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open Stereo Choreo Filter

structure Grammy (W : Palace S) (D : Daylight S) : Prop where
  sample
    {I L : Type} {U : UFrame I} {Z : UFrame L}
    {I' : L → Type} {U' : ∀ i, UFrame (I' i)}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    (π : (Z.bind U').Reindex U)
    (e : (W.B.prime p).Eval)
    {X : WireSys W.bg.N} {P : Seat W X U}
    {u : Tune l a} {q T k j fee wide x}
    {x' : ∀ i, ((P.series u.pair).row π i).Draft} :
    (∀ q, wide q → (u.high j).Wide q) →
    P.Poster (e := e) D q T k u j fee wide x →
    (∀ᶠ i in Z.f, ∃ d g A s,
      P.deck.Sync (π.piece i) d ∧
      (P.rescore (π.piece i) d g A s).Poster (e := e) D q (T ∘ π.piece i)
        (fun h b => k (π.piece i h) (π.piece i b)) u j fee wide (x' i)) →
    (P.series u.pair).Resampled π (Cuisine.Tide.Both Z wide) x x'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
