module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Soundcheck

/-! # Replaying width clips -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open Stereo Choreo Rush Filter

structure Reverb (W : Palace S) (D : Daylight S) : Prop where
  sample
    {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}
    {I' J' : L → Type} {U' : ∀ i, UFrame (I' i)} {V' : ∀ i, UFrame (J' i)}
    {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
    (π : (Z.bind U').Reindex U)
    (σ : (Z.bind V').Reindex V)
    {X : I → WireSys W.bg.N} {K : Career W.shop U X}
    {u : Tune l a} {w T n j wide x b k}
    {x' : ∀ i, (K.row π i).Draft} :
    S.Strong p → 0 < j → (∀ q, wide q → (u.high j).Wide q) →
    Soundcheck W D e V w T n u j wide K x b k →
    (∀ᶠ i in Z.f, ∃ b' k',
      Soundcheck W D e (V' i) (w ∘ σ.piece i) (T ∘ σ.piece i)
        (n.pull ((stageSample σ).piece i)) u j wide (K.row π i) (x' i) b' k' ∧
      Ricochet b k (π.piece i) ((stageSample σ).piece i) b' k') →
    K.Resampled π (Cuisine.Tide.Both Z wide) x x'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
