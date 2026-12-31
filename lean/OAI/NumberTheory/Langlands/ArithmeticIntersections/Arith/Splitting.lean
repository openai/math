module

public import OAI.NumberTheory.Langlands.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RatSub
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.StableWire

/-!
# Splitting richness

Each `Realm` here tailors splitting or identification requests to the intervals
in a chosen category (neutral, rational, or generic; or any compatible realization).
W serves if tensoring with W gives the requested map. For short exact sequences,
serving either the mono or the epi gives splitting.

The interval category is precisely the part on objects satisfying `TFun.Covered`.
In the rational instance, recall `Bundle.rational_iff_ratSub` and
`Bundle.rational_interval_iff` (in particular on graphs).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Filter

variable (R : Arith) [R.NeutralTensor]

structure Realm where
  K : Ac.{0}
  [tensor : Tensor K]
  [abel : Abel K]
  [measured : Measured K]
  [tensorMeasured : TensorMeasured K]
  functor : TFun R.N K
  weight : ∀ X, len K (functor X) = len R.N X

namespace Realm
attribute [instance] tensor abel measured tensorMeasured

abbrev neutral : R.Realm where
  K := R.N
  functor := .id _
  weight _ := rfl

abbrev rational : R.Realm where
  K := R.RatCat
  functor := R.nRat
  weight _ := rfl

abbrev generic : R.Realm where
  K := R.G
  functor := R.nGenT
  weight _ := rfl

end Realm


inductive SplitRequest : (R.N → Prop) → Prop
  | mono (S : R.Realm) {X Y : S.K} (hy : S.functor.Covered Y)
      (f : Mor X Y) (hf : f.Monic) :
      SplitRequest (fun W => ∃ g, f ▷ₐ S.functor W ≫ₐ g = aid _)
  | epi (S : R.Realm) {X Y : S.K} (hx : S.functor.Covered X)
      (f : Mor X Y) (hf : f.Epic) :
      SplitRequest (fun W => ∃ g, g ≫ₐ f ▷ₐ S.functor W = aid _)
  | iso (S : R.Realm) {X Y : S.K}
      (hx : S.functor.Covered X) (hy : S.functor.Covered Y) (he : len S.K X = len S.K Y) :
      SplitRequest (fun W => Nonempty (IsoA (X ⊗ₒ S.functor W) (Y ⊗ₒ S.functor W)))

def Splitting : Prop :=
  ∀ (I : Type) [Countable I] (q : I → R.N → Prop), (∀ i, SplitRequest R (q i)) →
    ∃ W : R.N, len R.N W = 1 ∧ ∀ i, q i W

theorem splitting_of_transverse [CountableInterFilter (batteryFilter (len R.N))]
    (h : UniversalTransverse (len R.N)) : Splitting R := by
  have := (h.compresses (Realm.neutral R).weight).neBot
  have serve {P} (p : SplitRequest R P) : ∀ᶠ W in batteryFilter (len R.N), P W := by
    cases p with
    | mono S hy _ hf => exact (h.compresses S.weight).mono hy hf
    | epi S hx _ hf => exact (h.compresses S.weight).epi hx hf
    | iso S hx hy he => exact (h.compresses S.weight).iso hx hy he
  intro I _ q hq
  exact ((batteryFilter.mass _).and (eventually_countable_forall.mpr
    fun i => serve (hq i))).exists

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
