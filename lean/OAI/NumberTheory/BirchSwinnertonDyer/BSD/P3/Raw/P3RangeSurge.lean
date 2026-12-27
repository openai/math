module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeSharpImpl


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Common SharedCat
open scoped ENNReal

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K] {J : Finset ℝ}

theorem Atlas.Partitions.surge {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj)
    (i : ℤ) (hi : i + 1 = J.card) [Fintype (SPlace K S)] (R : ℝ) :
    ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ q : (A.compact D J N).homology (i+1) ⟶ Pro.const.obj Q,
      Epi q ∧ A.alpha D J N (i+1) ≫ q = 0 ∧
      (∀ w : SPlace K S, Epi (A.toCompactAt D J N w i ≫ q) ∧
        A.laurentAlpha D J N w.val i ≫ A.toCompactAt D J N w i ≫ q = 0 ∧
        A.meroAlpha D J N i ≫ homologyMap (A.locAt D J N w.val) i ≫
          A.toCompactAt D J N w i ≫ q = 0) ∧
      HoldsBalance (fun w : SPlace K S =>
        homologyMap (A.locAt D J N w.val) i ≫ A.toCompactAt D J N w i ≫ q) := by
  exact p.surgeImpl D live ne N hN n i hi R

theorem Atlas.vast_any (A : Atlas K S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast Pro.const (A.anyAlpha D J w M i) := by
  exact A.vast_anyImpl D live ne w M n i hi

theorem vast_disc (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    {p : Nat.Primes} {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial (discι p) T) (M : FRep T) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast Pro.const
      (((ratDisc p).station r M).alpha (discEmb_injective ..) D J i) := by
  exact vast_discImpl D live ne r M n i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
