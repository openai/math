module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeSharpImpl


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Common SharedCat
open scoped ENNReal

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K] {J : Finset ℝ}

theorem Atlas.Partitions.fsurge {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj)
    (i : ℤ) (hi : i + 1 = J.card) [Fintype (SPlace K S)] (R : ℝ) :
    ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ q : (A.compactC .f D J N).homology (i+1) ⟶ (Formal.incl C ⋙ Pro.const).obj Q,
      Epi q ∧ A.alphaC .f D J N (i+1) ≫ q = 0 ∧
      (∀ w : SPlace K S, Epi (A.toCompactAtC .f D J N w i ≫ q) ∧
        A.laurentAlphaC .f D J N w.val i ≫ A.toCompactAtC .f D J N w i ≫ q = 0 ∧
        A.meroAlphaC .f D J N i ≫ homologyMap (A.locAtC .f D J N w.val) i ≫
          A.toCompactAtC .f D J N w i ≫ q = 0) ∧
      HoldsBalance (fun w : SPlace K S =>
        homologyMap (A.locAtC .f D J N w.val) i ≫ A.toCompactAtC .f D J N w i ≫ q) := by
  exact p.fsurgeImpl D live ne N hN n i hi R

theorem Atlas.fvast_any (A : Atlas K S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast (Formal.incl C ⋙ Pro.const) (A.anyAlphaC .f D J w M i) := by
  exact A.fvast_anyImpl D live ne w M n i hi

theorem fvast_disc (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    {p : Nat.Primes} {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial (discι p) T) (M : FRep T) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast (Formal.incl C ⋙ Pro.const)
      (((ratDisc p).station r M).alphaC (discEmb_injective ..) .f D J i) := by
  exact fvast_discImpl D live ne r M n i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
