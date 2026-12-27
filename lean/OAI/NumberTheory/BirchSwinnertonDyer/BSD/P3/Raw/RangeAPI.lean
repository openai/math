module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geography
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeAssemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeSharp


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

theorem rational_comparison
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (_ne : J.Nonempty) :
    (rational S).Comparison D J := by
  exact rational_assemble Recovery.stable two D live

theorem geographic_comparison
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (_ne : J.Nonempty) :
    (geographic i h r).Comparison D J := by
  exact geographic_assemble Recovery.stable two D live i h r

theorem Atlas.Partitions.vast {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj) :
    Vast Pro.const (A.alpha D J N J.card) := by
  exact vastImpl p D live ne N hN n

theorem Atlas.Partitions.sharp {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    A.Sharp D J := by
  intro N hN n
  exact (p.vast D live ne N hN n).not_epi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
