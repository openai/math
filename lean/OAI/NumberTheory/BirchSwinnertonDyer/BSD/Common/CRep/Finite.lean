module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cycl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CupCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.FiniteImpl.FiniteImpl

/-!
# Local duality and compact support duality via cup

Finite discrete coefficients over any scalar ring. A nondegenerate
pairing into cyclotomic coefficients induces nondegenerate cup pairings
on H¹ locally, and H¹ against Hc² globally.

For cohomological finiteness see `Amplitude`; for the additive-duality
consequences of nondegeneracy see `Cycl`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

open _root_.CategoryTheory CategoryTheory Function
variable {R : Type} [CommRing R]
section HOne

lemma finite_H1_local {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (M : CRep R (GalAbs F)) [DiscreteTopology M] [Finite M] : Finite M.H1 :=
  have := M.finite_H_local 1
  Finite.of_equiv _ M.h1Equiv.toEquiv

lemma finite_H1_global {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (M : CRep R (GalS K S)) [DiscreteTopology M] (h : Admissible S M) : Finite M.H1 :=
  have := M.finite_H_global h 1
  Finite.of_equiv _ M.h1Equiv.toEquiv

lemma finite_Z1 {G : Type} [Group G] [TopologicalSpace G] (M : CRep R G)
    [Finite M] [Finite M.H1] : Finite M.Z1 := by
  choose f hf using fun a : M.H1 => H1.mk_surjective a
  refine Finite.of_surjective (fun x : M × M.H1 => M.coboundary x.1 + f x.2) fun z => ?_
  obtain ⟨x,e⟩ := (H1.mk_eq_mk_iff ..).mp (hf (H1.mk z)).symm
  exact ⟨(x,H1.mk z),eq_sub_iff_add_eq.mp e⟩

end HOne

variable {n : ℕ} [NeZero n]

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  {M N T : CRep R (GalAbs F)} [DiscreteTopology T]

lemma IsCycl.cyclic_H_two (h : T.IsCycl n) :
    CyclicOf n (T.H 2) := by
  exact FiniteImpl.cyclic_H_two h

variable [DiscreteTopology M] [DiscreteTopology N] [Finite M] [Finite N]
  (P : Pair M N T)

lemma Pair.nondegenerate_cup (h : T.IsCycl n) (nd : P.map.Nondegenerate) :
    P.cup.Nondegenerate := by
  exact FiniteImpl.nondegenerate_cup P h nd

lemma Pair.card_two (h : T.IsCycl n) (nd : P.map.Nondegenerate) :
    Nat.card (N.H 2) = Nat.card (M.H 0) := by
  exact FiniteImpl.card_two P h nd

end Local

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

/-- Reciprocity criterion: a global absolute class trivial outside a single place
is trivial there too. -/
lemma IsCycl.one_place {T : CRep R (GalAbs K)} [DiscreteTopology T] (h : T.IsCycl n)
    (r : Ref K) (v : Place K) (x : T.H 2)
    (h0 : ∀ w, w ≠ v → T.restH (r.loc w) 2 x = 0) :
    T.restH (r.loc v) 2 x = 0 := by
  exact FiniteImpl.one_place h r v x h0

variable {M N T : CRep R (GalS K S)} [DiscreteTopology T]

lemma IsCycl.cyclic_Hc_three (h : T.absGal.IsCycl n) (hn : SupportedOn S n) (r : Ref K) :
    CyclicOf n (T.Hc r 3) := by
  exact FiniteImpl.cyclic_Hc_three h hn r

lemma IsCycl.injective_toCompactAt (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (r : Ref K) (v : SPlace K S) :
    Injective (T.toCompactAt r v 2) := by
  exact FiniteImpl.injective_toCompactAt h hn r v

lemma IsCycl.bijective_toCompactAt (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (r : Ref K) (v : FPlace K) (hv : v.p ∈ S) :
    Bijective (T.toCompactAt r (SPlace.finite v hv) 2) := by
  exact FiniteImpl.bijective_toCompactAt h hn r v hv

variable [DiscreteTopology M] [DiscreteTopology N] [Finite M] [Finite N]
  (P : Pair M N T)

lemma Pair.nondegenerate_cupC (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (nd : P.map.Nondegenerate) (r : Ref K) :
    (P.cupC r).Nondegenerate := by
  exact FiniteImpl.nondegenerate_cupC P h hn nd r

lemma Pair.card_three (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (nd : P.map.Nondegenerate) (r : Ref K) :
    Nat.card (N.Hc r 3) = Nat.card (M.H 0) := by
  exact FiniteImpl.card_three P h hn nd r


end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
