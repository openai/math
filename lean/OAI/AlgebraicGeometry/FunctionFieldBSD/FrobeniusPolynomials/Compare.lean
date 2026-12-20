module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Kummer
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Scale
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Hopf
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.EtHopf
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.DetNorm
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.IntegralSpectrum

/-!
# Comparison using point counts and the determinant bound

Suppose the normalized point count is the alternating trace on
ordinary cohomology. The latter factors by Hopf. The degree-one
factors include those for the Tate module, and all factors come from
cohomology, hence their eigenvalues are units. But the Tate factors
alone already explain the ℓ part of the point count. Hence there are
no extras (a sufficiently divisible exponent would detect them).

We state abstractly for an action `s` (intended: arithmetic
Frobenius on cohomology), intertwining with `g` (intended: geometric
Frobenius on points) under Kummer.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Function (Injective Bijective)
open Module Et

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]


noncomputable section

variable (ℓ) in
@[expose] public def pullOp (X : SchFT K) (s : X.X ⟶ X.X) :
    Hopf.Op (etaleQ K ℓ) X where
  act i := pullQ ℓ i s
  one := pullTower_oneQ ℓ s
  mul h := (pullTower_cupTower ℓ s h).rat

variable (ℓ) in
@[expose] public def alternating {X : Scheme.{0}} (s : X ⟶ X) (n : ℕ) : ℚ_[ℓ] :=
  ∑ᶠ i : ℤ, (-1)^i * LinearMap.trace ℚ_[ℓ] _ ((pullQ ℓ i s : End _ _) ^ n)

private lemma alternating_eq {X : SchFT K} {N : ℕ} (h : Hopf.Bounded (etaleQ K ℓ) X N)
    (s : X.X ⟶ X.X) (n : ℕ) :
    alternating ℓ s n =
      ∑ i ∈ Finset.range (N+1), (-1)^i * LinearMap.trace ℚ_[ℓ] _ ((pullOp ℓ X s).act i ^ n) := by
  rw [alternating, finsum_eq_sum_of_support_subset (s := Finset.Icc 0 (N : ℤ))]
  · symm
    refine Finset.sum_nbij' (↑) Int.toNat ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp; intros; omega
    · intro i _
      rw [zpow_natCast]; rfl
  · intro i hi
    rw [Finset.mem_coe,Finset.mem_Icc]
    by_contra hc
    have : Subsingleton (cohomQ X.X ℓ i) := h.van i (by omega)
    apply hi
    dsimp
    rw [Subsingleton.elim (_ ^ n) 0,map_zero,mul_zero]

local notation "L" => PadicAlgCl ℓ
local notation "σ" => algebraMap ℚ_[ℓ] L

private lemma factor [IsAlgClosed K] [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness]
    (hl : (ℓ : K) ≠ 0) {G : AGp (Sp K)} (a : G.Good)
    (fin : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite G.alg.X ℓ) (s : G.alg.X ⟶ G.alg.X) [IsIso s] :
    letI := fin.finiteQ
    ∃ t : Multiset L, ((pullQ ℓ 1 s).charpoly.map σ).roots ≤ t ∧
      (∀ z ∈ t, PeriodicUnit z) ∧
      ∀ n : ℕ, σ (alternating ℓ s n) = (t.map fun z => 1 - z^n).prod := by
  have := fin.finiteQ
  obtain ⟨N,hN⟩ := fin.bddQ
  have b : Hopf.Bounded (etaleQ K ℓ) G.alg N.toNat :=
    ⟨fin.finiteQ, fun i hi => hi.elim (fun h => negQ h) fun h => hN i (by omega)⟩
  obtain ⟨t,h1,h2,h3⟩ := (etTheory hl).factor a (pullOp ℓ G.alg s) b σ
  refine ⟨t,h1,fun z hz => ?_, fun n => by rw [alternating_eq b]; exact h3 n⟩
  obtain ⟨i,_,h⟩ := h2 z hz
  have := fin.tower
  refine periodic_unit (pullTower ℓ i s) ?_ (strict_tower _ _ _) h
  apply Finite.injective_iff_bijective.mp
  have e : (pullTower ℓ i (inv s)).comp (pullTower ℓ i s) = Deep.ATower.Hom.id _ := by
    rw [← pullTower_comp, IsIso.inv_hom_id,pullTower_id]
  exact Function.LeftInverse.injective (g := (pullTower ℓ i (inv s)).f 1)
    (fun x => congrArg (fun u => u.f 1 x) e)

variable [IsAlgClosed K] (hl : (ℓ : K) ≠ 0)
    {G : AGp (Sp K)} (a : G.Good)
    (s : G.alg.X ⟶ G.alg.X) (g : AddMonoid.End G.ratPt)
    (count : ∀ n : ℕ, 0 < n →
      ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (i : B →+ G.ratPt),
        Injective i ∧ (∀ x, (g ^ n) (i x) = i x) ∧
        ‖(Nat.card B : ℚ_[ℓ])‖ ≤ ‖alternating ℓ s n‖)

include hl a count

private lemma det_le (n : ℕ) (hn : 0 < n) :
    alternating ℓ s n ≠ 0 ∧
    ‖LinearMap.det (1 - Tate.map ℓ g ^ n)‖ ≤ ‖alternating ℓ s n‖ := by
  obtain ⟨B,_,_,i,hi,he,h⟩ := count n hn
  constructor
  · exact norm_pos_iff.mp ((norm_pos_iff.mpr (by exact_mod_cast Nat.card_pos.ne')).trans_le h)
  · change ‖LinearMap.det (1 - Tate.mapEnd ℓ g ^ n)‖ ≤ _
    rw [← map_pow, ← map_one (Tate.mapEnd (G := G.ratPt) ℓ), ← map_sub]
    exact (Tate.norm_det_le _ i hi (fun x => sub_eq_zero.mpr (he x).symm)
      (surj_smul a _ hl) (finite_torsion a _ hl)).trans h

/-- If `s` and `g` intertwine and alternating traces account for the
norms of fixed subgroup orders, then Kummer is an isomorphism and
alternating traces equal Tate determinants. -/
public theorem compare [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness] [IsIso s]
    (square : ∀ x, Kummer.rational hl a ((Tate.map ℓ g).dualMap x) =
      pullQ ℓ 1 s (Kummer.rational hl a x)) :
    Bijective (Kummer.rational hl a) ∧
    ∀ n : ℕ, LinearMap.det (1 - Tate.map ℓ g ^ n) = alternating ℓ s n := by
  have := a.smooth
  have fin := Finiteness.smooth G.alg.π hl
  have := fin.finiteQ
  have := Tate.finiteV _ _ (finite_torsion a (Sp.pt (.id K)) hl)
  obtain ⟨t,h1,ht,tr⟩ := factor hl a fin s
  have hs := Spectral.roots_le σ (Kummer.rational_inj hl a) square
  rw [Spectral.dual] at hs
  have he : ((Tate.map ℓ g).charpoly.map σ).roots = t := by
    apply no_extras (hs.trans h1) ht
    intro n hn
    rw [← tr, ← Spectral.det_one_sub, norm_algebraMap', norm_algebraMap',
      map_ne_zero_iff σ (σ).injective]
    exact det_le hl a s g count n hn
  have hc : (((Tate.map ℓ g).dualMap).charpoly.map σ).roots =
      ((pullQ ℓ 1 s).charpoly.map σ).roots := by
    rw [Spectral.dual]
    exact le_antisymm hs (he.symm ▸ h1)
  refine ⟨⟨Kummer.rational_inj hl a, ?_⟩, ?_⟩
  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (Kummer.rational_inj hl a)
    simpa only [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map,
      LinearMap.charpoly_natDegree] using congrArg Multiset.card hc
  · intro n
    apply (σ).injective
    rw [Spectral.det_one_sub, tr, he]

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
