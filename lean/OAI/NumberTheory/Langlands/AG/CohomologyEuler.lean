module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.AltSum
public import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.NumberTheory.Langlands.AG.DeltaEuler
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Euler characteristic

Defined without hypotheses. We prove the usual properties given the cohomology
and coherence APIs. Some results take a class instance on `pt k`; this is
canonical (import the scheme-theory API for these instances).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC

section
variable {k : Type} [CommRing k] {X Y : Space k}
  [HigherAPI] [QcSepScheme (pt k)]

lemma HigherAPI.cd_coh (X : Space k) [QcSepScheme X] :
    ∃ d : ℕ, ∀ i ≥ d, ∀ M : QC X, IsZero (M.H i) := by
  obtain ⟨d, h⟩ := cd (toPt X)
  exact ⟨d, fun i hi M => (evalPt k).map_isZero (h i hi M)⟩

lemma HigherAPI.leray_coh [QcSepScheme X] [QcSepScheme Y]
    {f : X ⟶ Y} {M : QC X} (h : M.AcyclicOver f) (i : ℕ) :
    Nonempty (M.H i ≅ ((push f).obj M).H i) := by
  obtain ⟨e⟩ := leray h (toPt Y) i
  exact ⟨(evalPt k).mapIso e⟩

end

open Module

variable {k : Type} [Field k]

lemma SEPair.finrank {V W U : ModuleCat.{0} k}
    {f : U ⟶ V} {g : V ⟶ W} (s : SEPair f g) [Module.Finite k V] :
    finrank k V = finrank k U + finrank k W := by
  have e : f.hom.range = g.hom.ker :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp s.exact
  have inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective _).mp s.mono_f
  rw [← LinearMap.finrank_range_add_finrank_ker g.hom, ← e,
    LinearMap.finrank_range_of_inj inj, (ModuleCat.epi_iff_range_eq_top _).mp s.epi_g,
    finrank_top, add_comm]

lemma finrank_eq_zero_of_isZero {V : ModuleCat.{0} k} (h : IsZero V) :
    finrank k V = 0 :=
  letI := ModuleCat.subsingleton_of_isZero h
  Module.finrank_zero_of_subsingleton

namespace QC

variable {X Y : Space k} {M N : QC X} {P : QC Y}

/-- Euler characteristic. Totalized: for usual interpretation, one
needs finite-dimensional and bounded cohomology. -/
def chi (M : QC X) : ℤ := altSum fun i => finrank k (M.H i)

lemma chi_eq (h : ∀ i, Nonempty (M.H i ≅ P.H i)) : M.chi = P.chi :=
  altSum_congr fun i => congrArg (Int.ofNat) (h i).some.toLinearEquiv.finrank_eq

lemma chi_iso (e : M ≅ N) : M.chi = N.chi :=
  chi_eq fun i => ⟨(coh X i).mapIso e⟩

lemma Acyclic.chi (h : M.Acyclic) : M.chi = finrank k (M.H 0) :=
  altSum_single (fun i => by simp [finrank_eq_zero_of_isZero (h i)])

lemma chi_zero (h : IsZero M) : M.chi = 0 := by
  have hh (i) : IsZero (M.H i) := (coh X i).map_isZero h
  rw [Acyclic.chi (M := M) (fun i => hh _), finrank_eq_zero_of_isZero (hh 0), Nat.cast_zero]

lemma chi_push [HigherAPI] [QcSepScheme (pt k)] [QcSepScheme X] [QcSepScheme Y]
    {f : X ⟶ Y} (h : M.AcyclicOver f) :
    ((push f).obj M).chi = M.chi :=
  (chi_eq (HigherAPI.leray_coh h)).symm

lemma add_chi [HigherAPI] [ProperAPI] [FTSep (pt k)] [FTSep X]
    (h : Proper (toPt X)) {L : QC X} {f : L ⟶ M} {g : M ⟶ N}
    (s : SEPair f g) (hL : L.IsFinite) (hM : M.IsFinite) (hN : N.IsFinite) :
    M.chi = L.chi + N.chi := by
  obtain ⟨d, hd⟩ := HigherAPI.cd_coh X
  refine (HigherAPI.les_coh X).add_altSum s
    (fun V => Module.Finite k V) (fun V => (finrank k V : ℤ)) ?_ ?_ ?_
    (h.finite_H hL) (h.finite_H hM) (h.finite_H hN) (n := d)
    (fun i hi => hd i hi _) (fun i hi => hd i hi _) (fun i hi => hd i hi _)
  · intro U V f hf _
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)
  · intro U h
    rw [finrank_eq_zero_of_isZero h, Nat.cast_zero]
  · intro U V W i p s _ _ _
    rw [s.finrank, Nat.cast_add]

end QC
end OAI.NumberTheory.Langlands.AG
