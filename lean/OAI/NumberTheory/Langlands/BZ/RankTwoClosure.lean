module

public import OAI.NumberTheory.Langlands.BZ.RankTwo
import OAI.NumberTheory.Langlands.BZ.CutSpectrum
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure
import OAI.NumberTheory.Langlands.SmRep.JordanHolder

/-!
# Closure for RankTwo
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Polynomial

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {π : SmRep (MGL 2 K)} {x y : Letter K}

local notation "J" => jacquet 1 1 (n := 2) rfl

private lemma pairs_two (hπ : π.Irred) :
    pairs (J π) = properCuts {Irr.ofRep π} := by
  rw [properCuts, coprod_singleton, Irr.cuts_ofRep hπ, ← filter_cutsRep]
  refine Multiset.filter_congr fun p hp => ?_
  have := rank_cutsRep hp
  omega

private lemma cross_unlinked [Classification K] (hu : x.toSeg.Unlinked y.toSeg) :
    ∃ z, x.toIrr.cross y.toIrr = {z} := by
  have hp : PairwiseUnlinked (x.toIrr.blocks + y.toIrr.blocks) := by
    rw [Letter.blocks_toIrr, Letter.blocks_toIrr]
    exact (PairwiseUnlinked.singleton _).add (.singleton _) (by simpa using hu)
  rw [← x.toIrr.ofRep_rep, ← y.toIrr.ofRep_rep] at hp
  have h := (hp.prodAt_unlinked rfl x.toIrr.irred y.toIrr.irred).1
  exact ⟨_,constituents_irred h⟩

private lemma mem_two [HopfTheory K] (hs : (Irr.ofRep π).support = {x,y}) :
    Irr.ofRep π ∈ x.toIrr.cross y.toIrr := by
  have h := (Irr.mem_letters_iff (l := [x,y])).mpr hs
  simpa using h

private lemma quadratic [HopfTheory K] (hπ : π.Irred) (hs : (Irr.ofRep π).support = {x,y}) (u : Kˣ) :
    aeval (jacquetTwoAction π u)
      ((X - C (x.toIrr.central u : ℂ)) * (X - C (y.toIrr.central u : ℂ))) = 0 := by
  have hf := finiteLength_jacquet 1 1 rfl hπ.finiteLength
  have h := aeval_pairs u hf 1
  simp only [one_smul, one_mul] at h
  have hp := properCuts_mono (Multiset.singleton_le.mpr (mem_two hs))
  rw [← pairs_two hπ, Irr.properCuts_pair x.cuspidal y.cuspidal x.pos y.pos] at hp
  have hd := Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
    (f := fun p : Irr K × Irr K => X - C (p.1.central u : ℂ)) hp)
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.map_singleton,
    Multiset.prod_singleton, Multiset.prod_singleton] at hd
  obtain ⟨_,e⟩ := hd
  rw [e, jacquetTwoAction, map_mul, h, zero_mul]

private lemma eigen [HopfTheory K] [Classification K] (hπ : π.Irred) (hs : (Irr.ofRep π).support = {x,y})
    (hu : x.toSeg.Unlinked y.toSeg) (u : Kˣ) :
    Module.End.HasEigenvalue (jacquetTwoAction π u) (x.toIrr.central u : ℂ) := by
  obtain ⟨z,hz⟩ := cross_unlinked hu
  have h := mem_two hs
  rw [hz, Multiset.mem_singleton] at h
  subst z
  refine hasEigenvalue_pairs u (finiteLength_jacquet 1 1 rfl hπ.finiteLength)
    (p := (x.toIrr, y.toIrr)) ?_
  rw [pairs_two hπ, ← hz, Irr.properCuts_pair x.cuspidal y.cuspidal x.pos y.pos]
  simp

end

public theorem rankTwo : AllRankTwo := by
  intro K _
  let := classification K
  let := hopfTheory K
  exact {
    jacquet_two_quadratic := fun h _ _ hs => quadratic h hs
    jacquet_two_eigenvalue := fun h _ _ hs hu => eigen h hs hu
  }

end OAI.NumberTheory.Langlands.BZ
