module

public import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairFactorProof

/-!
# Pair factors with spherical representations
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.PairProof

open Extensions

open BZ MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K}


public lemma letter_toIrr {l : Letter K} (h : l.Unramified) :
    l.toIrr = .ofChar l.toIrr.central :=
  (Irr.ofChar_central (x := l.toIrr) h.1).symm

lemma tensor_zero (m : Multiset ℂ) : m.tensor 0 = 0 := by
  simp [Multiset.tensor]

lemma tensor_one (m : Multiset ℂ) : m.tensor {1} = m := by
  simpa [Multiset.tensor] using Multiset.bind_singleton m id

variable [Operations K]

public lemma letter_nu {l : Letter K} (h : l.Unramified) :
    ∃ z : ℂ, l.toIrr = (Irr.ofChar 1).nu z ∧ l.root = (resCard K : ℂ) ^ (-z) := by
  obtain ⟨z, hu⟩ : ∃ z, l.toIrr.central = LocalChar.normPow K z :=
    ⟨_, h.2.eq_unram⟩
  refine ⟨z, ?_, ?_⟩
  · rw [Irr.nu, Operations.twist_ofChar, one_mul]
    exact (letter_toIrr h).trans (congrArg _ hu)
  · rw [Letter.root, ← normPow_uniformizer, ← hu]

variable [Satake.Classify] {π τ : Irr K}

public lemma blocks_sph (hπ : π.Spherical) :
    π.blocks = (π.support.map Letter.toIrr).bind Irr.blocks := by
  simp only [hπ.data.blocks, Multiset.bind_map, Operations.blocks_letter,
    Multiset.bind_singleton]

section
variable [PairRoots K]

lemma roots_sph (hπ : π.Spherical) (τ : Irr K) :
    pairRoots π τ = π.satake.tensor (pairRoots (.ofChar 1) τ) := by
  rw [PairRoots.blocks (blocks_sph hπ), Irr.satake, Multiset.tensor,
    Multiset.bind_map, Multiset.bind_map]
  refine Multiset.bind_congr fun l hl => ?_
  obtain ⟨z, e, he⟩ := letter_nu (hπ.data.unramified l hl)
  rw [e, PairRoots.nu, he]

lemma roots_std (hπ : π.Spherical) : pairRoots π (.ofChar 1) = π.satake := by
  rw [roots_sph hπ, PairRoots.ofChar, mul_one, LocalChar.unramified_one.roots_eq]
  exact tensor_one _

lemma L_ram (hπ : π.Spherical) (hτ : τ.Spherical) {χ : LocalChar K} (hχ : ¬ χ.Unramified) :
    pairL (π.twist χ) τ = 1 := by
  rw [pairL, PairRoots.twist, roots_sph hπ, ← PairRoots.twist,
    PairRoots.symm, roots_sph hτ, Operations.twist_ofChar, one_mul,
    PairRoots.ofChar, one_mul, LocalChar.roots_eq_zero hχ,
    tensor_zero, tensor_zero, ofRoots_zero]

end

variable [PairFactors K]

lemma conductor_sph (hπ : π.Spherical) (τ : Irr K) :
    pairConductor π τ = π.rank * pairConductor (.ofChar 1) τ := by
  rw [PairFactors.conductor_blocks (blocks_sph hπ), Multiset.map_map]
  have hc := hπ.data.card
  rw [Irr.satake, Multiset.card_map] at hc
  rw [← hc, ← nsmul_eq_mul, ← Multiset.sum_replicate, ← Multiset.map_const']
  congr 1
  refine Multiset.map_congr rfl fun l hl => ?_
  obtain ⟨z, e, -⟩ := letter_nu (hπ.data.unramified l hl)
  rw [Function.comp_apply, e, PairFactors.conductor_nu]

lemma conductor_std (hπ : π.Spherical) : pairConductor π (.ofChar 1) = 0 := by
  rw [conductor_sph hπ, PairFactors.conductor_ofChar, mul_one, LocalChar.conductor_one,
    Nat.cast_zero, mul_zero]

lemma epsilon_one (hψ : ψ ≠ 1) (hπ : π.Spherical)
    (h : pairEpsilon ψ (.ofChar 1) τ = 1) : pairEpsilon ψ π τ = 1 := by
  rw [PairFactors.blocks hψ (blocks_sph hπ), Multiset.map_map]
  refine Multiset.prod_eq_one fun _ ha => ?_
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨z, e, -⟩ := letter_nu (hπ.data.unramified l hl)
  rw [Function.comp_apply, e, PairFactors.nu hψ, h, map_one]

public theorem proveSpherical [PairRoots K] [LocalTateAt K] : PairSpherical K where
  roots := roots_sph
  roots_std := roots_std
  roots₂ hπ hτ := by rw [roots_sph hπ, PairRoots.symm, roots_std hτ]
  conductor := conductor_sph
  conductor_std := conductor_std
  conductor₂ hπ hτ := by
    rw [conductor_sph hπ, PairFactors.conductor_symm, conductor_std hτ, mul_zero]
  epsilon hψ h _ _ hπ hτ := by
    apply epsilon_one hψ hπ
    rw [PairFactors.symm hψ]
    apply epsilon_one hψ hτ
    rw [PairFactors.ofChar hψ, mul_one, tate_unram hψ h LocalChar.unramified_one]
  ord_ram hψ _ _ hπ hτ _ hχ z := by
    rw [pairGamma_eq, L_ram hπ hτ hχ, Operations.dual_twist,
      L_ram hπ.data.dual hτ.data.dual (LocalChar.unramified_inv.not.mpr hχ),
      map_one, mul_one, div_one]
    exact (PairFactors.degree hψ ..).ord z

end OAI.NumberTheory.Langlands.FiniteRS.PairProof
