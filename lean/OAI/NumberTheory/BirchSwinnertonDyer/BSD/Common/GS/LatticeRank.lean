module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula

/-!
# Ranks of period lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS

lemma finrank_lattice_av {K : Type} [RCLike K] (G : GS K) [G.IsAV] :
    finrank ℤ G.lattice = finrank ℝ K * G.dim := by
  rw [← finrank_lie, finrank_mul_finrank]
  exact (Arch.lattice_isBaseChange G.lattice).finrank_eq.symm

lemma finrank_lattice_complex_torus (G : GS ℂ) [h : G.IsTorus] :
    finrank ℤ G.lattice = G.dim := by
  have : G.Split := h.geometric_split (.id ℂ)
  obtain ⟨e⟩ := this.exists_iso
  rw [(latticeEquiv e).finrank_eq]
  rw [(latticePi (fun _ : Fin G.dim => Gm ℂ)).finrank_eq, finrank_pi_fintype,
    ← Gm.periodEquiv.finrank_eq, finrank_self]
  simp

section

variable {F : Type} [RCLike F] {G H I : GS F}
  [G.IsSmooth] [H.IsSmooth] [I.IsSmooth] {u : G ⟶ H} {v : H ⟶ I}

lemma SmoothExact.smul_mem_range_onLattice (h : SmoothExact u v)
    (n : ℤ) (hn : ∀ x, n • x ∈ G.exp.range) (z : I.lattice) :
    n • z ∈ LinearMap.range v.onLattice := by
  obtain ⟨y,hy⟩ := h.surjective_lie z
  obtain ⟨x,hx⟩ := (h.exact _ (H.exp y)).mp (by rw [v.app_exp, hy]; exact z.property)
  obtain ⟨a,ha⟩ := hn x
  refine ⟨⟨n • y-u.lie a, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_lattice, map_sub, map_zsmul, ← u.app_exp, ha, map_zsmul, hx, sub_self]
  · change v.lie (n • y-u.lie a) = n • (z : I.Lie)
    rw [map_sub, map_zsmul, hy, (h.exact_lie _).mpr ⟨a,rfl⟩, sub_zero]

lemma SmoothExact.finrank_lattice_of_smul (h : SmoothExact u v)
    (n : ℤ) (hne : n ≠ 0) (hn : ∀ x, n • x ∈ G.exp.range) :
    finrank ℤ H.lattice = finrank ℤ G.lattice + finrank ℤ I.lattice := by
  have e := v.onLattice.ker.finrank_quotient_add_finrank
  rw [v.onLattice.quotKerEquivRange.finrank_eq, h.exact_onLattice.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj h.injective_onLattice] at e
  rw [← e, add_comm, add_right_inj]
  apply v.onLattice.range.finrank_le.antisymm
  let f : I.lattice →ₗ[ℤ] v.onLattice.range :=
    (n • LinearMap.id).codRestrict _ (h.smul_mem_range_onLattice n hn)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  exact fun _ _ ha => smul_right_injective _ hne (congrArg Subtype.val ha)

end

section

variable {R : Type} [CommRing R] {G H I : GS R}
  [G.IsSmooth] [H.IsSmooth] [I.IsSmooth] [G.GeomConnected]
  {u : G ⟶ H} {v : H ⟶ I}

lemma SmoothExact.finrank_betti [Algebra R ℂ] (h : SmoothExact u v) :
    finrank ℤ H.betti = finrank ℤ G.betti + finrank ℤ I.betti :=
  (h.bc (algebraMap R ℂ)).finrank_lattice_of_smul 1 one_ne_zero (fun _ =>
    G.surjective_expOver_complex _)

lemma SmoothExact.finrank_realLattice [Algebra R ℝ] (h : SmoothExact u v) :
    finrank ℤ H.realLattice = finrank ℤ G.realLattice + finrank ℤ I.realLattice :=
  (h.bc (algebraMap R ℝ)).finrank_lattice_of_smul 2 (by decide) (fun x => by
    rw [exp_range_real]
    exact ⟨x, by simp [two_smul]⟩)

end

variable {K : Type} [Field K]

lemma finrank_betti_av (G : GS K) [Algebra K ℂ] [G.IsAV] :
    finrank ℤ G.betti = 2 * G.dim := by
  rw [betti, finrank_lattice_av, dim_bc, Complex.finrank_real_complex]

lemma finrank_realLattice_av (G : GS K) [Algebra K ℝ] [G.IsAV] :
    finrank ℤ G.realLattice = G.dim := by
  rw [realLattice, finrank_lattice_av, dim_bc, finrank_self, one_mul]

lemma finrank_betti_torus (G : GS K) [Algebra K ℂ] [G.IsTorus] :
    finrank ℤ G.betti = G.dim := by
  rw [betti, finrank_lattice_complex_torus, dim_bc]

lemma finrank_realLattice_torus (G : GS K) [Algebra K ℝ] [G.IsSplitTorus] :
    finrank ℤ G.realLattice = 0 :=
  finrank_zero_of_subsingleton

lemma finrank_betti_split (G : GS K) [Algebra K ℝ] [Algebra K ℂ] [hG : G.IsSplitSemiAV] :
    finrank ℤ G.betti = G.dim + finrank ℤ G.realLattice := by
  obtain ⟨T,A,u,v,hT,h⟩ := hG.exists_split_extension
  rw [h.finrank_betti, h.dim, h.finrank_realLattice, finrank_betti_torus T,
    finrank_betti_av, finrank_realLattice_torus T, finrank_realLattice_av,
    zero_add, two_mul, add_assoc]

lemma realComponents_torus (G : GS K) [Algebra K ℝ] [h : G.IsSplitTorus] :
    G.realComponents = 2 ^ G.dim := by
  obtain ⟨e⟩ := h.split.exists_iso
  rw [realComponents_iso e, realComponents_splitTorus, Nat.card_fin]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
