module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.LocalRing.Length

/-!
# Length-one modules over a local ring

For support devissage in G.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

namespace OAI.NumberTheory.Langlands.AG.SimpleStalk

variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

def scale (M : ModuleCat.{0} R) (u : Rˣ) : M ≅ M where
  hom := (u:R) • 𝟙 M
  inv := (↑u⁻¹:R) • 𝟙 M
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

lemma scale_nat (u : Rˣ) (f : M ⟶ N) :
    (scale M u).hom ≫ f = f ≫ (scale N u).hom := by simp [scale]

lemma scale_mul (u v : Rˣ) : scale M (u*v) = scale M u ≪≫ scale M v := by
  ext
  simp [scale, smul_smul, mul_comm]

variable [IsLocalRing R]

abbrev res (R : Type) [CommRing R] [IsLocalRing R] := ModuleCat.of R (ResidueField R)

lemma length_res : Module.length R (res R) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
    ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl ..⟩⟩)

lemma iso_res (h : Module.length R M = 1) : Nonempty (M ≅ res R) := by
  obtain ⟨I,hI,e⟩ := isSimpleModule_iff_quot_maximal.mp (Module.length_eq_one_iff.mp h)
  obtain rfl := eq_maximalIdeal hI
  exact ⟨e.some.toModuleIso⟩

lemma iso (h : Module.length R M = 1) (h' : Module.length R N = 1) :
    Nonempty (M ≅ N) :=
  ⟨(iso_res h).some ≪≫ (iso_res h').some.symm⟩

private lemma res_scale (f : ResidueField R ≃ₗ[R] ResidueField R) :
    ∃ u : Rˣ, ∀ x, f x = (u : R) • x := by
  obtain ⟨a,h⟩ := residue_surjective (f 1)
  have : IsUnit a := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, h]
    simp
  obtain ⟨u,rfl⟩ := this
  use u
  intro x
  obtain ⟨b,rfl⟩ := residue_surjective x
  change f (algebraMap _ _ b) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← h]
  simp [Algebra.smul_def, residue, mul_comm]

lemma aut_scale (h : Module.length R M = 1) (f : M ≅ M) :
    ∃ u, f = scale M u := by
  obtain ⟨e⟩ := iso_res h
  let g := e.symm ≪≫ f ≪≫ e
  obtain ⟨u,hu⟩ := res_scale g.toLinearEquiv
  have eq : g.hom = (scale (res R) u).hom := by ext x; exact hu x
  use u
  apply Iso.ext
  rw [← cancel_epi e.inv, ← scale_nat, ← eq]
  simp [g]

lemma quotient_res [Module.Finite R M] (h : Module.length R M ≠ 0) :
    ∃ f : M ⟶ res R, Epi f := by
  have := Module.length_pos_iff.mp (pos_iff_ne_zero.mpr h)
  obtain ⟨s,hs⟩ := IsCoatomic.exists_coatom (α := Submodule R M)
  obtain ⟨e⟩ := iso_res (M := ModuleCat.of R (M ⧸ s))
    (Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr hs))
  let q := ModuleCat.ofHom s.mkQ
  have : Epi q := (ModuleCat.epi_iff_surjective _).mpr s.mkQ_surjective
  exact ⟨q ≫ e.hom, inferInstance⟩

abbrev copies (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) :=
  ModuleCat.of R (Fin n → res R)

lemma length_copies (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) :
    Module.length R (copies R n) = n := by
  change Module.length R (Fin n → res R) = _
  simp [Module.length_pi_of_fintype, show Module.length R (ResidueField R) = 1 from length_res]

lemma copies_succ (n : ℕ) :
    Nonempty (res R ⊞ copies R n ≅ copies R (n+1)) :=
  ⟨ModuleCat.biprodIsoProd _ _ ≪≫
    (Fin.consLinearEquiv R (fun _ => res R)).toModuleIso⟩

open ModuleCat (restrictScalars)

private lemma res_restrict :
    Nonempty (res R ≅ (restrictScalars (residue R)).obj (ModuleCat.of _ (ResidueField R))) := by
  exact ⟨Iso.refl _⟩

lemma restrict_iso (f : R →+* R) (g : ResidueField R →+* ResidueField R)
    (w : (residue R).comp f = g.comp (residue R))
    {n : ℕ} (hn : 0 < n)
    (hd : Module.finrank (ResidueField R)
      ((restrictScalars g).obj (ModuleCat.of _ (ResidueField R))) = n)
    (hm : Module.length R M = 1) :
    Nonempty ((restrictScalars f).obj M ≅ copies R n) := by
  let K := ModuleCat.of (ResidueField R) (ResidueField R)
  let e := (iso_res hm).some ≪≫ res_restrict.some
  refine ⟨(restrictScalars f).mapIso e ≪≫
    ((ModuleCat.restrictScalarsComp f (residue R)).app K).symm ≪≫ ?_⟩
  rw [w]
  refine (ModuleCat.restrictScalarsComp _ _).app K ≪≫ ?_
  have := Module.finite_of_finrank_pos (hd.symm ▸ hn)
  exact (restrictScalars _).mapIso (Module.finBasisOfFinrankEq _ _ hd).equivFun.toModuleIso

omit [IsLocalRing R] in
lemma restrict_scale (f : R →+* R) (u v : Rˣ) (h : f u = (v : R)) :
    (restrictScalars f).mapIso (scale M v) = scale _ u := by
  ext x
  change (v:R) • (show M from x) = f u • (show M from x)
  rw [h]

end OAI.NumberTheory.Langlands.AG.SimpleStalk
