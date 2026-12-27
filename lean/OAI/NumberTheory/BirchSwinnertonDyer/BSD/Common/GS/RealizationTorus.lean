module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.splitTorus.LieSplitTorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap

/-!
# Split tori

We relate the standard coordinates of a split torus (also fixing the
positive Betti generator on each factor) to our coefficient coordinates.
In standard coordinates:

* The period matrix (Lie basis from logarithmic coordinates) is 2πi
  times the identity matrix.
* Galois acts by the cyclotomic character.
* The map on Betti realizations induced by a homomorphism is exactly
  the corresponding matrix of exponents.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix
open Complex (I)

namespace BSD.Common.GS

open P4 Gm

variable (p : Nat.Primes)
variable (ι : Type) [Fintype ι]

namespace splitTorus

local notation "T" => splitTorus ℚ ι
local notation "π" => piπ (fun _ : ι => Gm ℚ)
local notation "inc" => piι (fun _ : ι => Gm ℚ)

/-- The standard Betti coordinates. -/
def bettiPeriodEquiv : (ι → ℤ) ≃ₗ[ℤ] (T).betti :=
  (LinearEquiv.piCongrRight (fun _ => Gm.bettiPeriodEquiv ℚ)).trans
    (bettiPi (fun _ : ι => Gm ℚ)).symm

/-- From standard to coefficient coordinates. -/
def cofBasisEquiv : (ι → ℤ) ≃ₗ[ℤ] ((T).cofShape → ℤ) :=
  (bettiPeriodEquiv ι).trans (T).ofBetti

variable {ι}

lemma proj_bettiPeriodEquiv (x : ι → ℤ) (i : ι) :
    (π i).onBetti (bettiPeriodEquiv ι x) = Gm.bettiPeriodEquiv ℚ (x i) := by
  change bettiPi _ (bettiPeriodEquiv ι x) i = _
  rw [bettiPeriodEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma proj_cofBasisEquiv (x : ι → ℤ) (i : ι) :
    (π i).cof.matrix *ᵥ cofBasisEquiv ι x = Gm.cofBasisEquiv (x i) := by
  apply (Gm ℚ).perZ_injective
  rw [(π i).perZ_cof, cofBasisEquiv, Gm.cofBasisEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, perZ_ofBetti, perZ_ofBetti]
  exact congrArg Subtype.val (proj_bettiPeriodEquiv x i)

lemma proj_ext {x y : (T).cofShape → ℤ}
    (h : ∀ i, (π i).cof.matrix *ᵥ x = (π i).cof.matrix *ᵥ y) : x = y := by
  obtain ⟨x, rfl⟩ := (cofBasisEquiv ι).surjective x
  obtain ⟨y, rfl⟩ := (cofBasisEquiv ι).surjective y
  apply congrArg
  funext i
  apply Gm.cofBasisEquiv.injective
  rw [← proj_cofBasisEquiv, ← proj_cofBasisEquiv]
  exact h i

lemma cofBasisEquiv_single [DecidableEq ι] (i : ι) :
    cofBasisEquiv ι (Pi.single i 1) = (inc i).cof.matrix *ᵥ cofGen := by
  apply proj_ext
  intro j
  rw [proj_cofBasisEquiv, mulVec_mulVec, ← Coeff.comp_matrix, ← NatHom.comp_cof]
  rcases eq_or_ne i j with rfl | h
  · rw [piι_π_same, NatHom.id_cof, Coeff.id_matrix, one_mulVec,
      Pi.single_eq_same, Gm.cofBasisEquiv_one]
  · rw [piι_π_ne _ h, NatHom.zero_cof, Coeff.zero_matrix, zero_mulVec,
      Pi.single_eq_of_ne h.symm, map_zero]

variable (ι)

/-- The unimodular matrix from standard coordinates. -/
def cofMat : Matrix (T).cofShape ι ℤ :=
  of fun i j => ((inc j).cof.matrix *ᵥ cofGen) i

def cofMatInv : Matrix ι (T).cofShape ℤ :=
  LinearMap.toMatrix' (cofBasisEquiv ι).symm.toLinearMap

variable {ι}

lemma cofMat_col (j : ι) :
    (cofMat ι).col j = (inc j).cof.matrix *ᵥ cofGen := rfl

lemma cofMat_mulVec (x : ι → ℤ) :
    cofMat ι *ᵥ x = cofBasisEquiv ι x := by
  classical
  have : cofMat ι = LinearMap.toMatrix' (cofBasisEquiv ι).toLinearMap :=
    Matrix.ext fun i j => congrFun (cofBasisEquiv_single j).symm i
  rw [this, LinearMap.toMatrix'_mulVec]
  rfl

lemma cofMatInv_mulVec (x : (T).cofShape → ℤ) :
    cofMatInv ι *ᵥ x = (cofBasisEquiv ι).symm x :=
  LinearMap.toMatrix'_mulVec (cofBasisEquiv ι).symm.toLinearMap x

variable (ι)

lemma cofMat_mul_inv : cofMat ι * cofMatInv ι = 1 := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, cofMatInv_mulVec, cofMat_mulVec, LinearEquiv.apply_symm_apply, one_mulVec]

lemma cofMat_inv_mul [DecidableEq ι] : cofMatInv ι * cofMat ι = 1 := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, cofMat_mulVec, cofMatInv_mulVec, LinearEquiv.symm_apply_apply, one_mulVec]

lemma act_cofMat (σ : GalAbs ℚ) :
    (T).cof.act p σ * (cofMat ι).castInt _ =
      (cyc ℚ p σ).val • (cofMat ι).castInt _ := by
  -- Each column comes from an equivariant map.
  ext i j
  let e := Gm.cofIso.hom ≫ (inc j).cof
  have he : e.matrix.col () = (cofMat ι).col j := by
    unfold e
    rw [Coeff.comp_matrix, ← mulVec_single_one, ← mulVec_mulVec,
      mulVec_single_one, Gm.cofIso_hom_col, cofMat_col]
  have h := e.act p σ
  rw [Coeff.tate_act, Matrix.mul_smul, Matrix.mul_one] at h
  simp only [mul_apply, Matrix.smul_apply, castInt_apply]
  simp_rw [← show ∀ k, e.matrix k () = cofMat ι k j from congrFun he]
  exact congrFun (congrFun h i) ()

lemma cof_act (σ : GalAbs ℚ) :
    (T).cof.act p σ = (cyc ℚ p σ).val • 1 := by
  have h := congrArg (· * (cofMatInv ι).castInt _) (act_cofMat p ι σ)
  rw [Matrix.mul_assoc, Matrix.smul_mul, ← castInt_mul,
    cofMat_mul_inv, castInt_one, Matrix.mul_one] at h
  exact h

/-- The coefficient of a split torus is a sum of Tate coefficients. -/
def cofIso (a : Shape) : (Coeff.triv a).twist ≅ (splitTorus ℚ a).cof :=
  Coeff.Hom.iso ⟨cofMat a, by
    intro p σ
    rw [act_cofMat, Coeff.twist_act, Coeff.triv_act, Matrix.mul_smul, Matrix.mul_one]⟩
    (cofMatInv a) (cofMat_inv_mul a) (cofMat_mul_inv a)

lemma cofIso_hom_matrix (a : Shape) : (cofIso a).hom.matrix = cofMat a := rfl
lemma cofIso_inv_matrix (a : Shape) : (cofIso a).inv.matrix = cofMatInv a := rfl

variable {ι}

lemma cofMat_proj (i : ι) (x : ι → ℤ) :
    (π i).cof.matrix *ᵥ (cofMat ι *ᵥ x) = x i • cofGen := by
  rw [cofMat_mulVec, proj_cofBasisEquiv, Gm.cofBasisEquiv_apply]

lemma cofMat_proj_apply [DecidableEq ι] (i : ι) (k : (Gm ℚ).cofShape) (j : ι) :
    ((π i).cof.matrix * cofMat ι) k j = if j = i then cofGen k else 0 := by
  have e := congrFun (cofMat_proj i (Pi.single j 1)) k
  rw [mulVec_mulVec, mulVec_single_one] at e
  simpa [Pi.single_apply, eq_comm] using e

lemma cofMat_proj_cast {R : Type*} [CommRing R] (i : ι) (x : ι → R) :
    (π i).cof.matrix.castInt R *ᵥ ((cofMat ι).castInt R *ᵥ x) =
      Gm.cofIso.hom.matrix.castInt R *ᵥ (fun _ => x i) := by
  classical
  rw [mulVec_mulVec, ← castInt_mul, Gm.cofIso_hom_mulVec_cast]
  funext k
  simp only [mulVec, dotProduct, castInt_apply]
  simp -index only [cofMat_proj_apply]
  simp [mul_comm]

lemma per_cofMat_apply (x : ι → ℂ) (i : ι) :
    lieEquiv ℂ ι ((T).per ((cofMat ι).castInt ℂ *ᵥ x)) i =
      x i * (2 * Real.pi * I) := by
  change Gm.dlog ℂ ((π i).lieOver ℂ _) = _
  rw [← (π i).per_cof, cofMat_proj_cast, Gm.dlog_cofIso]

lemma perZ_cofMat_apply (x : ι → ℤ) (i : ι) :
    lieEquiv ℂ ι ((T).perZ (cofMat ι *ᵥ x)) i =
      x i * (2 * Real.pi * I) := by
  change Gm.dlog ℂ ((π i).lieOver ℂ _) = _
  rw [← (π i).perZ_cof, cofMat_proj, map_zsmul, map_zsmul, dlog_cofGen, zsmul_eq_mul]

variable (ι) in
lemma perMatrix_cofMat [DecidableEq ι] :
    (T).perMatrix (lieBasis ℚ ι) * (cofMat ι).castInt ℂ = (2 * Real.pi * I) • 1 := by
  apply ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, perMatrix_mulVec, lieBasisOver, lieBasis_equivFun,
    smul_mulVec, one_mulVec]
  funext i
  exact (per_cofMat_apply (Pi.single j 1) i).trans (mul_comm _ _)

variable (ι) in
lemma perMatrix_eq :
    (T).perMatrix (lieBasis ℚ ι) = (2 * Real.pi * I) • (cofMatInv ι).castInt ℂ := by
  classical
  rw [← Matrix.mul_one ((T).perMatrix _), ← castInt_one,
    ← cofMat_mul_inv, castInt_mul, ← Matrix.mul_assoc, perMatrix_cofMat,
    Matrix.smul_mul, Matrix.one_mul]

lemma tate_cofMat (x : ι → ℤ_[p]) (i : ι) :
    (π i).onTp p ((T).tateCofEquiv p ((cofMat ι).castInt _ *ᵥ x)) =
      bettiGenT p (x i) := by
  rw [← (π i).tateCofEquiv_cof, cofMat_proj_cast, tateCofEquiv_cofIso]

lemma endpoint_cofMat (n : ℕ) (x : ι → ℤ) (i : ι) :
    (unit (((T).emptyMotive.endpoint n (cofMat ι *ᵥ x)) i)).val =
      bettiRoot n ^ x i := by
  change (unit ((π i).onPts _ ((T).emptyMotive.endpoint n (cofMat ι *ᵥ x)))).val = _
  rw [← (π i).endpoint_cof, cofMat_proj, OneMotive.endpoint_zsmul,
    unit_zsmul, Units.val_zpow_eq_zpow_val, endpoint_cofGen]

end splitTorus

lemma NatHom.zsmul_cof {Y Z : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV]
    (u : Y ⟶ Z) (n : ℤ) :
    (n • u).cof = n • u.cof :=
  map_zsmul (cofHom Y Z) n u

namespace splitTorus

variable {ι} {κ : Type} [Fintype κ]

lemma torusChar_cof_apply (m : ι → ℤ) (k : (Gm ℚ).cofShape) (i : ι) :
    ((torusChar ℚ m).cof.matrix * cofMat ι) k i = m i * cofGen k := by
  have h : ((torusChar ℚ m).cof.matrix * cofMat ι).col i =
      (torusChar ℚ m).cof.matrix *ᵥ (cofMat ι).col i := rfl
  rw [cofMat_col, mulVec_mulVec, ← Coeff.comp_matrix, ← NatHom.comp_cof,
    ι_torusChar, NatHom.zsmul_cof, NatHom.id_cof, Coeff.zsmul_matrix,
    Coeff.id_matrix, smul_mulVec, one_mulVec] at h
  exact congrFun h k

lemma torusChar_cof (m : ι → ℤ) :
    (torusChar ℚ m).cof.matrix * cofMat ι =
      Gm.cofIso.hom.matrix * of (fun _ => m) := by
  ext k i
  rw [torusChar_cof_apply, mul_apply]
  change _ = ∑ _ : Unit, Gm.cofIso.hom.matrix.col () k * m i
  rw [Fintype.sum_unique, cofIso_hom_col, mul_comm]

lemma torusMap_cof (M : Matrix κ ι ℤ) :
    (torusMap ℚ M).cof.matrix * cofMat ι = cofMat κ * M := by
  classical
  apply ext_of_mulVec_single
  intro i
  apply proj_ext
  intro j
  rw [← mulVec_mulVec (M := cofMat κ), cofMat_proj,
    mulVec_mulVec, ← Matrix.mul_assoc,
    ← Coeff.comp_matrix, ← NatHom.comp_cof, torusMap_π, torusChar_cof,
    ← mulVec_mulVec, cofIso_hom_mulVec, mulVec_single_one, mulVec_single_one]
  rfl

lemma torusMap_cof_matrix (M : Matrix κ ι ℤ) :
    (torusMap ℚ M).cof.matrix = cofMat κ * M * cofMatInv ι := by
  rw [← torusMap_cof, Matrix.mul_assoc, cofMat_mul_inv, Matrix.mul_one]

lemma torusMap_bettiMat (M : Matrix κ ι ℤ) :
    (torusMap ℂ M : (splitTorus ℚ ι).HomOver (splitTorus ℚ κ) ℂ).bettiMat * cofMat ι =
      cofMat κ * M := by
  have e : (torusMap ℚ M).baseChange ℂ = torusMap ℂ M :=
    bc_torusMap (algebraMap ℚ ℂ) _
  rw [← e, ← NatHom.cof_matrix, torusMap_cof]

lemma torusMap_geoMat (M : Matrix κ ι ℤ) :
    (torusMap _ M :
      (splitTorus ℚ ι).HomOver (splitTorus ℚ κ) (AlgebraicClosure ℚ)).geoMat * cofMat ι =
      cofMat κ * M := by
  have e : (torusMap ℚ M).baseChange (AlgebraicClosure ℚ) = torusMap (AlgebraicClosure ℚ) M :=
    bc_torusMap (algebraMap ℚ _) _
  rw [← e, NatHom.baseChange_geoMat, torusMap_cof]

end splitTorus

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
