module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Archimedean sectors

We index by elements γ of Gal(ℚbar/ℚ) fixing i. Their value under the
distinguished embedding `qbarComplex` labels the sector/actual complex
embedding. Thus in a convention using frame representatives (g_x),
we have (g_x = γ^{-1}).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

theorem exists_iQbar : ∃ i : AlgebraicClosure ℚ, qbarComplex i = Complex.I := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (n := 2) (by decide)
  have : qbarComplex i ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hi, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
  · exact ⟨i, h⟩
  · exact ⟨-i, by rw [map_neg, h, neg_neg]⟩

/-- The algebraic number mapping to i under our chosen embedding. -/
def iQbar : AlgebraicClosure ℚ := exists_iQbar.choose

@[simp] theorem qbarComplex_iQbar : qbarComplex iQbar = Complex.I := exists_iQbar.choose_spec

theorem iQbar_sq : iQbar ^ 2 = -1 := by
  exact qbarComplex.injective (show qbarComplex _ = qbarComplex _ from by
    rw [map_pow, map_neg, map_one, qbarComplex_iQbar, Complex.I_sq])

theorem gal_isLocallyConstant (x : AlgebraicClosure ℚ) :
    IsLocallyConstant (fun g : GalAbs ℚ => g x) := by
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro g
  have h : IsOpen {h : GalAbs ℚ | (g⁻¹ * h) x = x} :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage
      (continuous_const.mul continuous_id)
  convert h using 1
  ext h
  exact (g.symm_apply_eq).symm

def gaussSub : OpenSubgroup (GalAbs ℚ) :=
  ⟨MulAction.stabilizer (GalAbs ℚ) iQbar, stabilizer_isOpen_of_isIntegral iQbar⟩

end BSD.Common

namespace BSD
open Common

/-- Archimedean sectors. A sector is labeled by a Galois element γ fixing i;
its embedding is x ↦ qbarComplex (γ x). -/
abbrev ArchSector := ↥gaussSub

namespace ArchSector


/-- The Galois element corresponding to a sector. -/
abbrev gal (γ : ArchSector) : GalAbs ℚ := γ.val

@[simp] theorem gal_I (γ : ArchSector) : γ.gal iQbar = iQbar := γ.property

/-- The complex embedding for a sector. -/
def emb (γ : ArchSector) : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := qbarComplex.comp γ.gal.toAlgHom

instance : CompactSpace ArchSector :=
  isCompact_iff_compactSpace.mp gaussSub.isClosed.isCompact

@[simp] theorem emb_I (γ : ArchSector) : γ.emb iQbar = Complex.I := by
  change qbarComplex (γ.gal iQbar) = Complex.I
  rw [gal_I, qbarComplex_iQbar]

theorem isLocallyConstant_gal (x : AlgebraicClosure ℚ) :
    IsLocallyConstant (fun γ : ArchSector => γ.gal x) :=
  (gal_isLocallyConstant x).comp_continuous continuous_subtype_val

/-- Evaluate an algebraic number on archimedean sectors. -/
def eval : AlgebraicClosure ℚ →ₐ[ℚ] LocallyConstant ArchSector ℂ where
  toFun x := ⟨fun γ => γ.emb x, (isLocallyConstant_gal x).comp qbarComplex⟩
  map_one' := LocallyConstant.ext fun γ => γ.emb.map_one
  map_zero' := LocallyConstant.ext fun γ => γ.emb.map_zero
  map_mul' _ _ := LocallyConstant.ext fun γ => γ.emb.map_mul _ _
  map_add' _ _ := LocallyConstant.ext fun γ => γ.emb.map_add _ _
  commutes' _ := LocallyConstant.ext fun γ => γ.emb.commutes _

@[simp] theorem eval_apply (x : AlgebraicClosure ℚ) (γ : ArchSector) :
    eval x γ = γ.emb x := rfl

end BSD.ArchSector

end OAI.NumberTheory.BirchSwinnertonDyer
