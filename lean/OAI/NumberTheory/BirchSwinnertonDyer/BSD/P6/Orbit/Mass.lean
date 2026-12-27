module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Regulator
public import Mathlib.NumberTheory.NumberField.ClassNumber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.CoindCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.Arch

/-!
# Orbit mass identity
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit

open NumberField InfinitePlace Common ArtinRep P1
open scoped Classical

section Trivial

variable (L : Type) [Field L] [NumberField L]

private theorem minus : ((triv L).coind ℚ).dMinus = nrComplexPlaces L := by
  let := Places.canonical L
  let : Fintype (IPlace L) := Fintype.ofFinite _
  have hp : ((triv L).coind ℚ).dPlus = Fintype.card (InfinitePlace L) := by
    have hp' (w : IPlace L) : (triv L).dPlusAt w = 1 := by
      apply Nat.cast_injective (R := ℂ)
      rw [dPlusAt_eq]
      norm_num
    rw [dPlus_coind]
    simp [hp']
    exact Fintype.card_congr IPlace.equivInfinite
  have hd := dPlus_add_dMinus ((triv L).coind ℚ)
  rw [dim_coind, dim_triv, mul_one, hp, card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← card_add_two_mul_card_eq_rank] at hd
  omega

private theorem arch_norm :
    ‖Y ((triv L).coind ℚ) 1‖ =
      Real.sqrt |(discr L : ℝ)| * (Real.pi⁻¹) ^ nrComplexPlaces L := by
  have hd : 0 < |(discr L : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero L)
  have hg : Complex.Gammaℝ (1 + 1) = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def]
    norm_num
    rw [Complex.cpow_neg, Complex.cpow_one]
  rw [Y, arch, logConductor_coind_triv, minus, Complex.Gammaℝ_one, one_pow, mul_one,
    one_mul, hg, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_exp]
  simp [Real.exp_half, Real.exp_log hd, -Real.log_abs]

private theorem zeta_mass :
    ‖xi ((triv L).coind ℚ) 0‖ =
      2 ^ Fintype.card (InfinitePlace L) * Units.regulator L * classNumber L /
        Units.torsionOrder L := by
  let := Places.canonical L
  have h : xi ((triv L).coind ℚ) 1 = Y ((triv L).coind ℚ) 1 * dedekindZeta_residue L := by
    have h := xi_coind_right (triv L)
    rw [invDim_triv, Y] at h
    exact MFunc.trivial_at_one L (xi_triv_nonneg L 1) h
  have hd : 0 < |(discr L : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero L)
  have hw : 0 < (Units.torsionOrder L : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos L)
  rw [← xi_triv_flip, sub_zero, h, norm_mul, arch_norm,
    Complex.norm_of_nonneg (dedekindZeta_residue_pos L).le,
    dedekindZeta_residue_def, card_eq_nrRealPlaces_add_nrComplexPlaces,
    mul_pow, pow_add, inv_pow]
  field_simp

theorem token_one : token L 1 =
    2 ^ Fintype.card (InfinitePlace L) * Units.regulator L * classNumber L /
      Units.torsionOrder L := by
  have h : Combo (rep (K := L) 1) (fun _ : Unit => triv L) (fun _ => 1) := by
    intro g
    rw [rep_character lisse_one]
    simp
  have e : xi ((rep (K := L) 1).coind ℚ) = xi ((triv L).coind ℚ) := by
    simpa using xi_combo (h.coind ℚ)
  rw [token, e, zeta_mass]

theorem token_rat : token ℚ 1 = 1 := by
  have hc : Fintype.card (InfinitePlace ℚ) = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
      Fintype.card_pos
  have hw : Units.torsionOrder ℚ = 2 :=
    Units.torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  have hR : Units.regulator ℚ = 1 := by
    have : IsEmpty {v : InfinitePlace ℚ // v ≠ Units.dirichletUnitTheorem.w₀} :=
      ⟨fun v => v.property (Subsingleton.elim _ _)⟩
    rw [Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]
  rw [token_one, hc, Rat.classNumber_eq, hw, hR]
  norm_num

end Trivial

variable {K L G : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [CommGroup G]
  (σ : G ≃* Gal(L/K)) (j : L →ₐ[K] AlgebraicClosure K)

@[expose] def project : GalAbs K →* G :=
  σ.symm.toMonoidHom.comp (GalAbs.quotient j).toMonoidHom

omit [NumberField K] [NumberField L] in
theorem project_surjective : Function.Surjective (project σ j) :=
  σ.symm.surjective.comp (GalAbs.quotient_surjective j)

theorem project_open : IsOpen ((project σ j).ker : Set (GalAbs K)) :=
  Subgroup.isOpen_mono (by
    intro g hg
    change σ.symm (GalAbs.quotient j g) = 1
    rw [show GalAbs.quotient j g = 1 from hg, map_one]) (GalAbs.quotient_openKer j)

variable [Fintype G]

private theorem combo : Combo ((triv L).coind K)
    (fun ξ : Ch G => rep (ξ.comp (project σ j))) (fun _ => 1) := by
  intro g
  have hr (ξ : Ch G) := rep_character (lisse_comp (project_open σ j) ξ) g
  rw [character_coind_triv_galois K L j]
  simp only [Int.cast_one, one_mul, hr, MonoidHom.comp_apply, ch_sum]
  have hd : Module.finrank K L = Fintype.card G := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr σ.toEquiv, Nat.card_eq_fintype_card]
  have h : project σ j g = 1 ↔ GalAbs.quotient j g = 1 := σ.symm.map_eq_one_iff
  simp only [hd, h]

theorem prod_token :
    ∏ ξ : Ch G, token K (ξ.comp (project σ j)) =
      2 ^ Fintype.card (InfinitePlace L) * Units.regulator L * classNumber L /
        Units.torsionOrder L := by
  have he : xi (((triv L).coind K).coind ℚ) = xi ((triv L).coind ℚ) :=
    xi_eq (congrFun (character_coind_coind ℚ K (triv L)))
  have h := xi_combo ((combo σ j).coind ℚ)
  simp only [he, zpow_one] at h
  rw [← zeta_mass, h, MFunc.prod_apply, norm_prod]
  · rfl
  · exact fun _ _ => xi_outside _ (by simp [InStrip])

/-- Orbit mass formula, allowing zero index. -/
theorem mass [Subsingleton (InfinitePlace K)]
    (w : InfinitePlace L) (hw : w.IsUnramified K) {β : L} (hβ : β ≠ 0)
    (u : G → (𝓞 L)ˣ) (hu : ∀ g, ((u g : 𝓞 L) : L) = σ g β / β) :
    ((aug u).index : ℝ) * Units.torsionOrder L * token K 1 =
      2 ^ Fintype.card G * classNumber L *
      ∏ ξ : Away (Ch G), (‖coeff σ w β ξ‖ / token K (ξ.val.comp (project σ j))) := by
  have hm := prod_token σ j
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1,
      show (1 : Ch G).comp (project σ j) = 1 from MonoidHom.ext fun _ => rfl,
      ← Fintype.card_congr (places σ w hw)] at hm
  let t := ∏ ξ : Away (Ch G), token K (ξ.val.comp (project σ j))
  change token K 1 * t = _ at hm
  have ht : t ≠ 0 := (Finset.prod_pos (fun _ _ => token_pos K _)).ne'
  have hz : (Units.torsionOrder L : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Units.torsionOrder_pos L)).ne'
  rw [Finset.prod_div_distrib, ← reg σ w hw hβ u hu, ← mul_div_assoc, eq_div_iff ht,
    mul_assoc, hm]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit
