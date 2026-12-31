module

public import OAI.NumberTheory.Langlands.CycloFrob
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Frobenius and the cyclotomic character
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FinPlace

open ArithmeticGeometry.Langlands

open AbsGal

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F)

lemma aFrob_apply_root {n : ℕ} (hn : ¬ v.p.val ∣ n)
    {ζ : AlgClosure F} (hζ : ζ ^ n = 1) :
    v.aFrob ζ = ζ ^ v.q := by
  apply v.loc.bar.injective
  rw [aFrob, v.loc.bar_galMap, map_pow,
    AbsGal.apply_root_of_degree 1 (by simp) (n := n),
    pow_one, resCard_comp]
  · rwa [resChar_comp]
  · rw [← map_pow, hζ, map_one]

variable {p : ℕ} [Fact p.Prime] (h : v.p.val ≠ p)
include h

lemma cycloQ_aFrob : cycloQ F p v.aFrob = (v.q : ℚ_[p]) := by
  rw [aFrob, cycloQ_galMap, Langlands.cycloQ_aFrob (by rwa [resChar_comp]), resCard_comp]

lemma cycloQ_gFrob : cycloQ F p v.gFrob = (v.q : ℚ_[p])⁻¹ := by
  rw [gFrob, cycloQ_galMap, Langlands.cycloQ_gFrob (by rwa [resChar_comp]), resCard_comp]

variable (k : Type) [Field k] [Algebra ℚ_[p] k]

lemma cycloPowOver_aFrob (n : ℤ) : cycloPowOver F p k n v.aFrob = (v.q : k) ^ n := by
  rw [cycloPowOver_apply', v.cycloQ_aFrob h, map_natCast]

lemma cycloPowOver_gFrob (n : ℤ) : cycloPowOver F p k n v.gFrob = (v.q : k) ^ (-n) := by
  simp [cycloPowOver_apply', v.cycloQ_gFrob h]

end OAI.NumberTheory.Langlands.FinPlace
