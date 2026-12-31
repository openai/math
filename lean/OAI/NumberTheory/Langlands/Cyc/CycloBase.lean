module

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.Xi
import Mathlib.RingTheory.WittVector.Domain

/-! Cyclotomic and standard generators. -/

public section
namespace OAI.NumberTheory.Langlands.Cyc

lemma B_geom {p : ℕ} [Fact p.Prime] (z : K p) : Associated (B z) (geom z) := ⟨_, B_mul z⟩

variable (p : ℕ) [Fact p.Prime]

open Ainf Tilt

local notation "Y" => ((p : AinfC p) - WittVector.teichmuller p (pFlat p))

lemma generator_flat : Generator Y := by
  apply generator_of_norm
  · rw [map_sub, map_natCast, theta_teichmuller, sub_eq_zero]
    exact Subtype.ext (sharp_pFlat p).symm
  · change ‖WittVector.constantCoeff Y‖ = _
    rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, norm_neg]
    simpa using norm_pFlat p

lemma xi_flat : Associated (xi p) Y := by
  apply associated_of_dvd_dvd
  · rw [← (generator_xi p).theta_eq_zero]
    exact (generator_flat p).1
  · rw [← (generator_flat p).theta_eq_zero]
    exact (generator_xi p).1

lemma B_base_assoc (k : ℤ) : Associated (B (base p k)) ((Witt.frob ^ k) Y) := by
  refine (B_geom _).trans ?_
  rw [geom_base]
  exact (xi_flat p).map _

end OAI.NumberTheory.Langlands.Cyc
