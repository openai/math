module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Strict local rings from absolute integral closure -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open Polynomial IsLocalRing

variable {R : Type} [CommRing R]

@[expose] def HasRoots (R : Type) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0

lemma HasRoots.lift [Nontrivial R] (h : HasRoots R)
    {K : Type} [Field K] (φ : R →+* K)
    (p : R[X]) (hp : p.Monic) (x) (hx : p.eval₂ φ x = 0) :
    ∃ a, p.eval a = 0 ∧ φ a = x := by
  induction hn : p.natDegree generalizing p with
  | zero => simp [hp.natDegree_eq_zero.mp hn] at hx
  | succ n ih =>
    obtain ⟨a, ha⟩ := h p hp (by omega)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha
    rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, mul_eq_zero, sub_eq_zero] at hx
    rcases hx with e|hx
    · exact ⟨a, ha, e.symm⟩
    · have hg := (monic_X_sub_C a).of_mul_monic_left hp
      rw [(monic_X_sub_C a).natDegree_mul hg, natDegree_X_sub_C] at hn
      obtain ⟨b, hb, rfl⟩ := ih _ hg hx (by omega)
      exact ⟨b, by rw [eval_mul, hb, mul_zero], rfl⟩

lemma of_hasRoots [IsLocalRing R] (h : HasRoots R) : StrictLocal R :=
  of_solves ((algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R))).comp (residue R))
    fun _ hp x hx _ => h.lift _ _ hp x hx

variable (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]

lemma roots_of_aic (inj : Function.Injective (algebraMap R K))
    (h : ∀ z : K, IsIntegral R z → z ∈ (algebraMap R K).range) :
    HasRoots R := by
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr inj
  intro p hp hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K p (natDegree_pos_iff_degree_pos.mp hd).ne'
  obtain ⟨a, rfl⟩ := h x ⟨p, hp, hx⟩
  exact ⟨a, inj (by rw [map_zero, ← eval₂_at_apply]; exact hx)⟩

lemma of_aic [IsLocalRing R] (inj : Function.Injective (algebraMap R K))
    (h : ∀ z : K, IsIntegral R z → z ∈ (algebraMap R K).range) :
    StrictLocal R :=
  of_hasRoots (roots_of_aic K inj h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
