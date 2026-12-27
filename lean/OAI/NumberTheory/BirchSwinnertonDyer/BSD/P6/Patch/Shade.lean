module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tate

/-!
A criterion for latch and local polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common

variable {p q : Primes} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : RepMat Γ ι ℤ_[p]}

/-- A prime with minus identity on inertia. -/
def Shade (ρ : RepMat Γ ι ℤ_[p]) (q : Primes) : Prop :=
  ∃ g ∈ (ratPlace q).inertia, ρ g = -1

def Shaded (ρ : RepMat Γ ι ℤ_[p]) (q : Primes) : Prop :=
  ∃ g ∈ (ratPlace q).inertia, (1 - ρ g).det ≠ 0

theorem Shade.shaded (h : Shade ρ q) : Shaded ρ q := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨g,hg,?_⟩
  rw [e, sub_neg_eq_add, ← two_smul ℤ_[p], Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (by norm_num)

theorem Shaded.dual (h : Shaded ρ q) (ne : q ≠ p) : Shaded (arithDual ρ) q := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨g⁻¹, (ratPlace q).inertia.inv_mem hg, ?_⟩
  rw [arithDual, starM_apply, inv_inv,
    κ_quiet p q (by simpa) _ ((ratPlace q).inertia.inv_mem hg), one_smul]
  rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]; exact e

theorem Shaded.label (h : Shaded ρ q) : Label ρ q 1 := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨0, ?_, fun v _ _ => by rw [zero_act,act_zero], ?_⟩
  · intro v hv
    have eq := hv g hg
    let hm := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=ι)
    change act (hm (ρ g)) v = v at eq
    have hd : (1 - hm (ρ g)).det ≠ 0 := by
      have he : algebraMap ℤ_[p] ℚ_[p] (1 - ρ g).det ≠ 0 := by
        rw [Ne, ← map_zero (algebraMap ℤ_[p] ℚ_[p])]
        exact (FaithfulSMul.algebraMap_injective _ _).ne e
      rwa [RingHom.map_det, map_sub, map_one] at he
    rw [zero_act]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
      (by rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, ← act_eq,eq,sub_self])
  · simp [Matrix.charpolyRev]

theorem Shaded.bright (h : Shaded ρ q) (ne : q ≠ p) : Bright ρ q 1 where
  coeff := by simp
  coprime := by simp; exact ⟨1,0,by simp⟩
  label := h.label
  dual := (h.dual ne).label

theorem Shade.bright (h : Shade ρ q) (ne : q ≠ p) : Bright ρ q 1 := h.shaded.bright ne

theorem Shade.latch (h : Shade ρ q) (ne : q ≠ p) : Latch ρ := by
  obtain ⟨g,hg,e⟩ := h.shaded
  exact ⟨g,κ_quiet p q (by simpa) _ hg,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
