module

public import OAI.NumberTheory.BSD.C13.Light.Mesh

/-!
# Lamp moments

For BSD.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C13

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR
open scoped Quaternion

variable {E : Geo} {J : Scope} {A : AC} {F : BLex (widthChart E J) A}

namespace Mesh

variable (M : Mesh F) (l : Lamp) (x : Width)
variable (X : (F.gen.eval x).Cut)

def momentAt : Width →ₗ[ℝ] ℝ where
  toFun p := ∑ i, l.g (M.point i) p * M.portionAt i x X
  map_add' p q := by simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    RingHom.id_apply]

lemma momentAt_def (p : Width) :
    M.momentAt l x X p = ∑ i, l.g (M.point i) p * M.portionAt i x X := rfl

lemma moment_eq (Y : F.gen.Cut) (p : Width) :
    M.moment l Y x p = M.momentAt l x (Y.eval x) p := rfl

lemma le_momentAt_sub {Y : (F.gen.eval x).Cut} (h : X ≤ Y) {p : Width} {c : ℝ}
    (hc : ∀ i, c ≤ l.g (M.point i) p) :
    c * (HeckeWeil.AR.len Y - HeckeWeil.AR.len X) ≤ M.momentAt l x Y p - M.momentAt l x X p := by
  rw [← M.sum_portionAt x Y, ← M.sum_portionAt x X, ← Finset.sum_sub_distrib, Finset.mul_sum,
    momentAt_def, momentAt_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (hc i) (sub_nonneg.mpr (M.portionAt_mono i x h))

end Mesh

variable {S : Split J}

lemma Light.g_uu (L : Light S F) (s : ℍ) (p : Width) :
    L.lamp.g s (S.uu p) = L.lamp.g s p := by
  rw [S.uu_def, ← L.scope_eq]
  exact L.lamp.g_restrict ..

lemma Mesh.momentAt_uu (M : Mesh F) (L : Light S F) (x : Width)
    (X : (F.gen.eval x).Cut) (p : Width) :
    M.momentAt L.lamp x X (S.uu p) = M.momentAt L.lamp x X p := by
  simp only [M.momentAt_def, L.g_uu]

end OAI.NumberTheory.BSD.C13
