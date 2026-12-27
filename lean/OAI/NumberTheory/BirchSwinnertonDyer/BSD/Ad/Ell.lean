module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix Topology
open scoped MatrixGroups UpperHalfPlane

/-- Elliptic coordinate `v₀ + τ v₁`. -/
def ell (τ : ℍ) : (Fin 2 → ℝ) ≃L[ℝ] ℂ where
  toFun v := v 0 + τ * v 1
  invFun z := ![z.re - τ.re * (z.im / τ.im), z.im / τ.im]
  map_add' v w := by simp; ring
  map_smul' a v := by simp; ring
  left_inv v := by
    ext i
    fin_cases i <;> simp [τ.im_ne_zero]
  right_inv z := by
    apply Complex.ext <;> simp
    field_simp [τ.im_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma ell_apply (τ : ℍ) (v : Fin 2 → ℝ) :
    ell τ v = v 0 + τ * v 1 := by rfl

lemma ell_symm_apply (τ : ℍ) (z : ℂ) :
    (ell τ).symm z = ![z.re - τ.re * (z.im / τ.im), z.im / τ.im] := by rfl


@[fun_prop]
lemma continuous_ell {X : Type*} [TopologicalSpace X] {τ : X → ℍ}
    {v : X → Fin 2 → ℝ} (hτ : Continuous τ) (hv : Continuous v) :
    Continuous fun x => ell (τ x) (v x) := by
  simp_rw [ell_apply]
  fun_prop

@[fun_prop]
lemma continuous_ell_symm {X : Type*} [TopologicalSpace X] {τ : X → ℍ}
    {z : X → ℂ} (hτ : Continuous τ) (hz : Continuous z) :
    Continuous fun x => (ell (τ x)).symm (z x) := by
  simp_rw [ell_symm_apply]
  fun_prop (disch := exact fun x => (τ x).im_ne_zero)

section Label

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Sign twist (^Lγ in Ad). -/
def labelSL : SL(2, R) →* SL(2, R) where
  toFun g := ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1],
    by simpa [det_fin_two] using (det_fin_two g.val).symm.trans g.property⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring


lemma labelSL_val (g : SL(2, R)) :
    (labelSL g).val = !![g 0 0, -g 0 1; -g 1 0, g 1 1] := by rfl

lemma labelSL_apply (g : SL(2, R)) (i j) :
    (labelSL g) i j = if i = j then g i j else -g i j := by
  fin_cases i <;> fin_cases j <;> simp [labelSL_val]

@[simp] lemma labelSL_twice (g : SL(2, R)) : labelSL (labelSL g) = g := by
  ext i j
  simp only [labelSL_apply]
  split <;> simp

lemma labelSL_map (f : R →+* S) (g : SL(2, R)) :
    labelSL (SpecialLinearGroup.map f g) = SpecialLinearGroup.map f (labelSL g) := by
  ext i j
  simp only [labelSL_apply]
  change (if i = j then f _ else -f _) = f ((labelSL g) i j)
  rw [labelSL_apply]
  split <;> simp

lemma labelSL_intCast (g : SL(2, ℤ)) :
    labelSL (g : SL(2, R)) = (↑(labelSL g) : SL(2, R)) :=
  labelSL_map (Int.castRingHom R) g


@[fun_prop]
lemma continuous_labelSL [TopologicalSpace R] [ContinuousNeg R] :
    Continuous (labelSL : SL(2, R) → SL(2, R)) := by
  apply IsInducing.continuous_iff IsInducing.subtypeVal |>.mpr
  change Continuous (fun g => (labelSL g).val)
  apply continuous_matrix
  intro i j
  simp_rw [labelSL_apply]
  split <;> fun_prop

end Label

lemma ell_labelSL (g : SL(2, ℝ)) (τ : ℍ) (v : Fin 2 → ℝ) :
    ell (g • τ) (labelSL g • v) = ell τ v / UpperHalfPlane.denom g τ := by
  have hd := UpperHalfPlane.denom_ne_zero g τ
  simp [UpperHalfPlane.denom] at hd
  have hdet := (det_fin_two g.val).symm.trans g.property
  have : ((g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ)) = 1 := by
    exact_mod_cast hdet
  simp [ell_apply, UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.denom,
    SpecialLinearGroup.smul_def, smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two,
    labelSL_apply]
  apply (eq_div_iff hd).mpr
  rw [add_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd]
  linear_combination ((v 0 : ℂ) + τ * v 1) * this


namespace Ell

abbrev V := Fin 2 → ℝ
abbrev Z := Fin 2 → ℤ

/-- Integral vectors. -/
def zcast : Z →+ V where
  toFun n j := n j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma zcast_apply (n : Z) (j) : zcast n j = n j := by rfl

lemma zcast_smul (g : SL(2, ℤ)) (n : Z) :
    zcast (g • n) = (g : SL(2, ℝ)) • zcast n := by
  ext i
  simp [SpecialLinearGroup.smul_def, smul_eq_mulVec, mulVec, dotProduct]

lemma norm_eq (v : V) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    fin_cases j <;> simp
  · apply max_le <;> exact norm_le_pi_norm v _

/-- Distance to ℤ. -/
def dz (x : ℝ) := |x - round x|

lemma dz_eq (x : ℝ) : dz x = |x - round x| := by rfl

lemma dz_nonneg (x : ℝ) : 0 ≤ dz x := abs_nonneg _
lemma dz_le_half (x : ℝ) : dz x ≤ 1 / 2 := abs_sub_round _
lemma dz_le (x : ℝ) (n : ℤ) : dz x ≤ |x - n| := round_le x n

@[simp] lemma dz_add_intCast (x : ℝ) (n : ℤ) : dz (x + n) = dz x := by
  simp [dz, round_add_intCast]
lemma dz_sub_intCast (x : ℝ) (n : ℤ) : dz (x - n) = dz x := by
  simpa [sub_eq_add_neg] using dz_add_intCast x (-n)


@[simp] lemma dz_intCast (n : ℤ) : dz n = 0 := by simp [dz]
lemma dz_eq_zero (x : ℝ) : dz x = 0 ↔ ∃ n : ℤ, x = n := by
  constructor
  · exact fun h => ⟨_, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨n,rfl⟩
    apply dz_intCast

@[simp] lemma dz_neg (x : ℝ) : dz (-x) = dz x := by
  have h (y : ℝ) : dz (-y) ≤ dz y := by
    refine (dz_le _ (-round y)).trans_eq ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm, dz]
  exact le_antisymm (h x) (by simpa using h (-x))

lemma dz_lip : LipschitzWith 1 dz := by
  have h (x y : ℝ) : dz x - dz y ≤ dist x y :=
    sub_le_iff_le_add.mpr <| (dz_le _ (round y)).trans (abs_sub_le x y _)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h x y, (h y x).trans_eq (dist_comm ..)⟩

@[fun_prop] lemma continuous_dz : Continuous dz := dz_lip.continuous

/-- Distance to ℤ². -/
def dlat (v : V) := max (dz (v 0)) (dz (v 1))
/-- Distance to ℤ horizontally when vertical is integral, else vertically. -/
def dstar (v : V) := if dz (v 1) = 0 then dz (v 0) else dz (v 1)

lemma dlat_eq (v : V) : dlat v = max (dz (v 0)) (dz (v 1)) := by rfl
lemma dstar_eq (v : V) :
    dstar v = if dz (v 1) = 0 then dz (v 0) else dz (v 1) := by rfl


lemma dstar_nonneg (v : V) : 0 ≤ dstar v := by
  rw [dstar_eq]
  split <;> apply dz_nonneg
lemma dstar_le (v : V) : dstar v ≤ dlat v := by
  rw [dstar_eq, dlat_eq]
  split <;> simp
lemma dlat_nonneg (v : V) : 0 ≤ dlat v := (dstar_nonneg v).trans (dstar_le v)
lemma dlat_le_half (v : V) : dlat v ≤ 1 / 2 := max_le (dz_le_half _) (dz_le_half _)
lemma dlat_le (v : V) (n : Z) : dlat v ≤ ‖v - zcast n‖ := by
  rw [norm_eq]
  exact max_le_max (dz_le _ _) (dz_le _ _)

lemma dlat_attain (v : V) : ∃ n : Z, dlat v = ‖v - zcast n‖ := by
  refine ⟨fun j => round (v j), ?_⟩
  rw [norm_eq]
  rfl

lemma dlat_eq_zero (v : V) : dlat v = 0 ↔ ∃ n : Z, v = zcast n := by
  constructor
  · intro hv
    obtain ⟨n, hn⟩ := dlat_attain v
    exact ⟨n, sub_eq_zero.mp (norm_eq_zero.mp (hn.symm.trans hv))⟩
  · rintro ⟨n,rfl⟩
    simp [dlat]

lemma dstar_pos (v : V) : 0 < dstar v ↔ 0 < dlat v := by
  rw [dstar_eq, dlat_eq]
  split_ifs with h
  · simp [h]
  · simp [lt_of_le_of_ne (dz_nonneg _) (Ne.symm h)]


@[simp] lemma dlat_add_zcast (v : V) (n : Z) : dlat (v + zcast n) = dlat v := by
  simp [dlat]
@[simp] lemma dstar_add_zcast (v : V) (n : Z) : dstar (v + zcast n) = dstar v := by
  simp [dstar]

lemma dlat_smul_pos (g : SL(2, ℤ)) (v : V) (hv : 0 < dlat v) :
    0 < dlat ((g : SL(2, ℝ)) • v) := by
  by_contra! h
  obtain ⟨n,hn⟩ := (dlat_eq_zero _).mp (le_antisymm h (dlat_nonneg _))
  apply (ne_of_gt hv)
  apply (dlat_eq_zero _).mpr
  refine ⟨g⁻¹ • n, ?_⟩
  rw [zcast_smul, ← hn, ← mul_smul]
  have : (↑(g⁻¹) : SL(2,ℝ)) = (g : SL(2,ℝ))⁻¹ :=
    map_inv (SpecialLinearGroup.map (Int.castRingHom ℝ)) g
  rw [this, inv_mul_cancel, one_smul]

@[fun_prop] lemma continuous_dlat : Continuous dlat :=
  (continuous_dz.comp (continuous_apply _)).max (continuous_dz.comp (continuous_apply _))

lemma dstar_shear (v : V) (n : ℤ) :
    dstar ![v 0 + n * v 1, v 1] = dstar v := by
  simp only [dstar_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with h
  · obtain ⟨m,hm⟩ := (dz_eq_zero _).mp h
    rw [hm, ← Int.cast_mul, dz_add_intCast]
  · rfl


end Ell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
