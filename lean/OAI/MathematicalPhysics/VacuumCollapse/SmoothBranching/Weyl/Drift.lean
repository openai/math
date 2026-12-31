module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWeylRotate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The low-gain order ≤1 cone

Exact classification by the common angular cutoff and the triangular order.
This classification is uniform (no box depth hypothesis). Besides constants
only the drift vector fields occur, even with longitudinal primitives allowed
in the ambient localized algebra. Conversely those fields all have gain in
[-1,0]. This identifies the fixed monomial subspace used for stabilizer
projection across nearby choices of rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section
namespace Mono

open SmoothBranching.Frame

/-- Stabilizer vector fields (normal monomials). -/
inductive Drift : Mono → ℕ → Prop
  | slide {a : ℕ} (i : Fin 2) : Drift (D i.succ) a
  | bend {a : ℕ} (u : Multi) (hu : u 0 = 0) (hs : u.size ≤ a) :
      Drift (poly u + D 0) a
  | dil {a : ℕ} : Drift (X 0 + D 0) a
  | tri {a : ℕ} (i j : Fin 2) (h : i ≤ j) : Drift (X i.succ + D j.succ) a

variable {z : Mono} {a : ℕ} {r : Rates}

lemma drift_D (i : Fin 3) : (D i).Drift a := by
  refine Fin.cases ?_ (.slide ·) i
  simpa [show poly 0 = 0 from rfl] using Drift.bend (a := a) 0 rfl (by simp)

lemma Drift.depth_le (d : z.Drift a) (ha : 1 ≤ a) : z.depth ≤ a+1 := by
  cases d with
  | slide i => simp
  | bend u hu hs => exact (depth_add_le _ _).trans (by simpa using hs)
  | _ => rw [add_comm, depth_add_X, depth_D]; omega

lemma Drift.order (d : z.Drift a) : z.order = 1 := by
  cases d <;> simp [Mono.order, Pi.single_apply]

lemma Drift.ne (d : z.Drift a) : z ≠ 0 := by
  rintro rfl
  simpa [Mono.order] using d.order

variable (h : r.Valid a) (u : Multi)

private lemma poly_gain :
    (poly u).gain r.weight = ∑ i, (u i : ℝ) * r.weight i := by simp [gain]

include h

lemma poly_gain_nonneg : 0 ≤ (poly u).gain r.weight := by
  rw [poly_gain]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (h.weight_pos i).le

lemma poly_gain_lower : r.α 0 * u.size ≤ (poly u).gain r.weight := by
  rw [mul_comm, Multi.size, Nat.cast_sum, Finset.sum_mul, poly_gain]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h.weight_min i) (Nat.cast_nonneg _)

lemma poly_gain_upper (hu : u 0 = 0) : (poly u).gain r.weight ≤ r.α 1 * u.size := by
  rw [mul_comm, Multi.size, Nat.cast_sum, Finset.sum_mul, poly_gain]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  induction i using Fin.cases with
  | zero => simp [hu]
  | succ i => rw [Rates.weight_succ]
              exact mul_le_mul_of_nonneg_left (h.α_max i) (Nat.cast_nonneg _)

lemma Drift.gain (d : z.Drift a) : z.gain r.weight ∈ Set.Icc (-1) 0 := by
  cases d with
  | slide i =>
    rw [gain_D]
    exact ⟨neg_le_neg (h.weight_le_one _), neg_nonpos.mpr (h.weight_pos _).le⟩
  | bend u hu hs =>
    rw [gain_add, gain_D, Rates.weight_zero]
    constructor
    · rarith [poly_gain_nonneg h u]
    · have he : r.α 1 * u.size ≤ r.α 1 * a :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (h.α_pos 1).le
      linarith only [poly_gain_upper h u hu, he, h.α_mul_a 1, common_pos a]
  | dil => simp
  | tri i j hij =>
    rw [gain_add, gain_D, gain_X, Rates.weight_succ, Rates.weight_succ]
    constructor
    · linarith only [h.α_small j, h.α_pos i]
    · rcases hij.eq_or_lt with rfl | hij
      · simp
      have : i = 0 ∧ j = 1 := by omega
      rw [this.1, this.2]
      rarith [h.α_lt]

/-! ### Converse: eliminate primitives -/

private lemma δ_le : common a ^ 3 / 4 ≤ common a / 4 := by
  linarith only [cube_common_small h.large, sq_common_small h.large, common_pos a]

private lemma δ_lt : common a ^ 3 / 4 < r.α 0 :=
  (δ_le h).trans_lt (by linarith only [h.α_lower' 0, common_pos a])

private lemma no_primitive (ho : z.order ≤ 1)
    (hg : z.gain r.weight ≤ common a ^ 3 / 4) : 0 ≤ z.d 0 := by
  by_contra! hd
  -- even if angular derivatives help, they can't buy one longitudinal primitive
  have hk : (z.d 0 : ℝ) ≤ -1 := by exact_mod_cast (show z.d 0 ≤ -1 by omega)
  have he : z.gain r.weight = (poly z.p).gain r.weight -
      ∑ i, (z.d i : ℝ) * r.weight i := by
    rw [poly_gain, gain, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hx : ∑ i, (z.d i : ℝ) * r.weight i ≤
      z.d 0 * (1 - r.α 1) + z.order * r.α 1 := by
    rw [order, Int.cast_sum, Finset.sum_mul]
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Rates.weight_zero, ← add_assoc]
    refine add_le_add (le_of_eq (by rarith)) (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Rates.weight_succ]
    exact mul_le_mul_of_nonneg_left (h.α_max i)
      (by exact_mod_cast z.valid _ (Fin.succ_ne_zero i))
  have hs : r.α 1 < 1/8 := (h.α_small 1).trans (by norm_num)
  have ho' : (z.order : ℝ) ≤ 1 := by exact_mod_cast ho
  have hu : 0 ≤ 1 - r.α 1 := by rarith [hs]
  rarith [hs, hg, δ_lt h, h.α_lt, he, poly_gain_nonneg h z.p, hx, hk * hu, ho' * h.α_pos 1]

private lemma low_poly (hg : (poly u).gain r.weight < r.α 0) : u = 0 := by
  have hs := poly_gain_lower h u
  have hn : u.size = 0 := by
    by_contra! hh
    have hu : (1:ℝ) ≤ u.size := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
    rarith [hs, hg, hu * h.α_pos 0]
  simpa [depth_zero_iff] using congrArg Mono.p
    ((depth_zero_iff (poly u)).mp (by simpa using hn))

/-! ### Classify vector fields -/

omit h in
private lemma peel (i : Fin 3) (hu : u i ≠ 0) : ∃ v, poly u = poly v + X i := by
  refine ⟨u - Pi.single i 1, ?_⟩
  apply Mono.ext
  · simp only [p_poly, p_add, p_X]
    funext j
    rcases eq_or_ne j i with rfl | hne
    · simp; omega
    · simp [hne]
  · simp

private lemma low_v (hg : (poly u + D 0).gain r.weight ≤ common a ^ 3 / 4) :
    (poly u + D 0).Drift a := by
  rw [gain_add, gain_D, Rates.weight_zero] at hg
  by_cases hu : u 0 = 0
  · refine .bend u hu ?_
    by_contra! hn
    have hc : (a:ℝ) + 1 ≤ u.size := by exact_mod_cast hn
    have he := mul_le_mul_of_nonneg_left hc (h.α_pos 0).le
    linarith only [poly_gain_lower h u, he, hg, δ_le h, h.α_mul_a_add_one 0, common_pos a]
  obtain ⟨v,hv⟩ := peel u 0 hu
  rw [hv, gain_add, gain_X, Rates.weight_zero] at hg
  rw [hv, low_poly h v (by rarith [hg, δ_lt h]), show poly 0 = 0 from rfl, zero_add]
  exact .dil

private lemma low_θ (j : Fin 2)
    (hg : (poly u + D j.succ).gain r.weight ≤ common a ^ 3 / 4) :
    (poly u + D j.succ).Drift a := by
  by_cases hu : ∀ i, u i = 0
  · rw [show u = 0 from funext hu, show poly 0 = 0 from rfl, zero_add]
    exact .slide j
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  obtain ⟨v,hv⟩ := peel u i hi
  rw [hv, gain_add, gain_add, gain_X, gain_D, Rates.weight_succ] at hg
  have hz : v = 0 := by
    apply low_poly h
    linarith only [hg, δ_le h, h.weight_min i, h.α_upper' j, h.α_lower' 0, common_pos a]
  have hx : r.weight i - r.α j ≤ common a ^ 3 / 4 := by
    rarith [hg, poly_gain_nonneg h v]
  rw [hv, hz, show poly 0 = 0 from rfl, zero_add]
  clear hi hg hv
  induction i using Fin.cases with
  | zero =>
    rw [Rates.weight_zero] at hx
    linarith only [hx, h.α_small j, δ_lt h, h.α_small 0]
  | succ i =>
    rw [Rates.weight_succ] at hx
    apply Drift.tri
    by_contra! hlt
    have : i = 1 ∧ j = 0 := by omega
    rw [this.1,this.2] at hx
    exact h.gap.not_ge hx

/-- Exact stabilized cone; strictly positive gap outside. -/
lemma drift_iff_gap :
    z = 0 ∨ z.Drift a ↔ z.order ≤ 1 ∧ z.gain r.weight ≤ common a ^ 3 / 4 := by
  have hδ : 0 ≤ common a ^ 3 / 4 := div_nonneg (pow_nonneg (common_pos _).le _) (by norm_num)
  constructor
  · rintro (rfl | d)
    · simpa [order]
    · exact ⟨d.order.le, (d.gain h).2.trans hδ⟩
  rintro ⟨ho,hg⟩
  by_cases hd : ∀ i, z.d i = 0
  · have he : z = poly z.p := Mono.ext rfl (funext hd)
    rw [he] at hg ⊢
    rw [low_poly h _ (hg.trans_lt (δ_lt h))]
    exact .inl rfl
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  have hu : z = poly z.p + D i := by
    apply Mono.ext (by simp)
    have h0 := no_primitive h ho hg
    have h1 := z.valid 1 (by decide)
    have h2 := z.valid 2 (by decide)
    rw [order, Fin.sum_univ_three] at ho
    simp only [d_add,d_D,d_poly,zero_add]
    funext j
    have he : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases he i with rfl|rfl|rfl <;> rcases he j with rfl|rfl|rfl <;> simp <;> omega
  right
  rw [hu] at hg ⊢
  clear hu hi
  induction i using Fin.cases with
  | zero => exact low_v h _ hg
  | succ i => exact low_θ h _ i hg

lemma drift_iff :
    z = 0 ∨ z.Drift a ↔ z.order ≤ 1 ∧ z.gain r.weight ≤ common a ^ 9 := by
  have hp := (common_pos a).le
  constructor
  · rintro (rfl | d)
    · simp [order, pow_nonneg hp]
    · exact ⟨d.order.le, (d.gain h).2.trans (pow_nonneg hp _)⟩
  · rintro ⟨ho,hg⟩
    apply (drift_iff_gap h).mpr
    refine ⟨ho,hg.trans ?_⟩
    rw [show 9 = 3+6 from rfl, pow_add, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hp (common_small h.large).le _).trans (by norm_num))
      (pow_nonneg hp _)

end Mono
end

/-! ## Coefficient projection on stabilizer generators -/

namespace Hue

open scoped Matrix.Norms.Elementwise

/-- Four colors: scalar, spin, two tracefree symmetric. -/
def color : Fin 4 → Mat 2 2 :=
  ![1, Rotate.J, !![1, 0;0, -1], !![0, 1;1, 0]]

@[simp] lemma color_zero : color 0 = 1 := rfl
@[simp] lemma color_one : color 1 = Rotate.J := rfl

def tint (i : Fin 4) : Mat 2 2 →ₗ[ℝ] ℝ :=
  let e : Fin 2 → Fin 2 → Mat 2 2 →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ
  (1/2 : ℝ) • ![e 0 0 + e 1 1, e 1 0 - e 0 1, e 0 0 - e 1 1, e 1 0 + e 0 1] i

lemma tint_zero (A : Mat 2 2) : tint 0 A = 1/2 * (A 0 0 + A 1 1) := rfl
lemma tint_one (A : Mat 2 2) : tint 1 A = 1/2 * (A 1 0 - A 0 1) := rfl
lemma tint_two (A : Mat 2 2) : tint 2 A = 1/2 * (A 0 0 - A 1 1) := rfl
lemma tint_three (A : Mat 2 2) : tint 3 A = 1/2 * (A 1 0 + A 0 1) := rfl

lemma resume (A : Mat 2 2) : ∑ i, tint i A • color i = A := by
  rw [Fin.sum_univ_four,tint_zero,tint_one,tint_two,tint_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [color,Rotate.J] <;> rarith

private lemma four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

lemma tint_color (i j : Fin 4) : tint i (color j) = if i=j then 1 else 0 := by
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    simp [tint_zero,tint_one,tint_two,tint_three,color,Rotate.J] <;> norm_num

lemma ext {A B : Mat 2 2} (h : ∀ i, tint i A = tint i B) : A = B := by
  rw [← resume A, ← resume B]
  simp only [h]

lemma tint_le (A : Mat 2 2) (i : Fin 4) : |tint i A| ≤ ‖A‖ := by
  have h i j : |A i j| ≤ ‖A‖ := Matrix.norm_entry_le_entrywise_sup_norm A
  have hp (i j k l) : |1/2 * (A i j + A k l)| ≤ ‖A‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    rarith [abs_add_le (A i j) (A k l), h i j, h k l]
  have hm (i j k l) : |1/2 * (A i j - A k l)| ≤ ‖A‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    rarith [abs_sub (A i j) (A k l), h i j, h k l]
  rcases four i with rfl|rfl|rfl|rfl
  · exact hp 0 0 1 1
  · exact hm 1 0 0 1
  · exact hm 0 0 1 1
  · exact hp 1 0 0 1

lemma norm_color_le (d : Fin 4) : ‖color d‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rcases four d with rfl|rfl|rfl|rfl <;>
    fin_cases i <;> fin_cases j <;> simp [color,Rotate.J]

lemma norm_color (d : Fin 4) : ‖color d‖ = 1 :=
  le_antisymm (norm_color_le d) (by simpa only [tint_color,↓reduceIte,abs_one] using tint_le (color d) d)

/-- Retained components. -/
def Clear (a : ℕ) (z : Mono) (d : Fin 4) : Prop :=
  (d = 0 ∧ (z = 0 ∨ z.Drift a)) ∨ (d = 1 ∧ z = 0)

open Classical in
def gleam (a : ℕ) (z : Mono) : Mat 2 2 →ₗ[ℝ] Mat 2 2 :=
  (if z = 0 ∨ z.Drift a then (tint 0).smulRight (color 0) else 0) +
    (if z = 0 then (tint 1).smulRight (color 1) else 0)

variable (a : ℕ) (A : Mat 2 2)

lemma gleam_zero :
    gleam a 0 A = tint 0 A • color 0 + tint 1 A • color 1 := by
  simp [gleam]

variable {a} {z : Mono}

lemma gleam_drift (h : z.Drift a) : gleam a z A = tint 0 A • color 0 := by
  simp [gleam,h,h.ne]

lemma gleam_other (h : ¬(z = 0 ∨ z.Drift a)) : gleam a z A = 0 := by
  push Not at h
  simp [gleam,h]

variable (a z)

lemma tint_gleam (d : Fin 4) [Decidable (Clear a z d)] :
    tint d (gleam a z A) = if Clear a z d then tint d A else 0 := by
  by_cases hz : z = 0
  · subst z
    rw [gleam_zero,map_add,map_smul,map_smul,tint_color,tint_color]
    rcases four d with rfl|rfl|rfl|rfl <;> simp [Clear]
  by_cases hd : z.Drift a
  · rw [gleam_drift A hd,map_smul,tint_color]
    simp [Clear,hz,hd]
    split
    · subst d; rfl
    · rfl
  rw [gleam_other A (not_or.mpr ⟨hz,hd⟩)]
  simp [Clear,hz,hd]

lemma gleam_color (d : Fin 4) [Decidable (Clear a z d)] :
    gleam a z (color d) = if Clear a z d then color d else 0 := by
  classical
  refine ext (fun i => ?_)
  rw [tint_gleam,tint_color]
  rcases eq_or_ne i d with rfl|hne
  · split <;> simp [tint_color]
  · rw [ite_eq_right hne]
    split_ifs <;> simp [tint_color,hne]

lemma gleam_twice : gleam a z (gleam a z A) = gleam a z A := by
  classical
  refine ext (fun i => ?_)
  rw [tint_gleam,tint_gleam]
  split <;> rfl

lemma norm_gleam : ‖gleam a z A‖ ≤ 2*‖A‖ := by
  have e (d : Fin 4) : ‖tint d A • color d‖ ≤ ‖A‖ := by
    rw [norm_smul,norm_color,mul_one]
    exact tint_le A d
  by_cases hz : z = 0 ∨ z.Drift a
  · rcases hz with rfl|hd
    · rw [gleam_zero, two_mul]
      exact (norm_add_le ..).trans (add_le_add (e _) (e _))
    · rw [gleam_drift A hd]
      exact (e _).trans (by rarith [norm_nonneg A])
  · rw [gleam_other A hz,norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

end Hue

namespace WOp
open Hue
open scoped Matrix.Norms.Elementwise

/-- Stabilizer projection. -/
def glint (a : ℕ) : WOp (Fin 2) (Fin 2) →ₗ[ℝ] WOp (Fin 2) (Fin 2) :=
  map (gleam a)

variable (a : ℕ) (W : WOp (Fin 2) (Fin 2))

lemma coeff_glint (z : Mono) : (glint a W).coeff z = gleam a z (W.coeff z) :=
  coeff_map ..

lemma coeff_glint_zero :
    (glint a W).coeff 0 = tint 0 (W.coeff 0) • (1 : Mat 2 2) +
      tint 1 (W.coeff 0) • Rotate.J := by
  rw [coeff_glint]
  exact gleam_zero ..

lemma coeff_glint_drift {z : Mono} (h : z.Drift a) :
    (glint a W).coeff z = tint 0 (W.coeff z) • (1 : Mat 2 2) := by
  rw [coeff_glint]
  exact gleam_drift _ h

lemma on_glint : (glint a W).On (fun z => z = 0 ∨ z.Drift a) :=
  on_iff.mpr fun _ h => by rw [coeff_glint,gleam_other _ h]

lemma glint_glint : glint a (glint a W) = glint a W :=
  WOp.ext fun z => by rw [coeff_glint,coeff_glint,gleam_twice]

lemma norm_glint : ‖glint a W‖ ≤ 2*‖W‖ :=
  norm_le.mpr fun z => by
    rw [coeff_glint]
    exact (norm_gleam ..).trans (mul_le_mul_of_nonneg_left (W.norm_coeff_le z) (by norm_num))

lemma glint_single (z : Mono) (A : Mat 2 2) :
    glint a (single z A) = single z (gleam a z A) :=
  map_single ..

lemma glint_single_color (z : Mono) (d : Fin 4) [Decidable (Clear a z d)] :
    glint a (single z (color d)) = if Clear a z d then single z (color d) else 0 := by
  rw [glint_single,gleam_color]
  split
  · rfl
  · rw [single_zero]

lemma On.glint {P} {W : WOp (Fin 2) (Fin 2)} (h : W.On P) : (glint a W).On P :=
  h.map _

lemma depth_glint : (glint a W).depth ≤ W.depth :=
  depth_map ..

lemma depth_glint_le (ha : 1 ≤ a) : (glint a W).depth ≤ a+1 := by
  refine depth_le.mpr ((on_glint a W).mono fun z hz => ?_)
  rcases hz with rfl|hd
  · simp
  · exact hd.depth_le ha

lemma glint_cut (P : Mono → Prop) : glint a (cut P W) = cut P (glint a W) := by
  classical
  refine WOp.ext fun z => ?_
  rw [coeff_glint,coeff_cut,coeff_cut,coeff_glint]
  split
  · rfl
  · rw [map_zero]

end WOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
