module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Algebra of real screens

* Rotations `rot`, coordinates `vec`, `coord`, ratios `ratio`.
* Oriented transverse orthonormal pairs: `Pos`.
  Two such pairs at a given momentum differ by the rotation by their ratio.
* Local frames `std`: existence, conformity and regularity.
* Linked screens: linear isometries, orientation, conformal frame definitions.

All are pointwise in a metric matrix `G` and momentum `p`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section

open scoped _root_.Matrix Matrix.Norms.Elementwise ComplexConjugate _root_.ContDiff

variable {G : Mat 4 4} {p : V 3} {e f : Pair} {x y : V 4} {z : ℂ}

/-! ## Rotations and coordinates -/

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] lemma norm_cis (s : ℝ) : ‖cis s‖ = 1 := by simp [cis]

lemma cis_neg (s : ℝ) : cis (-s) = conj (cis s) := by
  rw [cis, Complex.ofReal_neg, cis, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

lemma cis_re (s : ℝ) : (cis s).re = Real.cos s := by
  rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

lemma cis_im (s : ℝ) : (cis s).im = Real.sin s := by
  rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

lemma cis_arg (hz : ‖z‖ = 1) : cis z.arg = z := by
  simpa [hz, cis] using Complex.norm_mul_exp_arg_mul_I z

section
variable (e)

@[simp] lemma vec_zero : vec e 0 = 0 := by simp [vec]

lemma vec_add (z w : ℂ) : vec e (z + w) = vec e z + vec e w := by
  simp only [vec, Complex.add_re, Complex.add_im, add_smul]
  exact add_add_add_comm _ _ _ _

lemma vec_smul (r : ℝ) (z : ℂ) : vec e (r • z) = r • vec e z := by
  simp only [vec, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, sub_zero, add_zero, smul_add, mul_smul]

lemma vec_mul_I (z : ℂ) : vec e (z * Complex.I) = z.re • e 1 - z.im • e 0 := by
  simp [vec, sub_eq_neg_add]

@[simp] lemma vec_one : vec e 1 = e 0 := by simp [vec]

@[simp] lemma vec_I : vec e Complex.I = e 1 := by simp [vec]

lemma rot_first (z : ℂ) : rot e z 0 = vec e z := rfl

lemma rot_second (z : ℂ) : rot e z 1 = vec e (z * Complex.I) := rfl

lemma vec_rot (z w : ℂ) : vec (rot e z) w = vec e (z * w) := by
  rw [vec, rot_first, rot_second, ← vec_smul, ← vec_smul, ← vec_add]
  congr 1
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

lemma rot_rot (z w : ℂ) : rot (rot e z) w = rot e (z * w) := by
  funext i
  fin_cases i
  · exact vec_rot ..
  · exact (vec_rot _ _ _).trans (congrArg (vec e) (mul_assoc ..).symm)

@[simp] lemma rot_one : rot e 1 = e := by
  funext i; fin_cases i
  · exact vec_one e
  · change vec e (1 * Complex.I) = e 1
    rw [one_mul, vec_I]

end

section
variable (G e)

@[simp] lemma coord_zero : coord G e 0 = 0 :=
  Complex.ext (bil_zero_right ..) (bil_zero_right ..)

lemma coord_add (x y : V 4) : coord G e (x + y) = coord G e x + coord G e y :=
  Complex.ext (bil_add_right ..) (bil_add_right ..)

lemma coord_smul (r : ℝ) (x : V 4) : coord G e (r • x) = r • coord G e x := by
  apply Complex.ext <;> simp [Complex.real_smul, coord, bil_smul_right]

lemma coord_rot (z : ℂ) (x : V 4) : coord G (rot e z) x = conj z * coord G e x := by
  apply Complex.ext <;>
    simp [coord, rot_first, rot_second, vec, bil_add_left, bil_smul_left, bil_neg_left]
  exact add_comm ..

lemma bil_vec (z : ℂ) (x : V 4) :
    bil G (vec e z) x = (conj z * coord G e x).re :=
  congrArg Complex.re (coord_rot ..)

end

/-! ## Signed volume -/

section
variable (p)

lemma vol_eq (x y : V 4) : vol p x y = p ⬝ᵥ sp x ⨯₃ sp y := (triple_product_eq_det ..).symm

lemma vol_swap (x y : V 4) : vol p y x = -vol p x y := by
  rw [vol_eq, vol_eq, ← cross_anticomm, dotProduct_neg]

@[simp] lemma vol_self (x : V 4) : vol p x x = 0 := by simp [vol_eq]

@[simp] lemma vol_zero_right (x : V 4) : vol p x 0 = 0 := by simp [vol_eq]

@[simp] lemma vol_zero_left (x : V 4) : vol p 0 x = 0 := by simp [vol_eq]

lemma vol_add_right (x y z : V 4) : vol p x (y + z) = vol p x y + vol p x z := by
  simp only [vol_eq, sp_add, map_add, dotProduct_add]

lemma vol_add_left (x y z : V 4) : vol p (x + y) z = vol p x z + vol p y z := by
  simp only [vol_eq, sp_add, map_add, LinearMap.add_apply, dotProduct_add]

lemma vol_sub_right (x y z : V 4) : vol p x (y - z) = vol p x y - vol p x z := by
  simp only [vol_eq, sp_sub, map_sub, dotProduct_sub]

lemma vol_smul_right (x : V 4) (r : ℝ) (y : V 4) : vol p x (r • y) = r * vol p x y := by
  rw [vol_eq, sp_smul, map_smul, dotProduct_smul, smul_eq_mul, vol_eq]

lemma vol_smul_left (r : ℝ) (x y : V 4) : vol p (r • x) y = r * vol p x y := by
  rw [vol_swap, vol_smul_right, vol_swap, mul_neg, neg_neg]

lemma vol_rescale (r : ℝ) (x y : V 4) : vol (r • p) x y = r * vol p x y := by
  rw [vol_eq, vol_eq, smul_dotProduct, smul_eq_mul]

lemma vol_vec (e : Pair) (z w : ℂ) :
    vol p (vec e z) (vec e w) = (conj z * w).im * vol p (e 0) (e 1) := by
  simp only [vec, vol_add_left, vol_add_right, vol_smul_left, vol_smul_right, vol_self, mul_zero,
    zero_add, add_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  rw [vol_swap p (e 0)]
  ring

end

/-! ## Transverse vectors -/

lemma Trans.add (hx : Trans p x) (hy : Trans p y) : Trans p (x + y) :=
  ⟨by rw [Pi.add_apply, hx.time, hy.time, add_zero],
   by rw [sp_add, dotProduct_add, hx.ker, hy.ker, add_zero]⟩

lemma Trans.sub (hx : Trans p x) (hy : Trans p y) : Trans p (x - y) :=
  ⟨by rw [Pi.sub_apply, hx.time, hy.time, sub_self],
   by rw [sp_sub, dotProduct_sub, hx.ker, hy.ker, sub_self]⟩

lemma Trans.smul (hx : Trans p x) (r : ℝ) : Trans p (r • x) :=
  ⟨by rw [Pi.smul_apply, hx.time, smul_zero],
   by rw [sp_smul, dotProduct_smul, hx.ker, smul_zero]⟩

lemma Trans.rescale (hx : Trans p x) (r : ℝ) : Trans (r • p) x :=
  ⟨hx.time, by rw [smul_dotProduct, hx.ker, smul_zero]⟩

lemma trans_zero (p) : Trans p 0 := ⟨rfl, dotProduct_zero p⟩

lemma Trans.eq_of_sp_eq (hx : Trans p x) (hy : Trans p y) (h : sp x = sp y) : x = y := by
  funext i; refine Fin.cases (hx.time.trans hy.time.symm) (fun k => congrFun h k) i

lemma Trans.proj (hx : Trans p x) (G : Mat 4 4) : proj G p x = x := by
  rw [Spin.proj, hx.time, zero_smul, sub_zero]

/-! ## A frame is a basis of transverse vectors -/

namespace Screen

variable (h : Screen G p e)
include h

lemma rescale (r : ℝ) : Screen G (r • p) e := ⟨fun i => (h.trans i).rescale _, h.gram⟩

lemma vec_trans (z : ℂ) : Trans p (vec e z) :=
  ((h.trans 0).smul z.re).add ((h.trans 1).smul z.im)

lemma coord_vec (z : ℂ) : coord G e (vec e z) = z := by
  apply Complex.ext <;> simp [coord, vec, bil_add_right, bil_smul_right, h.gram]

lemma bil_vec_vec (z w : ℂ) :
    bil G (vec e z) (vec e w) = (conj z * w).re := by
  rw [bil_vec, h.coord_vec]

lemma ratio_self : ratio G e e = 1 :=
  (congrArg (coord G e) (vec_one e).symm).trans (h.coord_vec _)

lemma ratio_rot (z : ℂ) : ratio G e (rot e z) = z := h.coord_vec _

private def mat (p : V 3) (e : Pair) : Mat 3 3 :=
  (Matrix.of ![p, sp (e 0), sp (e 1)])ᵀ

private lemma solve (hp : p ≠ 0) (hx : Trans p x) (u : V 3)
    (hu : mat p e *ᵥ u = sp x) :
    u 0 = 0 ∧ coord G e x = ⟨u 1, u 2⟩ ∧ vec e (coord G e x) = x := by
  let z : ℂ := ⟨u 1, u 2⟩
  have eq : u 0 • p + sp (vec e z) = sp x := by
    rw [← hu]
    funext i
    rw [vec, Pi.add_apply, sp_add, sp_smul, sp_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, z]
  have hv := h.vec_trans z
  have hn := congrArg (fun y => p ⬝ᵥ y) eq
  simp only [dotProduct_add, dotProduct_smul, hv.ker, hx.ker, add_zero, smul_eq_mul] at hn

  have hz := (mul_eq_zero.mp hn).resolve_right (fun h => hp (dotProduct_self_eq_zero.mp h))
  rw [hz, zero_smul, zero_add] at eq
  have hw := hv.eq_of_sp_eq hx eq
  rw [← hw, h.coord_vec]
  exact ⟨hz, rfl, rfl⟩

private lemma det (hp : p ≠ 0) : (mat p e).det ≠ 0 := by
  apply mulVec_injective_iff_det_ne.mp
  apply mulVec_injective_iff.mpr
  intro u hu
  obtain ⟨h0, h12, -⟩ := h.solve hp (trans_zero p) u hu
  rw [coord_zero] at h12
  funext i; fin_cases i
  · exact h0
  · exact congrArg Complex.re h12.symm
  · exact congrArg Complex.im h12.symm

lemma vol_ne_zero (hp : p ≠ 0) : vol p (e 0) (e 1) ≠ 0 := by
  simpa only [vol, mat, Matrix.det_transpose] using h.det hp

lemma vec_coord (hp : p ≠ 0) (hx : Trans p x) : vec e (coord G e x) = x := by
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_det_ne.mpr (h.det hp) (sp x)
  exact (h.solve hp hx u hu).2.2

lemma inner_coord (hp : p ≠ 0) (hx : Trans p x) (y : V 4) :
    (conj (coord G e x) * coord G e y).re = bil G x y := by
  rw [← bil_vec, h.vec_coord hp hx]

lemma norm_coord_sq (hp : p ≠ 0) (hx : Trans p x) : ‖coord G e x‖ ^ 2 = bil G x x := by
  rw [← h.inner_coord hp hx, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma coord_ext (hp : p ≠ 0) (hx : Trans p x) (hy : Trans p y)
    (e : coord G e x = coord G e y) : x = y :=
  (h.vec_coord hp hx).symm.trans ((congrArg _ e).trans (h.vec_coord hp hy))

lemma norm_ratio (hp : p ≠ 0) (k : Screen G p f) : ‖ratio G e f‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [ratio, h.norm_coord_sq hp (k.trans _), k.gram, ite_eq_left rfl, one_pow]

lemma rotate (hz : ‖z‖ = 1) : Screen G p (rot e z) where
  trans i := by
    fin_cases i
    · exact h.vec_trans z
    · exact h.vec_trans _
  gram i j := by
    have back (w : ℂ) : coord G (rot e z) (vec (rot e z) w) = w := by
      rw [coord_rot, vec_rot, h.coord_vec, ← mul_assoc, Complex.conj_mul', hz, Complex.ofReal_one,
          one_pow, one_mul]
    have h₀ := back 1; have h₁ := back Complex.I
    rw [vec_one] at h₀; rw [vec_I] at h₁
    fin_cases i <;> fin_cases j
    · exact congrArg Complex.re h₀
    · exact congrArg Complex.re h₁
    · exact congrArg Complex.im h₀
    · exact congrArg Complex.im h₁

end Screen

lemma vol_rot (p) (e : Pair) (hz : ‖z‖ = 1) :
    vol p (rot e z 0) (rot e z 1) = vol p (e 0) (e 1) := by
  rw [rot_first, rot_second, vol_vec, ← mul_assoc, Complex.conj_mul', hz, Complex.ofReal_one,
      one_pow, one_mul, Complex.I_im, one_mul]

namespace Pos

variable (h : Pos G p e)
include h

lemma ne : p ≠ 0 := by
  rintro rfl
  simpa [vol_eq] using h.pos

lemma rescale {r : ℝ} (hr : 0 < r) : Pos G (r • p) e :=
  ⟨h.toScreen.rescale _, by rw [vol_rescale]; exact mul_pos hr h.pos⟩

lemma rotate (hz : ‖z‖ = 1) : Pos G p (rot e z) :=
  ⟨h.toScreen.rotate hz, by rw [vol_rot _ _ hz]; exact h.pos⟩

lemma ext (k : Pos G p f) (hf : e 0 = f 0) : e = f := by
  let z := coord G e (f 1)
  have hz : vec e z = f 1 := h.vec_coord h.ne (k.trans _)
  have hz₀ : z.re = 0 := by
    change bil G (e 0) (f 1) = 0
    rw [hf, k.gram]; rfl
  rw [vec, hz₀, zero_smul, zero_add] at hz
  have hn := k.gram 1 1
  rw [← hz, bil_smul_smul, h.gram, ite_eq_left rfl, mul_one] at hn
  have hp := k.pos
  rw [← hz, ← hf, vol_smul_right] at hp
  have hp' := pos_of_mul_pos_left hp h.pos.le
  have hi : z.im = 1 := by
    apply (sq_eq_sq₀ hp'.le zero_le_one).mp
    rw [hn, one_pow]

  rw [hi, one_smul] at hz
  funext i; fin_cases i
  · exact hf
  · exact hz

lemma norm_ratio (k : Pos G p f) : ‖ratio G e f‖ = 1 :=
  h.toScreen.norm_ratio h.ne k.toScreen

lemma rot_ratio (k : Pos G p f) : rot e (ratio G e f) = f :=
  (h.rotate (h.norm_ratio k)).ext k (h.vec_coord h.ne (k.trans 0))

lemma eq_rot (k : Pos G p f) : f = rot e z ↔ ratio G e f = z := by
  constructor
  · intro e; rw [e]; exact h.ratio_rot z
  · rintro rfl; exact (h.rot_ratio k).symm

lemma exists_angle (k : Pos G p f) : ∃ θ, rot e (cis θ) = f :=
  ⟨_, (congrArg (rot e) (cis_arg (h.norm_ratio k))).trans (h.rot_ratio k)⟩

lemma vol_eq_of_pos (k : Pos G p f) : vol p (e 0) (e 1) = vol p (f 0) (f 1) := by
  rw [← h.rot_ratio k, vol_rot _ _ (h.norm_ratio k)]

lemma change_coord (k : Pos G p f) (x : V 4) :
    coord G e x = ratio G e f * coord G f x := by
  conv_rhs => rhs; rw [← h.rot_ratio k, coord_rot]
  rw [← mul_assoc, Complex.mul_conj', h.norm_ratio k, Complex.ofReal_one, one_pow, one_mul]

lemma ratio_trans (k : Pos G p f) (a : Pair) :
    ratio G e f * ratio G f a = ratio G e a :=
  (h.change_coord k _).symm

lemma ratio_swap (k : Pos G p f) : ratio G f e = conj (ratio G e f) := by
  rw [ratio]
  conv_lhs => rw [← h.rot_ratio k, coord_rot]
  rw [← ratio, h.ratio_self, mul_one]

end Pos

/-! ## Gram–Schmidt -/

def rest (G : Mat 4 4) (x y : V 4) : V 4 :=
  y - bil G y (normal G x) • normal G x

lemma gs_first (G x y) : gs G x y 0 = normal G x := rfl

lemma gs_second (G x y) : gs G x y 1 = normal G (rest G x y) := rfl

lemma Trans.normal (hx : Trans p x) (G) : Trans p (normal G x) := hx.smul _

lemma Trans.rest (hx : Trans p x) (hy : Trans p y) (G) :
    Trans p (rest G x y) := hy.sub ((hx.normal _).smul _)

lemma bil_normal (hx : 0 < bil G x x) :
    bil G (normal G x) (normal G x) = 1 := by
  rw [normal, bil_smul_smul, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma vol_rest (p G x y) : vol p x (rest G x y) = vol p x y := by
  rw [rest, vol_sub_right, vol_smul_right, normal, vol_smul_right, vol_self,
      mul_zero, mul_zero, sub_zero]

lemma gs_gram (h : G.IsSymm) (hx : 0 < bil G x x) (hy : 0 < bil G (rest G x y) (rest G x y))
    (i j) : bil G (gs G x y i) (gs G x y j) = if i = j then 1 else 0 := by
  have off : bil G (gs G x y 1) (gs G x y 0) = 0 := by
    rw [gs_second, normal, bil_smul_left, gs_first]
    apply mul_eq_zero_of_right
    rw [rest, bil_sub_left, bil_smul_left, bil_normal hx, mul_one, sub_self]

  fin_cases i <;> fin_cases j
  · exact bil_normal hx
  · exact (bil_comm h ..).trans off
  · exact off
  · exact bil_normal hy

lemma gs_sizes (h : Sliced G) (hx : Trans p x) (hy : Trans p y) (hv : vol p x y ≠ 0) :
    0 < bil G x x ∧ 0 < bil G (rest G x y) (rest G x y) := by
  constructor
  · exact h.bil_pos hx.time (fun he => hv (he ▸ vol_zero_left ..))
  · exact h.bil_pos (hx.rest hy G).time (fun he => hv (by rw [← vol_rest p G, he, vol_zero_right]))

lemma gs_pos (h : Sliced G) (hx : Trans p x) (hy : Trans p y) (hv : 0 < vol p x y) :
    Pos G p (gs G x y) := by
  obtain ⟨a, b⟩ := gs_sizes h hx hy hv.ne'
  refine ⟨⟨?_, gs_gram h.isSymm a b⟩, ?_⟩
  · intro i; fin_cases i
    · exact hx.normal G
    · exact (hx.rest hy G).normal G
  · rw [gs_first, gs_second, normal, vol_smul_left, normal, vol_smul_right, vol_rest]
    exact mul_pos (by positivity) (mul_pos (by positivity) hv)

/-! ## The standard frame -/

variable {k : Fin 3}

lemma ne_zero_of_patch (hp : p k ≠ 0) : p ≠ 0 :=
  fun he => hp (congrFun he k)

lemma axis_trans (hp : p k ≠ 0) (j) : Trans p (axis k j p) where
  time := by simp [axis]
  ker := by
    rw [axis, sp_tx, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one,
        mul_div_cancel₀ _ hp, sub_self]

lemma vol_axis (hp : p k ≠ 0) :
    vol p (axis k (k + 1) p) (p k • axis k (k + 2) p) = p ⬝ᵥ p := by
  rw [vol_eq, axis, axis, sp_smul, sp_tx, sp_tx]
  congr 1
  have cross (i : Fin 3) (u v : V 3) :
      (u ⨯₃ v) i = u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1) := by
    fin_cases i <;> rfl
  have e : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have facts : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 ∧
      k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  obtain ⟨a, b, c, d, u, v, w⟩ := facts k
  funext i; rw [cross]
  rcases e k i with rfl | rfl | rfl <;>
    simp [a, b, c, d, u, v, w, u.symm, v.symm, w.symm] <;> field_simp

lemma vol_axis_pos (hp : p k ≠ 0) : 0 < vol p (axis k (k + 1) p) (p k • axis k (k + 2) p) := by
  rw [vol_axis hp]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, mul_self_pos.mpr hp⟩

lemma std_pos (h : Sliced G) (hp : p k ≠ 0) : Pos G p (std k G p) :=
  gs_pos h (axis_trans hp _) ((axis_trans hp _).smul _) (vol_axis_pos hp)

lemma exists_pos (h : Sliced G) (hp : p ≠ 0) : ∃ e, Pos G p e := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
  exact ⟨_, std_pos h hk⟩

variable {r : ℝ}

lemma axis_rescale (hr : r ≠ 0) (p k j) : axis k j (r • p) = axis k j p := by
  simp only [axis, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hr]

lemma normal_smul (hr : 0 < r) (G x) : normal G (r • x) = normal G x := by
  rw [normal, bil_smul_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
      smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, normal]

lemma rest_smul (r : ℝ) (G x y) : rest G x (r • y) = r • rest G x y := by
  rw [rest, bil_smul_left, rest, smul_sub, smul_smul]

lemma gs_smul (hr : 0 < r) (G x y) : gs G x (r • y) = gs G x y := by
  funext i
  fin_cases i
  · rfl
  · change normal _ (rest G x (r • y)) = normal _ (rest G x y)
    rw [rest_smul, normal_smul hr]

lemma std_rescale (hr : 0 < r) (k G p) : std k G (r • p) = std k G p := by
  simp only [std, axis_rescale hr.ne', Pi.smul_apply, smul_eq_mul, mul_smul, gs_smul hr]

lemma normal_conformal (hr : 0 < r) (G x) : normal (r ^ 2 • G) x = r⁻¹ • normal G x := by
  rw [normal, smul_bil, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
      mul_inv, normal, smul_smul]

lemma rest_conformal (hr : 0 < r) (G x y) : rest (r ^ 2 • G) x y = rest G x y := by
  have a (c : ℝ) : r ^ 2 * (r⁻¹ * c) * r⁻¹ = c := by field_simp
  rw [rest, normal_conformal hr, smul_bil, bil_smul_right, smul_smul, a, rest]

lemma gs_conformal (hr : 0 < r) (G x y) : gs (r ^ 2 • G) x y = r⁻¹ • gs G x y := by
  funext i; fin_cases i
  · exact normal_conformal hr G x
  · change normal _ (rest (r ^ 2 • G) x y) = r⁻¹ • normal _ (rest G x y)
    rw [normal_conformal hr, rest_conformal hr]

lemma std_conformal (hr : 0 < r) (k G p) : std k (r ^ 2 • G) p = r⁻¹ • std k G p :=
  gs_conformal hr ..

lemma bil_conformal (hr : r ≠ 0) (G : Mat 4 4) (x y) :
    bil (r ^ 2 • G) (r⁻¹ • x) (r⁻¹ • y) = bil G x y := by
  rw [smul_bil, bil_smul_smul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]

lemma vec_smul_pair (r : ℝ) (e z) : vec (r • e) z = r • vec e z := by
  rw [vec, vec, smul_add, Pi.smul_apply, Pi.smul_apply, smul_comm z.re, smul_comm z.im]

lemma rot_smul_pair (r : ℝ) (e z) : rot (r • e) z = r • rot e z := by
  funext i; fin_cases i
  · exact vec_smul_pair ..
  · exact vec_smul_pair ..

lemma coord_conformal (hr : r ≠ 0) (G e x) :
    coord (r ^ 2 • G) (r⁻¹ • e) (r⁻¹ • x) = coord G e x :=
  Complex.ext (bil_conformal hr ..) (bil_conformal hr ..)

lemma ratio_conformal (hr : r ≠ 0) (G e f) :
    ratio (r ^ 2 • G) (r⁻¹ • e) (r⁻¹ • f) = ratio G e f :=
  coord_conformal hr _ _ _

lemma Screen.conformal (h : Screen G p e) (hr : r ≠ 0) :
    Screen (r ^ 2 • G) p (r⁻¹ • e) :=
  ⟨fun i => (h.trans i).smul _, fun i j => (bil_conformal hr ..).trans (h.gram i j)⟩

lemma Pos.conformal (h : Pos G p e) (hr : r ≠ 0) :
    Pos (r ^ 2 • G) p (r⁻¹ • e) := by
  refine ⟨h.toScreen.conformal hr, ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, vol_smul_left, vol_smul_right, ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr (inv_ne_zero hr)) h.pos

/-! ## Regularity -/

variable {m : ℕ∞ω}

lemma hasDerivAt_cis (s : ℝ) : HasDerivAt cis (cis s * Complex.I) s := by
  simpa only [Complex.ofReal_one, one_mul] using!
    ((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).cexp

lemma contDiff_cis : ContDiff ℝ m cis :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma contDiff_vec : ContDiff ℝ m (fun x : Pair × ℂ => vec x.1 x.2) :=
  ((Complex.reCLM.contDiff.comp contDiff_snd).smul
    (contDiff_pi.mp contDiff_fst 0)).add
  ((Complex.imCLM.contDiff.comp contDiff_snd).smul
    (contDiff_pi.mp contDiff_fst 1))

lemma contDiff_rot : ContDiff ℝ m (fun x : Pair × ℂ => rot x.1 x.2) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_vec
  · exact contDiff_vec.comp (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const))

lemma contDiff_coord : ContDiff ℝ m (fun x : Mat 4 4 × Pair × V 4 => coord x.1 x.2.1 x.2.2) := by
  have b (i : Fin 2) : ContDiff ℝ m (fun x : Mat 4 4 × Pair × V 4 => bil x.1 (x.2.1 i) x.2.2) :=
    contDiff_fst.bil (contDiff_pi.mp contDiff_snd.fst i) contDiff_snd.snd
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((b 0).prodMk (b 1))

lemma contDiff_ratio : ContDiff ℝ m (fun x : Mat 4 4 × Pair × Pair => ratio x.1 x.2.1 x.2.2) :=
  contDiff_coord.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_pi.mp contDiff_snd.snd 0)))

lemma contDiff_vol : ContDiff ℝ m (fun x : V 3 × V 4 × V 4 => vol x.1 x.2.1 x.2.2) := by
  apply ContDiff.matrix_det
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd.fst.sp
  · exact contDiff_snd.snd.sp

lemma contDiffAt_axis (hp : p k ≠ 0) (j) : ContDiffAt ℝ m (axis k j) p := by
  apply contDiffAt_const.tx
  refine contDiffAt_const.sub (contDiffAt_pi.mpr fun i => ?_)
  by_cases hi : i = k
  · simp only [hi, Pi.single_eq_same]
    apply (contDiffAt_pi.mp contDiffAt_id j).div (contDiffAt_pi.mp contDiffAt_id k)
    exact hp
  · simp only [Pi.single_eq_of_ne hi]
    exact contDiffAt_const

lemma contDiffAt_normal (h : 0 < bil G x x) :
    ContDiffAt ℝ m (fun a => normal a.1 a.2) (G, x) :=
  (((contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd).sqrt h.ne').inv
    (Real.sqrt_pos_of_pos h).ne').smul contDiffAt_snd

lemma contDiffAt_rest (h : 0 < bil G x x) (y) :
    ContDiffAt ℝ m (fun a => rest a.1 a.2.1 a.2.2) (G, x, y) := by
  have c := (contDiffAt_normal (m := m) h).comp (G, x, y)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact contDiffAt_snd.snd.sub ((contDiffAt_fst.bil contDiffAt_snd.snd c).smul c)

lemma contDiffAt_gs (hx : 0 < bil G x x) (hy : 0 < bil G (rest G x y) (rest G x y)) :
    ContDiffAt ℝ m (fun a => gs a.1 a.2.1 a.2.2) (G, x, y) := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiffAt_normal hx).comp (G, x, y) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  · exact (contDiffAt_normal hy).comp (G, x, y)
      (contDiffAt_fst.prodMk (contDiffAt_rest hx y))

lemma contDiffAt_std (h : Sliced G) (hp : p k ≠ 0) :
    ContDiffAt ℝ m (fun a => std k a.1 a.2) (G, p) := by
  obtain ⟨hx, hy⟩ := gs_sizes h (axis_trans hp _) ((axis_trans hp _).smul _) (vol_axis_pos hp).ne'
  exact (contDiffAt_gs hx hy).comp (G, p) (contDiffAt_fst.prodMk
    (((contDiffAt_axis hp _).comp _ contDiffAt_snd).prodMk
      ((contDiffAt_pi.mp contDiffAt_snd k).smul
        ((contDiffAt_axis hp _).comp _ contDiffAt_snd))))

end

section

open Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

/-! ## Null directions, and linked directions -/

/-- Standing assumptions at a point. -/
structure Beam (G : Mat 4 4) (p : V 3) : Prop where
  sliced : Sliced G
  ne : p ≠ 0

/-- Linked directions via a linear isometry: momentum magnitude ignored. -/
structure Link (G : Mat 4 4) (p : V 3) (H : Mat 4 4) (q : V 3) (A : Mat 4 4) : Prop where
  src : Beam G p
  dst : Beam H q
  pull : SmoothBranching.pull H A = G
  lift : A *ᵥ tang G p = ((A *ᵥ tang G p) 0) • tang H q

/-- Push forward a screen representative. -/
def send (H : Mat 4 4) (q : V 3) (A : Mat 4 4) (x : V 4) : V 4 := proj H q (A *ᵥ x)

def sent (H : Mat 4 4) (q : V 3) (A : Mat 4 4) (e : Pair) : Pair := fun i => send H q A (e i)

variable {G H K A B : Mat 4 4} {p q u : V 3} {e f : Pair} {x y : V 4}
variable {m : ℕ∞ω}

lemma tang_time (G p) : tang G p 0 = 1 := by simp [tang]

private lemma tang_ne (G p) : tang G p ≠ 0 := fun h =>
  one_ne_zero ((tang_time ..).symm.trans (congrFun h 0))

section
variable (G p)

lemma proj_add (x y) : proj G p (x + y) = proj G p x + proj G p y := by
  simp only [proj, Pi.add_apply, add_smul]
  exact add_sub_add_comm ..

lemma proj_sub (x y) : proj G p (x - y) = proj G p x - proj G p y := by
  simp only [proj, Pi.sub_apply, sub_smul]
  exact sub_sub_sub_comm ..

lemma proj_smul (r : ℝ) (x) : proj G p (r • x) = r • proj G p x := by
  simp only [proj, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub]

lemma proj_time (x) : proj G p x 0 = 0 := by
  simp [proj, tang_time]

lemma proj_tang : proj G p (tang G p) = 0 := by
  rw [proj, tang_time, one_smul, sub_self]

lemma proj_eq (hx : x 0 = 0) : proj G p x = x := by
  rw [proj, hx, zero_smul, sub_zero]

lemma proj_proj (x) : proj G p (proj G p x) = proj G p x :=
  proj_eq _ _ (proj_time ..)

lemma send_add (A x y) : send G p A (x + y) = send G p A x + send G p A y := by
  rw [send, Matrix.mulVec_add, proj_add]; rfl

lemma send_sub (A x y) : send G p A (x - y) = send G p A x - send G p A y := by
  rw [send, Matrix.mulVec_sub, proj_sub]; rfl

lemma send_smul (A) (r : ℝ) (x) : send G p A (r • x) = r • send G p A x := by
  rw [send, Matrix.mulVec_smul, proj_smul]; rfl

lemma send_vec (A e z) : send G p A (vec e z) = vec (sent G p A e) z := by
  rw [vec, send_add, send_smul, send_smul]; rfl

lemma sent_rot (A e z) : sent G p A (rot e z) = rot (sent G p A e) z := by
  funext i; fin_cases i
  · exact send_vec ..
  · exact send_vec ..

lemma send_one (x) : send G p 1 x = proj G p x := by rw [send, Matrix.one_mulVec]

lemma wav_dot (hx : x 0 = 0) : wav G p ⬝ᵥ x = p ⬝ᵥ sp x := by
  rw [wav, dotProduct, Fin.sum_univ_succ, hx, mul_zero, zero_add]
  simp only [tx_succ]
  rfl

end

lemma Trans.wav_dot (hx : Trans p x) (G) : wav G p ⬝ᵥ x = 0 :=
  (Spin.wav_dot _ _ hx.time).trans hx.ker

lemma bil_proj_left (hy : bil G (tang G p) y = 0) (x) : bil G (proj G p x) y = bil G x y := by
  rw [proj, bil_sub_left, bil_smul_left, hy, mul_zero, sub_zero]

namespace Beam

variable (h : Beam G p)
include h

private lemma tang_vel : tang G p = minVel G (Pi.single 0 1) (tx 0 p) := by
  rw [tang, Bichar.vel]
  exact (congrArg (fun a => tx a _) (h.sliced.speedData_tx 0 h.ne).minVel_zero.symm).trans
    (tx_sp _)

lemma null : bil G (tang G p) (tang G p) = 0 := by
  rw [h.tang_vel]
  exact (h.sliced.speedData_tx 0 h.ne).minVel_null

lemma aff_neg : aff G p < 0 := by
  rw [aff, wav, ham, ← minCov_tx_zero]
  exact (h.sliced.speedData_tx 0 h.ne).minCov_neg_zero

lemma wav_eval (x) : wav G p ⬝ᵥ x = aff G p * bil G (tang G p) x := by
  rw [← bil_smul_left, h.tang_vel, aff, wav, ham, ← minCov_tx_zero,
      ← (h.sliced.speedData_tx 0 h.ne).minCov_raise_zero,
      bil_raise_left h.sliced.isSymm h.sliced.det_ne]

lemma bil_zero (hx : Trans p x) : bil G (tang G p) x = 0 := by
  simpa only [h.wav_eval, mul_eq_zero, h.aff_neg.ne, false_or] using hx.wav_dot G

lemma wav_proj (x) : wav G p ⬝ᵥ proj G p x = wav G p ⬝ᵥ x := by
  rw [proj, dotProduct_sub, dotProduct_smul, h.wav_eval (tang G p), h.null,
      mul_zero, smul_zero, sub_zero]

lemma trans_proj_iff : Trans p (proj G p x) ↔ bil G (tang G p) x = 0 := by
  have e := h.wav_proj x
  rw [wav_dot _ _ (proj_time ..), h.wav_eval] at e
  constructor
  · intro hx
    exact (mul_eq_zero.mp (e.symm.trans hx.ker)).resolve_left h.aff_neg.ne
  · intro hx
    exact ⟨proj_time .., by rw [e, hx, mul_zero]⟩

lemma bil_proj_right (hx : bil G (tang G p) x = 0) (y) : bil G x (proj G p y) = bil G x y := by
  rw [bil_comm h.sliced.isSymm, bil_proj_left hx, bil_comm h.sliced.isSymm]

lemma bil_proj (hx : bil G (tang G p) x = 0) (hy : bil G (tang G p) y = 0) :
    bil G (proj G p x) (proj G p y) = bil G x y := by
  rw [bil_proj_left (h.bil_zero (h.trans_proj_iff.mpr hy)), h.bil_proj_right hx]

lemma cd_tang : ContDiffAt ℝ m (fun a => tang a.1 a.2) (G, p) :=
  contDiffAt_const.tx ((contDiffAt_fst.minVel contDiffAt_const
    (contDiffAt_const.tx contDiffAt_snd) (h.sliced.speedData_tx 0 h.ne)).sp)

lemma cd_proj (x) : ContDiffAt ℝ m (fun a => proj a.1 a.2.1 a.2.2) (G, p, x) :=
  contDiffAt_snd.snd.sub ((contDiffAt_pi.mp contDiffAt_snd.snd (0 : Fin 4)).smul
    (h.cd_tang.comp (G, p, x) (contDiffAt_fst.prodMk contDiffAt_snd.fst)))

lemma cd_send (A x) : ContDiffAt ℝ m (fun a => send a.1 a.2.1 a.2.2.1 a.2.2.2) (G, p, A, x) :=
  (h.cd_proj _).comp (G, p, A, x) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.fst.matrix_mulVec contDiffAt_snd.snd.snd)))

lemma cd_sent (A e) : ContDiffAt ℝ m (fun a => sent a.1 a.2.1 a.2.2.1 a.2.2.2) (G, p, A, e) :=
  contDiffAt_pi.mpr fun i => (h.cd_send _ _).comp (G, p, A, e)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk
      (contDiffAt_pi.mp contDiffAt_snd.snd.snd i))))

end Beam

/-- Scale factor on ray tangents. -/
def scale (A : Mat 4 4) (G : Mat 4 4) (p : V 3) : ℝ := (A *ᵥ tang G p) 0

namespace Link

lemma of_lift (h : Beam G p) (h' : Beam H q) (hpull : SmoothBranching.pull H A = G)
    {c : ℝ} (hl : A *ᵥ tang G p = c • tang H q) : Link G p H q A where
  src := h
  dst := h'
  pull := hpull
  lift := by rw [hl, Pi.smul_apply, tang_time, smul_eq_mul, mul_one]

lemma refl (h : Beam G p) : Link G p G p 1 :=
  of_lift h h (pull_one _) (by rw [Matrix.one_mulVec, one_smul])

variable (h : Link G p H q A)
include h

lemma bil_mulVec (x y) : bil H (A *ᵥ x) (A *ᵥ y) = bil G x y := by
  rw [← bil_pull, h.pull]

lemma det : A.det ≠ 0 := by
  have hx := h.src.sliced.det_ne
  rw [← h.pull] at hx
  exact (pull_det_ne_iff.mp hx).2

lemma lift_eq : A *ᵥ tang G p = scale A G p • tang H q := h.lift

lemma scale_ne : scale A G p ≠ 0 := by
  intro he
  apply mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det) (tang_ne G p)
  rw [h.lift_eq, he, zero_smul]

lemma inverse : Link H q G p A⁻¹ := by
  have e := inv_mulVec_mulVec₀ h.det (tang G p)
  rw [h.lift_eq, Matrix.mulVec_smul] at e
  refine of_lift h.dst h.src ?_ (eq_inv_smul_iff₀ h.scale_ne |>.mpr e)
  rw [← h.pull, pull_pull_inv _ h.det]

lemma mul (k : Link H q K u B) : Link G p K u (B * A) := by
  refine of_lift h.src k.dst ?_ (c := scale A G p * scale B H q) ?_
  · rw [pull_mul, k.pull, h.pull]
  · rw [← Matrix.mulVec_mulVec, h.lift_eq, Matrix.mulVec_smul, k.lift_eq, smul_smul]

lemma scale_bil (x) :
    scale A G p * bil H (tang H q) (A *ᵥ x) = bil G (tang G p) x := by
  rw [← bil_smul_left, ← h.lift_eq, h.bil_mulVec]

lemma mulVec_perp (hx : bil G (tang G p) x = 0) : bil H (tang H q) (A *ᵥ x) = 0 :=
  (mul_eq_zero.mp ((h.scale_bil _).trans hx)).resolve_left h.scale_ne

lemma send_trans (hx : Trans p x) : Trans q (send H q A x) :=
  h.dst.trans_proj_iff.mpr (h.mulVec_perp (h.src.bil_zero hx))

lemma send_tang : send H q A (tang G p) = 0 := by
  rw [send, h.lift_eq, proj_smul, proj_tang, smul_zero]

lemma send_proj (x) : send H q A (proj G p x) = send H q A x := by
  rw [proj, send_sub, send_smul, h.send_tang, smul_zero, sub_zero]

lemma send_mul (B x) :
    send H q (A * B) x = send H q A (send G p B x) := by
  change send H q _ _ = send H q A (proj G p (B *ᵥ x))
  rw [h.send_proj, send, send, Matrix.mulVec_mulVec]

lemma sent_mul (B e) : sent H q (A * B) e = sent H q A (sent G p B e) :=
  funext fun _ => h.send_mul _ _

lemma back (hx : Trans p x) : send G p A⁻¹ (send H q A x) = x := by
  rw [← h.inverse.send_mul, mat_inv_mul h.det, send_one, hx.proj]

lemma bil_send (hx : Trans p x) (hy : Trans p y) :
    bil H (send H q A x) (send H q A y) = bil G x y :=
  (h.dst.bil_proj (h.mulVec_perp (h.src.bil_zero hx))
    (h.mulVec_perp (h.src.bil_zero hy))).trans (h.bil_mulVec ..)

lemma screen (he : Screen G p e) : Screen H q (sent H q A e) :=
  ⟨fun i => h.send_trans (he.trans i),
    fun i j => (h.bil_send (he.trans i) (he.trans j)).trans (he.gram i j)⟩

lemma ratio_sent (he : Screen G p e) (hf : Screen G p f) :
    ratio H (sent H q A e) (sent H q A f) = ratio G e f :=
  Complex.ext (h.bil_send (he.trans 0) (hf.trans 0)) (h.bil_send (he.trans 1) (hf.trans 0))

end Link

/-! ## Orientation of linked screens -/

private def d4 (x y z w : V 4) : ℝ :=
  (Matrix.of ![x, y, z, w]).det

private lemma d4_mul (A : Mat 4 4) (x y z w : V 4) :
    d4 (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) (A *ᵥ w) = A.det * d4 x y z w := by
  rw [d4, d4, ← Matrix.det_transpose A, mul_comm Aᵀ.det, ← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i
  · exact dotProduct_comm (A j) x
  · exact dotProduct_comm (A j) y
  · exact dotProduct_comm (A j) z
  · exact dotProduct_comm (A j) w

private lemma d4_smul (c : ℝ) (x y z w : V 4) :
    d4 (c • x) y z w = c * d4 x y z w := by
  let M := Matrix.of ![x, y, z, w]
  have e (a : V 4) : d4 a y z w = (M.updateRow 0 a).det := by
    unfold d4
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Matrix.updateRow_self]; rfl
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      fin_cases j <;> rfl
  rw [e, e, Matrix.det_updateRow_smul]

private lemma d4_proj (G p x y z) :
    d4 (tang G p) x y z = vol (sp (proj G p x)) (proj G p y) (proj G p z) := by
  let M := Matrix.of ![tang G p, proj G p x, proj G p y, proj G p z]
  have e : d4 (tang G p) x y z = M.det := by
    have h (u : V 4) (j) : u j = proj G p u j + u 0 * tang G p j :=
      (sub_add_cancel ..).symm
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const ![0, x 0, y 0, z 0] 0 rfl ?_
    intro i j
    fin_cases i
    · exact (by show tang G p j = tang G p j + 0 * tang G p j; rw [zero_mul, add_zero])
    · exact h x j
    · exact h y j
    · exact h z j
  rw [e, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have ht : M 0 0 = 1 := tang_time G p
  have hv (i : Fin 3) : M i.succ 0 = 0 := by
    fin_cases i
    · exact proj_time G p x
    · exact proj_time G p y
    · exact proj_time G p z
  simp only [Fin.val_zero, pow_zero, ht, mul_one, one_mul, hv, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  unfold vol
  congr 1
  ext i j; fin_cases i <;> rfl

private lemma vol_transverse (hx : Trans p x) (hy : Trans p y) (v : V 3) :
    (p ⬝ᵥ p) * vol v x y = (p ⬝ᵥ v) * vol p x y := by
  rw [vol_eq, vol_eq]
  have e := cross_dot_cross p v p (sp x ⨯₃ sp y)
  rw [cross_cross_eq_smul_sub_smul', hy.ker, dotProduct_comm (sp x) p, hx.ker, zero_smul,
      zero_smul, sub_self, dotProduct_zero, dotProduct_comm v p] at e
  rw [sub_eq_zero.mp e.symm, mul_comm]

private lemma Beam.dot_pos (h : Beam G p) : 0 < p ⬝ᵥ p := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h.ne
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, mul_self_pos.mpr hk⟩

lemma Link.orientation (h : Link G p H q A) (hx : Trans p x) (hy : Trans p y) :
    0 < vol q (send H q A x) (send H q A y) ↔ 0 < A.det * vol p x y := by
  let v := tx 0 p
  have v₀ : v 0 = 0 := by simp [v]
  have vp : sp v = p := sp_tx ..
  have vp' : bil G (tang G p) v < 0 := by
    by_contra! hn
    have hs := mul_nonpos_of_nonpos_of_nonneg h.src.aff_neg.le hn
    rw [← h.src.wav_eval, wav_dot _ _ v₀, vp] at hs
    exact h.src.dot_pos.not_ge hs
  have hp : 0 < scale A G p * (q ⬝ᵥ sp (send H q A v)) := by
    rw [send, ← wav_dot _ _ (proj_time H q _), h.dst.wav_proj,
        h.dst.wav_eval, mul_left_comm, h.scale_bil]
    exact mul_pos_of_neg_of_neg h.dst.aff_neg vp'

  have he : scale A G p * vol (sp (send H q A v)) (send H q A x) (send H q A y)
      = A.det * vol p x y := by
    rw [send, send, send, ← d4_proj, ← d4_smul, ← h.lift_eq,
        d4_mul, d4_proj, proj_eq _ _ v₀, hx.proj, hy.proj, vp]
  rw [← mul_pos_iff_of_pos_left hp, mul_assoc,
      ← vol_transverse (h.send_trans hx) (h.send_trans hy), mul_left_comm,
      he, mul_pos_iff_of_pos_left h.dst.dot_pos]

lemma Link.pos_iff (h : Link G p H q A) (he : Pos G p e) :
    Pos H q (sent H q A e) ↔ 0 < A.det := by
  have f := (h.orientation (he.trans 0) (he.trans 1)).trans (mul_pos_iff_of_pos_right he.pos)
  exact ⟨fun hp => f.mp hp.pos, fun hd => ⟨h.screen he.toScreen, f.mpr hd⟩⟩

lemma Link.pos (h : Link G p H q A) (he : Pos G p e) (hd : 0 < A.det) :
    Pos H q (sent H q A e) := (h.pos_iff he).mpr hd

end

open Bichar
open scoped _root_.Matrix

/-! ## Observer frames

Conventions for conversion between screen pairs and full conformal
frames, with last spatial axis the given ray in the observer's frame.
Notably the **second** spatial axis has the opposite sign from
the second screen vector due to our orientation.
-/

def size (G : Mat 4 4) (T : V 4) : ℝ :=
  Real.sqrt (-bil G T T)

/-- Columns. -/
def cols (T x y z : V 4) : Mat 4 4 :=
  (Matrix.of ![T, x, y, z])ᵀ

/-- Orthogonalize with `T` along the ray. -/
def adjust (G : Mat 4 4) (p : V 3) (T x : V 4) : V 4 :=
  x - (bil G T x / bil G T (tang G p)) • tang G p

/-- Frame, with first column `T`. Needs a timelike observer and
positive screen pair. -/
def frame (G : Mat 4 4) (p : V 3) (T : V 4) (e : Pair) : Mat 4 4 :=
  cols T
    (size G T • adjust G p T (e 0))
    (-(size G T • adjust G p T (e 1)))
    (-adjust G p T T)

/-- Project to screen along T. -/
def seat (G : Mat 4 4) (p : V 3) (T x : V 4) : V 4 :=
  proj G p (x - (bil G (tang G p) x / bil G (tang G p) T) • T)

/-- Make a new screen pair from columns, by projection and Gram–Schmidt. -/
def init (G : Mat 4 4) (p : V 3) (T x y : V 4) : Pair :=
  gs G (seat G p T x) (seat G p T y)

def InitOK (G : Mat 4 4) (p : V 3) (T x y : V 4) : Prop :=
  0 < vol p (seat G p T x) (seat G p T y)

structure Camera (G F : Mat 4 4) : Prop where
  time : (Cone.ofSlice G).time (F.col 0)
  pull : SmoothBranching.pull G F = size G (F.col 0) ^ 2 • eta 4
  det : 0 < F.det

/-- Standard outgoing ray is in the last spatial direction. -/
def pilot : V 3 := ![0, 0, -1]

/-- Repair a frame close to conformal. The formula again uses `frame`,
in coordinates in which raw frame is the identity. -/
def repair (G M : Mat 4 4) : Mat 4 4 :=
  let H := pull G M
  M * frame H pilot (Pi.single 0 1) (std 2 H pilot)

structure RepairOK (G M : Mat 4 4) : Prop where
  sliced : Sliced (pull G M)
  time : (Cone.ofSlice G).time (M.col 0)
  det : 0 < M.det

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
