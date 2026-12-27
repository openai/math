module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LinearBasic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-!
# The Lefschetz sl₂ on blades

Here we build an orthonormal frame to verify that the sl₂ lowering operator
exists, and to make positivity and volume computations in later files.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm

open Module (Basis End finrank)
open Complex (I)
open scoped ComplexConjugate
open Blade VK

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {J : Turn E} (g : Herm J)

/-- The symplectic bilinear form ω. -/
def symp : E →ₗ[ℝ] Cov E where
  toFun v := Blade.read (cut v g.ω)
  map_add' v w := by simp
  map_smul' r v := by simp [LinearMap.map_smul_of_tower]

lemma of_symp (v) : of (g.symp v) = cut v g.ω := by
  dsimp only [symp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← part_one_read]
  exact deg_cut _ g.deg

lemma symp_eq (v w) : g.symp v w = eval [v,w] g.ω := by
  simp [symp, read_apply]

variable (v w : E)

lemma symp_flip : g.symp v w = -g.symp w v := by
  rw [symp_eq, symp_eq, eval_cons, eval_cons, cut_swap, map_neg]
  simp

@[simp] lemma symp_self : g.symp v v = 0 := by simp [symp_eq]

@[simp] lemma conj_symp : conj (g.symp v w) = g.symp v w := by
  rw [symp_eq, ← eval_bar, g.real]

@[simp] lemma symp_I_I : g.symp (J.i v) (J.i w) = g.symp v w := by
  simpa only [symp_eq, List.map_cons, List.map_nil, invariant] using
    (eval_pull J.i [v,w] g.ω).symm

/-- Metric dual (as a real covector with complex values). -/
def dual : E →ₗ[ℝ] Cov E := g.symp.comp (-J.i)

lemma symp_I : g.symp (J.i v) = -g.dual v := by simp [dual]

lemma dual_I : g.dual (J.i v) = g.symp v := by simp [dual]

lemma dual_eq : g.dual v w = g.symp v (J.i w) := by
  rw [← symp_I_I, J.sq, map_neg, symp_I, LinearMap.neg_apply, neg_neg]

lemma dual_flip : g.dual v w = g.dual w v := by
  rw [dual_eq, symp_flip, symp_I, LinearMap.neg_apply, neg_neg]

@[simp] lemma conj_dual : conj (g.dual v w) = g.dual v w := by simp [dual_eq]

lemma dual_pos {x} (hx : x ≠ 0) : 0 < (g.dual x x).re := by
  rw [dual_eq, symp_eq]
  exact g.pos x hx

private lemma exists_vectors [FiniteDimensional ℝ E] :
    ∃ x : Fin (half E) → E,
      ∀ i j, g.dual (x i) (x j) + I * g.symp (x i) (x j) = if i = j then 1 else 0 := by
  let := J.module
  let := J.finite
  let core : InnerProductSpace.Core ℂ E := {
    inner v w := g.dual v w + I * g.symp v w
    conj_inner_symm v w := by
      rw [map_add, map_mul, conj_dual, conj_symp, Complex.conj_I,
        dual_flip, symp_flip, neg_mul_neg]
    re_inner_nonneg v := by
      by_cases h : v = 0
      · subst v; simp
      simpa using (g.dual_pos h).le
    add_left u v w := by
      simp only [map_add, LinearMap.add_apply]
      ring
    smul_left v w z := by
      rw [J.smul_eq, J.act_formula]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        dual_I, symp_I, LinearMap.neg_apply, Complex.real_smul]
      rw [show conj z = z.re - z.im * I by apply Complex.ext <;> simp]
      linear_combination (z.im * g.symp v w) * Complex.I_sq
    definite v h := by
      by_contra h0
      have hp := g.dual_pos h0
      rw [symp_self, mul_zero, add_zero] at h
      simp [h] at hp
  }
  unfold half
  rw [← J.finrank_module]
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore core.toCore
  exact ⟨_, orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ E).orthonormal⟩

variable [FiniteDimensional ℝ E]

/-- Complex orthonormal frame. -/
def frame : Fin (half E) → E := g.exists_vectors.choose

@[simp] lemma symp_frame (i j) : g.symp (g.frame i) (g.frame j) = 0 := by
  have h : g.dual (g.frame i) (g.frame j) + I * g.symp (g.frame i) (g.frame j) =
      if i=j then 1 else 0 := g.exists_vectors.choose_spec i j
  replace h := congrArg Complex.im h
  rw [← Complex.conj_eq_iff_re.mp (g.conj_symp _ _)]
  split at h <;> simpa [Complex.conj_eq_iff_im.mp (g.conj_dual (g.frame i) (g.frame j))] using h

lemma dual_frame (i j) : g.dual (g.frame i) (g.frame j) = if i=j then 1 else 0 := by
  have h : g.dual (g.frame i) (g.frame j) + I * g.symp (g.frame i) (g.frame j) =
      if i=j then 1 else 0 := g.exists_vectors.choose_spec i j
  simpa using h

variable (E) in
abbrev Ax := Fin (half E) ⊕ Fin (half E)

omit [FiniteDimensional ℝ E] in
variable (J) in
include J in
lemma card_ax : Fintype.card (Ax E) = finrank ℝ E := by
  simpa [Ax, half, two_mul] using J.twice

/-- Real orthonormal frame. -/
@[expose] def axis : Ax E → E := Sum.elim g.frame (fun i ↦ J.i (g.frame i))

lemma dual_axis (i j) : g.dual (g.axis i) (g.axis j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [axis, dual_frame, dual_I, ← dual_eq]
  rw [dual_flip, dual_I, symp_frame]

lemma axis_lin : LinearIndependent ℝ g.axis := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  replace hf := congrArg (g.dual (g.axis i)) hf
  simpa [map_sum, dual_axis, -Fintype.sum_sum_type] using hf

private def axisBasis : Basis (Ax E) ℝ E :=
  Basis.mk g.axis_lin (g.axis_lin.span_eq_top_of_card_eq_finrank' (card_ax J)).ge

private lemma basis_apply (i) : g.axisBasis i = g.axis i := by simp [axisBasis]

private lemma realDual_axis (i) : realDual g.axisBasis i = g.dual (g.axis i) := by
  apply g.axisBasis.ext
  intro j
  rw [realDual_basis, basis_apply, dual_axis]

lemma sum_dual (l : Cov E) : ∑ i, l (g.axis i) • g.dual (g.axis i) = l := by
  simpa only [realDual_axis, basis_apply] using realDual_sum g.axisBasis l

lemma euler {k : ℤ} {a} (ha : Deg k a) :
    ∑ i, of (g.dual (g.axis i)) * cut (g.axis i) a = (k:ℂ) • a := by
  simpa only [realDual_axis, basis_apply] using sum_of_cut g.axisBasis ha

/-! ### Lowering operator -/

omit [FiniteDimensional ℝ E] in
lemma cut_L (a) : cut v (g.L a) = of (g.symp v) * a + g.L (cut v a) := by
  rw [L_apply, cut_mul, of_symp, g.odd_omega, L_apply]

omit [FiniteDimensional ℝ E] in
private lemma cut₂_L (hv : g.dual v v = 1) (a) :
    g.L (cut (J.i v) (cut v a)) - cut (J.i v) (cut v (g.L a)) =
    of (g.dual v) * cut v a + of (g.dual (J.i v)) * cut (J.i v) a - a := by
  rw [cut_L, map_add, cut_L, cut_of_mul, ← dual_eq, hv, one_smul,
    symp_I, map_neg, neg_mul, dual_I]
  abel

/-- Lowering candidate via a frame. -/
private def lower : End ℂ (Blade E) :=
  ∑ i, cut (J.i (g.frame i)) * cut (g.frame i)

private lemma lower_deg {k : ℤ} {a} (ha : Deg k a) : Deg (k + -2) (g.lower a) := by
  rw [lower, LinearMap.sum_apply]
  exact total.deg_sum fun i _ ↦ (deg_cut _ (deg_cut _ ha)).congr (by omega)

private lemma lower_comm : g.L * g.lower - g.lower * g.L = level := by
  apply LinearMap.ext
  intro a
  induction a using total.induction with
  | add x y h k => rw [map_add, map_add, h, k]
  | deg k a ha =>
    rw [LinearMap.sub_apply, End.mul_apply, End.mul_apply, lower,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
    have h (i) := g.cut₂_L (g.frame i) (by simp [dual_frame]) a
    simp_rw [End.mul_apply, h]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, level_deg ha, sub_smul, Nat.cast_smul_eq_nsmul]
    have e := g.euler ha
    rw [Fintype.sum_sum_type] at e
    exact congrArg (· - half E • a) e

variable (J) in
include J in
private lemma half_bound : (total (E := E)).Bound (Finset.Icc 0 (2 * (half E:ℤ))) := by
  apply total_bound
  exact_mod_cast J.twice.ge

lemma L_nil : g.L ^ (half E + 1) = 0 :=
  Tint.nil_shift _ (half_bound J) _ _ (Or.inl rfl) (fun _ _ h ↦ g.deg_L h)

/-- The blade space has a Lefschetz sl₂ action. -/
theorem triple : Triple g.L g.lam level := by
  apply g.lam_spec
  refine ⟨g.lower, g.lower_comm, ?_, ?_, ⟨_, g.L_nil⟩, ⟨half E + 1, ?_⟩⟩
  · simpa using comm_level g.L 2 (fun _ _ h ↦ g.deg_L h)
  · simpa using comm_level g.lower (-2) (fun _ _ h ↦ g.lower_deg h)
  · exact Tint.nil_shift _ (half_bound J) _ _ (Or.inr rfl) (fun _ _ h ↦ g.lower_deg h)

lemma deg_lam {k : ℤ} {a} (ha : Deg k a) : Deg (k-2) (g.lam a) := by
  have hl : g.lower = g.lam := g.triple.unique _ g.lower_comm
    (by simpa using comm_level g.lower (-2) (fun _ _ h ↦ g.lower_deg h))
  rw [← hl]
  exact g.lower_deg ha

lemma lam_nil : g.lam ^ (half E + 1) = 0 :=
  Tint.nil_shift _ (half_bound J) _ _ (Or.inr rfl) (fun _ _ h ↦ g.deg_lam h)

lemma deg_W {k : ℤ} {a} (ha : Deg k a) : Deg (finrank ℝ E - k) (g.W a) := by
  rw [deg_iff_level]
  have d : 2 * (half E:ℂ) = finrank ℝ E := by exact_mod_cast J.twice
  simpa [W, ← d, show 2*(half E:ℂ) - k - half E = -(k-half E) by ring]
    using g.triple.wt_weyl (level_deg ha)

@[simp] lemma Wi_W (a) : g.Wi (g.W a) = a :=
  DFunLike.congr_fun g.triple.weyl_inv a

@[simp] lemma W_Wi (a) : g.W (g.Wi a) = a := by
  have h := g.triple.neg.weyl_inv
  rw [neg_neg, neg_neg] at h
  exact DFunLike.congr_fun h a

lemma W_part (k : ℤ) (a) : g.W (part k a) = part (finrank ℝ E-k) (g.W a) := by
  induction a using total.induction with
  | deg j a ha =>
    rw [ha.part k, (g.deg_W ha).part]
    simp only [sub_right_inj]
    split <;> simp
  | add a b h k => rw [map_add, map_add, map_add, map_add, h, k]

/-! ### Volume -/

lemma deg_vol : Deg (finrank ℝ E) g.vol :=
  (g.deg_W deg_one).congr (sub_zero _)

lemma vol_ne_zero : g.vol ≠ 0 := by
  unfold vol
  intro h
  exact one_ne_zero ((g.Wi_W 1).symm.trans (by rw [h, map_zero]))

/-- Extract the top-degree coefficient. -/
lemma part_top_eq (a) :
    part (finrank ℝ E) a = scalar (g.Wi a) • g.vol := by
  have h := g.W_part 0 (g.Wi a)
  rw [part_zero, map_smul, sub_zero, g.W_Wi] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
lemma L_pow (n : ℕ) (a) : (g.L^n) a = g.ω^n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', End.mul_apply, ih, L_apply, pow_succ', mul_assoc]

lemma vol_eq : g.vol = ((half E).factorial : ℂ)⁻¹ • g.ω ^ half E := by
  change weyl _ _ _ = _
  rw [g.triple.primitive (half E), L_pow, mul_one]
  · rw [level_deg deg_one]; simp
  · rw [g.L_nil, LinearMap.zero_apply]

omit [FiniteDimensional ℝ E] in
private lemma cut_pow (n : ℕ) :
    cut v (g.ω ^ (n+1)) = ((n+1:ℕ):ℂ) • (of (g.symp v) * g.ω ^ n) := by
  induction n with
  | zero => simp [of_symp]
  | succ n ih =>
    rw [pow_succ', cut_mul, ih, g.odd_omega, of_symp, mul_smul_comm]
    rw [← mul_assoc g.ω, g.omega_comm, mul_assoc, ← pow_succ']
    push_cast
    module

omit [FiniteDimensional ℝ E] in
private lemma eval_ann (l : Cov E) (vs : List E)
    (hl : ∀ y ∈ vs, l y = 0) (a) :
    eval vs (of l * a) = 0 := by
  induction vs generalizing a with
  | nil => simp
  | cons y vs ih =>
    simp only [List.forall_mem_cons] at hl
    rw [eval_cons, cut_of_mul, hl.1, zero_smul, zero_sub, map_neg, ih hl.2, neg_zero]

private lemma eval_pow (is : List (Fin (half E))) (hi : is.Nodup) :
    eval (is.flatMap fun i ↦ [g.frame i, J.i (g.frame i)]) (g.ω ^ is.length)
      = is.length.factorial := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hn, hi⟩ := List.nodup_cons.mp hi
    rw [List.length_cons, List.flatMap_cons, List.cons_append, List.cons_append,
      List.nil_append, eval_cons, g.cut_pow, map_smul, eval_cons, cut_of_mul]
    rw [← dual_eq, dual_frame, _root_.ite_eq_left rfl, one_smul, map_sub, eval_ann, sub_zero,
      ih hi, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    intro y hy
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hy
    have hij : i ≠ j := by rintro rfl; contradiction
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact symp_frame ..
    · rw [← dual_eq, dual_frame, _root_.ite_eq_right hij]

lemma eval_vol :
    eval ((List.ofFn g.frame).flatMap fun x ↦ [x, J.i x]) g.vol = 1 := by
  let l := List.ofFn (@id (Fin (half E)))
  have h : l.Nodup := by simp [l, List.nodup_ofFn, Function.injective_id]
  replace h := g.eval_pow l h
  rw [show l.length = half E by simp [l]] at h
  rw [vol_eq, map_smul, show List.ofFn g.frame = l.map g.frame by simp [l]]
  rw [List.flatMap_map, h, smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast Nat.factorial_ne_zero _

/-! ### Naturality -/

variable {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
variable {K : Turn F}

namespace Isometry

variable {g} {g' : Herm K} {f : E →ₗ[ℝ] F} (h : g.Isometry g' f)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma pull_L (a) : pull f (g'.L a) = g.L (pull f a) := by
  rw [L_apply, map_mul, h.omega, L_apply]

lemma pull_lam (a) : pull f (g'.lam a) = g.lam (pull f a) := by
  let e := LinearEquiv.ofBijective f h.bij
  let p : Blade F ≃ₗ[ℂ] Blade E := {
    (pull e.toLinearMap).toLinearMap with
    invFun := pull e.symm.toLinearMap
    left_inv a := by
      change pull _ (pull e.toLinearMap a) = _
      rw [pull_pull]; simp
    right_inv a := by
      change pull e.toLinearMap (pull _ a) = _
      rw [pull_pull]; simp
  }
  exact g'.triple.equiv g.triple p h.pull_L (pull_level f h.dim) a

lemma pull_W (a) : pull f (g'.W a) = g.W (pull f a) :=
  natural_weyl g'.triple.nil_e g'.triple.nil_f g.triple.nil_e g.triple.nil_f
    (pull f) h.pull_L h.pull_lam _

lemma pull_vol : pull f g'.vol = g.vol := by
  unfold vol
  rw [h.pull_W, map_one]

lemma pull_Wi (a) : pull f (g'.Wi a) = g.Wi (pull f a) := by
  conv_rhs => rw [← g'.W_Wi a, h.pull_W, Wi_W]

lemma pull_pair (a b) :
    pull f (g'.pair a b) = g.pair (pull f a) (pull f b) := by
  rw [pair, pull_part, ← h.dim, map_mul, pull_rev, h.pull_W, h.respects.pull_tau, pair]

lemma h_pull (a b) : g.h (pull f a) (pull f b) = g'.h a b := by
  unfold Herm.h
  rw [← pull_rev, ← h.respects.pull_tau, ← h.pull_W, ← map_mul, ← h.pull_Wi, scalar_pull]

end Isometry

omit [FiniteDimensional ℝ E] in
lemma bar_L (a) : bar (g.L a) = g.L (bar a) := by
  rw [L_apply, map_mul, g.real, L_apply]

lemma bar_lam (a) : bar (g.lam a) = g.lam (bar a) := by
  let p : Blade E ≃ₗ⋆[ℂ] Blade E := {
    toFun := bar
    invFun := bar
    left_inv := bar_bar
    right_inv := bar_bar
    map_add' := map_add bar
    map_smul' := bar_smul
  }
  exact g.triple.equiv g.triple p g.bar_L bar_level a

lemma bar_W (a) : bar (g.W a) = g.W (bar a) :=
  natural_weyl g.triple.nil_e g.triple.nil_f g.triple.nil_e g.triple.nil_f
    bar g.bar_L g.bar_lam _

lemma bar_vol : bar g.vol = g.vol := by unfold vol; rw [bar_W, map_one]

omit [FiniteDimensional ℝ E] in
lemma tau_L (a) : J.tau (g.L a) = g.L (J.tau a) := by
  rw [L_apply, map_mul, tau_omega, L_apply]

lemma tau_lam (a) : J.tau (g.lam a) = g.lam (J.tau a) := by
  rw [J.tau_apply, bar_lam, g.isometry_neg.pull_lam, J.tau_apply]

lemma tau_W (a) : J.tau (g.W a) = g.W (J.tau a) := by
  rw [J.tau_apply, bar_W, g.isometry_neg.pull_W, J.tau_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm
