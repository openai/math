module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Resize
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Evaluation

/-!

# Probe studies

Weighted expected H kernels. Finite estimates and identities.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {A : Arena κ} {m l : ℕ}

/-- A weight on column choices. -/
structure Mask (m l : ℕ) where
  f : Col m l → ℝ
  nn (w) : 0 ≤ f w
  le (w) : f w ≤ 1
  ple : Pleasant f

attribute [fun_prop] Mask.ple

namespace Mask

instance : One (Mask m l) := ⟨⟨fun _ => 1, fun _ => zero_le_one, fun _ => le_rfl,
  Pleasant.const _⟩⟩

variable (r : Mask m l)

def rest : Mask m l :=
  ⟨fun w => 1 - r.f w, fun w => sub_nonneg.mpr (r.le w),
    fun w => sub_le_self _ (r.nn w), by fun_prop⟩

def mass := avg (gauss _) r.f

theorem mass_nn : 0 ≤ r.mass := ann _ r.nn

theorem mass_le : r.mass ≤ 1 := by
  simpa only [avg_pull] using! amono (gauss _) r.le

theorem mass_one : (1 : Mask m l).mass = 1 := avg_const ..

theorem mul_abs (w) (x : ℝ) : |r.f w * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (r.nn w)]
  exact mul_le_of_le_one_left (abs_nonneg _) (r.le w)

theorem mul_le (w) {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : r.f w * x ≤ y :=
  (mul_le_mul_of_nonneg_left h (r.nn _)).trans (mul_le_of_le_one_left hy (r.le _))

end Mask

theorem IsQuad.avg {E X : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace X]
    {f : E → X → ℝ} (μ : MeasureTheory.Measure X)
    (h : ∀ x, IsQuad (fun s => f s x)) :
    IsQuad (fun s => avg μ (f s)) := by
  intro s t a
  simp only [← avg_const_mul, ← avg_add, ← avg_sub]
  exact avg_congr fun x => h x s t a

theorem IsQuad.inner_l {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : QuadraticMap ℝ E V) (x : V) : IsQuad (fun s => ⟪q s, x⟫) := by
  rw [show (fun s => ⟪q s, x⟫) = (fun s => ⟪x,q s⟫) from funext fun _ => real_inner_comm ..]
  exact IsQuad.post (innerₛₗ ℝ x) q

namespace Plan

variable (p : Plan A m)

def H (i j : Bool) (z t : Param m) :=
  ⟪p.g i z, p.g j t⟫ - ⟪p.c z, p.c t⟫

theorem H_symm (i j z t) : p.H i j z t = p.H j i t z :=
  congrArg₂ _ (real_inner_comm ..) (real_inner_comm ..)

theorem H_quad (i j t) : IsQuad (fun z => p.H i j z t) :=
  (IsQuad.inner_l _ _).sub (IsQuad.inner_l _ _)

@[fun_prop] theorem ple_H (i j) :
    Pleasant (fun z : Param m × Param m => p.H i j z.1 z.2) := by
  unfold H; fun_prop

theorem H_le (i j z t) : |p.H i j z t| ≤
    (‖p.g i z‖^2 + ‖p.g j t‖^2 + (‖p.c z‖^2 + ‖p.c t‖^2))/2 := by
  unfold H
  refine (abs_sub ..).trans ((add_le_add
    (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..)).trans ?_)
  linarith only [sq_nonneg (‖p.g i z‖-‖p.g j t‖), sq_nonneg (‖p.c z‖-‖p.c t‖)]

theorem H_lower [A.Valid] (i j z t) :
    -p.H i j z t ≤ ‖p.G i z‖ * dist (p.center j t) (p.pc t) := by
  rw [H, neg_sub, ← p.proj_G i z, ← embedR, dist_comm]
  exact (sub_le_sub (p.dot_pc ..) le_rfl).trans (diffR ..)

theorem H_diff [A.Valid] (i j z t) :
    |p.H i j z t - (p.pc z ⬝ p.pc t - ⟪p.c z, p.c t⟫)| ≤
      dist (p.center i z) (p.pc z) * ‖p.g j t‖ +
      dist (p.center j t) (p.pc t) * ‖p.c z‖ := by
  have h : p.center i z ⬝ p.center j t = ⟪p.g i z, p.g j t⟫ := by
    rw [center, dot_embed, center, proj_embed]
  rw [H, ← h, sub_sub_sub_cancel_right, ← p.norm_pc, ← p.norm_center]
  apply (abs_sub_le _ (p.pc z ⬝ p.center j t) _).trans
  refine add_le_add (abs_diff ..) ?_
  rw [Room.symm, Room.symm (p.pc z)]
  exact abs_diff ..

def study (r : Mask m l) (i j : Bool) (s t : Param l) :=
  avg (gauss _) (fun w => r.f w * p.H i j (eval w s) (eval w t))

theorem study_quad (r : Mask m l) (i j t) :
    IsQuad (fun s => p.study r i j s t) :=
  IsQuad.avg _ fun w => ((p.H_quad i j _).comp (evalLin w)).mul _

theorem study_symm (r : Mask m l) (i j s t) :
    p.study r i j s t = p.study r j i t s :=
  avg_congr fun _ => congrArg _ (p.H_symm ..)

theorem study_add (r : Mask m l) (i j s t) :
    p.study r i j s t + p.study r.rest i j s t = p.study 1 i j s t := by
  rw [study, study, study, ← avg_add]
  refine avg_congr fun w => ?_
  rw [← add_mul]
  exact congrArg (· * _) (add_sub_cancel _ _)

theorem study_one (i j) (s t : Param l) :
    p.study 1 i j s t = avg (gauss (Col m l)) (fun w => p.H i j (eval w s) (eval w t)) :=
  avg_congr fun _ => one_mul _

end Plan

/-! ## Resized laws -/

def rad (x : Half l) := Real.sqrt (x ⬝ᵥ x)

theorem rad_nn (x : Half l) : 0 ≤ rad x := Real.sqrt_nonneg _

theorem rad_null {s : Param l} (h : J s s = 0) : rad s.2 = rad s.1 :=
  congrArg Real.sqrt (sub_eq_zero.mp h).symm

theorem avg_null {s : Param l} (h : J s s = 0)
    (f : Param m → ℝ) (hf : Pleasant f := by fun_prop) :
    avg (gauss _) (fun w => f (eval w s)) =
      avg (gauss _) (fun z => f (rad s.1 • z)) := by
  rw [avg_eval _ f]
  rw [← rad, ← rad, rad_null h]
  rfl

namespace Plan

variable (p : Plan A m)

abbrev sizeAt (s : Param l) := p.resize (rad s.1) (rad s.2)

def meanG (i : Bool) (s : Param l) := A.g p.h ((p.sizeAt s).T i)

theorem meanG_null (i) {s : Param l} (h : J s s = 0) :
    p.meanG i s = rad s.1 ^ 2 • A.g p.h (p.T i) := by
  rw [meanG, sizeAt, p.resize_T, rad_null h, ← smul_add, ← p.T_axis, map_smul]

theorem study_orth (i j) {s t : Param l} (h : Orth s t) :
    p.study 1 i j s t = ⟪p.meanG i s, p.meanG j t⟫ := by
  rw [study_one, avg_eval_pair s t h.1 h.2 (fun z => p.H i j z.1 z.2)]
  let k := p.sizeAt s
  let u := p.sizeAt t
  change avg (gauss _) (fun z =>
    avg (gauss _) (fun x => ⟪k.g i z, u.g j x⟫ - ⟪k.c z, u.c x⟫)) = _
  simp only [avg_pull, u.avg_c, k.avg_g, u.avg_g, inner_zero_right, sub_zero]
  rfl

theorem meanG_le (i) (s : Param l) :
    ‖p.meanG i s‖ ^ 2 ≤ (p.sizeAt s).gg i := by
  let k := p.sizeAt s
  change ‖A.g k.h (k.T i)‖ ^ 2 ≤ k.gg i
  rw [← k.avg_g]
  exact norm_avg_sq_le (by fun_prop)

theorem eval_gg (i) (s : Param l) :
    avg (gauss _) (fun w => ‖p.g i (eval w s)‖ ^ 2) = (p.sizeAt s).gg i :=
  avg_eval _ (fun z => ‖p.g i z‖ ^ 2)

theorem eval_S (s : Param l) :
    avg (gauss _) (fun w => ‖p.c (eval w s)‖ ^ 2) = (p.sizeAt s).S :=
  avg_eval _ (fun z => ‖p.c z‖ ^ 2)

theorem study_le (r : Mask m l) (i j s t) :
    |p.study r i j s t| ≤
      ((p.sizeAt s).gg i + (p.sizeAt t).gg j + ((p.sizeAt s).S + (p.sizeAt t).S))/2 := by
  rw [← p.eval_gg, ← p.eval_gg, ← p.eval_S, ← p.eval_S,
    ← avg_add, ← avg_add, ← avg_add, ← avg_div]
  exact abs_amono _ fun w => (r.mul_abs w _).trans (p.H_le ..)

variable [A.Valid]

theorem eval_GG (i) (s : Param l) :
    avg (gauss _) (fun w => ‖p.G i (eval w s)‖ ^ 2) = (p.sizeAt s).GG i :=
  avg_eval _ (fun z => ‖p.G i z‖ ^ 2)

theorem eval_residual (i) (s : Param l) :
    avg (gauss _) (fun w => dist (p.G i (eval w s)) (p.center i (eval w s)) ^ 2) =
      (p.sizeAt s).residual i :=
  avg_eval _ (fun z => dist (p.G i z) (p.center i z) ^ 2)

def nullCost (i : Bool) (s : Param l) := (rad s.1 ^ 2)^2 * p.comparison i

theorem eval_null (i) {s : Param l} (h : J s s = 0) :
    avg (gauss _) (fun w => dist (p.center i (eval w s)) (p.pc (eval w s)) ^ 2) =
      p.nullCost i s := by
  rw [avg_null h (fun z => dist (p.center i z) (p.pc z)^2)]
  simp only [center_scale, pc_scale, dist_scale (sq_nonneg _), mul_pow, avg_pull]
  rfl

theorem study_lower (r : Mask m l) (i j s) {t} (ht : J t t = 0) :
    -p.study r i j s t ≤
      Real.sqrt ((p.sizeAt s).GG i) * Real.sqrt (p.nullCost j t) := by
  rw [study, ← avg_neg, ← p.eval_GG, ← p.eval_null _ ht]
  exact acs _ fun w => by
    rw [← mul_neg]
    exact r.mul_le w (mul_nonneg (nn _) dist_nonneg) (p.H_lower ..)

end Plan

open MeasureTheory

theorem abs_acs2 {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [Zero X]
    (μ : Measure X) [Nice μ] {f a b c d : X → ℝ}
    (h : ∀ x, |f x| ≤ a x * b x + c x * d x)
    (hf : Pleasant f := by fun_prop)
    (ha : Pleasant a := by fun_prop)
    (hb : Pleasant b := by fun_prop)
    (hc : Pleasant c := by fun_prop)
    (hd : Pleasant d := by fun_prop) :
    |avg μ f| ≤
      Real.sqrt (avg μ fun x => a x ^ 2) * Real.sqrt (avg μ fun x => b x ^ 2) +
      Real.sqrt (avg μ fun x => c x ^ 2) * Real.sqrt (avg μ fun x => d x ^ 2) := by
  apply (abs_amono μ h).trans
  rw [avg_add]
  exact add_le_add (acs _ fun _ => le_rfl) (acs _ fun _ => le_rfl)

def toggle (z : Param m) : Param m := (z.1,-z.2)

@[fun_prop] theorem ple_toggle : Pleasant (toggle (m := m)) := by unfold toggle; fun_prop

theorem avg_toggle (f : Param m → ℝ) (hf : Pleasant f := by fun_prop) :
    avg (gauss _) (fun z => f (toggle z)) = avg (gauss _) f :=
  avg_comp ((MeasurePreserving.id _).prod (preserving_neg _)) f hf

namespace Plan

variable (p : Plan A m) [A.Valid]

theorem study_diag (r : Mask m l) (i j) {s} (hs : J s s = 0) :
    |p.study r i j s s| ≤
      Real.sqrt (p.nullCost i s) * Real.sqrt ((p.sizeAt s).gg j) +
      Real.sqrt (p.nullCost j s) * Real.sqrt (p.sizeAt s).S := by
  rw [← p.eval_null _ hs, ← p.eval_null _ hs, ← p.eval_gg, ← p.eval_S]
  exact abs_acs2 _ fun w => (r.mul_abs w _).trans (by
    simpa only [Room.self, norm_pc, real_inner_self_eq_norm_sq, sub_self, sub_zero]
      using p.H_diff i j (eval w s) (eval w s))

def alt (i j : Bool) := avg (gauss _) (fun z => p.H i j z (toggle z))

theorem alt_diff (i j) :
    |p.alt i j - p.B| ≤
      Real.sqrt (p.comparison i) * Real.sqrt (p.gg j) +
      Real.sqrt (p.comparison j) * Real.sqrt p.S := by
  unfold alt B gg comparison Shape.S
  rw [← avg_sub,
    ← avg_toggle (fun z => ‖p.g j z‖^2),
    ← avg_toggle (fun z => dist (p.center j z) (p.pc z) ^ 2)]
  exact abs_acs2 _ fun z => by
    have hc : p.c (toggle z) = -p.c z := p.c_neg ..
    have h := p.H_diff i j z (toggle z)
    unfold pc at *
    rw [hc, inner_neg_right, real_inner_self_eq_norm_sq, sub_neg_eq_add, add_comm] at h
    rw [hc]
    exact h

end Plan
end OAI.NumberTheory.BSD.RADCOM.Frames
