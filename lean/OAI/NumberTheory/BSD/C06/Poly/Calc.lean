module

public import OAI.NumberTheory.BSD.C06.Poly.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Grid
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP

open FMat

variable {s : Scope} {x y z w : MarkRow} {c : Color}
variable {U V W : Width} {P Q : Poly} {a b : Op}

/-! ## Construction of D -/

def Der (U : Width) (a : Op) : Prop :=
  ∀ (P : Poly) (W : Width), HasDerivAt (fun t : ℝ => P (W + t • U)) ((a • P) W) 0

lemma Der.unique (ha : Der U a) (hb : Der U b) : a = b := by
  ext P W
  exact (ha P W).unique (hb P W)

lemma Der.zero : Der 0 0 := by
  intro P W
  simpa only [zero_smul, Poly.zero_apply, smul_zero, add_zero] using hasDerivAt_const (0 : ℝ) (P W)

lemma Der.congr (h : Der U a) (he : projectWidth V = projectWidth U) : Der V a := by
  intro P W
  have e (t : ℝ) : P (W + t • V) = P (W + t • U) := by
    apply P.eq_of_project
    rw [map_add, map_add, map_smul, map_smul, he]
  simp_rw [e]
  exact h P W

lemma diff_eq (P : Poly) (W : Width) (hx : SqRow x) (t : ℝ) :
    P (W + t • outer x) = P W + t * ((shift (outer x) - 1) • P) W := by
  rw [P.affine hx, sub_smul, one_smul, Poly.sub_apply, shift_apply']

lemma Der.step (h : Der U a) (hx : SqRow x) (r : ℝ) :
    Der (U + r • outer x) (a + r • (shift (outer x) - 1)) := by
  intro P W
  simp only [add_smul, smul_assoc, Poly.add_apply, Poly.smul_apply]
  simp_rw [smul_add, ← add_assoc, smul_smul, diff_eq P _ hx]
  apply (h P W).add
  let Q := (shift (outer x) - 1) • P
  simpa only [one_mul, zero_smul, add_zero, zero_mul] using!
    (((hasDerivAt_id' (0:ℝ)).mul_const r).mul (h Q W))

lemma exists_der (U : Width) : ∃ a, Der U a := by
  have he : ∃ a, Der (projectWidth U) a := by
    apply square_induction (p := fun W => ∃ a, Der W a) _ _ (realWidth_projectWidth U)
    · exact ⟨_, .zero⟩
    · rintro W x r hx ⟨_, h⟩
      exact ⟨_, h.step hx r⟩
  obtain ⟨a, h⟩ := he
  exact ⟨_, h.congr (projectWidth_projectWidth U).symm⟩

def dr (U : Width) : Op := (exists_der U).choose
lemma der (U : Width) : Der U (dr U) := (exists_der U).choose_spec

lemma dr_congr (he : projectWidth U = projectWidth V) : dr U = dr V :=
  (der U).unique ((der V).congr he)

lemma dr_zero : dr 0 = 0 := (der _).unique .zero

lemma dr_step (U : Width) (hx : SqRow x) (r : ℝ) :
    dr (U + r • outer x) = dr U + r • (shift (outer x) - 1) :=
  (der _).unique ((der _).step hx r)

lemma dr_add (U V : Width) : dr (U + V) = dr U + dr V := by
  calc
    _ = dr (U + projectWidth V) := dr_congr (by rw [map_add, map_add, projectWidth_projectWidth])
    _ = dr U + dr (projectWidth V) := by
      refine square_induction (p := fun W => dr (U + W) = dr U + dr W) ?_ ?_ (realWidth_projectWidth V)
      · rw [dr_zero, add_zero, add_zero]
      intro W x r hx he
      rw [← add_assoc, dr_step _ hx, dr_step _ hx, he, add_assoc]
    _ = _ := by rw [dr_congr (projectWidth_projectWidth V)]

lemma dr_smul (r : ℝ) (U : Width) : dr (r • U) = r • dr U := by
  refine (der _).unique ?_
  intro P W
  rw [smul_assoc, Poly.smul_apply, mul_comm]
  simp_rw [smul_smul]
  have h : HasDerivAt (fun t => t * r) r 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const r
  exact HasDerivAt.comp (h₂ := fun t : ℝ => P (W + t • U)) _ (by simpa using der U P W) h

public section

lemma isD : IsD D := by
  apply isD_of_exists
  let L : Width →ₗ[ℝ] Op := ⟨⟨dr, dr_add⟩, dr_smul⟩
  refine ⟨L, fun U => dr_congr (projectWidth_projectWidth U), ?_⟩
  intro x hx
  change dr (outer x) = _
  simpa only [dr_zero, one_smul, zero_add] using dr_step 0 hx 1

@[simp] lemma D_project (U : Width) : D (projectWidth U) = D U := isD.1 U

lemma u_eq (hx : SqRow x) : u x = shift (outer x) - 1 := isD.2 hx

lemma shift_outer (hx : SqRow x) : shift (outer x) = 1 + u x := by
  rw [u_eq hx, add_sub_cancel]

lemma Poly.add_outer (P : Poly) (hx : SqRow x) (W : Width) :
    P (W + outer x) = P W + (u x • P) W := by
  rw [← shift_apply', shift_outer hx, add_smul, one_smul, Poly.add_apply]

lemma Poly.add_smul_outer (P : Poly) (hx : SqRow x) (W : Width) (r : ℝ) :
    P (W + r • outer x) = P W + r * (u x • P) W := by
  rw [u_eq hx]
  exact diff_eq P W hx r

lemma shift_smul_outer (hx : SqRow x) (r : ℝ) : shift (r • outer x) = 1 + r • u x := by
  ext P W
  rw [shift_apply', add_smul, one_smul, smul_assoc, Poly.add_apply, Poly.smul_apply,
    P.add_smul_outer hx]

private lemma der_D (U : Width) : Der U (D U) := by
  suffices h : Der (projectWidth U) (D (projectWidth U)) by
    rw [D_project] at h
    exact h.congr (projectWidth_projectWidth U).symm
  refine square_induction (p := fun W => Der W (D W)) ?_ ?_ (realWidth_projectWidth U)
  · rw [map_zero]; exact .zero
  intro W x r hx hW
  rw [map_add, map_smul, isD.2 hx]
  exact hW.step hx r

lemma Poly.hasDerivAt_zero (P : Poly) (W U : Width) :
    HasDerivAt (fun t : ℝ => P (W + t • U)) ((D U • P) W) 0 :=
  der_D U P W

lemma Poly.hasDerivAt (P : Poly) (W U : Width) (r : ℝ) :
    HasDerivAt (fun t : ℝ => P (W + t • U)) ((D U • P) (W + r • U)) r := by
  have h : HasDerivAt (fun t : ℝ => P ((W + r • U) + t • U)) ((D U • P) (W + r • U)) (r-r) :=
    sub_self r ▸ P.hasDerivAt_zero (W + r • U) U
  have he (t : ℝ) : W + r • U + (t-r) • U = W + t • U := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  simpa only [Function.comp_def, he, mul_one] using h.comp (h := fun t => t-r) r ((hasDerivAt_id' r).sub_const r)

@[simp] lemma D_one (U : Width) : D U • (1 : Poly) = 0 := by
  ext W
  have h := Poly.hasDerivAt_zero 1 W U
  simp only [Poly.one_apply] at h
  rw [Poly.zero_apply]
  exact h.unique (hasDerivAt_const _ _)

@[simp] lemma u_one (x : MarkRow) : u x • (1 : Poly) = 0 := D_one _

@[simp] lemma e_one (x y : MarkRow) : e x y • (1 : Poly) = 0 := by
  rw [e, neg_smul, D_one, neg_zero]

/-! ## Support -/

private lemma project_in (h : W.In s) : (projectWidth W).In s := by
  constructor
  · intro i j hi
    rw [projectWidth_apply, h.1 hi, h.2 hi, map_zero, map_zero, star_zero, add_zero, smul_zero]
  · intro i j hj
    rw [projectWidth_apply, h.2 hj, h.1 hj, map_zero, map_zero, star_zero, add_zero, smul_zero]

lemma Op.On.D (h : W.In s) : (D W).On s := by
  rw [← D_project]
  refine square_induction_in (p := fun V => (EP.D V).On s) ?_ ?_
    ⟨realWidth_projectWidth W, project_in h⟩
  · rw [map_zero]; exact .zero
  intro V x r hx hs hV
  rw [map_add, map_smul, isD.2 hx]
  exact hV.add (.smul (.sub (.shift (.outer hs)) .one) r)

lemma Op.On.u (hx : x.support ⊆ s) : (u x).On s := .D (.outer hx)

lemma Op.On.e (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (e x y).On s := .neg (.D (.crossW hx hy))

lemma Poly.On.restrict_D (h : P.On s) (W : Width) :
    D (W.restrict s s) • P = D W • P := by
  ext V
  refine (P.hasDerivAt_zero _ _).unique ?_
  have e (t : ℝ) : P (V + t • W.restrict s s) = P (V + t • W) := by
    refine h.eq (fun i hi j hj => ?_)
    simp only [FMat.add_apply, FMat.smul_apply, restrict_apply, ite_eq_left (And.intro hi hj)]
  simp_rw [e]
  exact P.hasDerivAt_zero V W

/-! ## Bracket relations -/

instance : IsAddTorsionFree Op := .of_isTorsionFree ℝ _
instance : IsAddTorsionFree Poly := .of_isTorsionFree ℝ _

lemma u_sq (hx : SqRow x) : u x ^ 2 = 0 := by
  have h := shift_smul_outer hx 2
  rw [two_smul ℝ, shift_add, shift_outer hx, two_smul ℝ] at h
  linear_combination h

lemma u_mul_self (hx : SqRow x) : u x * u x = 0 := by rw [← sq, u_sq hx]

lemma e_sq (hx : RealRow c x) (hy : RealRow c y) :
    e x y ^ 2 = -2 * (u x * u y) := by
  have hp := u_sq (hx.add hy).sqRow
  have hm := u_sq (hx.sub hy).sqRow
  rw [u_add] at hp
  rw [u_sub] at hm
  apply (nsmul_right_inj (by decide : 2 ≠ 0)).mp
  rw [two_smul, two_smul]
  linear_combination hp + hm - 2 * u_sq hx.sqRow - 2 * u_sq hy.sqRow

lemma e_fork (hx : RealRow c x) (hy : RealRow c y) (hz : RealRow c z) :
    e x y * e x z = u x * e y z := by
  have h := e_sq hx (hy.add hz)
  rw [e_add_right, u_add] at h
  apply (nsmul_right_inj (by decide : 2 ≠ 0)).mp
  rw [two_smul, two_smul]
  linear_combination h - e_sq hx hy - e_sq hx hz

lemma u_mul_e (hx : RealRow c x) (hy : RealRow c y) : u x * e x y = 0 := by
  have h := e_fork hx hx hy
  rw [e_self] at h
  apply (nsmul_right_inj (by decide : 3 ≠ 0)).mp
  rw [smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination -h

lemma plucker (hx : RealRow c x) (hy : RealRow c y)
    (hz : RealRow c z) (hw : RealRow c w) :
    e x y * e z w + e x z * e y w + e x w * e y z = 0 := by
  have h := e_fork (hx.add hy) hz hw
  rw [e_add_left, e_add_left, u_add] at h
  linear_combination h - e_fork hx hz hw - e_fork hy hz hw

lemma e_mul_shift (hx : RealRow c x) (hy : RealRow c y) (r : ℝ) :
    e x y * shift (r • outer x) = e x y := by
  rw [shift_smul_outer hx.sqRow, mul_add, mul_one, mul_smul_comm, mul_comm, u_mul_e hx hy,
    smul_zero, add_zero]

lemma u_mul_shift (hx : SqRow x) (r : ℝ) :
    u x * shift (r • outer x) = u x := by
  rw [shift_smul_outer hx, mul_add, mul_one, mul_smul_comm, u_mul_self hx, smul_zero, add_zero]

/-! ## Polynomial paths -/

open Polynomial

/-- An ordinary polynomial function of one variable. -/
@[expose] def IsPolynomial (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ t, f t = p.eval t

namespace IsPolynomial

variable {f g : ℝ → ℝ}

lemma congr (hf : IsPolynomial f) (he : ∀ t, f t = g t) : IsPolynomial g :=
  funext he ▸ hf

lemma const (r : ℝ) : IsPolynomial (fun _ => r) :=
  ⟨C r, fun _ => eval_C.symm⟩

lemma id : IsPolynomial (fun t => t) :=
  ⟨X, fun _ => eval_X.symm⟩

lemma add (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun t => f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p+q, fun _ => by simp only [hp, hq, eval_add]⟩

lemma mul (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p*q, fun _ => by simp only [hp, hq, eval_mul]⟩

lemma neg (hf : IsPolynomial f) : IsPolynomial (fun t => -f t) :=
  ((const (-1)).mul hf).congr (fun t => neg_one_mul (f t))

lemma sub (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun t => f t - g t) :=
  (hf.add hg.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

lemma pow (hf : IsPolynomial f) (n : ℕ) : IsPolynomial (fun t => f t ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p^n, fun _ => by simp only [hp, eval_pow]⟩

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IsPolynomial (f i)) :
    IsPolynomial (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IsPolynomial (f i)) :
    IsPolynomial (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma continuous (hf : IsPolynomial f) : Continuous f := by
  obtain ⟨p, hp⟩ := hf
  rw [funext hp]
  exact p.continuous

lemma eq_of_infinite (hf : IsPolynomial f) (hg : IsPolynomial g)
    (he : Set.Infinite {t | f t = g t}) (t : ℝ) : f t = g t := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  simp only [hp, hq] at he
  rw [hp, hq, eq_of_infinite_eval_eq p q he]

lemma eq_of_nat (hf : IsPolynomial f) (hg : IsPolynomial g)
    (he : ∀ n : ℕ, f n = g n) (t : ℝ) : f t = g t :=
  hf.eq_of_infinite hg
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
      (by rintro _ ⟨n, rfl⟩; exact he n)) t

end IsPolynomial

/-- A path giving polynomial values against every `Poly`. -/
@[expose] def PathPoly (f : ℝ → Width) : Prop :=
  ∀ P : Poly, IsPolynomial (fun t => P (f t))

namespace PathPoly

variable {f : ℝ → Width} {g : ℝ → ℝ}

lemma const (W : Width) : PathPoly (fun _ => W) :=
  fun _ => .const _

lemma add_smul_outer (hf : PathPoly f) (hg : IsPolynomial g) (hx : SqRow x) :
    PathPoly (fun t => f t + g t • outer x) := by
  intro P
  simp only [P.add_smul_outer hx]
  exact (hf P).add (hg.mul (hf (u x • P)))

lemma add_smul (hf : PathPoly f) (hg : IsPolynomial g) (W : Width) :
    PathPoly (fun t => f t + g t • W) := by
  suffices h : PathPoly (fun t => f t + g t • projectWidth W) from
    fun P => (h P).congr (fun t => by dsimp only; rw [← map_smul, P.add_project])
  refine square_induction (p := fun V => PathPoly (fun t => f t + g t • V))
    ?_ ?_ (realWidth_projectWidth W)
  · simp only [smul_zero, add_zero]
    exact hf
  intro V x r hx hV
  simp only [smul_add, ← add_assoc, smul_smul]
  exact hV.add_smul_outer (hg.mul (.const r)) hx

lemma add_sum {ι : Type*} (hf : PathPoly f)
    (s : Finset ι) (g : ι → ℝ → ℝ) (W : ι → Width) (hg : ∀ i ∈ s, IsPolynomial (g i)) :
    PathPoly (fun t => f t + ∑ i ∈ s, g i t • W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, add_zero]; exact hf
  | @insert i s hi ih =>
    have hm := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hi, add_comm (g i _ • W i) (∑ _ ∈ _, _), ← add_assoc]
    exact hm.add_smul (hg i (Finset.mem_insert_self ..)) (W i)

lemma line (W V : Width) : PathPoly (fun t => W + t • V) :=
  (const W).add_smul .id V

lemma quadratic (W U V : Width) : PathPoly (fun t => W + t • U + t^2 • V) :=
  (line W U).add_smul (.pow .id 2) V

end PathPoly

lemma Poly.isPolynomial (P : Poly) (W V : Width) :
    IsPolynomial (fun t : ℝ => P (W + t • V)) :=
  PathPoly.line W V P

lemma Poly.isPolynomial_quad (P : Poly) (W U V : Width) :
    IsPolynomial (fun t : ℝ => P (W + t • U + t^2 • V)) :=
  PathPoly.quadratic W U V P

end
end OAI.NumberTheory.BSD.EP
