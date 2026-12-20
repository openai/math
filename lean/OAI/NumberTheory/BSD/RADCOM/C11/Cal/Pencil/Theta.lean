module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Game
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Manifold
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Square

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
open Sheet Curve C11EC

namespace Kummer

structure Cross (k : Type) [Field k] where
  a : Bool → k
  b : Bool → k
  w : k
  det : w * (a false * b true - a true * b false) = 1

namespace Cross
variable {k : Type} [Field k] (c : Cross k)

def entry (i j) := c.w * (c.a i * c.b j)

def plus : BitFrame k where
  p := c.a false
  q := c.a true
  u := c.w * c.b true
  v := -(c.w * c.b false)
  pv := by linear_combination c.det

def minus : BitFrame k where
  p := c.b false
  q := c.b true
  u := -(c.w * c.a true)
  v := c.w * c.a false
  pv := by linear_combination c.det

lemma opposite : c.minus.proj = 1 - c.plus.proj := by
  ext (_|_) (_|_) <;> simp [BitFrame.proj, plus, minus, bmat]
  · linear_combination c.det
  · ring
  · ring
  · linear_combination c.det

lemma proj (i j) :
    c.plus.proj i j = cond i (c.entry (!i) j) (-(c.entry (!i) j)) := by
  cases i <;> cases j <;> simp [BitFrame.proj, plus, entry, bmat] <;> ring

end Cross

lemma avoid (x : Γ) : ∃ y : Γ, (2 : ℕ) • y ≠ 0 ∧ ((2 : ℕ) • x ≠ 0 → y = x) := by
  by_cases h : (2 : ℕ) • x ≠ 0
  · exact ⟨x, h, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : Γ)
  obtain ⟨y, rfl⟩ := Γ.nsmul_surjective (n := 2) (by decide) z
  exact ⟨y, hz, fun e => (h e).elim⟩

def pt (x : Γ) : Curve.aux.Proj KB :=
  torpt (avoid x).choose

lemma pt_eq {x : Γ} (hx : (2 : ℕ) • x ≠ 0) :
    pt x = torpt x :=
  congrArg torpt ((avoid x).choose_spec.2 hx)

lemma v_ne (x : Γ) : (pt x).kum.v ≠ 0 := by
  intro h
  have ek : (-(pt x)).kum = (pt x).kum := by
    rw [Proj.kum_neg]
    exact Kum.ext rfl rfl (by simp only [h, neg_zero])
  have ep : -(pt x) = pt x :=
    Proj.unique_of_rep (pt x).kum_prim (by rw [ek]; exact .refl _) (.refl _)
  apply (avoid x).choose_spec.1
  apply torpt_injective
  rw [two_smul, torpt_add, torpt_zero]
  exact neg_eq_iff_add_eq_zero.mp ep

def denom (x y : Γ) := (-4 * (pt x).kum.v) * (pt y).kum.v

lemma denom_ne (x y : Γ) : denom x y ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (v_ne x)) (v_ne y)

lemma skew (x y : Γ) :
    ((pt x).col (pt y) true).pair false - ((pt x).col (pt y) false).pair true =
      denom x y := by
  simp only [Proj.col, colK, Kum.col, Kum.pair, denom]
  ring

def cross (x y : Γ) : Cross KB where
  a := (pt x + pt y).kum.pair
  b := (pt x - pt y).kum.pair
  w := (denom x y)⁻¹ * ((pt x).sqFactor (pt y) : KB)
  det := by
    rw [mul_assoc, mul_sub ((pt x).sqFactor (pt y) : KB),
      ← Proj.col_pair, ← Proj.col_pair, skew, inv_mul_cancel₀ (denom_ne x y)]

lemma entry (x y : Γ) (i j) :
    (cross x y).entry i j =
      (denom x y)⁻¹ * ((pt x).col (pt y) j).pair i := by
  simp only [cross, Cross.entry]
  rw [mul_assoc, Proj.col_pair]

lemma sep_sq {f : Γ → Γ → KB} (h : Separated f) :
    Separated fun x y => (f x y)^2 := by
  simp_rw [pow_two]
  exact h.mul h

open Separated in
lemma sep_col_aux (a b : KB) (F : Γ → Kum KB) (i j : Bool) :
    Separated fun x y => (Kum.col a b (F x) (F y) j).pair i := by
  have xu : Separated fun x y => (F x).x * (F y).u := prod _ _
  have ux : Separated fun x y => (F y).x * (F x).u := mul (right _) (left _)
  have xx : Separated fun x y => (F x).x * (F y).x := prod _ _
  have uu : Separated fun x y => (F x).u * (F y).u := prod _ _
  have au : Separated fun x y => a * (F x).u * (F y).u := prod _ _
  have hh : Separated fun x y => Kum.h a b (F x) (F y) :=
    ((xu.add ux).mul (xx.add au)).add (mul (left _) (sep_sq uu))
  have vv : Separated fun x y => 2 * ((F x).v * (F y).v) :=
    mul (left _) (prod _ _)
  cases j <;> cases i
  · exact (sep_sq (xx.sub au)).sub (mul (prod _ _) (xu.add ux))
  · exact hh.add vv
  · exact hh.sub vv
  · exact sep_sq (xu.sub ux)

lemma sep_entry (i j) : Separated fun x y => (cross x y).entry i j := by
  simp_rw [entry, denom, mul_inv]
  exact (Separated.prod _ _).mul (sep_col_aux _ _ (fun x => (pt x).kum) i j)

end Kummer

public section

/-- Global orientation sign. -/
@[expose] def direction (o : Bool) : ℤ := cond o (-1) 1

/-- Pointwise frame, plus if false, minus if true. -/
def thetaFrame (o : Bool) (x y : Γ) : BitFrame KB :=
  cond o (Kummer.cross x y).minus (Kummer.cross x y).plus

lemma thetaFrame_sep (i j) : Separated fun x y => (thetaFrame false x y).proj i j := by
  simp only [thetaFrame, Bool.cond_false, Kummer.Cross.proj]
  cases i
  · exact (Kummer.sep_entry _ _).neg
  · exact Kummer.sep_entry _ _

lemma thetaFrame_opposite (x y) :
    (thetaFrame true x y).proj = 1 - (thetaFrame false x y).proj :=
  (Kummer.cross x y).opposite

lemma thetaFrame_pair (o : Bool) {x y : Γ} (hx : (2 : ℕ) • x ≠ 0) (hy : (2 : ℕ) • y ≠ 0) :
    (thetaFrame o x y).p = kum 0 (torpt (x + direction o • y)) ∧
    (thetaFrame o x y).q = kum 1 (torpt (x + direction o • y)) := by
  cases o
  · have e : torpt (x + direction false • y) = Kummer.pt x + Kummer.pt y := by
      rw [direction, Bool.cond_false, one_smul, torpt_add, Kummer.pt_eq hx, Kummer.pt_eq hy]
    rw [e]
    exact ⟨rfl, rfl⟩
  · have e : torpt (x + direction true • y) = Kummer.pt x - Kummer.pt y := by
      rw [direction, Bool.cond_true, neg_smul, one_smul, ← sub_eq_add_neg, torpt_sub,
        Kummer.pt_eq hx, Kummer.pt_eq hy]
    rw [e]
    exact ⟨rfl, rfl⟩

/-- Uniform parity cost for the Kummer frame. -/
def thetaCost : ℕ := (exists_cost (thetaFrame false) thetaFrame_sep).choose

namespace Probe

variable {C : Sheet} {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Algebra KB V.End]
variable (P : Probe V I Λ (I × Bool → Γ) KB) (π : Λ → Equiv.Perm I)

/-- Beam of pencils at matched pairs. -/
@[expose] def theta (o : Bool) : Beam P π where
  f i w := thetaFrame o (w.2 (i,false)) (w.2 (π w.1 i,true))

lemma theta_lowCost : (P.theta π false).LowCost thetaCost :=
  (exists_cost _ thetaFrame_sep).choose_spec _
    (fun x i => x (i,false)) (fun x i => x (i,true)) (fun _ _ => rfl)

lemma theta_opposite : (P.theta π false).Opposite (P.theta π true) :=
  fun _ _ => thetaFrame_opposite _ _

end Probe

end
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
