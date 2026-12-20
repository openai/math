module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Stencil
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Marks
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Assigning axes and computing line classes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase

open Coh Sheet CategoryTheory Filter
open scoped Quaternion

variable {W D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z} {κ : Type*} {p : c.Germ κ}
  {r : κ → Z' → Z} {H : Ultrafilter κ} {s : Z' → ℍ}
  (T : Tower)

open AG AG.Space

variable (c) in
def axis (i : I) : c.X ⟶ T.X :=
  Hom.pi fun k => match k with
  | 1 => c.marks i
  | _ => 0

variable (c) in
def axisPair (i j : I) : c.P ⟶ T.X :=
  Hom.pi fun k => match k with
  | 1 => c.left ≫ c.marks i
  | 3 => c.right ≫ c.marks j
  | _ => 0

namespace Germ

variable [T.Bridge]

variable (p) in
def unaryE (i : I) (k : κ) := Stencil.std (c.axis T i) (p.n k)
variable (p) in
def pairE (i j : I) (k : κ) := Stencil.std (c.axisPair T i j) (p.n k)

def sumWidth : HMat ℕ := (QMat.unitRow 1 + QMat.unitRow 3).sq

private lemma integr1 : (QMat.unitRow 1).Integral True (fun _ => .M) color :=
  QMat.Graded.unitRow (c := color) _
private lemma integr3 : (QMat.unitRow 3).Integral True (fun _ => .M) color :=
  QMat.Graded.unitRow (c := color) _

private lemma pic_std [CubeLaw] {v : QRow ℕ} {N : ℕ} {X : Space KB}
    {f : X ⟶ T.X} (m : ℕ) (hv : v.Integral True (fun _ => .M) color)
    (hN : Even N) {x : X ⟶ (Color.M.curve T.E).X KB}
    (hx : x = (m * N) • (f ≫ T.E.row kbI .M color v)) :
    ((Stencil.std f N).line (m^2 • v.sq)).pic =
      (((Color.M.curve T.E).theta KB).pull x).pic := by
  have he : Even ((m * N)^2) := (hN.mul_left m).pow_of_ne_zero (by decide)
  dsimp only [Stencil.std, Tower.levelLine]
  rw [← mul_smul, ← mul_pow, show N * m = m * N from mul_comm .., Line.pic_pull,
    ← T.E.pic_theta_row kbI hv he, ← comp_pic, map_nsmul, map_nsmul, hx, Line.pic_pull,
    Curve.pic_theta_nsmul]

lemma mark_basisTest (p : c.Germ κ) (i : I) (k : κ) :
    c.mark (p.basisTest k i) = p.n k • c.marks i := by
  classical
  unfold mark basisTest
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same, natCast_zsmul]
  intro j _ h
  rw [Pi.single_eq_of_ne h, zero_smul]

namespace Good

variable [W.C.Linear KB]

lemma even (h : p.Good r H s) : ∀ᶠ k in H, Even (p.n k) :=
  (h.level 2 (by decide)).mono fun _ => even_iff_two_dvd.mpr

variable [CubeLaw]

lemma unary_pic (h : p.Good r H s) (i) (m : ℕ) :
    ∀ᶠ k in H,
      ((p.unaryE T i k).line (m^2 • HMat.diagId {1})).pic =
      (c.unaryLine (m • p.basisTest k i)).pic := by
  filter_upwards [h.even] with k hk
  have he : c.mark (m • p.basisTest k i) = m • c.mark (p.basisTest k i) :=
    map_nsmul c.markHom _ _
  rw [← QMat.sq_unitRow, unaryE, unaryLine, he, mark_basisTest]
  apply pic_std T m integr1 hk
  erw [mul_smul, T.E.row_unitRow kbI color 1]
  rfl

lemma pair_pic (h : p.Good r H s) (i j) :
    ∀ᶠ k in H,
      ((p.pairE T i j k).line sumWidth).pic =
      (c.pairLine (p.basisTest k i) (p.basisTest k j)).pic := by
  filter_upwards [h.even] with k hk
  rw [show sumWidth = ((1:ℕ)^2) • sumWidth by simp, sumWidth, pairE, pairLine, mark_basisTest,
    mark_basisTest]
  apply pic_std T 1 (integr1.add integr3) hk
  erw [T.E.row_add kbI integr3, Hom.comp_add, T.E.row_unitRow kbI color 1,
    T.E.row_unitRow kbI color 3, one_mul, smul_add, Hom.comp_nsmul, Hom.comp_nsmul]
  rfl

end Good
end Germ
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
