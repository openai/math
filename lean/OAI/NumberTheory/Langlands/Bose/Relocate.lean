module

public import OAI.NumberTheory.Langlands.Bose.Roots.Increment
import OAI.NumberTheory.Langlands.Tensor.BlendOps
public import Mathlib.Analysis.Convex.Basic

/-! # Relocating and blending panels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage E K} {s : Back E K A}
  {a b : ℝ}

theorem blend_tap (r : ℝ) (y : A) (e f : AffineEnd E) :
    Sheet.Blend a b (tap r e y) (tap r f y) (tap r (a • e + b • f) y) := by
  unfold tap
  rw [show (fun n : ℕ => n*((a • e + b • f).2/r)) =
      (fun n : ℕ => a*(n*(e.2/r)) + b*(n*(f.2/r))) by ext; simp; ring]
  exact .single ..

theorem Stage.blend (σ : Stage E K) (s : Back E K A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) {x y z}
    (h : Sheet.Blend a b x y z) :
    bill σ.p s z ≤ (a : EReal)*bill σ.p s x + (b : EReal)*bill σ.p s y :=
  σ.sheet.blend σ.na σ.flat ha hb hab ((Sheet.Blend.refl hab s).zipWith h _)

theorem Free.blend {x y z w : Sheet E A}
    (hy : Free σ.p s x y) (hz : Free σ.p s x z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (h : Sheet.Blend a b y z w) :
    Free σ.p s x w := by
  intro u
  refine (σ.blend s ha hb hab (((Sheet.Blend.refl hab x).mul h).mul (.refl hab u))).trans ?_
  have ca : (0:EReal) ≤ a := by simpa
  have cb : (0:EReal) ≤ b := by simpa
  refine (add_le_add (mul_le_mul_of_nonneg_left (hy u) ca)
    (mul_le_mul_of_nonneg_left (hz u) cb)).trans ?_
  rw [← EReal.right_distrib_of_nonneg ca cb, ← EReal.coe_add, hab, EReal.coe_one, one_mul]

theorem taps_convex (σ : Stage E K) (s : Back E K A) (x y) :
    Convex ℝ {e | Taps σ s x y e} :=
  fun _ he _ hf _ _ ha hb hab => Free.blend (σ := σ) he hf ha hb hab (blend_tap ..)

variable {ι : Type}

namespace Panel

section
omit [InnerProductSpace ℝ E]

def move (P : Panel E ι) (w : AffineEnd E) : Panel E ι :=
  ⟨P.J, P.L, fun j => P.e j + w⟩

@[simp] theorem move_zero (P : Panel E ι) : P.move 0 = P := by
  cases P; simp [move]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem move_move (P : Panel E ι) (u v) :
    (P.move u).move v = P.move (u+v) := by simp [move, add_assoc]

@[simp] theorem move_add (P Q : Panel E ι) (w) :
    (P+Q).move w = P.move w + Q.move w := by
  unfold move
  congr 1
  funext j; cases j <;> rfl

theorem Has.move {P : Panel E ι} {L e} (h : P.Has L e) (w) :
    (P.move w).Has L (e+w) := by
  obtain ⟨j, rfl, rfl⟩ := h
  exact (P.move w).has j

theorem move_mono {P Q : Panel E ι} (h : P ≤ Q) (w) :
    P.move w ≤ Q.move w :=
  le_iff.mpr fun j => (h (P.has j)).move w

end

theorem blend_move [Fintype ι] (P : Panel E ι) (r : ℝ) (y : ι → A)
    (hab : a + b = 1) (u v) :
    Sheet.Blend a b ((P.move u).sheet r y) ((P.move v).sheet r y)
      ((P.move (a • u + b • v)).sheet r y) := by
  apply Sheet.Blend.prod
  intro j _
  have e : P.e j + (a • u + b • v) = a • (P.e j + u) + b • (P.e j + v) := by
    rw [smul_add, smul_add, add_add_add_comm, ←add_smul, hab, one_smul]
  dsimp [move]
  rw [e]; exact blend_tap ..

end Panel

namespace Roots
open Panel MvPolynomial

variable (R : Roots E ι)

def move (w : AffineEnd E) : Roots E ι := ⟨R.q, fun i => R.o i + w⟩

variable [Fintype ι]

omit [InnerProductSpace ℝ E] in
@[simp] theorem move_panel (w) : (R.move w).panel = R.panel.move w := rfl

theorem blend_move (σ : Stage E K) (P Q : Panel E ι)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (u v) :
    R.price σ (P + Q.move (a • u + b • v)) ≤
    (a : EReal)*R.price σ (P + Q.move u) + (b : EReal)*R.price σ (P + Q.move v) := by
  apply σ.blend _ ha hb hab
  simp only [sheet_add]
  exact (Sheet.Blend.refl hab _).mul (Q.blend_move _ _ hab _ _)


set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem price_move (σ : Stage E K) (P : Panel E ι) (w : AffineEnd E) :
    (R.move w).price σ (P.move w) = R.price σ P := by
  simp only [price, bill, base_apply, lower, sheet_eq, Sheet.zipWith_mk]
  conv_rhs => rw [← σ.sheet.translate σ.na σ.flat _ w.1, Sheet.place_mk]
  rw [σ.sheet.cost_mk, σ.sheet.cost_mk]
  refine σ.sheet.pad (fun i => i) ⟨?_, fun _ => rfl, fun j h => (h ⟨j, rfl⟩).elim⟩ ?_
  · intro x i j
    obtain ⟨x, rfl⟩ : ∃ z, x = w.1+z := ⟨-w.1+x, by abel⟩
    simp [Roots.fmt, Panel.fmt, move, Panel.move, add_comm _ w.1]
  · rintro ⟨m, n⟩ h
    have he := balanced R.q P m n (A := K) h
    have h' : (∑ i, (m i : ℝ)) = ∑ i, (n i : ℝ) := by exact_mod_cast he
    simp [Roots.fmt, Panel.fmt, move, Panel.move, finsum_eq_sum_of_fintype,
      add_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h']
    abel!

end Roots
end OAI.NumberTheory.Langlands.Bose
