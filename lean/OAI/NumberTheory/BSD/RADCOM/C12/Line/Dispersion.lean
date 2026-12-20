module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Product
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.HN
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Height
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-! # Dispersion via binary domination -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

private theorem dev_shift_bound (a : SLaw) (t s : ℝ) :
    a.dev t ≤ 2 * a.dev s + |a.moment - a.mass * t| := by
  refine (a.dev_le t s).trans ?_
  have h : a.mass * |t-s| ≤ |a.moment-a.mass*t| + a.dev s := by
    nth_rw 1 [← abs_of_nonneg a.mass_nonneg]
    rw [← abs_mul, mul_sub]
    exact (abs_sub_le _ a.moment _).trans (add_le_add (abs_sub_comm ..).le (a.le_dev s))
  linarith

private theorem dev_mul_bound (a b : SLaw) (t : ℝ) :
    a.dev t * b.mass ≤
      2 * (a*b).dev 0 + |a.moment - a.mass * t| * b.mass := by
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  obtain ⟨s,hs⟩ : ∃ s, b.moment = b.mass * s :=
    ⟨_, (mul_div_cancel₀ _ (b.mass_eq_zero.not.mpr hb)).symm⟩
  have d := a.le_dev_mul b (-s) hs
  rw [neg_add_cancel] at d
  refine (mul_le_mul_of_nonneg_right (dev_shift_bound a t (-s)) b.mass_nonneg).trans ?_
  rw [add_mul, mul_assoc]
  gcongr

namespace Coh.LineAction
open AG CategoryTheory

variable {W : Coh} [W.Metric] [W.Strict] {P : Space KB}
  {G : W.LineAction P} (h : G.Ex) (h0 : W.Neutral (G.obj 0))
  {A B : AG.Line P}
include h h0

theorem Ex.dev_sub (p : A.HasPencil) (q : B.HasPencil) :
    (W.slope (G.obj (A-B))).dev 0 ≤ 3 * (W.d (G.obj A) + W.d (G.obj B)) := by
  have lower := h.lower p h0.lower
  rw [zero_add] at lower
  have call := h.call_le q (A-B) 0
  have e := (W.slope (G.obj A)).moment_eq
  rw [lower.put, sub_zero, (h.bundle _).slope_moment] at e
  rw [sub_add_cancel, ← e] at call
  rw [← SLaw.call_add_put, SLaw.put_eq, (h.bundle _).slope_moment, h.d_sub h0 p.mem q.mem]
  linarith only [call, h.d_nonneg h0 q]

theorem Ex.dev_sign (p : A.HasPencil) (q : B.HasPencil)
    {k : ℤ} (hk : k = 1 ∨ k = -1) :
    (W.slope (G.obj (k • (A-B)))).dev 0 ≤ 3 * (W.d (G.obj A) + W.d (G.obj B)) := by
  rcases hk with rfl|rfl
  · rw [one_smul]
    exact h.dev_sub h0 p q
  · rw [neg_smul, one_smul, neg_sub, add_comm]
    exact h.dev_sub h0 q p

variable [W.TensorCompat]
  {X Y : Space KB} {l : P ⟶ X} {r : P ⟶ Y}
  {F : W.LineAction X} {H : W.LineAction Y}
  {γ : AG.Line X → AG.Line Y → W.C.Arr}

theorem Product.binary (pr : G.Product l r F H γ) (hf : F.Ex) (hh : H.Ex)
    (p : A.HasPencil) (q : B.HasPencil)
    {k : ℤ} (hk : k = 1 ∨ k = -1) {L : AG.Line X} {M : AG.Line Y}
    (e : (L.pull l + M.pull r).pic = (k • (A-B)).pic) (t) :
    (W.slope (F.obj L)).dev t * W.r (H.obj M) ≤
      6 * (W.d (G.obj A) + W.d (G.obj B)) +
      |W.d (F.obj L) - W.r (F.obj L) * t| * W.r (H.obj M) := by
  have u := dev_mul_bound (W.slope (F.obj L)) (W.slope (H.obj M)) t
  rw [← pr.slope hf hh, h.slope_congr e, (hf.bundle _).slope_moment,
    (hf.bundle _).slope_mass, (hh.bundle _).slope_mass] at u
  linarith only [u, h.dev_sign h0 p q hk]

end Coh.LineAction
end OAI.NumberTheory.BSD.RADCOM
