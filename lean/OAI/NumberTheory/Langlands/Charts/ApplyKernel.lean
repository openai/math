module

public import OAI.NumberTheory.Langlands.Charts.Op
public import OAI.ArithmeticGeometry.Langlands.Seam.Kernel
import OAI.NumberTheory.Langlands.Charts.Price.Good.Pricing
import Mathlib.Analysis.MeanInequalities

/-!
# First order analysis on a middle row

Temporary endpoints map into the middle row in the lower case; out in the upper.
By convexity and sewing, each price first-order function is antitone. We apply
the scalar Kernel analysis on these endpoints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Charts
open scoped Ac
open ArithmeticGeometry.Langlands.Seam Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {R : H.Rel}
variable {A B D : Row C}

namespace Price.Good

private theorem homogeneous {s t x y z : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : z ^ (s + t) ≤ x ^ s * y ^ t) :
    (s + t) * z ≤ s * x + t * y := by
  have ht' := add_pos hs ht
  have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg hz _) h (inv_nonneg.mpr ht'.le)
  rw [← Real.rpow_mul hz, mul_inv_cancel₀ ht'.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
      ← Real.rpow_mul hx, ← Real.rpow_mul hy] at h₁
  have h₂ := h₁.trans (Real.geom_mean_le_arith_mean2_weighted
    (by positivity) (by positivity) hx hy (by field_simp))
  apply (mul_le_mul_of_nonneg_left h₂ ht'.le).trans_eq
  field_simp

private theorem anti_of_bounded (f : ℝ → ℝ)
    (cv : ∀ x y : ℝ, 0 < x → 0 < y →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → f (a * x + b * y) ≤ a * f x + b * f y)
    (c : ℝ) (bd : ∀ y, 2 < y → f y ≤ c)
    {x y} (hx : 0 < x) (h : x ≤ y) : f y ≤ f x := by
  rcases h.eq_or_lt with he | hxy
  · exact he ▸ le_rfl
  suffices H : ∀ᶠ b in 𝓝[>] (0 : ℝ), f y ≤ (1 - b) * f x + b * c by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto (((h0.const_sub _).mul_const _).add (h0.mul_const _)) H
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (sub_pos.mpr hxy)))] with b hb hb1 hbxy
  change 0 < b at hb
  change b < (y - x) / 2 at hbxy
  let z := (y - x) / b + x
  have hz : 2 < z := (show 2 < (y - x) / b from (lt_div_iff₀ hb).mpr (by linarith)).trans
    (lt_add_of_pos_right _ hx)
  have k := cv x z hx (zero_lt_two.trans hz) (1 - b) b (sub_pos.mpr hb1) hb (sub_add_cancel ..)
  rw [show _ + b * z = y by unfold z; field_simp; ring] at k
  exact k.trans (add_le_add le_rfl <| mul_le_mul_of_nonneg_left (bd z hz) hb.le)

variable {P : H.Price}

theorem sew_lin (p : P.Good) (h : B.Same A) (k : A.Same D)
    (x : H B) (f : Mor B.obj A.obj) (g : Mor A.obj D.obj) (y : H D)
    {J L} (hJ : 0 < J) (hL : 0 < L) :
    (J + L) * P x (f ≫ₐ g) y (J + L) ≤
      J * P x f (H.origin A) J + L * P (H.origin A) g y L :=
  homogeneous hJ hL (p.nonneg h _ _ _ hJ) (p.nonneg k _ _ _ hL)
    (p.nonneg (h.trans k) _ _ _ (add_pos hJ hL)) (p.sew h k x f g y hJ hL)

theorem anti_lin (p : P.Good) (h : B.Same A) (k : A.Same D)
    (x : H B) (f : Mor B.obj A.obj) (g : Mor A.obj D.obj) (y : H D)
    {J L} (hJ : 0 < J) (hL : J ≤ L) :
    L * (P x (f ≫ₐ g) y L - A.dim) ≤ J * (P x (f ≫ₐ g) y J - A.dim) := by
  apply anti_of_bounded (fun J => J * (P x (f ≫ₐ g) y J - A.dim)) _
    (P x f (H.origin A) 1 + P (H.origin A) g y 1 - 2 * A.dim) _ hJ hL
  · intro t s ht hs a b ha hb hab
    have N : ∀ {t : ℝ}, 0 < t → 0 ≤ P x (f ≫ₐ g) y t := p.nonneg (h.trans k) x _ y
    linear_combination homogeneous (mul_pos ha ht) (mul_pos hb hs) (N ht) (N hs)
      (N (by positivity)) (p.convex (h.trans k) x _ y ht hs ha hb hab)
  · intro t ht
    have hp := sub_pos.mpr ht
    have a := p.sew_lin h k x f g y zero_lt_one (add_pos hp zero_lt_one)
    have b := p.sew_lin .rfl k (H.origin A) (aid _) g y hp zero_lt_one
    rw [Mor.aid_seq, p.partner _ hp] at b
    rw [show 1 + (t - 2 + 1) = t by ring] at a
    linear_combination a + b

end Price.Good

theorem Rel.Theory.op (r : R.Theory) : R.op.Theory where
  toStable := r.toStable.op
  toStructural := r.toStructural.op
  aid x := r.aid x
  seq h k _ _ _ _ _ w₁ w₂ := r.seq k.symm.unop h.symm.unop w₂ w₁

/-- Temporary endpoint on row A. -/
structure EndPt (r : R.Theory) (A : Row C) where
  B : Row C
  same : B.Same A
  chart : H B
  f : Mor B.obj A.obj

namespace EndPt

variable {r : R.Theory}

theorem row (x y : EndPt r A) : x.B.Same y.B := x.same.trans y.same.symm

def plain (r : R.Theory) (x : H A) : EndPt r A := ⟨A, .rfl, x, aid _⟩

instance : Side (EndPt r A) where
  le x y := ∃ w, R x.chart w y.chart ∧ x.f = w ≫ₐ y.f
  le_refl x := ⟨_, r.aid _, (Mor.aid_seq _).symm⟩
  le_trans x y z := by
    rintro ⟨f, hf, e⟩ ⟨g, hg, e'⟩
    exact ⟨_, r.seq (row ..) (row ..) hf hg, by rw [e, e', Mor.seq_assoc]⟩
  join x y :=
    ⟨_, (x.row y).left.symm.trans x.same, H.sum _ x.chart y.chart, bip.desc x.f y.f⟩
  inl x y := ⟨_, r.inl .., (bip.inl_desc ..).symm⟩
  inr x y := ⟨_, r.inr .., (bip.inr_desc ..).symm⟩
  join_le {x y z} := by
    rintro ⟨f, hf, e⟩ ⟨g, hg, e'⟩
    refine ⟨_, r.desc (row ..) (row ..) hf hg, ?_⟩
    dsimp
    apply bip.ext_out <;> simp [e, e']
  sh x t := { x with chart := H.shift x.chart t }
  sh_zero x :=
    ⟨⟨_, (r.shift_zero _).1, (Mor.aid_seq _).symm⟩,
     ⟨_, (r.shift_zero _).2, (Mor.aid_seq _).symm⟩⟩
  sh_mono {x y s t} := by
    rintro ⟨f, hf, e⟩ st
    refine ⟨f, ?_, e⟩
    simpa using r.seq (x.row y) .rfl (r.shift (x.row y) s hf) (r.shift_mono _ st)
  sh_add x s t := ⟨_, (r.shift_shift _ s t).2, (Mor.aid_seq _).symm⟩

end EndPt

namespace Price.Good

variable {P : H.Price} (p : P.Good)

abbrev L (A) := EndPt p.theoryLeft A
abbrev U (A : Row C) := EndPt p.theoryRight.op A.op

set_option backward.isDefEq.respectTransparency.types false in
def kernel (A) : Kernel (p.L A) (p.U A) where
  Q J x y := P.p (B := y.B.unop) x.chart (x.f ≫ₐ y.f.unop) y.chart J / A.dim
  nonneg hJ x y := div_nonneg
    (p.nonneg (x.same.trans y.same.unop.symm) _ _ _ hJ) A.dim_pos.le
  sh_left hJ x y t := by
    rw [← mul_div_assoc, ← p.shift_left (x.same.trans y.same.unop.symm) _ _ _ t hJ]
    rfl
  sh_right hJ x y t := by
    have e := p.shift_right (x.same.trans y.same.unop.symm) x.chart
      (x.f ≫ₐ y.f.unop) y.chart (-t) hJ
    rw [neg_neg] at e
    rw [← mul_div_assoc, ← e]
    rfl
  mono hJ x x' y y' := by
    rintro ⟨f, hf, e⟩ ⟨g, hg, d⟩
    apply div_le_div_of_nonneg_right _ A.dim_pos.le
    rw [e, Mor.seq_assoc]
    apply (P.okLeft.mono (x.row x') (x'.same.trans y.same.unop.symm) hf _ _ hJ).trans
    erw [d, Mor.unop_seq, ← Mor.seq_assoc]
    exact P.okRight.mono (y'.row y).unop (x'.same.trans y'.same.unop.symm) hg _ _ hJ
  rect hJ x x' y y' := by
    rintro ⟨f, hf, e⟩ ⟨g, hg, d⟩
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ A.dim_pos.le
    have h := p.rectangle (x.row x') (y.row y').unop (x.same.trans y.same.unop.symm)
      hf hg (x'.f ≫ₐ y'.f.unop) hJ
    apply (add_comm ..).trans_le
    apply le_trans _ (add_comm ..).le
    simpa only [e, d, Mor.unop_seq, Mor.seq_assoc] using! h

  anti {J L} hJ h x y := by
    have e (a b : ℝ) : a * (b / A.dim - 1) = a * (b - A.dim) / A.dim := by
      have := A.dim_pos.ne'
      field_simp
    rw [e, e]
    apply div_le_div_of_nonneg_right _ A.dim_pos.le
    exact p.anti_lin x.same y.same.unop.symm x.chart x.f y.f.unop y.chart hJ h
  subadd_left hJ x x' y := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ A.dim_pos.le
    refine le_trans ?_ (p.desc_le (x.row x') (x.same.trans y.same.unop.symm) _ _ _ _ _ hJ)
    apply le_of_eq
    exact congrArg (fun f => P.p (B := y.B.unop) (H.sum (x.row x') x.chart x'.chart) f y.chart _)
      (bip.desc_seq x.f x'.f y.f.unop)
  subadd_right hJ x y y' := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ A.dim_pos.le
    refine le_trans ?_ (p.lift_le (y.row y').unop (x.same.trans y.same.unop.symm) _ _ _ _ _ hJ)
    apply le_of_eq
    exact congrArg (fun f => P x.chart f (H.sum (y.row y').unop y.chart y'.chart) _)
      (bip.seq_lift x.f y.f.unop y'.f.unop)

def down (x : H A) : p.L A := EndPt.plain _ x
def up (x : H A) : p.U A := EndPt.plain _ x

theorem kernel_up (x : p.L A) (y : H A) (J : ℝ) :
    (p.kernel A).Q J x (p.up y) = P x.chart x.f y J / A.dim := by
  change P x.chart (x.f ≫ₐ aid _) y J / _ = _
  rw [Mor.seq_aid]

theorem kernel_down (x : H A) (y : p.U A) (J : ℝ) :
    (p.kernel A).Q J (p.down x) y =
      P.op.p (B := A.op) y.chart y.f x J / A.dim := by
  change P.op.p (B := A.op) y.chart (y.f ≫ₐ aid _) x J / _ = _
  rw [Mor.seq_aid]

theorem kernel_pair (x y : H A) (J : ℝ) :
    (p.kernel A).Q J (p.down x) (p.up y) = P.Q x y J :=
  p.kernel_up ..

theorem paired (x : H A) : (p.kernel A).Pair (p.down x) (p.up x) := by
  intro J hJ
  rw [kernel_pair, Q, p.partner x hJ, div_self A.dim_pos.ne']

end Price.Good
end OAI.NumberTheory.Langlands.Charts
