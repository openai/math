module

public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.Seep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Miss

/-! Paying to impose a common test on an intersection. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {X Y : B.R.Bundle}


def ScaleRate (X : B.R.Bundle) (a : ℝ) :=
  ∀ x, X.Rational x → a * rk x ≤ charge X x

abbrev Net (X : B.R.Bundle) (a : ℝ) (x : X.Cut) (c : ℝ) :=
  Bill X x (a*rk x+c)

namespace Till

open CategoryTheory.Langlands

structure Clean (t : Till X) : Prop where
  neutral : t.D.Neutral
  clear : t.D.Clear t.y

variable {t : Till X}

omit [Venue B] in
lemma Clean.bill (k : t.Clean) : Bill t.D t.y 0 :=
  (clear_iff k.neutral _).mp k.clear

omit [Venue B] in
lemma Clean.rat (k : t.Clean) : X.Rational t.demand := k.bill.rat.pull ..

lemma salvage (s : Span B) (k : t.Clean) {a d} (ea : a = d*s.time) (nd : 0 ≤ d)
    (r : ScaleRate X a) {x y c e} (u : Net X a x c) (v : Net X a y e) :
    (1-d)*(rk (s.sp X x ⊓ s.sp X y) - s.time * rk (t.next (x ⊓ y))) ≤
      c+e+gap (s.sp X x ⊓ s.sp X y) (t.toll s) := by
  subst a
  let z := x ⊓ y
  have rz := u.rat.inf v.rat
  have l := le_inf (s.mono X (inf_le_left (a:=x) (b:=y))) (s.mono X inf_le_right)

  have lm := rk_mono l
  have i := s.intercept u.rat v.rat
  have j := t.claim_one rz k.bill.rat s
  rw [loss,cash] at j
  refine le_trans ?_ (add_le_add le_rfl (gap_mono_left l _))
  rw [gap]
  rw [s.size] at i j lm ⊢
  linear_combination d*lm + i+j + u.bound+v.bound+k.bill.bound +
    r _ (u.rat.sup v.rat) + r _ (t.paid rz k.bill.rat) +
    Debit.nn k.neutral.nonpos (t.out z) -
    d*s.time * rk_sup_add_rk_inf x y


abbrev inflate (t : Till X) (Y : B.R.Bundle) : Till (X.tensor Y) :=
  ⟨t.D.tensor Y,t.f ▷ₐ Y.obj,t.y.tensor ⊤⟩

lemma Clean.inflate (h : t.Clean) (n : Y.Neutral) : (t.inflate Y).Clean where
  neutral := h.neutral.tensor n
  clear := (clear_iff (h.neutral.tensor n) _).mpr
    ((h.bill.tensor (bill_top_zero n)).weaken (by simp))

omit [Venue B] in
lemma full_demand (t : Till X) (Y) : (t.inflate Y).demand = t.demand.tensor ⊤ := by
  change ((X.tensor Y).map (t.D.tensor Y) (t.f ▷ₐ _)).pull (t.y.tensor ⊤) = _
  rw [Bundle.map_tensor,Bundle.map_aid,Sb.tensor_top,Sb.tensor_top]
  exact ((tRight_exact Y.gen).sub_pull ..).symm

omit [Venue B] in
lemma net_next (t : Till X) (Δ : (X.tensor Y).Cut) (y) :
    (t.inflate Y).next (Δ ⊓ .tensor ⊤ y) = Δ ⊓ t.demand.tensor y := by
  rw [next,full_demand,inf_assoc,inf_comm (Sb.tensor ⊤ y) _,
    Sb.tensor_top,Sb.top_tensor,←Sb.tensor_eq_inf]

lemma lifts (s : Span B) (Y) {x} (l : s.sp X x ≤ t.toll s) :
    s.sp (X.tensor Y) (.tensor x ⊤) ≤ (t.inflate Y).toll s := by
  rw [s.spL]
  apply Mor.push_le_iff.mp
  refine le_trans (s.place.map_lft_le ..) ?_
  change s.L _ Y _ ≤ s.sp (t.D.tensor Y) (.tensor _ _)
  rw [s.spL]
  exact (s.L _ Y).monotone (Mor.push_le_iff.mpr l)

lemma prize (s : Span B) (k : t.Clean) (n : Y.Neutral)
    {a d} (ea : a = d*s.time) (nd : 0 ≤ d)
    (r : ScaleRate (X.tensor Y) a)
    {Δ y c e b} (u : Net (X.tensor Y) a Δ c) (v : Net X a ⊤ e)
    (i : Bill Y y b)
    {x} (l : s.sp X x ≤ t.toll s) :
    (1-d)*(rk (s.sp (X.tensor Y) Δ ⊓ s.sp (X.tensor Y) (.tensor ⊤ y)) -
      s.time * rk (Δ ⊓ t.demand.tensor y)) ≤
      c+(e*rk y+b*X.rank)+gap (s.sp (X.tensor Y) Δ ⊓ s.sp (X.tensor Y) (.tensor ⊤ y))
        (s.sp (X.tensor Y) (.tensor x ⊤)) := by
  rw [← net_next]
  apply le_trans (salvage s (k.inflate n) ea nd r u (e:=e*rk y+b*X.rank)
    ((v.tensor i).weaken (by
      rw [Sb.rk_tensor,show rk (⊤ : X.Cut) = X.rank from Sb.rk_top _]; exact le_of_eq (by ring))))
  exact add_le_add le_rfl (gap_anti_right (lifts s Y l) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
