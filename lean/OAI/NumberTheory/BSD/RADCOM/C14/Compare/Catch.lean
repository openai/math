module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Woven
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Big intersection with a vertical criterion

At the first prime both the cone and an admissible horizontal cut
have very small excess over a common supporting price m. Their **local**
intersection is big and almost entirely in the criterion. The charge
inequalities, with duration exceeding m by a definite fraction,
force a big **generic** triple intersection. Therefore it specializes
as large at any second prime.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR
attribute [local instance] Coh.blFrac

variable {W : Coh} {A B : W.C.Ob} {v : W.Place} {h : ℝ}
  [BackAPI] [BackLocal] [W.Strict]
  {f : W.C.Back.Arr} {X Y : W.G.Back.Cut}

/-- For arrow to neutral, kernel length minus specialized kernel
length is charged by cost difference. -/
public theorem kernel_charge (n : v.Normal) (hh : 0 ≤ h)
    (hf : f :ₒ A.back ⟶ B.back) (x : W.Regular A X) (b : W.Neutral B)
    {U} (u : U ≤ v.bar h A X) (k : U ≤ (v.bredArr h f).ker) :
    W.bmass U - h * len (X ⊓ (W.Harr f).ker)
      ≤ W.cost A X - W.cost A (X ⊓ (W.Harr f).ker) := by
  have t := x.charge b.bundle.regular_bot hf v hh u
  rw [(Arr.map_eq_bot_iff (k.trans (Arr.ker_le_full _))).mpr k,
    Charge.gap_of_le _ bot_le, sub_zero, Arr.comap_bot, W.cost_bot, add_zero, bot_sup_eq] at t
  have d := x.inf (x.bundle.regular_ker hf.src)
  rw [← n.bmass_bar hh d.toBHost]
  exact le_trans ((v.strict_bred hh A).sub_le_gap _ (v.bar_le ..)) <|
    t.trans (sub_le_self _ ((x.map b.bundle hf).cost_nonneg b))

@[expose] public def slack (m : ℝ) (A : W.C.Ob) (X : W.G.Back.Cut) :=
  W.cost A X - m * len X

@[expose] public def Supporting (m : ℝ) (A : W.C.Ob) : Prop :=
  ∀ ⦃X⦄, W.Regular A X → 0 ≤ slack m A X

private theorem meet_slack (n : v.Normal) (hh : 0 ≤ h)
    (x : W.Regular A X) (y : W.Regular A Y)
    {m} (a : Supporting m A) :
    0.1 * (W.bmass (v.bar h A X ⊓ v.bar h A Y) - h * len (X ⊓ Y)) +
      slack m A (X ⊓ Y) ≤ slack m A X + slack m A Y := by
  have t := x.charge_inf y v hh
  have t' := (v.strict_bred hh A).gap_nonneg
    (inf_le_left.trans (v.bar_le h A X)) (v.bar h A (X ⊓ Y))
    (U := v.bar h A X ⊓ v.bar h A Y)
  have l := n.bar_inf_le hh x.toBHost y.toBHost
  rw [Charge.gap_of_ge _ l, n.bmass_bar hh (x.inf y).toBHost] at t t'
  have s := a (x.sup y)
  unfold slack at *
  linear_combination t + s + 0.9 * t' + -m * (len_val X Y)

private theorem kernel_slack (n : v.Normal) (hh : 0 ≤ h)
    (x : W.Regular A X)
    (hf : f :ₒ A.back ⟶ B.back) (b : W.Neutral B)
    {m} (hm : m ≤ 0.9 * h) (a : Supporting m A)
    {z} (k : v.bar h A X ⊓ z ≤ (v.bredArr h f).ker) :
    0.1 * (h * len X - h * len (X ⊓ (W.Harr f).ker))
      ≤ slack m A X + W.bmass.gap (v.bar h A X) z := by
  have t := kernel_charge n hh hf x b inf_le_left k
  have s := a (x.inf (x.bundle.regular_ker hf.src))
  have sm : 0 ≤ (0.9*h - m)*(len X - len (X ⊓ (W.Harr f).ker)) :=
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (len_mono inf_le_left))
  rw [Charge.gap, n.bmass_bar hh x.toBHost]
  unfold slack at *
  linear_combination t + s + sm

private theorem capture (n : v.Normal) (hh : 0 < h)
    (x : W.Regular A X) (y : W.Regular A Y)
    (hf : f :ₒ A.back ⟶ B.back) (b : W.Neutral B)
    {m} (hm : m ≤ 0.9 * h) (a : Supporting m A)
    {z} (k : v.bar h A Y ⊓ z ≤ (v.bredArr h f).ker)
    (s : slack m A X + slack m A Y ≤ 1/10^20 * (h * len X))
    (g : W.bmass.gap (v.bar h A X) z ≤ 1/10^27 * (h * len X))
    (size : 0.00098 * (h * len X) ≤ W.bmass (v.bar h A X ⊓ v.bar h A Y)) :
    0.0009 * len X ≤ len (X ⊓ Y ⊓ (W.Harr f).ker) := by
  have t := meet_slack n hh.le x y a
  have g' := ((v.strict_bred hh.le A).gap_mono_left (v.bar_le ..)
    (n.bar_mono hh.le x.toBHost inf_le_left) z (U := v.bar h A (X ⊓ Y))).trans g
  have t' := kernel_slack n hh.le (x.inf y) hf b hm a
    ((inf_le_inf_right z (n.bar_mono hh.le y.toBHost inf_le_right)).trans k)
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [t, s, t', g', size, mul_nonneg hh.le (Cut.len_nonneg X)]

private theorem transport_bound (n : v.Normal) (hh : 0 < h)
    (a : Positive A) (x : W.BHost A X) (y : W.BHost A Y)
    (hf : f :ₒ A.back ⟶ B.back) (b : W.Bundle B)
    (l : 0.0009 * len X ≤ len (X ⊓ Y ⊓ (W.Harr f).ker)) :
    0.0009 * len (v.bar h A X) ≤
    len ((v.bredArr h f).ker ⊓ v.bar h A X ⊓ v.bar h A Y) := by
  let Z := X ⊓ Y ⊓ (W.Harr f).ker
  have zx : Z ≤ X := inf_le_left.trans inf_le_left
  have z := (⟨a.bundle,zx.trans x.le⟩ : W.BHost A Z)
  apply le_trans (b := len (v.bar h A Z))
  · rw [a.len_bar n hh x.le, a.len_bar n hh z.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right l a.pos.le
  apply len_mono
  refine le_inf (le_inf ?_ (n.bar_mono hh.le x zx))
    (n.bar_mono hh.le y (inf_le_left.trans inf_le_right))
  have g := n.map_bar hh.le z ⟨b, bot_le⟩ hf
    ((Arr.map_le_iff_le_comap (by rw [(W.Harr_on hf).src]; exact z.le)).mpr inf_le_right)
  rw [v.bar_bot hh.le b] at g
  exact (Arr.map_le_iff_le_comap (by rw [(v.bredArr_on h hf).src]; exact v.bar_le ..)).mp g

variable {Λ : Type*} [Zero Λ] {V H : Wing W Λ}

public structure Ready (H : Wing W Λ) (v : W.Place) (h : ℝ)
    (X : W.G.Back.Cut) : Prop extends W.Regular H.obj X where
  rank : 1/10^41 * W.r H.obj ≤ len X
  cost : W.cost H.obj X ≤ 1/10^27 * (h * len X)
  gap : W.bmass.gap (v.bar h H.obj X) ((H.bar v h).pkt 0 (1/10^8)) ≤
    1/10^27 * (h * len X)

public structure Tight (V H : Wing W Λ) (v : W.Place) (h m : ℝ)
    (C : W.G.Back.Cut) : Prop extends W.Regular (V.obj*H.obj) C where
  hm : m ≤ 0.9*h
  supporting : Supporting m (V.obj*H.obj)
  vertical : slack m V.obj (W.H V.obj).full ≤ 1/10^70 * (h * W.r V.obj)
  cone : slack m (V.obj*H.obj) C ≤ 1/10^70 * (h * W.r (V.obj*H.obj))
  profile : Profile (V.bar v h) (H.bar v h) (v.bar h (V.obj*H.obj) C)

namespace Tight

variable {m : ℝ} {C : W.G.Back.Cut}
  (n : v.Normal) (hh : 0 < h)
  (a : Positive V.obj)
  (t : Tight V H v h m C) (x : Ready H v h X)
include a x

omit a [BackLocal] [W.Strict] in
private theorem cyl_len :
    len ((W.H V.obj).full * X) = W.r V.obj * len X := by
  rw [Cut.len_mul le_rfl x.le, Ob.len_full, W.rk_H]

include hh

omit [BackLocal] in
include t in
private theorem cyl_slack :
    slack m (V.obj*H.obj) ((W.H V.obj).full * X) + slack m (V.obj*H.obj) C ≤
    1/10^20 * (h * len ((W.H V.obj).full * X)) := by
  have cv := mul_le_mul_of_nonneg_right t.vertical (Cut.len_nonneg X)
  have cx := mul_le_mul_of_nonneg_left x.cost a.pos.le
  have cr := mul_le_mul_of_nonneg_left x.rank (mul_nonneg hh.le a.pos.le)
  have cc := t.cone
  have nn := mul_nonneg hh.le (mul_nonneg a.pos.le (Cut.len_nonneg X))
  rw [W.r_mul] at cc
  rw [slack, Ob.len_full, W.rk_H] at cv
  rw [slack, a.bundle.regular_full.cost_mul x.toRegular,
    cyl_len x, Ob.len_full, W.rk_H]
  linarith only [cv,cx,cr,cc,nn]

include n

private theorem cyl_bar :
    v.bar h (V.obj*H.obj) ((W.H V.obj).full * X) =
      (v.bred h V.obj).full ⊛ v.bar h H.obj X := by
  rw [n.bar_mul hh.le ⟨a.bundle,le_rfl⟩ x.toBHost, v.bar_full hh.le a.bundle]

private theorem cyl_gap :
    W.bmass.gap (v.bar h (V.obj*H.obj) ((W.H V.obj).full * X))
      (rhs (V.bar v h) (H.bar v h) 0 (1/10^8)) ≤
      1/10^27 * (h * len ((W.H V.obj).full * X)) := by
  rw [cyl_len x, n.bar_mul hh.le ⟨a.bundle,le_rfl⟩ x.toBHost]
  change W.bmass.gap _ ((v.bred h V.obj).full ⊛ v.bar h H.obj _) ≤ _
  rw [Charge.gap, ← v.bar_full hh.le a.bundle,
    ← Cut.rmul_inf (v.bar_le ..) (v.bar_le ..) (v.bar_le ..),
    n.bmass_bar_rmul hh.le ⟨a.bundle,le_rfl⟩ x.bundle (v.bar_le ..),
    n.bmass_bar_rmul hh.le ⟨a.bundle,le_rfl⟩ x.bundle (inf_le_left.trans (v.bar_le ..)),
    Ob.len_full, W.rk_H, ← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_left x.gap a.pos.le)
  exact le_of_eq (by ring)

variable [Infinite Λ]
  (fan : IsDFan (W.H V.obj).full 1 V.pkt)
include fan t

private theorem cyl_size :
    0.00098 * (h * len ((W.H V.obj).full * X)) ≤
      W.bmass (v.bar h (V.obj*H.obj) ((W.H V.obj).full * X) ⊓
        v.bar h (V.obj*H.obj) C) := by
  let z := v.bar h H.obj X ⊓ (H.bar v h).pkt 0 (1/10^8)
  apply le_trans (b := W.bmass (v.bar h V.obj (V.pkt 0 0.00099) ⊛ z))
  · have hv := fan.rank_of_mem (.ofLen bot_le) Cut.len_bot 0
      (show (0.00099 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    have g := x.gap
    rw [Charge.gap, n.bmass_bar hh.le x.toBHost] at g
    rw [n.bmass_bar_rmul hh.le ⟨a.bundle,fan.le ..⟩ x.bundle
        (inf_le_left.trans (v.bar_le ..)), hv, cyl_len x, Ob.len_full, W.rk_H]
    have nn := mul_nonneg hh.le (Cut.len_nonneg X)
    linarith only [mul_le_mul_of_nonneg_left g a.pos.le, mul_nonneg a.pos.le nn]
  · apply (v.strict_bred hh.le (V.obj*H.obj)).mono_le (inf_le_left.trans (v.bar_le ..))
    rw [cyl_bar n hh a x]
    exact le_inf (Cut.rmul_mono (v.bar_le ..) inf_le_left)
      ((Cut.rmul_mono le_rfl inf_le_right).trans t.profile.contains)

/-- Big local intersection at *any* positive interval. -/
public theorem caught
    (hp : Positive H.obj)
    (hf : f :ₒ V.obj.back ⟶ B.back)
    (b : W.Neutral (B*H.obj))
    (k : (V.bar v h).pkt 0 0.00105 ≤ (v.bredArr h f).ker)
    {u : W.Place} {r : ℝ} (e : u.Normal) (hr : 0 < r) :
    0.0009 * len (u.bar r H.obj X) ≤
    len ((u.bredArr r f).ker ⊛ u.bar r H.obj X ⊓ u.bar r (V.obj*H.obj) C) := by
  have p : f * H.obj.back.id :ₒ (V.obj*H.obj).back ⟶ (B*H.obj).back := by
    rw [Ob.back_mul, Ob.back_mul]
    exact hf.mul ⟨Ob.src_id _, Ob.tgt_id _⟩
  have y := a.bundle.regular_full.mul x.toRegular
  have g := capture n hh y t.toRegular p b t.hm t.supporting
    (z := rhs (V.bar v h) (H.bar v h) 0 (1/10^8))
    (by
      rw [v.bredArr_mul hh.le, v.bredArr_id, Arr.ker_rmul_full]
      exact t.profile.inf_le.trans (Cut.rmul_mono k le_rfl))
    (cyl_slack hh a t x) (cyl_gap n hh a x) (cyl_size n hh a t x fan)
  have l := transport_bound e hr (a.mul hp) y.toBHost t.toBHost p b.bundle g
  have z : (u.bredArr r f).ker ≤ (u.bred r V.obj).full := by
    rw [← (u.bredArr_on r hf).src]
    exact Arr.ker_le_full _
  rwa [e.bar_mul hr.le ⟨a.bundle,le_rfl⟩ x.toBHost, u.bar_full hr.le a.bundle,
    (a.bred e hr).len_left (hp.bred e hr) (u.bar_le ..),
    u.bredArr_mul hr.le, u.bredArr_id, Arr.ker_rmul_full,
    Cut.exchange_rmul z (u.bar_le ..)] at l

end Tight

end OAI.NumberTheory.BSD.RADCOM.Compare
