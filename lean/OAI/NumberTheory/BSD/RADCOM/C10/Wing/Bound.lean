module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Gate
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical

/-!
# Normalized rank error in transfer

Choose parameter η ∈ [0,1]. Assume:

* V has rank within relative error η of pre/post rank units,
  respectively L and short window rank S.
* Kernel of upstairs V, both on short exit and on gate exit,
  has rank ≤ η S.
* `rate * L` between S and (1 + η)S.
* Upstairs U zip V gives exact rank product.

Then normalized rank of the transfer is close to normalized mark,
hence at most 8η|Y| from a target r, provided mark has the
expected rank r L ± η L |Y|.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing.Gate
open Sheet Term

private theorem num {y u m v w k d e S L t r η : ℝ}
    (hy : 0 ≤ y) (hu : u ∈ Set.Icc 0 y) (hr : r ∈ Set.Icc 0 y)
    (hs : 0 < S) (hL : 0 < L) (hn : 0 ≤ η) (hn' : η ≤ 1)
    (lo : y * w - k * (y * v - m) - y * d ≤ t)
    (hi : t ≤ k * m + y * e + (u * S - u * w))
    (hw : |w - S| ≤ η * S)
    (hv : |v - L| ≤ η * L)
    (hd : d ≤ η * S)
    (he : e ≤ η * S)
    (hk : k * L ∈ Set.Icc S ((1 + η) * S))
    (hm : |m - r * L| ≤ y * (η * L)) :
    |t / S - r| ≤ 8 * η * y := by
  have kp : 0 ≤ k := nonneg_of_mul_nonneg_left (hs.le.trans hk.1) hL
  have fee : 0 ≤ η * S := mul_nonneg hn hs.le
  have slack : 0 ≤ y * (η * S) := mul_nonneg hy fee
  have kL₂ : k * L ≤ 2 * S := hk.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hn']) hs.le)
  have kfee := mul_le_mul_of_nonneg_left kL₂ (mul_nonneg hy hn)
  have top : k * m ≤ r * S + 3 * (y * (η * S)) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hm).2 kp,
      mul_le_mul_of_nonneg_left hk.2 hr.1, mul_le_mul_of_nonneg_right hr.2 fee, kfee]
  have bot : r * S - 2 * (y * (η * S)) ≤ k * m := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hm).1 kp,
      mul_le_mul_of_nonneg_left hk.1 hr.1, kfee]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hs]
    linarith only [hi, top, slack, mul_le_mul_of_nonneg_left he hy,
      mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hu.1, mul_le_mul_of_nonneg_right hu.2 fee]
  · have vv : k * (y * v) ≤ y * S + 3 * (y * (η * S)) := by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (mul_nonneg kp hy),
        mul_le_mul_of_nonneg_left hk.2 hy, kfee]
    rw [sub_le_comm, le_div_iff₀ hs]
    linarith only [lo, bot, vv, slack, mul_le_mul_of_nonneg_left hd hy,
      mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hy]

variable {s : Kit} [s.Law] {I : Type} [Fintype I]
  {P R Q : Pins I} (g : Gate s P R Q)
  {A B C Y : s.N.Ob} {f b : s.N.Arr} {X : HMat I} {L η : ℝ}
local notation "X'" => R.after X

theorem estimate (U : Term s P Y) (V : Term s P A)
    (hf : f :ₒ A ⟶ B) (hb : b :ₒ A ⟶ C)
    (hx : P.Legal X) (hres : (R.res X).PosDef)
    (hs : 0 < C.rk) (hL : 0 < L) (hn : 0 ≤ η) (hn' : η ≤ 1)
    (pre : |V.rk X - L| ≤ η * L)
    (post : |(g.up V).rk X' - C.rk| ≤ η * C.rk)
    (short : ((g.up V).lost C b).rk X' ≤ η * C.rk)
    (gate : (g.ker (g.up V)).rk X' ≤ η * C.rk)
    (rate : g.rate X * L ∈ Set.Icc C.rk ((1 + η) * C.rk))
    (rect : ((g.up U).zip (g.up V)).rk X' = (g.up U).rk X' * (g.up V).rk X')
    {r : ℝ} (hr : r ∈ Set.Icc 0 Y.rk)
    (mark : |(U.mark V B f).rk X - r * L| ≤ Y.rk * (η * L)) :
    |(g.transfer U V B f C b).rk X' / C.rk - r| ≤ 8 * η * Y.rk := by
  have hi := g.upper_transfer U V hx hres hf hb
  rw [rect] at hi
  have hx' := g.t.legal_after hx hres
  exact num Y.rk_nonneg ⟨rk_nonneg hx' _, rk_le hx' _⟩ hr hs hL hn hn'
    (g.lower_transfer U V B f hx hres hb) hi post pre short gate rate mark

/-- The mark estimate when L equals the long window rank. -/
theorem mark_estimate (U : Term s P Y) (V : Term s P A)
    (hf : f :ₒ A ⟶ B) (hx : P.Legal X) (hB : B.rk = L)
    (pre : |V.rk X - L| ≤ η * L)
    (long : (V.lost B f).rk X ≤ η * L) :
    |(U.mark V B f).rk X - U.rk X * L| ≤ Y.rk * (η * L) := by
  subst L
  rw [abs_sub_le_iff]
  constructor
  · linarith only [rk_mark_upper hx U V hf, mul_le_mul_of_nonneg_left long Y.rk_nonneg]
  · linarith only [rk_mark_lower hx U V B f,
      mul_le_mul_of_nonneg_left (abs_le.mp pre).1 Y.rk_nonneg]

end OAI.NumberTheory.BSD.RADCOM.C10.Wing.Gate
