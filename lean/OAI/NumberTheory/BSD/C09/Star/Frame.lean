module

public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.C08.Sections.Conv
import OAI.NumberTheory.BSD.C09.Pivot.CallMeet
import OAI.NumberTheory.BSD.C09.Star.Corner
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C09.Star

variable {X Z J : Type*} [RankLat X] [RankLat Z] [RankLat J]

section Loss

/-- Below `U`, call loss from imposing H is bounded by `a`. -/
def Paid (D : Degree X) (U H : X) (t a : ℝ) : Prop :=
  ∀ ⦃W⦄, W ≤ U → D.callOn W t ≤ D.callOn (W ⊓ H) t + a

namespace Paid

variable {D : Degree X} {U H K : X} {a b t : ℝ}

theorem restr (p : Paid D U H t a) {V : X} (h : V ≤ U) : Paid D V H t a :=
  fun _ hw => p (hw.trans h)

theorem of_interval (reg : D.reg K) (lo : K ≤ U) (kh : K ≤ H)
    (ha : D.callBetween K U t ≤ a) : Paid D U H t a := by
  intro W hw
  have h := D.callOn_meet_le reg hw lo (le_refl t)
  rw [sub_self, zero_mul, add_zero, sub_le_iff_le_add'] at h
  exact h.trans (add_le_add (D.callOn_mono (inf_le_inf_left W kh) t) ha)

theorem inf (p : Paid D U H t a) (q : Paid D U K t b) :
    Paid D U (H ⊓ K) t (a + b) := by
  intro W hw
  rw [← inf_assoc, add_comm a, ← add_assoc]
  exact (p hw).trans (add_le_add_left (q (inf_le_left.trans hw)) _)

theorem iInf {ι : Type*} [Fintype ι] {H : ι → X} {a : ι → ℝ}
    (p : ∀ i, Paid D U (H i) t (a i)) :
    Paid D U (⨅ i, H i) t (∑ i, a i) := by
  classical
  suffices ∀ s : Finset ι, Paid D U (⨅ i ∈ s, H i) t (∑ i ∈ s, a i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => intro W _; simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.iInf_insert]
    exact (p i).inf ih

end Paid
end Loss

theorem shift {D : Degree X} {x y : X} (hx : D.reg x) (h : x ≤ y)
    (t : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    D.callBetween x y (t - b) ≤ D.callBetween x y t + b * (len y - len x) := by
  apply D.callBetween_le hx h
  intro u hu xl uy
  cash only [D.le_callBetween hu xl uy t, hb, len_mono uy]

structure Frame (R : Rect X Z J) (D : Degree X) (E : Degree Z) (F : Degree J) : Prop where
  d : D.Closed
  e : E.Closed
  f : F.Closed
  grid : R.Grid D E F
  cell : R.CellConv D E F

structure Focus (E : Degree Z) (L f : Z) (m r b δ : ℝ) : Prop where
  pos : 0 < m
  nonneg : 0 ≤ b
  reg : E.reg L
  reg_inf : E.reg (L ⊓ f)
  len_sub : len L - len (L ⊓ f) = m
  call : E.callOn (L ⊓ f) (-b) = 0
  tail : E.callBetween (L ⊓ f) L (len L * r - b) +
    |m * r - b| * len L ≤ m * r * δ

private theorem pay {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) (d : ℝ) :
    d * x ≤ |d| * y :=
  mul_le_mul (le_abs_self d) k h (abs_nonneg _)

private theorem pay_neg {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) (d : ℝ) :
    (-d) * x ≤ |d| * y :=
  mul_le_mul (neg_le_abs d) k h (abs_nonneg _)

def fee (D : Degree X) (E : Degree Z) (F : Degree J) (M : X) (L : Z) (toll : ℝ) : ℝ :=
  F.call 0 + len M * |E.d L| + len (⊤ : Z) * (D.call 0 + |D.d M| + toll)

namespace Frame

variable {R : Rect X Z J} {D : Degree X} {E : Degree Z} {F : Degree J}
  (g : Frame R D E F)
include g

private theorem whisker {a x : X} {b y : Z}
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y)
    (ax : a ≤ x) (by' : b ≤ y) (s t : ℝ) :
    F.callBetween (R.cross a b) (R.cross a b ⊔ R.box x y) (s + t) ≤
      (len y - len b) * D.callBetween a x s +
        (len x - len a) * E.callBetween b y t := by
  have reg := g.grid.reg_cross ha hb
  rw [← g.f.call_lawBetween reg le_sup_left (F.reg_sup reg (g.grid.reg_box hx hy)),
    g.cell.whisker g.grid ax by' ha hx hb hy,
    ← g.d.call_lawBetween ha ax hx, ← g.e.call_lawBetween hb by' hy,
    ← g.d.mass_lawBetween ha ax hx, ← g.e.mass_lawBetween hb by' hy,
    mul_comm _ ((D.lawBetween a x).call s)]
  exact Law.call_mul_add_le ..

/-- Loss bound after adding a target `b`. -/
theorem cross {a x : X} {b : Z}
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (ax : a ≤ x) (s : ℝ) :
    F.callBetween (R.cross a b) (R.cross x b) s ≤
      len (⊤ : Z) * D.callBetween a x s +
        len (⊤ : X) * E.callBetween b ⊤ 0 := by
  have h := g.whisker ha hx hb E.reg_top ax le_top s 0
  rw [add_zero, R.box_top_right, sup_comm, R.left_sup_cross, sup_eq_left.mpr ax] at h
  exact h.trans <| add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ (len_nonneg _)) (D.callBetween_nonneg ha ax _))
    (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (len_nonneg _)).trans (len_mono le_top)) (E.callBetween_nonneg hb le_top _))

variable {M Y Y' : X} {L f : Z} {m r b δ toll : ℝ} {S S' : J}

theorem lower (h : Focus E L f m r b δ) (hM : D.reg M)
    (hy : Y ≤ M) (hs : S' ≤ R.box M L)
    (drop : ∀ W, W ≤ R.box M L → W ≤ R.cross Y f →
      F.callOn W (-b) ≤ F.callOn S' (-b) + len (⊤ : Z) * toll) :
    m * D.callOn Y (-(len L * r)) ≤
      m * r * (len S' + δ * len M) + fee D E F M L toll := by
  have h₁ := g.grid.corner_call_lower hM h.reg_inf h.reg hy inf_le_left
    (sub_pos.mp (h.len_sub.trans_gt h.pos)) b (len L * r)
  rw [h.len_sub] at h₁
  have h₂ := drop _ (R.corner_le_box hy inf_le_left)
    ((R.corner_le_cross Y M (L ⊓ f) L).trans (R.cross_mono le_rfl inf_le_right))
  have h₃ := shift F.reg_bot (bot_le (a := S')) 0 h.nonneg
  rw [zero_sub, F.callBetween_bot, HeckeWeil.AR.len_bot, sub_zero] at h₃
  have hs' := len_mono hs
  rw [R.len_box] at hs'
  unfold fee
  cash only [h₁, h₂, h₃, F.callOn_le_call S' 0,
    mul_le_mul_of_nonneg_right h.tail (len_nonneg M),
    pay (sub_nonneg.mpr hs') (sub_le_self _ (len_nonneg S')) (m * r - b),
    pay_neg (len_nonneg M) le_rfl (E.d L),
    pay_neg (len_nonneg (L ⊓ f)) (len_mono le_top) (D.d M),
    mul_nonneg (len_nonneg (⊤ : Z)) (D.call_nonneg 0)]

private theorem null (h : Focus E L f m r b δ) :
    F.callOn (R.right (L ⊓ f)) (-b) ≤ len (⊤ : Z) * D.call 0 := by
  have hn := g.whisker D.reg_bot D.reg_top E.reg_bot h.reg_inf bot_le bot_le 0 (-b)
  rw [R.cross_bot_left, map_bot, bot_sup_eq, R.box_top_left, zero_add,
    F.callBetween_bot, D.callBetween_bot, E.callBetween_bot, h.call, mul_zero, add_zero,
    HeckeWeil.AR.len_bot, sub_zero] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (len_mono le_top) (D.call_nonneg _))

theorem upper (h : Focus E L f m r b δ)
    (hY : D.reg Y') (hy : Y' ≤ M) (hS : F.reg S) (hs : S ≤ R.box M L)
    (capture : S ≤ R.cross Y' f) (ht : 0 ≤ toll) {err : ℝ}
    (restore : D.callOn Y' (-(len L * r)) ≤
      D.callOn Y (-(len L * r)) + (r * err + toll)) :
    m * r * len S ≤
      m * D.callOn Y (-(len L * r)) + m * r * (err + δ * len M) +
        (fee D E F M L toll + |F.d S|) := by
  have hc := le_inf capture (hs.trans (R.box_le_right ..))
  rw [R.cross_inf_right_cyl] at hc
  have h₁ := (F.le_callOn hS hc (-b)).trans
    (F.callOn_le_add (g.grid.reg_right h.reg_inf) le_sup_left _)
  have h₂ := g.whisker D.reg_bot hY h.reg_inf h.reg bot_le inf_le_left
    (-(len L * r)) (len L * r - b)
  rw [← add_sub_assoc, neg_add_cancel, zero_sub,
    R.cross_bot_left, D.callBetween_bot, h.len_sub, HeckeWeil.AR.len_bot, sub_zero] at h₂
  have hs' := len_mono hs
  rw [R.len_box] at hs'
  have hm : m ≤ len (⊤ : Z) :=
    h.len_sub ▸ (sub_le_self _ (len_nonneg _)).trans (len_mono le_top)
  unfold fee
  cash only [h₁, h₂, g.null h,
    mul_le_mul_of_nonneg_left restore h.pos.le,
    pay (len_nonneg S) hs' (m * r - b),
    mul_le_mul_of_nonneg_right (len_mono hy)
      (E.callBetween_nonneg h.reg_inf inf_le_left (len L * r - b)),
    mul_le_mul_of_nonneg_right h.tail (len_nonneg M),
    mul_le_mul_of_nonneg_right hm ht, F.call_nonneg 0,
    mul_nonneg (len_nonneg M) (abs_nonneg (E.d L)),
    mul_nonneg (len_nonneg (⊤ : Z)) (abs_nonneg (D.d M)),
    neg_le_abs (F.d S)]

end Frame
end OAI.NumberTheory.BSD.C09.Star
