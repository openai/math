module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Weave


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open Band Plane Filter Topology MeasureTheory
open scoped Classical

variable {J K : Type} [Field K] {A B C D E F : Shape J} {m : Hub J K}
variable {g : Lot J} {e : Axis} {d : ℝ}
namespace gain

variable {x : Band m A} {y : Band m B} {z : Band m C} {w : Band m D}

theorem cols {a : Mat B A K} {c : Mat B C K} :
    gain e g (blockSum x z) (cols a c) y =
      gain e g z c y + gain e g x a (y ⊔ push c z) := by
  unfold gain; rw [push_cols,sup_comm (push a x),← sup_assoc]; ring

theorem rows (hx : Ready e g x) (hy : Ready e g y) (hw : Ready e g w)
    {a : Mat B A K} {b : Mat D A K} (ha : m.Limited a) (hb : m.Limited b) :
    gain e g x (rows a b) (blockSum y w) =
      gain e g x b w + gain e g (x ⊓ pull b w) a y := by
  rw [loss hx (hy.blocks hw) (ha.rows hb),loss hx hw hb,
    loss (hx.inf_pull hw hb) hy ha,pull_rows,inf_comm (pull a y),← inf_assoc]
  ring


theorem into (hx : Ready e g x) (hy : Ready e g y)
    {i : Mat B C K} (hz : Ready e g (pull i y)) (hi : m.Limited i)
    {a : Mat C A K} (ha : m.Limited a) :
    gain e g x a (pull i y) = gain e g x (i ◆ a) y := by
  rw [loss hx hz ha,loss hx hy (hi.mm ha),pull_pull]

theorem out {p : Mat C A K} {a : Mat B C K} :
    gain e g (push p x) a y = gain e g x (a ◆ p) y := by
  rw [gain,gain,push_push]

theorem block (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    {a : Mat B A K} {b : Mat D A K} {c : Mat B C K}
    (ha : m.Limited a) (hb : m.Limited b) (hc : m.Limited c) :
    gain e g (blockSum x z) (block a c b 0) (blockSum y w)
      - gain e g x b w - gain e g z c y =
      gain e g (x ⊓ pull b w) a (y ⊔ push c z) := by
  rw [show Mat.block a c b (0 : Mat D C K) =
      Mat.cols (Mat.rows a b) (inl B D K ◆ c) by
        apply ext_rows <;> apply ext_cols <;> simp,cols]
  rw [← into hz (hy.blocks hw) (by simpa) (m.limited_inl B D) hc,inl_blockSum]
  rw [← push_push, show blockSum y w ⊔ push (inl _ _ K) (push c z)
    = blockSum (y ⊔ push c z) w by simp only [blockSum,push_sup];ac_rfl]

  rw [rows hx (hy.sup_push hz hc) hw ha hb]
  ring

theorem neg {a : Mat B A K} :
    gain e g x (-a) y = gain e g x a y := by simp [gain]

end gain

variable {x : Band m A} {y : Band m B} {z : Band m C} {w : Band m D}
variable {a : Mat B A K} {b : Mat C B K}

namespace earnings

theorem neg :
    earnings e g d x (-a) y = earnings e g d x a y := by
  simp only [earnings, curve, gain.neg]

theorem cash (hx : Ready e g x) (t : ℝ) :
    earnings e g d x (m.cash t • a) y = Real.exp (t/d) * earnings e g d x a y := by
  rw [← raised hx]
  simp only [earnings, curve, gain.cash, hx.raise_raise, add_comm t]

theorem unit (hx : Ready e g x) (hd : 0 < d) :
    earnings e g d x 1 x = g.size m A := by
  conv_rhs => rw [← one_mul (g.size m A), ← Real.exp_zero, ← zero_div d, ← kernel_mgf hd]
  rw [earnings, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [curve, gain.one, zero_sub, neg_neg, mul_assoc]
  rcases le_total 0 s with h|h
  · rw [posPart_of_nonneg h,
      sup_eq_right.mpr (hx.raise_zero.ge.trans (hx.raise_le h)), hx.value_raise, add_sub_cancel_left]
  · rw [posPart_of_nonpos h,
      sup_eq_left.mpr ((hx.raise_le h).trans_eq hx.raise_zero), sub_self, zero_mul]


theorem add (hx : Ready e g x) (hy : Ready e g y)
    {c : Mat B A K} (ha : m.Limited a) (hc : m.Limited c) (hd : 0 < d) :
    earnings e g d x (a+c) y ≤ earnings e g d x a y + earnings e g d x c y := by
  unfold earnings
  have ia := curve.integrable hx hy ha hd
  have ic := curve.integrable hx hy hc hd
  rw [← integral_add ia ic]
  refine integral_mono (curve.integrable hx hy (ha.add hc) hd) (ia.add ic) fun s => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (gain.add (hx.raise s) hy ha hc) (kernel_nonneg ..)

theorem tendsto (hx : Ready e g x) (hy : Ready e g y)
    {c : Mat B A K} (ha : m.Limited a) (hc : m.Limited c) (hd : 0 < d) :
    Tendsto (fun t => earnings e g d x (a + m.cash t • c) y) atBot
      (𝓝 (earnings e g d x a y)) := by
  have h : Tendsto (fun t => earnings e g d x (m.cash t • c) y) atBot (𝓝 0) := by
    simp_rw [cash hx]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.atBot_div_const hd)).mul_const (earnings e g d x c y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨(sub_le_iff_le_add'.mpr (add hx hy ha (hc.cash t) hd)), sub_le_iff_le_add'.mpr ?_⟩
  simpa [neg] using add hx hy (ha.add (hc.cash t)) (hc.cash t).neg hd


theorem blocks (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    {c : Mat D C K} (ha : m.Limited a) (hc : m.Limited c) (hd : 0 < d) :
    earnings e g d (blockSum x z) (bidi a c) (blockSum y w) =
      earnings e g d x a y + earnings e g d z c w := by
  unfold earnings
  rw [← integral_add (curve.integrable hx hy ha hd) (curve.integrable hz hw hc hd)]
  simp only [curve, raise_blockSum, gain.blocks (hx.raise _) hy (hz.raise _) hw ha hc, mul_add]

theorem triangular (hx : Ready e g x) (hy : Ready e g y)
    (hz : Ready e g z) (hw : Ready e g w)
    {b : Mat D A K} {c : Mat B C K} (ha : m.Limited a)
    (hb : m.Limited b) (hc : m.Limited c) (hd : 0 < d) :
    earnings e g d x b w + earnings e g d z c y ≤
      earnings e g d (blockSum x z) (block a c b 0) (blockSum y w) := by
  unfold earnings
  have ib := curve.integrable hx hw hb hd
  have ic := curve.integrable hz hy hc hd
  rw [← integral_add ib ic]
  refine integral_mono (ib.add ic) (curve.integrable (hx.blocks hz) (hy.blocks hw)
    (ha.block hc hb (m.limited_zero ..)) hd) fun s => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg ..)
  unfold curve
  rw [← sub_nonneg, ← sub_sub, raise_blockSum, gain.block (hx.raise _) hy (hz.raise _) hw ha hb hc]
  exact gain.nonneg ((hx.raise _).inf_pull hw hb) (hy.sup_push (hz.raise _) hc) ha


/-- Precomposition by an arrow. -/
theorem pre (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z)
    (ha : m.Limited a) (hb : m.Limited b)
    (h : gain e g x a y = 0) (hd : 0 < d) :
    earnings e g d x (b ◆ a) z ≤ earnings e g d y b z := by
  refine integral_mono (curve.integrable hx hz (hb.mm ha) hd)
    (curve.integrable hy hz hb hd) fun s => mul_le_mul_of_nonneg_left ?_ (kernel_nonneg ..)
  apply (gain.mm (hx.raise s) (hy.raise s) hz ha hb).trans_eq
  rw [gain.raised _ hx hy ha, h, zero_add, curve]

theorem post (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z)
    (ha : m.Limited a) (hb : m.Limited b)
    (h : gain e g y b z = 0) (hd : 0 < d) :
    earnings e g d x (b ◆ a) z ≤ earnings e g d x a y := by
  refine integral_mono (curve.integrable hx hz (hb.mm ha) hd)
    (curve.integrable hx hy ha hd) fun s => mul_le_mul_of_nonneg_left ?_ (kernel_nonneg ..)
  apply (gain.mm (hx.raise s) hy hz ha hb).trans_eq
  rw [h, add_zero, curve]


theorem via (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z)
    (ha : m.Limited a) (hb : m.Limited b) (hxy : push a x ≤ y)
    {r : ℝ} (hyz : push b (raise r y) ≤ z) (hd : 0 < d) :
    earnings e g d x (b ◆ a) z ≤ Real.exp (-r/d) * g.size m B := by
  apply (pre hx hy hz ha hb (gain.vanishes hxy) hd).trans
  have := post hy (hy.raise r) hz (m.limited_one _) hb (gain.vanishes hyz) hd
  rw [mm_one] at this
  apply this.trans_eq
  rw [← unit (hy.raise r) hd, ← raised (hy.raise r), hy.raise_raise,
    neg_add_cancel, hy.raise_zero]

end earnings


/-- Comparable earnings via pre- and post-arrows carrying into (already on
presentations, not just on taking valuations). -/
def Covered (x : Band m A) (a : Mat B A K) (y : Band m B)
    (z : Band m C) (c : Mat D C K) (w : Band m D) : Prop :=
  ∃ i p, m.Limited i ∧ m.Limited p ∧
    push i x ≤ z ∧ push p w ≤ y ∧ a = p ◆ c ◆ i

namespace Covered

variable {c : Mat D C K} {u : Band m E} {v : Band m F}

theorem le (h : Covered x a y z c w)
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    (hc : m.Limited c) (hd : 0 < d) :
    earnings e g d x a y ≤ earnings e g d z c w := by
  obtain ⟨_,_,hi,hp,hx',hy',rfl⟩ := h
  exact (earnings.post hx hw hy (hc.mm hi) hp (gain.vanishes hy') hd).trans
    (earnings.pre hx hz hw hi hc (gain.vanishes hx') hd)

theorem tensor (h : Covered x a y z c w) (b : Mat F E K) :
    Covered (bind x u) (a ⍟ b) (bind y v) (bind z u) (c ⍟ b) (bind w v) := by
  obtain ⟨_,_,hi,hp,hx,hy,rfl⟩ := h
  exact ⟨_, _, hi.kron (m.limited_one _), hp.kron (m.limited_one _),
    (bind_push_L hi x u).trans (bind_mono hx le_rfl),
    (bind_push_L hp w v).trans (bind_mono hy le_rfl), by rw [kron_mm, kron_mm, mm_one, one_mm]⟩


theorem square (hx : Ready e g x) (hy : Ready e g y) (ha : m.Limited a) :
    ∃ C, g.Whole C ∧ ∃ (z : Band m C), Ready e g z ∧ ∃ (c : Mat C C K), m.Limited c ∧
      c ◆ c = 0 ∧ Covered x a y z c z ∧ Covered z c z x a y := by
  obtain ⟨F,hF⟩ := (hx.blocks hy).fits.pad
  have hi := (m.limited_inl (A+B) F).mm (m.limited_inl A B)
  have hj := (m.limited_inl (A+B) F).mm (m.limited_inr A B)
  have hp := (m.limited_fst A B).mm (m.limited_fst (A+B) F)
  have hq := (m.limited_snd A B).mm (m.limited_fst (A+B) F)
  refine ⟨_, hF, _, (hx.blocks hy).blocks (Ready.origin hF.fits.right),
    _, hj.mm (ha.mm hp), ?_, ⟨_, _, hi, hq, ?_, ?_, ?_⟩, ⟨_, _, hp, hj, ?_, ?_, rfl⟩⟩
  · simp
  · rw [push_le, ← pull_pull, inl_blockSum, inl_blockSum]
  · rw [← push_push, fst_blockSum, snd_blockSum]
  · simp
  · rw [← push_push, fst_blockSum, fst_blockSum]
  · rw [push_le, ← pull_pull, inl_blockSum, inr_blockSum]

end Covered
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
