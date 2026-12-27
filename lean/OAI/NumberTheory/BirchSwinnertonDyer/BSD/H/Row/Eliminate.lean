module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open Band Plane _root_.Filter Filter Topology MeasureTheory
open scoped Classical

variable {J K : Type} [Field K] {A B C D E F : Shape J} {m : Hub J K}
variable {g : Lot J} {e : Axis} {d : ℝ}
namespace gain

variable {x : Band m A} {y : Band m B} {z : Band m C} {w : Band m D}

theorem triple (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    {i : Mat C A K} {p : Mat B D K} {a : Mat D C K}
    (hi : m.Limited i) (hp : m.Limited p) (ha : m.Limited a) :
    gain e g x (p ◆ a ◆ i) y ≤
      gain e g z a w + gain e g x i z + gain e g w p y := by
  rw [add_comm _ (gain e g x i z)]
  exact (mm hx hw hy (ha.mm hi) hp).trans (add_le_add (mm hx hz hw hi ha) le_rfl)

theorem erase (hx : Ready e g x) (hy : Ready e g y)
    {a b c : Mat B A K} (ha : m.Limited a) (hb : m.Limited b) (h : b+c=a)
    (ha' : push a x ≤ y) :
    gain e g x c y ≤ gain e g x b y := by
  rw [show c=a+ -b by rw [← h];abel]
  simpa [neg,vanishes ha'] using add hx hy ha hb.neg

variable {i : Mat A E K} {b : Mat D A K} {p : Mat E A K} {u : Mat A D K}
variable {c : Mat B C K} {q : Mat F B K} {v : Mat C B K} {j : Mat B F K}
variable {a : Mat F E K}

theorem cut (h : m.Parts i b p u) (k : m.Parts c q v j)
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    (ha : m.Limited a) :
    gain e g (x ⊓ pull b w) (j ◆ a ◆ p) (y ⊔ push c z) ∈
      Set.Icc (gain e g (pull i x) a (push q y))
        (gain e g (pull i x) a (push q y) + gain e g w u x + gain e g y v z) := by
  have hX := hx.inf_pull hw h.hp.limited
  have hY := hy.sup_push hz k.hi.limited
  have H := hx.restrict h.split
  have G := hy.proj k.split
  constructor
  · have hi : push i (pull i x) ≤ x ⊓ pull b w := le_inf (push_pull_le _ _)
      (by rw [← push_le,push_push,h.pi,push_zero]; exact bot_le)
    have hq : push q (y ⊔ push c z) ≤ push q y := by simp [k.pi]
    simpa [k.pj_assoc,h.ri,vanishes hi,vanishes hq] using triple H G hX hY
      h.hi.limited k.hp.limited (k.hj.limited.mm (ha.mm h.hr.limited))

  · refine (triple hX hY H G h.hr.limited k.hj.limited ha).trans
      (add_le_add (add_le_add le_rfl ?_) ?_)
    · rw [into hX hx H h.hi.limited h.hr.limited]
      apply (erase hX hx (m.limited_one _) (h.hj.limited.mm h.hp.limited)
        h.swap.total (by simp)).trans
      refine (mm hX hw hx h.hp.limited h.hj.limited).trans ?_
      rw [vanishes,zero_add]; rw [push_le]; exact inf_le_right
    · rw [out]
      apply (erase hy hY (m.limited_one _) (k.hi.limited.mm k.hr.limited)
        k.total (by simp)).trans
      refine (mm hy hz hY k.hr.limited k.hi.limited).trans ?_
      rw [vanishes (a:=c) le_sup_right,add_zero]

end gain

theorem pull_cash (t) {w : Band m D} (hw : Ready e g w) (b : Mat D A K) :
    pull (m.cash t • b) w = pull b (raise (-t) w) := by
  rw [← hw.smul (-t) (m.pays_cash t).inv,← (m.cash_basis D t).pull_eq]
  simp

variable {i : Mat A E K} {b : Mat D A K} {p : Mat E A K} {u : Mat A D K}
variable {c : Mat B C K} {q : Mat F B K} {v : Mat C B K} {j : Mat B F K}
variable {a : Mat F E K}

theorem earnings.primary (h : m.Parts i b p u) (k : m.Parts c q v j)
    {x : Band m A} {y : Band m B} {z : Band m C} {w : Band m D}
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (hw : Ready e g w)
    (ha : m.Limited a) (hd : 0 < d) :
    Tendsto (fun t => earnings e g d (blockSum x z)
      (block (j ◆ a ◆ p) (m.cash t • c) (m.cash t • b) 0)
      (blockSum y w) - earnings e g d x (m.cash t • b) w
      - earnings e g d z (m.cash t • c) y) atTop
      (𝓝 (earnings e g d (pull i x) a (push q y))) := by
  let f t s := kernel d s * gain e g (raise s x ⊓ pull b (raise (-t) w))
    (j ◆ a ◆ p) (y ⊔ push c (raise (t+s) z))
  have l := k.hj.limited.mm (ha.mm h.hr.limited)
  have info t : Integrable (f t) ∧
      earnings e g d (blockSum x z) (block (j ◆ a ◆ p) (m.cash t • c) (m.cash t • b) 0)
        (blockSum y w) - earnings e g d x (m.cash t • b) w
        - earnings e g d z (m.cash t • c) y = ∫ s, f t s := by
    have lb := h.hp.limited.cash t
    have lc := k.hi.limited.cash t
    have P := curve.integrable (hx.blocks hz) (hy.blocks hw) (l.block lc lb (m.limited_zero ..)) hd
    have B := curve.integrable hx hw lb hd
    have C := curve.integrable hz hy lc hd

    unfold earnings
    rw [← integral_sub' P B, ← integral_sub (P.sub B) C]
    suffices h : (fun s => kernel d s * curve e g (blockSum x z)
        (block (j ◆ a ◆ p) (m.cash t • c) (m.cash t • b) 0) (blockSum y w) s
        - kernel d s * curve e g x (m.cash t • b) w s
        - kernel d s * curve e g z (m.cash t • c) y s) = f t by
      rw [← h]; exact ⟨(P.sub B).sub C,rfl⟩
    funext s
    unfold f curve
    rw [← mul_sub,← mul_sub,raise_blockSum,gain.block (hx.raise s) hy (hz.raise s) hw l lb lc,
      pull_cash t hw, push_cash, ← push_raise, hz.raise_raise]
  simp_rw [(info _).2]
  have X s t := (hx.raise s).inf_pull (hw.raise (-t)) h.hp.limited
  have Y (s t : ℝ) := hy.sup_push (hz.raise (t+s)) k.hi.limited
  refine tendsto_integral_filter_of_dominated_convergence (f 0)
    (.of_forall fun t => (info t).1.aestronglyMeasurable) ?_ (info 0).1 ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine .of_forall fun s => ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (kernel_nonneg ..) (gain.nonneg (X s t) (Y s t) l))]
    exact mul_le_mul_of_nonneg_left
      ((gain.mono (X s t) (X s 0) (Y s t) l
          (inf_le_inf le_rfl (pull_mono _ (hw.raise_le (by linarith))))).trans
        (gain.anti (X s 0) (Y s 0) (Y s t) l
          (sup_le_sup le_rfl (push_mono _ (hz.raise_le (by linarith))))))
      (kernel_nonneg ..)

  · refine .of_forall fun s => Tendsto.const_mul _ ?_
    have h₁ : Tendsto (fun t => gain e g (raise (-t) w) u (raise s x)) atTop (𝓝 0) :=
      (curve.tendsto hw (hx.raise s) h.hj.limited).comp tendsto_neg_atTop_atBot
    have h₂ : Tendsto (fun t => gain e g y v (raise (t+s) z)) atTop (𝓝 0) := by
      suffices eq : ∀ t, gain e g y v (raise (t+s) z) = curve e g y v z (-(t+s)) by
        simp_rw [eq]
        exact (curve.tendsto hy hz k.hr.limited).comp
          (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ s tendsto_id))
      intro t
      rw [← gain.raised (-(t+s)) hy (hz.raise _) k.hr.limited,
        hz.raise_raise,neg_add_cancel,hz.raise_zero,curve]
    have cut t := gain.cut h k (hx.raise s) hy (hz.raise (t+s)) (hw.raise (-t)) ha
    rw [curve,← pull_raise]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (h₁.const_add _).add h₂)
      (fun t => (cut t).1) (fun t => (cut t).2)

section Fees
variable {x : Band m A} {y : Band m B} {z : Band m C}
  {f : Mat B A K} {h : Mat C B K}

theorem earnings.into (hx : Ready e g x) (hz : Ready e g z)
    (hy : Ready e g (pull h z)) (hh : m.Limited h) (hf : m.Limited f) :
    earnings e g d x f (pull h z) = earnings e g d x (h ◆ f) z := by
  unfold earnings curve
  simp_rw [gain.into (hx.raise _) hz hy hh hf]

end Fees

namespace Venue
open H2

variable {I R : Type} [Nonempty I] {M : Menu I} [CommRing R] [CharZero R]
  {v : Venue J K M R} {X : M.rig R} {y z : v.Bands X}

private theorem curve_at_one (hy : v.Valid X y) (hz : v.Valid X z)
    (hd : 0 < d) :
    curve v.axis (v.lot X) z 1 y d ≤ d * earnings v.axis (v.lot X) d z 1 y := by
  have h := v.holds_usher X hy
  have k := v.holds_usher X hz
  apply (div_le_div_iff_of_pos_right (wt_pos X)).mp
  obtain ⟨i,q⟩ := mgf_earnings k h hd
  have c := disp_call (v.raw.cmp (v.usher X hy)) (v.raw.cmp (v.usher X hz)) (-d)
  rw [← Raw.cmp_shift,H2.gap,← Raw.cmp_sup,Raw.vol_cmp,Raw.vol_cmp,← H2.gap,k.call h,neg_neg] at c
  rw [← c,mul_div_assoc,← q,← integral_const_mul]
  refine integral_mono (((disp_integrable ..).sub (integrable_const _)).pos_part)
    (i.const_mul d) fun t => max_le ?_ (by positivity)
  have := Real.add_one_le_exp (t/d)
  field_simp at this
  linarith

theorem ramp (hy : v.Valid X y) {x : Band v.hub A}
    (hx : Ready v.axis (v.lot X) x) {f} (hf : v.hub.Limited f) {h}
    (hd : 0 < d) (hk : d ≤ h) :
    curve v.axis (v.lot X) x f y (d-h) ≤
      d * (earnings v.axis (v.lot X) d x f (raise h y) + Real.exp (-h/d) * wt X) := by
  have hz := hy.raise h
  have k := hy.sup_push hx hf
  refine le_trans ?_ ((curve_at_one hz k hd).trans (mul_le_mul_of_nonneg_left ?_ hd.le))
  · rw [curve, ← gain.raised h (hx.raise _) hy hf, hx.raise_raise, add_sub_cancel,
      curve, gain, gain, raise_sup, push_raise, push_one, ← sup_assoc,
      sup_eq_left.mpr (hy.raise_le hk)]
  · rw [show y ⊔ push f x = push (cols f 1) (blockSum x y) from by simp [sup_comm],
      ← earnings.out, one_mm, cols_eq,
      ← v.size_wt, ← earnings.unit hz hd, ← earnings.raised hz,
      hy.raise_raise, neg_add_cancel, hy.raise_zero]
    have hb := hx.blocks hy
    apply (earnings.add hb hz (hf.mm (v.hub.limited_fst ..))
      ((v.hub.limited_one _).mm (v.hub.limited_snd ..)) hd).trans
    rw [earnings.out, fst_blockSum, earnings.out, snd_blockSum]

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
