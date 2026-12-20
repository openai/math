module

public import OAI.NumberTheory.BSD.C03.Slope.Tilt
public import OAI.NumberTheory.BSD.Prob.Degree.Neutral
public import OAI.NumberTheory.BSD.C09.Width.Match
import OAI.NumberTheory.BSD.C09.Width.Mesh
import OAI.NumberTheory.BSD.C09.Pivot.CallMeet
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C09.Width

open HeckeWeil.AR

variable {L R W : Type*} [RankLat L] [RankLat R] [RankLat W]
  {D : Degree L} {E : Degree R} {F : Degree W}
  {r : Rect L R W}

public structure Cap (D : Degree L) (E : Degree R) (F : Degree W) (r : Rect L R W) : Prop where
  cd : D.Closed
  ce : E.Closed
  cf : F.Closed
  nd : D.Neutral
  ne : E.Neutral
  nf : F.Neutral
  grid : r.Grid D E F
  cell : r.CellConv D E F
  box_strict {x y} : D.reg x → E.reg y → ∀ s t,
    r.box (D.strictOn x s) (E.strictOn y t) ≤ F.strictOn (r.box x y) (s + t)

namespace Cap


lemma upperOn (c : D.Closed) (n : D.Neutral) {x : L} (rx : D.reg x) :
    (D.lawOn x).Upper 0 := by
  rw [← Law.call_eq_zero, c.call_lawOn rx]
  exact le_antisymm ((D.callOn_le_call x 0).trans n.call_zero.le) (D.callOn_nonneg x 0)

variable (h : Cap D E F r)
include h

/-! ## Dropping via a whisker -/

lemma drop_whisker {C : W} {a x : L} {b y : R}
    (ra : D.reg a) (rb : E.reg b) (rx : D.reg x) (ry : E.reg y)
    (ax : a ≤ x) (by' : b ≤ y) (hC : C ≤ r.cross a b ⊔ r.box x y) (s : ℝ) :
    F.callOn C s - F.callOn (C ⊓ r.cross a b) s ≤
      (D.lawBetween a x * E.lawBetween b y).call s := by
  have reg := h.grid.reg_cross ra rb
  rw [← h.cell.whisker h.grid ax by' ra rx rb ry,
    h.cf.call_lawBetween reg le_sup_left (F.reg_sup reg (h.grid.reg_box rx ry))]
  simpa using F.callOn_meet_le reg hC le_sup_left (le_refl s)

/-- If `C` inside a right cylinder on `y` is captured, modulo `b ≤ y`,
by a left condition `x`, we can control the capacity loss in terms
of `x` and the layer `[b,y]`. -/
public theorem layer_step {C : W} {x : L} {b y : R}
    (rx : D.reg x) (rb : E.reg b) (ry : E.reg y) (hy : b ≤ y)
    (capture : C ≤ r.cross x b) (right : C ≤ r.right y) (s : ℝ) :
    F.callOn C s - F.callOn (C ⊓ r.right b) s ≤
      (D.lawOn x * E.lawBetween b y).call s := by
  have hc := le_inf capture right
  rw [r.cross_inf_right_cyl, inf_eq_right.mpr hy] at hc
  rw [← r.cross_bot_left] at hc ⊢
  exact h.drop_whisker D.reg_bot rb rx ry bot_le hy hc s

/-! ## Matched depletion and insertion -/

/-- A finite lower bound for the drop from imposing a diagonal on
the box of `x` and `y`. -/
public theorem match_drop
    {G : PhaseGroup} {C : Cost G} {e : Early G} {K : Profile G → L}
    {N : Profile G → R} {d : W} {f : Profile G}
    (l : Port C e K D.reg) (n : Port C e N E.reg)
    (hc : C.Good) (hf : f.Lsc) (pos : 0 < f.mass)
    (inc : Increment C r K N d f) (inc' : Increment C r.swap N K d (star f))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : L} (bx : Budget C K x a) {y : R} (by' : Budget C N y b)
    (rx : D.reg x) (ry : E.reg y) (rd : F.reg d)
    (s : ℝ) :
    (a * f.mass + b * f.comass + f.comass * f.mass) * F.callOn (r.box x y) s ≤
      (a + f.comass) * (b + f.mass) *
        (F.callOn (r.box x y) s - F.callOn (r.box x y ⊓ d) s) := by
  refine l.match_bound n hc hf pos inc inc' ha hb bx by' (F.callOn_nonneg _ _) ?_
  intro S T gS gT left right k j hk hj killX killY
  have rz := h.grid.reg_box rx ry
  have rz' := F.reg_inf rz rd
  rw [← h.cf.call_lawOn rz, ← h.cf.call_lawOn rz', h.cell.box rx ry]
  refine mesh (upperOn h.cd h.nd rx) (upperOn h.ce h.ne ry) (upperOn h.cf h.nf rz')
    (D.strictOn x) (E.strictOn y) (F.strictOn (r.box x y))
    (fun t => (h.cd.tail_lawOn rx t).symm)
    (fun t => (h.ce.tail_lawOn ry t).symm)
    (fun t => ?_) (fun t => ?_)
    (h.box_strict rx ry) ?_ ?_ left right hk hj
    (fun t => killX.mono (h.cd.opt_strictOn x t).hi)
    (fun t => killY.mono (h.ce.opt_strictOn y t).hi) s
  · rw [← h.cell.box rx ry, h.cf.tail_lawOn rz]
  · rw [h.cf.tail_lawOn rz']
    exact len_mono (le_inf (h.cf.strictOn_mono inf_le_left t)
      ((h.cf.opt_strictOn _ _).hi.trans inf_le_right))
  · rw [gS]
    exact fun t => (h.cd.opt_strictOn x t).reg
  · rw [gT]
    exact fun t => (h.ce.opt_strictOn y t).reg

public theorem insert {x : L} {y : R} (rx : D.reg x) (ry : E.reg y)
    {t : ℝ} (ht : len y * t ≤ E.d y) (s : ℝ) :
    len y * D.callOn x (s - t) ≤ F.callOn (r.box x y) s := by
  rw [← h.ce.mass_lawOn ry, ← h.cd.call_lawOn rx,
      ← h.cf.call_lawOn (h.grid.reg_box rx ry), h.cell.box rx ry]
  exact mul_lower _ _ (by rwa [h.ce.mass_lawOn ry, h.ce.mean_lawOn ry]) _

/-! ## Three vertices -/

variable {A L₀ U : L} {B N : R} {C : W} {s : ℝ}

omit h in
lemma upper_interval (c : D.Closed) (n : D.Neutral)
    (rA : D.reg A) (rU : D.reg U) (dU : D.d U = 0)
    (opt : D.OptOn (A ⊓ U) s L₀) (hs : s ≤ 0) :
    (D.lawBetween L₀ A).Upper 0 := by
  obtain ⟨hA, hU⟩ := le_inf_iff.mp opt.hi
  rw [← Law.call_eq_zero, c.call_lawBetween opt.reg hA rA]
  apply le_antisymm _ (D.callBetween_nonneg opt.reg hA _)
  apply D.callBetween_le opt.reg hA
  intro x rx lo hi
  have e := D.le_callBetween (D.reg_inf rx rU) (le_inf lo hU)
    (inf_le_inf hi le_rfl) 0
  rw [opt.callBetween_right_zero hs] at e
  cash only [e, dU, n.nonpos (x ⊔ U), D.supermod rx rU]

omit h in
lemma interval_le (opt : D.OptOn (A ⊓ U) s L₀) :
    D.callBetween L₀ A s ≤ D.callOn A s - D.callOn (A ⊓ U) s := by
  apply D.callBetween_le opt.reg (opt.hi.trans inf_le_left)
  intro x rx _ hi
  cash only [opt.eqOn, D.le_callOn rx hi s]

/-- No loss in first restricting `C` to the cross of `L₀` and `N`. -/
lemma restrict (capture : C ≤ r.cross U N) (hC : C ≤ r.left A)
    (rA : D.reg A) (rU : D.reg U)
    (rN : E.reg N) (dN : E.d N = 0)
    (opt : D.OptOn (A ⊓ U) s L₀) :
    F.callOn C s ≤ F.callOn (C ⊓ r.cross L₀ N) s := by
  have capture' : C ≤ r.cross L₀ N ⊔ r.box (A ⊓ U) ⊤ := by
    rw [r.box_top_right, sup_comm, r.left_sup_cross, sup_eq_left.mpr opt.hi, r.cross_inf_left]
    exact le_inf (hC.trans (r.left_le_cross ..)) capture
  have rAU := D.reg_inf rA rU
  apply sub_nonpos.mp
  refine (h.drop_whisker opt.reg rN rAU E.reg_top opt.hi le_top capture' _).trans ?_
  apply (mul_upper _ _ s 0).trans
  rw [h.cd.call_lawBetween opt.reg opt.hi rAU,
      h.ce.call_lawBetween rN le_top E.reg_top, sub_zero,
      opt.callBetween_right_zero le_rfl, h.ne.callBetween le_top rN E.reg_top dN h.ne.top]
  simp

/-- Loss in `C` from cutting by a left cylinder, compared with
loss in `A` itself. -/
public theorem triple_step (hC : C ≤ r.box A B) (capture : C ≤ r.cross U N)
    (rA : D.reg A) (rB : E.reg B)
    (rU : D.reg U) (dU : D.d U = 0)
    (rN : E.reg N) (dN : E.d N = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    b * (F.callOn C (-b) - F.callOn (C ⊓ r.left U) (-b)) ≤
      (D.callOn A (-b) - D.callOn (A ⊓ U) (-b)) * E.callOn (B ⊓ N) (-b) := by
  obtain ⟨L₀, opt⟩ := h.cd.exists_optOn (A ⊓ U) (-b)
  obtain ⟨hA, hU⟩ := le_inf_iff.mp opt.hi
  let Y := C ⊓ r.cross L₀ N
  have y₁ : Y ≤ r.cross L₀ ⊥ ⊔ r.box A (B ⊓ N) := by
    refine (inf_le_inf hC le_rfl).trans ?_
    rw [r.box_inf_cross, inf_eq_right.mpr hA, r.cross_bot_right]
    exact sup_le_sup (r.box_le_left ..) le_rfl
  have y₂ : Y ⊓ r.cross L₀ ⊥ ≤ C ⊓ r.left U := by
    rw [r.cross_bot_right]
    exact inf_le_inf inf_le_left (r.left_mono hU)
  have rBN := E.reg_inf rB rN
  calc
    _ ≤ b * (F.callOn Y (-b) - F.callOn (Y ⊓ r.cross L₀ ⊥) (-b)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub
        (h.restrict capture (hC.trans (r.box_le_left ..)) rA rU rN dN opt)
        (F.callOn_mono y₂ _)) hb
    _ ≤ b * (D.lawBetween L₀ A * E.lawOn (B ⊓ N)).call (-b) :=
      mul_le_mul_of_nonneg_left
        (h.drop_whisker opt.reg E.reg_bot rA rBN hA bot_le y₁ _) hb
    _ ≤ (D.lawBetween L₀ A).call (-b) * (E.lawOn (B ⊓ N)).call (-b) :=
      mul_upper_product
        (upper_interval h.cd h.nd rA rU dU opt (neg_nonpos.mpr hb))
        (upperOn h.ce h.ne rBN) _
    _ ≤ _ := by
      rw [h.cd.call_lawBetween opt.reg hA rA, h.ce.call_lawOn rBN]
      exact mul_le_mul_of_nonneg_right (interval_le opt) (E.callOn_nonneg _ _)

end Cap
end OAI.NumberTheory.BSD.C09.Width
