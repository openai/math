module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Seam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Afterimage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Cost-to-surface reductions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith

namespace Deck

attribute [local instance] MasterAPI.ambient

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
    (X Y : Deck q) {f : Profile T.K}

/-- Integral kernel. -/
abbrev ink (X : Deck q) (f : Profile T.K) := X.source.sat (X.ker f)

/-- Exact energy cost shown for this profile. Degenerate widths ruled out. -/
structure Ticket (X : Deck q) (f : Profile T.K) (E : ℝ) : Prop where
  level : OnLevel q f
  width : f.mass < X.w
  degree : X.source.d (X.ker f) = ((-((X.w - f.mass) * f.moment + E) : ℝ) : EReal)

namespace Ticket

variable {X} {E : ℝ} (h : X.Ticket f E)
include h

lemma nonneg : 0 ≤ X.w := f.mass_nonneg.trans h.width.le

lemma rational : X.source.Rational (X.ker f) :=
  Bundle.d_ne_bot.mp (by rw [h.degree]; exact (EReal.bot_lt_coe _).ne')

lemma deg : B.R.deg (X.ink f).obj = -((X.w - f.mass) * f.moment + E) :=
  EReal.coe_injective (h.rational.d_eq.symm.trans h.degree)

end Ticket

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [MasterAPI]


lemma slope_drop (hx : 0 ≤ X.w) (hf : OnLevel q f)
    (hl : LowerSemicontinuous (drop q f)) :
    X.source.degree.capacity (X.ker f) f.moment = 0 := by
  rw [← hf.moment_drop]
  exact X.good.regular.slope hl hx

lemma cap_upper (hx : 0 ≤ X.w) (hf : OnLevel q f)
    (hl : LowerSemicontinuous (drop q f)) (v : ℝ) :
    X.source.degree.capacity (X.ker f) v ≤
      max (X.w - f.mass) 0 * max (v - f.moment) 0 := by
  rcases le_total v f.moment with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, ← X.slope_drop hx hf hl]
    exact X.source.degree.capacity_monotone _ h
  · have h' := X.source.degree.capacity_sub_le (X.ker f) h
    rw [X.slope_drop hx hf hl, sub_zero, X.ker_rk hx hf] at h'
    rwa [max_eq_left (sub_nonneg.mpr h), mul_comm]

lemma J_upper (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) (hf : OnLevel q f) (hc : Continuous f) :
    rk (X.J Y f) ≤ max (X.w - f.mass) 0 * max (Y.w - f.moment) 0 :=
  (X.J_rk Y hx hy hf hc).le.trans
    (X.cap_upper hx hf (hf.continuous_drop.mpr hc).lowerSemicontinuous _)

namespace Ticket

variable {X} {E : ℝ} (h : X.Ticket f E)
include h

lemma rank : B.R.rk (X.ink f).obj = X.w - f.mass := by
  rw [← X.source.rank_fiber, ink, h.rational.fiber_sat]
  exact (X.ker_rk h.nonneg h.level).trans (max_eq_left (sub_nonneg.mpr h.width.le))

lemma chi (v : ℝ) :
    B.R.chi v (X.ink f).obj = (X.w - f.mass) * (v - f.moment) - E := by
  rw [Arith.chi, h.rank, h.deg]
  ring

lemma fade_le (hl : LowerSemicontinuous (drop q f)) {v : ℝ} (hv : f.moment ≤ v) :
    afterimage v (X.ink f) ≤ E := by
  rw [afterimage, h.chi, ink, h.rational.capacity_sat]
  have h' := X.cap_upper h.nonneg h.level hl v
  rw [max_eq_left (sub_nonneg.mpr h.width.le), max_eq_left (sub_nonneg.mpr hv)] at h'
  linarith

lemma surface (hc : Continuous f) (hy : 0 ≤ Y.w) :
    rk (X.J Y f) = (X.w - f.mass) * (Y.w - f.moment) - E + afterimage Y.w (X.ink f) := by
  rw [X.J_rk Y h.nonneg hy h.level hc, afterimage, h.chi, ink, h.rational.capacity_sat]
  ring


lemma lower (hc : Continuous f) (hy : 0 ≤ Y.w) :
    (X.w - f.mass) * (Y.w - f.moment) - E ≤ rk (X.J Y f) := by
  rw [h.surface Y hc hy]
  exact le_add_of_nonneg_right (afterimage.nonneg ..)

end Ticket

lemma rational_of_ticket (hx : 0 ≤ X.w) (hf : OnLevel q f) {E : ℝ}
    (h : f.mass < X.w → X.Ticket f E) : X.source.Rational (X.ker f) := by
  rcases lt_or_ge f.mass X.w with hm | hm
  · exact (h hm).rational
  · have he : X.ker f = ⊥ :=
      X.good.toRankLaws.ker_bot hx (hf.mass_drop.ge.trans' hm)
    rw [he]
    exact X.source.rational_bot


variable {g : Profile T.K}

lemma ink_sup (hx : 0 ≤ X.w) (hf : OnLevel q f) (hg : OnLevel q g)
    (h : X.source.Rational (X.ker f)) (k : X.source.Rational (X.ker g)) :
    X.ink (f ⊔ g) = X.ink f ⊓ X.ink g := by
  rw [ink, X.ker_sup hx hf hg]
  exact h.sat_inf k

lemma ker_inf (hf : OnLevel q f) (hg : OnLevel q g) (hm : (f ⊔ g).mass ≤ X.w) :
    X.ker (f ⊓ g) = X.ker f ⊔ X.ker g := by
  have hl : OnLevel q (f ⊔ g) := fun _ _ e ↦ congrArg₂ max (hf e) (hg e)
  rw [ker,hf.drop_inf hg]
  apply X.good.toRankLaws.ker_inf
  rwa [← hf.drop_sup hg, hl.mass_drop]

lemma fade_inf (hf : OnLevel q f) (hg : OnLevel q g) (hm : (f ⊔ g).mass ≤ X.w)
    (h : X.source.Rational (X.ker f)) (k : X.source.Rational (X.ker g)) (v : ℝ) :
    afterimage v (X.ink (f ⊓ g)) ≤ afterimage v (X.ink f) + afterimage v (X.ink g) := by
  rw [ink,X.ker_inf hf hg hm]
  refine le_trans ?_ (afterimage.sup_le ..)
  unfold ink
  refine afterimage.reverse v ((h.sup k).le_sat_iff.mpr ?_) ?_
  · rw [Bundle.fiber_sup, h.fiber_sat, k.fiber_sat]
  rw [← X.source.rank_fiber, Bundle.fiber_sup, h.fiber_sat, k.fiber_sat,
    ← X.source.rank_fiber (X.source.sat _), (h.sup k).fiber_sat]


/-- If two extensions share core profile r, and their kernels generate L,
which generically fills the core kernel, can compare either price. -/
lemma fade_step (hx : 0 ≤ X.w) (hf : OnLevel q f) (hg : OnLevel q g)
    {r : Profile T.K} (hr : OnLevel q r) (hrf : r ≤ f) (hrg : r ≤ g)
    (h : X.source.Rational (X.ker f)) (k : X.source.Rational (X.ker g))
    (L : Sb X.source.obj) (hL : L ≤ X.ink f ⊔ X.ink g)
    (hLr : X.source.fiber L = X.ker r) (v : ℝ) :
    afterimage v (X.ink f) ≤ afterimage v (X.ink (f ⊔ g)) + afterimage v L := by
  rw [X.ink_sup hx hf hg h k]
  refine afterimage.step _ _ _ hL (le_antisymm (B.R.rk_mono hL) ?_)
  rw [← X.source.rank_fiber,← X.source.rank_fiber, hLr,
    Bundle.fiber_sup, ink, ink, h.fiber_sat, k.fiber_sat]
  exact rk_mono (sup_le (X.ker_anti hx hr hf hrf) (X.ker_anti hx hr hg hrg))

end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP
