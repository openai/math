module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Upgrading band estimates from approximation

Telescoping over ordinary real caps. In the valuation bounds, each
layer costs a mesh error (taken to zero); summing costs nothing.
Use e.g. in the interference argument
to link a sup estimate with good cap preservation to a size estimate
through many derivatives.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

variable {K : Scale} {E F ι : Type} {d : View K E} {n : ℕ} {b x y : ℝ}

theorem Bd.tighten [Norm F] {f : ℋ (E → F)}
    (h : ∀ ε : ℝ, 0 < ε → d.Bd (b + ε) f) :
    d.Bd b f := by
  intro z hz ε he
  have he2 := half_pos he
  refine (h (ε/2) he2 z hz (ε/2) he2).mono ?_
  intro _ h'
  refine h'.trans (le_of_eq ?_)
  dsimp only
  rw [Real.rpow_add K.pos, ← mul_assoc (d.w z), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos K.pos (ε/2)),
      mul_comm |d.w z * _|, ← mul_assoc, ← Real.rpow_add K.pos, add_halves]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)}

theorem Low.tighten (h : ∀ ε : ℝ, 0 < ε → d.Low n (b + ε) f) :
    d.Low n b f :=
  .intro (h 1 one_pos).uc fun w hw => .tighten fun ε he => (h ε he).jet w hw

/-- Valuation interpolation via successive finer approximants. -/
theorem Reg.refine_band [Finite ι] (hr : d.Reg x) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : d.Cap y f) (hb : d.Bd b f)
    (ap : ∀ r : ℝ, x ≤ r → r < y → ∃ g : ℋ (E → F),
      d.Cap r g ∧ d.Bd (b + n*(x-r)) (f - g)) :
    d.Band n y (b + n*x) f := by
  refine (hr.mono hxy).renew hc (Low.tighten fun ε he => ?_)
  let δ : ℝ := ε/(n+1)
  have dpos : 0 < δ := by unfold δ; positivity
  have dsmall : n*δ ≤ ε :=
    calc _ ≤ (n+1)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dpos.le
         _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨j, hj⟩ := Archimedean.arch (y-x) dpos
  rw [nsmul_eq_mul, sub_le_iff_le_add'] at hj
  -- Through i mesh widths, every approximant clears the order-n hurdle.
  suffices layer :
      ∀ i : ℕ, ∀ r : ℝ, x ≤ r → r ≤ y → r ≤ x + i*δ → ∀ g : ℋ (E → F),
        d.Cap r g → d.Bd (b + n*(x-r)) (f - g) →
        d.Low n (b + n*x + ε) g by
    refine layer j y hxy le_rfl hj f hc ?_
    intro z _
    exact Gauge.Dom.zero.congr (Ev.all (sub_self (f z)).symm)
  intro i
  induction i with
  | zero =>
    intro r hxr _ hi g cap gap
    have : r = x := le_antisymm (by simpa using hi) hxr
    subst r
    rw [sub_self, mul_zero, add_zero] at gap
    have gb : d.Bd b g := fun z hz =>
      ((hb z hz).sub (gap z hz)).congr (Ev.all (sub_sub_cancel (f z) (g z)))
    exact (hr.renew_bd cap gb n).grow
      (by rw [Nat.sub_zero, max_eq_left hx]; exact le_add_of_nonneg_right he.le)
  | succ i ih =>
    intro r hxr hry ri g cap gap
    let s : ℝ := x + i*δ
    rcases le_or_gt r s with hrs | hsr
    · exact ih r hxr hry hrs g cap gap
    have hxs : x ≤ s := le_add_of_nonneg_right (by positivity)
    obtain ⟨k, capK, gapK⟩ := ap s hxs (hsr.trans_le hry)
    have weaker : d.Bd (b + n*(x-s)) (f - g) :=
      gap.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl hsr.le) (Nat.cast_nonneg _)))
    -- Price the layer g - k: small at coarse rate s, with cap r.
    have piece : d.Bd (b + n*(x-s)) (g - k) :=
      fun z hz => ((gapK z hz).sub (weaker z hz)).congr
        (Ev.all (sub_sub_sub_cancel_left (k z) (g z) (f z)))
    have width : r ≤ s + δ := by
      simpa [s, add_mul, add_assoc] using ri
    have low : d.Low n (b + n*x + ε) (g - k) := by
      refine ((hr.mono hxr).renew_bd (cap.sub (capK.mono hsr.le)) piece n).grow ?_
      rw [Nat.sub_zero, max_eq_left (hx.trans hxr)]
      linarith only [mul_le_mul_of_nonneg_left width (Nat.cast_nonneg (α := ℝ) n), dsmall]
    exact (low.add (ih s hxs (hsr.le.trans hry) le_rfl k capK gapK)).congr
      (Ev.all (sub_add_cancel g k))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
