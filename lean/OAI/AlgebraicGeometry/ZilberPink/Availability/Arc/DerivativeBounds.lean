module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.SmallDisc
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Schwarz

/-! Derivative control via Schwarz. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Nonstandard Metric

abbrev dshare [World] (f : ★(ℂ → ℂ)) (x y : ★ℂ) := ☆(dslope f x y)

theorem drop_share : ∀ᵂ M, ∀ {p} [Alcove p] {f} (_ : Drop p f)
    {x y} (_ : InSmallDisc p x) (_ : InSmallDisc p y), Holds p (dshare f x y) := by
  eventually M =>
  intro p _ f a x y hx hy
  by_contra n
  obtain ⟨t,ht,e⟩ : ∃ t : ★ℝ, 0 ≤ t ∧ cnorm (dshare f x y) = t*t := by
    transfer
    exact ⟨_,Real.sqrt_nonneg _,(Real.mul_self_sqrt (norm_nonneg _)).symm⟩
  have h : ¬p t := by
    intro b
    apply n
    rw [Holds,abv_cnorm,e]
    exact MulTo.mul (p := p) (q := p) ht ht b b
  have hpos := ht.lt_of_ne (by rintro rfl; exact h AddCut.zero)
  have d := mist_inv ht h
  let r := cnorm (y-x) + (t⁻¹+t⁻¹)
  have ht' := inv_nonneg.mpr ht
  have hr : Mist p r := AddCut.add (ComplexAPI.cnorm_nonneg _) (add_nonneg ht' ht')
    (hy.sub hx) (AddCut.add ht' ht' d d)

  have hb (z : ★ℂ) (hz : cnorm (z-x) ≤ r) :
      ☆(AnalyticAt ℂ f z) ∧ cnorm (notate f z - notate f x) ≤ t := by
    have g : InSmallDisc p z := by
      rw [← sub_add_cancel z x]
      exact (show Holds (Mist p) (z-x) from hr.mono hz).add hx
    exact ⟨a.hol g, le_of_not_ge fun hn =>
      h (AddCut.mono ht hn ((a.soft g).sub (a.soft hx)))⟩
  transfer +zeta [hpos,e,hb]
  let R := ‖y-x‖ + (t⁻¹+t⁻¹)
  have ym : y ∈ ball x R := by
    rw [mem_ball,dist_eq_norm_sub]
    exact lt_add_of_pos_right _ (by positivity)
  have m : ‖dslope f x y‖ ≤ t / R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball
      (fun z hz => (hb z (by rw [← dist_eq_norm_sub]; exact (mem_ball.mp hz).le)).1.differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [mem_closedBall,dist_eq_norm_sub]
        exact (hb z (by rw [← dist_eq_norm_sub]; exact (mem_ball.mp hz).le)).2)
      ym
  have ip : t⁻¹ < R := by dsimp [R]; linarith [norm_nonneg (y-x),inv_pos.mpr hpos]
  have := m.trans_lt (div_lt_div_of_pos_left hpos (inv_pos.mpr hpos) ip)
  simp [e] at this

theorem drop_writeD : ∀ᵂ M, ∀ {p} [Alcove p] {f} (_ : Drop p f) {z} (_ : InSmallDisc p z),
    Holds p (writeD f z) := by
  eventually M =>
  intro p _ f a z hz
  have e : writeD f z = dshare f z z := by transfer; simp
  rw [e]
  exact ‡drop_share a hz hz

private theorem qanalytic {f : ℂ → ℂ} {x y} (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ f y) :
    AnalyticAt ℂ (dslope f x) y := by
  let s := {z | AnalyticAt ℂ f z}
  have o : IsOpen s := isOpen_analyticAt ℂ f
  have d : DifferentiableOn ℂ (dslope f x) s :=
    (Complex.differentiableOn_dslope (o.mem_nhds h)).mpr
      (fun _ hz => (show AnalyticAt _ _ _ from hz).differentiableAt.differentiableWithinAt)
  exact d.analyticAt (o.mem_nhds k)

theorem drop_div : ∀ᵂ M, ∀ {p} [Alcove p] {f} (_ : Drop p f),
    ∃ g, Drop p g ∧ ∀ z, notate f z - notate f 0 = z * notate g z := by
  eventually M =>
  intro p _ f a
  refine ⟨☆(dslope f 0), ⟨?_,?_⟩, ?_⟩
  · intro z hz
    transfer [a.hol (wet_zero p), a.hol hz]
    exact qanalytic ‹_› ‹_›
  · intro z hz
    have e : notate ☆(dslope f 0) z = dshare f 0 z := by transfer; rfl
    rw [e]
    exact ‡drop_share a (wet_zero p) hz
  · transfer
    intro z
    simpa using (sub_smul_dslope f 0 z).symm

theorem drop_inv : ∀ᵂ M, ∀ {p} [Alcove p] {f} (_ : Drop p f) (_ : notate f 0 = 1),
    ∃ g, Drop p g ∧ ∀ ⦃z⦄, InSmallDisc p z → notate f z * notate g z = 1 := by
  eventually M =>
  intro p _ f a h
  obtain ⟨_,b,e⟩ := ‡drop_div a
  have c {z} (hz : InSmallDisc p z) : Holds (Mist p) (notate f z - 1) := by
    rw [← h,e]
    exact hz.mul (b.soft hz)
  have t (z) : notate ☆(f⁻¹) z = (notate f z)⁻¹ := by transfer; rfl
  refine ⟨☆(f⁻¹), ⟨?_,?_⟩, ?_⟩
  · intro z hz
    transfer [a.hol hz,(c hz).near_ne]
    exact AnalyticAt.inv ‹_› ‹_›
  · intro z hz
    rw [t]
    exact (c hz).near_inv
  · intro z hz
    rw [t, mul_inv_cancel₀ (c hz).near_ne]

end OAI.AlgebraicGeometry.ZilberPink.Availability
