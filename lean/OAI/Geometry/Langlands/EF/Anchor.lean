module

public import OAI.Geometry.Langlands.EF.World
import OAI.Geometry.Langlands.EF.Frame
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Anchoring inequality

One-frame infinitesimal rigidity with uniform constants. In a world of
rank ≤k with k positive, if all k antipodal pairs are near saturated,
a nearby off-center point must have noticeable excess distance to some
endpoint, at scale *linear* in its off-centering.

Otherwise one constructs an approximate (k+1)-frame by contracting
the k-frame toward a midpoint. Separation excludes it.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

namespace Anchor

open NumberTheory.Langlands

variable {k : ℕ} {X : Type} [MetricSpace X] [CAT0 X]

-- CAT step algebra
private theorem error {R t η m d : ℝ}
    (hR : 1 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) (e : t*R = 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ R + η)
    (hm : R - 2*η ≤ m) :
    (1-t)*1^2 + t*d^2 - t*(1-t)*m^2 ≤ 2 + 8*η := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have h1 : d^2 ≤ R^2 + 3*R*η := by
    linear_combination (pow_le_pow_left₀ hd hd' 2) + η*hη' + η*hR
  have h2 : R^2 - 4*R*η ≤ m^2 := by
    linear_combination 2*R*hm + sq_nonneg (m-R)

  have hs := sub_nonneg.mpr ht'
  linear_combination t*h1 + t*(1-t)*h2 + (1+t*R+η*(7-4*t))*e + ht + (1+4*t)*hη

private def bigger (u : Bool → X) (w : Axis k → X) : Axis (k+1) → X :=
  fun (i, b) => Fin.cases (u b) (fun j => w (j, b)) i

private theorem grow {R η : ℝ} (hR : 1 ≤ R)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (u : Bool → X) (x : Axis k → X)
    (hd : dist (u false) (u true) = 2)
    (hm : ∀ b a, dist (u b) (x a) ≤ R + η)
    (ho : ∀ a, 2*R - η ≤ dist (x a) (x (axisOpp a)))
    (hc : ∀ a b, a.1 ≠ b.1 → dist (x a) (x b)^2 ≤ 2*R^2) :
    ∃ y : Axis (k+1) → X,
      (∀ a, |dist (y a) (y (axisOpp a)) - 2| ≤ 8*η) ∧
      (∀ a b, a.1 ≠ b.1 → dist (y a) (y b)^2 ≤ 2 + 8*η) := by
  have hp := zero_lt_one.trans_le hR
  let t := R⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hp.le
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ hR

  have hs := sub_nonneg.mpr ht'
  have e : t*R = 1 := inv_mul_cancel₀ hp.ne'
  let z := interp (u false) (u true) (1/2)
  have dzu (b) : dist z (u b) = 1 := by
    unfold z
    cases b
    · rw [dist_interp_left, hd] <;> norm_num
    · rw [dist_interp_right, hd] <;> norm_num
  have dz (a) : dist z (x a) ≤ R + η := by
    refine (dist_interp_le _ _ _ (by norm_num) (by norm_num)).trans ?_
    linarith only [hm false a, hm true a]
  have dz' (a) : R - 2*η ≤ dist z (x a) := by
    rw [dist_comm]
    linear_combination ho a + dz (axisOpp a) + dist_triangle (x a) z (x (axisOpp a))

  let w (a) := interp z (x a) t
  have side (a b) : dist (w a) (u b)^2 ≤ 2 + 8*η := by
    refine (dist_interp_sq_le _ _ _ ht ht').trans ?_
    rw [dzu, dist_comm (x a)]
    exact error hR ht ht' e hη hη' dist_nonneg (hm b a) (dz' a)

  have short (a a') : dist (w a) (w a') ≤ t * dist (x a) (x a') := by
    simpa only [dist_self, mul_zero, zero_add] using
      dist_interp_interp_le z (x a) z (x a') ht ht'

  have right (a) : dist (w a) (x a) ≤ R - 1 + η := by
    rw [dist_interp_right _ _ ht ht']
    linear_combination (1-t)*dz a - e + t*hη
  have left (a) : dist (w a) z ≤ 1 + η := by
    rw [dist_interp_left _ _ ht ht']
    linear_combination t*dz a + e + η*ht'
  have opp (a) : |dist (w a) (w (axisOpp a)) - 2| ≤ 8*η := by
    let a' := axisOpp a
    apply abs_le.mpr
    constructor
    · have t₁ := dist_triangle (x a) (w a) (x a')
      rw [dist_comm (x a) (w a)] at t₁
      linear_combination ho a + t₁ + dist_triangle (w a) (w a') (x a') +
        right a + right a' + 5*hη
    · have t₁ := dist_triangle (w a) z (w a')
      rw [dist_comm z] at t₁
      linear_combination t₁ + left a + left a' + 6*hη
  have cross (a a' : Axis k) (h : a.1 ≠ a'.1) : dist (w a) (w a')^2 ≤ 2 + 8*η := by
    refine (pow_le_pow_left₀ dist_nonneg (short a a') 2).trans ?_
    linear_combination t^2*hc a a' h + 2*(1+t*R)*e + 8*hη

  refine ⟨bigger u w, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases i using Fin.cases
    · change |dist (u b) (u !b) - 2| ≤ _
      cases b <;> simp [hd, dist_comm (u true), hη]
    · exact opp _

  · rintro ⟨i, b⟩ ⟨i', b'⟩
    cases i using Fin.cases <;> cases i' using Fin.cases <;>
      simp only [bigger, Fin.cases_zero, Fin.cases_succ] <;> intro h
    · exact (h rfl).elim
    · rw [dist_comm]
      exact side _ _
    · exact side _ _
    · exact cross _ _ (fun e => h (congrArg Fin.succ e))

end Anchor

/-- Linear anchoring inequality. The frame is centered at `y`; `h` bounds
the antipodal distance defects. Some endpoint witnesses the displacement
to `z`, modulo a defect charge. -/
theorem World.RankLE.anchor {W : World} {k : ℕ} (hr : W.RankLE k) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {V} {d : V → V → ℝ}, W.Has d →
      ∀ (x : Axis k → V) (y z : V) {R h : ℝ}, 0 ≤ h → d y z ≤ 2*R →
        (∀ a, d y (x a) ≤ R) →
        (∀ a, 2*R - h ≤ d (x a) (x (axisOpp a))) →
        (∀ a b, a.1 ≠ b.1 → d (x a) (x b)^2 ≤ 2*R^2) →
        ∃ a, c * d y z ≤ d z (x a) - R + 2*h := by
  obtain ⟨ε, ⟨he, he'⟩, hsep⟩ := hr.separation
  let c := ε / 16
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c, cp, ?_⟩
  intro V d hd x y z R h hh hyz hy ho hc
  by_contra! hsmall
  have hs : h < c * d y z := by
    let a : Axis k := (⟨0, hk⟩, false)
    have tri := hd.triangle (x a) z (x (axisOpp a))
    rw [hd.comm (x a) z] at tri
    linarith only [tri, ho a, hsmall a, hsmall (axisOpp a), hh]
  have hp : 0 < d y z := pos_of_mul_pos_right (hh.trans_lt hs) cp.le

  let t := 2 / d y z
  have ht : 0 ≤ t := by unfold t; positivity
  have et : t * d y z = 2 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨X, _, _, hX, f, ef⟩ := W.realize (W.smul hd ht)
  have eε : ε = 8*(2*c) := by unfold c; ring

  have g : ∃ v : Axis (k+1) → X,
      (∀ a, |dist (v a) (v (axisOpp a)) - 2| ≤ ε) ∧
      (∀ a b, a.1 ≠ b.1 → dist (v a) (v b)^2 ≤ 2 + ε) := by
    rw [eε]
    let u (b : Bool) := f (if b then z else y)
    apply Anchor.grow (R := t*R) _ _ _ u (fun a => f (x a))
    · change dist (f y) (f z) = 2
      rw [← ef, et]
    · intro b a
      unfold u
      rw [← ef]
      split
      · linear_combination t*(hsmall a).le + c*et + 2*t*hh
      · linear_combination t*hy a + 2*cp.le
    · intro a
      rw [← ef]
      linear_combination t*ho a + t*hs.le + c*et
    · intro a b hab
      rw [← ef]
      linear_combination t^2*hc a b hab
    · linear_combination t/2*hyz - et/2
    · positivity
    · linarith only [eε, he']
  obtain ⟨v, o, q⟩ := g
  exact hsep hX v o q

end OAI.Geometry.Langlands.EF
