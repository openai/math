module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Marker phases across a seam

A seam for the **displaced** phase data, together with agreement of
the ink, implies exact agreement of the scalar oscillations. Use the
slot detector itself to localize where we must test the vertex phase:
there we have an integral slot index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard

set_option autoImplicit false
public section

open Ultra ZoomCalc DSL D.Geo DSL.Geo Head Lyre

/-- The cocycle calculation for adding slide and wind. -/
private theorem cocycle {R : Type} [Field R] (s : Spindle R) (d t z : R) (w w' : R × R) :
    s.delta d t z + s.delta d w'.1 w'.2 =
      s.delta d w.1 w.2 + s.delta d (t + w'.1 - w.1) (z + w'.2 - w.2) := by
  funext j
  fin_cases j <;> simp [Spindle.delta] <;> ring

variable [Zoom] [Request] [Design] [Forecast] {m : Menu}
variable {ρ ρ' : Type} {y : Yard m ρ} {y' : Yard m ρ'}
variable {σ : ρ → K} {σ' : ρ' → K} {a a' : Coord K}

/-- Compare packets according to total displacement, including both
winds. The slide parameters t,z are in pocket units. -/
theorem packet_delta {t z : K} {h : Hue m}
    (roll : y'.b = y.b)
    (shift : a'.1 = a.1 + (y.b.spindle h).delta ((y.b.spindle h).center a.1) t z)
    (center : (y.b.spindle h).center a'.1 = (y.b.spindle h).center a.1)
    (W : (y.b.wing h).w 0 a' = (y.b.wing h).w 0 a) :
    let u := y.packet h σ a
    y'.packet h σ' a' =
      (u.1, u.2.1 + (y.b.spindle h).delta u.1
        (t + (y'.wind σ').1 - (y.wind σ).1)
        (z + (y'.wind σ').2 - (y.wind σ).2), u.2.2) := by
  dsimp only [packet, Roll.packet, displacement]
  rw [roll, center, W, shift, add_assoc, add_assoc,
    cocycle _ _ _ _ (y.wind σ)]

variable [E.Size] {P : Post m K} {e : Leaf m}
variable {I : Ink ρ} {I' : Ink ρ'}

theorem flag_price {q : ℝ} (ink : ∀ v, |v| ≤ 2 → Price q (I σ a.1 v))
    (θ : Mode m K) :
    Price q (y.flag P e I θ σ a) := by
  dsimp only [flag]
  set ψ := θ (clock e.hue .mask) + y.psi e.hue σ a.1
  by_cases h : P.badge y.b e.hue e.pool ψ = 0
  · rw [h, KC.ofK_zero, zero_mul, zero_mul, zero_mul]
    exact .zero
  have i := (P.price_badge y.b e.hue e.pool ψ).ofK.mul (ink _ (Post.badge_active h).2.1)
  simpa only [zero_add, add_zero] using (i.mul (Price.phase _)).mul (Price.wave _)

/-- Across a seam of the displaced phase data. -/
theorem flag_eq_of_seam
    (roll : y'.b = y.b)
    (seam : y.b.Seam e.hue (y'.packet e.hue σ' a') (y.packet e.hue σ a))
    (ink : ∀ v, |v| ≤ 2 → I' σ' a'.1 v = I σ a.1 v)
    (θ : Mode m K) :
    y'.flag P e I' θ σ' a' = y.flag P e I θ σ a := by
  dsimp only [flag]
  rw [roll]
  set ψ := θ (clock e.hue .mask) + y.psi e.hue σ a.1
  set ψ' := θ (clock e.hue .mask) + y'.psi e.hue σ' a'.1
  have mask : IntK (ψ' - ψ) := by
    rw [show ψ' - ψ = y'.psi e.hue σ' a'.1 - y.psi e.hue σ a.1 from add_sub_add_left_eq_sub ..]
    -- the first penMask uses y'.b; change it without changing the packet
    let u := y'.packet e.hue σ' a'
    change IntK (y'.b.penMask _ u.1 u.2.1 - _)
    rw [roll]
    exact seam.mask
  have h := P.period y.b e.hue e.pool ψ mask
  rw [add_sub_cancel] at h
  rw [h.1, h.2]
  by_cases off : P.badge y.b e.hue e.pool ψ = 0
  · rw [off, KC.ofK_zero]
    simp only [zero_mul]
  have n := Post.badge_active off
  rw [ink _ n.2.1]
  unfold gust
  rw [roll, Roll.Seam.phase_eq (seam.vertex _ _ 1 _ .one n.1)]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard
