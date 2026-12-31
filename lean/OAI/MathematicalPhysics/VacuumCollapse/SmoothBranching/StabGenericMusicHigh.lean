module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Input

/-!
# Echo response regularity API in arena

Higher regularity for individual voices, both in probing cubes
(high but fixed level) and on individual plays (linear wedge inputs).
Used in wave comparison; for the sensing criterion itself see instead
`Audio`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Stab
open scoped FastInstances FastInstances.Normed Weyl.Fast

namespace Generic

variable [Tracks]

structure Singing {θ : Turf} (τ : Take θ) (R : ℝ) (v : Voice) : Prop where
  support (w) : tsupport (v.tag θ τ.tape w) ⊆ Page.box R
  wind : τ.Wind v.z (v.tag θ τ.tape) (v.song τ)
  input {lo : ℝ} (clear : ∀ w, Wedge.Clears τ.rates lo (v.tag θ τ.tape w)) (w) :
    Wedge.WInput .base τ lo (v.song τ w) (fun t => Real.exp (v.ν * τ.rates.κ * t))

structure SingingCube {θ : Turf} (P : ℝ) (τ : HC (Take θ)) (v : Voice) : Prop where
  tag (w : ℂ) (k : ℕ) :
    v.tag θ τ.tape w ≲g[poly, (Page.gauge k).box (box duo)] 1
  body (w : ℂ) :
    (v.song τ w).body ≲g[poly, (Body.volume θ (wide P)).box (box duo)] 1
  slice (w : ℂ) :
    τ.slice 0 (v.song τ w) ≲g[poly, (stGauge θ (θ.S + 2000 * θ.B)).box (box duo)] 1

structure PlaysMusic (u : Arena) (p : Page) (R : ℝ) : Prop where
  pos : 0 < R
  ordinary {v : Voice} {r : ℕ} : v.OK (u.star p).toTake r →
    ∀ {x}, x ∈ u.U → Singing (u.a.play x).toTake R v
  cube {v : Voice} {r : ℕ} : v.OK (u.star p).toTake r →
    ∀ {q : HC (View u.B)}, Path (p,0) q → SingingCube (u.star p).P (u.a.play q).toTake v

class MusicAPI [Stadium] : Prop where
  plays {u : Arena} {p : Page} : u.Good → u.Has p → ∃ R, PlaysMusic u p R

end Generic

namespace Wedge

variable [Tracks] {θ : Turf}

/-- Ordinary twisted echo songs yield wedge inputs. -/
theorem WInput.of_wind {τ : Take θ} {s : Cx (Song θ)} {p : Cx Page}
    {z : ℂ} {R lo μ : ℝ}
    (hg : (stGauge θ θ.mid).Valid)
    (hs : τ.Wind z p s) (hR : 0 < R) (hb : ∀ w, tsupport (p w) ⊆ Page.box R)
    (hc : ∀ w, Clears τ.rates lo (p w))
    (hz : ‖z‖ = Real.exp (μ * τ.P))
    (hl : -(0.1 * τ.rates.κ) ≤ μ)
    (ha : |μ| ≤ θ.B * τ.rates.κ)
    (w : ℂ) :
    WInput .base τ lo (s w) (fun t => Real.exp (μ * t)) := by
  have e (n : ℤ) : ‖z ^ n‖ = Real.exp (μ * (n * τ.P)) := by
    rw [norm_zpow, hz]
    rw [← Real.exp_log (zpow_pos (Real.exp_pos _) n), Real.log_zpow, Real.log_exp, mul_left_comm]
  have nz : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; positivity)
  have hd (w) : (s w).drive = Drive.wind z p w := DFunLike.congr_fun hs.1 w
  have he (w) : (s w).tape 0 = p w := by
    change (s w).drive.tape 0 = _
    simp [hd]
  apply of_zero_force (.exp (.const μ) (.of_forall hl)) (.of_forall (hs.2.2 w).1)
  · intro n
    apply echo_seam hg (.of_forall nz) (.of_forall hs.2.1) _ (.const ‖w‖)
    · exact .of_ev_eq (.of_forall (e _))
    · intro w'
      obtain ⟨M, h⟩ := (hs.2.2 w').2
      exact ⟨M, .of_forall h, .const M⟩
  · exact .of_forall (congrArg Drive.force (hd w))
  · intro t
    rw [show (s w).rates = 0 from congrArg Drive.rates (hd w)]
    simp only [norm_zero]
    exact .zero
  · refine echo_tape (.of_forall nz) (.of_forall hs.2.1) (fun _ _ => .const _) hR
      (.of_forall (fun w => by rw [he]; exact hb w))
      (.of_forall (fun w => by rw [he]; exact hc w)) ?_ (.const ‖w‖)
    intro n t
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    refine .of_forall ?_
    intro
    rw [tab, e, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add', ← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
