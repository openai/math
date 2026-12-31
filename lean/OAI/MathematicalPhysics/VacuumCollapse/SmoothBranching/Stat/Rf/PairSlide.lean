module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairRapid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Moving targets

Differentiation in time of the target covariance. Joint translation
stability in time and space, useful for moments in Rf9.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem target_apply (n : ℝ) (q : MSym 3 J I) (p) :
    target n q p =
      (lpLowSym (n ^ 2) (freq p.1.1) : ℂ) *
      ((lpLowSym (n ^ 2) (freq (revFreq p.2).1) : ℂ) *
        mat (qt 0 q) p.1 (revFreq p.2)) := by
  rw [target_def, toPair_apply, mat, LinearMap.comp_apply, lpLow_apply,
    LinearMap.comp_apply, lpLow, diagOp_unit, map_smul]
  rfl

variable [Freq] {m : ℝ} {q : Hy (ℝ → MSym 3 J I)}

local notation "N" => Freq.N

theorem TRapidSym.target_deriv (hq : TRapidSym m q) :
    Ev (∀ t p, HasDerivAt (fun u => target N (q u) p)
      (target N (fun z => deriv (fun u => q u z) t) p) t) := by
  filter_upwards [hq.basic.diff, hq.dt.basic.diff, hq.basic.diff_time] with _ h h' g t p
  have f := qt_param_deriv isPreconnected_univ h.continuous.continuousOn h'.continuous.continuousOn
    (fun u _ z => (g z u).hasDerivAt.hasDerivWithinAt) (mem_univ t) 0 p.1 (revFreq p.2)
  simp only [target_apply]
  exact ((hasDerivWithinAt_univ.mp f).const_mul _).const_mul _

omit [Freq] in
private theorem move {b : Budget} {f g : Hy (ℝ → ℂ)} {C : Hy ℝ}
    (hd : Ev (∀ t, HasDerivAt f (g t) t)) (h : ∀ t : Hy ℝ, ‖g t‖ ≲[b] C)
    (x y : Hy ℝ) :
    ‖f y - f x‖ ≲[b] C * |y - x| := by
  obtain ⟨D, hD, -, hm⟩ := GRel.uniform (fun _ : ℝ => True) (fun t => ‖g t‖) (fun _ => C)
    (fun t _ => h t)
  have hp : Ev (‖f y - f x‖ ≤ D * |C| * |y - x|) := by
    filter_upwards [hd, hm] with _ h hc
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (h t).hasDerivWithinAt)
      (fun t _ => (le_abs_self _).trans (hc t trivial))
      (mem_univ x) (mem_univ y)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) hp).trans (by ugrow [hD])

theorem TRapidSym.slide_time [TargetAPI] [Later]
    (hq : TRapidSym m q) (t t' : Hy ℝ) :
    SmoothFast (target N (q t') - target N (q t)) (N ^ m * |t' - t|) := by
  intro d e s k l
  simp only [← mul_assoc]
  exact move (hq.target_deriv.mono fun h u => h u (k,l))
    (fun u => (hq.dt.at_time u).fast d e s k l) t t'

omit [Freq] in
theorem osc_brk (k : Λ 3) (x : V 3) :
    ‖osc k x - 1‖ ≤ 3 * (brk (freq k) * ‖x‖) := calc
  _ ≤ |freq k ⬝ᵥ x| := by
    simpa only [osc, cis_zero, sub_zero] using norm_cis_sub_le (freq k ⬝ᵥ x) 0
  _ ≤ ∑ _i : Fin 3, brk (freq k) * ‖x‖ :=
    norm_sum_le_of_le _ fun i _ =>
      (norm_mul_le ..).trans (mul_le_mul ((norm_le_pi_norm _ _).trans (norm_le_brk _))
        (norm_le_pi_norm _ _) (norm_nonneg _) (brk_pos _).le)
  _ = _ := by simp

omit [Fintype I] [Fintype J] in
theorem SmoothFast.slide {T : Hy (FPair I J)} {C : Hy ℝ} (h : SmoothFast T C)
    (x : Hy (V 3)) :
    SmoothFast ((fun p : Port I × Port J => osc (p.1.1 + p.2.1) x * T p) - T)
      (C * ‖x‖) := by
  intro d e s k l
  have move := Budget.Bound.of_le (b := sharp) (.of_forall (norm_nonneg _))
    (.of_forall (osc_brk (k.1 + l.1) x))
  simp only [Pi.sub_apply, ← sub_one_mul, norm_mul]
  refine (move.mul (h d e (s - 1) k l)).trans ?_
  ugrow [show Ev (0 < brk (freq (k.1 + l.1))) from .of_forall (brk_pos _)]

/-- Joint translation stability. -/
theorem TRapidSym.slide [TargetAPI] [Later]
    (hq : TRapidSym m q) (t t' : Hy ℝ) (x : Hy (V 3)) :
    SmoothFast ((fun p : Port I × Port J => osc (p.1.1 + p.2.1) x * target N (q t') p) -
        target N (q t)) (N ^ m * (‖x‖ + |t' - t|)) := by
  refine SmoothFast.congr ?_
    (.of_forall (sub_add_sub_cancel _ (target N (q t')) _))
  exact (((hq.at_time t').fast.slide x).trans (by ugrow [])).add
    ((hq.slide_time t t').trans (by ugrow []))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
