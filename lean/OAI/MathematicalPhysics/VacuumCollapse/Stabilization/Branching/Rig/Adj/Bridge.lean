module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.GravityAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

/-!
# Mh2 input to the adjoint lemma via Spaces
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra Filter Set
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory SmoothBranching.Rig.Zoom SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Render

private def bill (g g' : Tensor) (j : ℤ) (η : V 4 → ℝ) (v z : Tensor) (x : V 4) : ℝ :=
  η x * (v x ⬝ᵥ (gravLin (recenter j g) z x - gravLin (recenter j g') z x))

private lemma grav_cont {g z : Tensor} (h : Good g) (hg : IsCd 2 g)
    (hz : ContDiff ℝ ∞ z) (j : ℤ) {x} (hx : x ≠ 0) :
    ContinuousAt (gravLin (recenter j g) z) x := by
  have hr : Good (recenter j g) := fun y hy =>
    h (dy j y) (by change dy j y ≠ 0; unfold dy; exact smul_ne_zero (by positivity) hy)
  have a := gravLin_isCd (k := 0) hr (by simpa using hg.recenter j)
    (isCd_puncture (fun _ _ => (hz.of_le (by decide)).contDiffAt))
  apply (a.contDiffAt hx).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact gravLin_congr .rfl (puncture_ev z hy).symm

private lemma bill_int {g g' v z : Tensor} {η} (h : TestMask η) (j : ℤ)
    (hg : Good g) (hc : IsCd 2 g) (hg' : Good g') (hc' : IsCd 2 g')
    (hv : Continuous v) (hz : ContDiff ℝ ∞ z) :
    Integrable (bill g g' j η v z) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr (fun x => ?_))
    h.toMask.annular.compact.mul_right
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const (y := 0)).congr_of_eventuallyEq
    filter_upwards [h.toMask.annular.ev_zero] with y hy using by simp [bill, hy]
  have a := (grav_cont hg hc hz j hx).sub (grav_cont hg' hc' hz j hx)
  refine h.smooth.continuous.continuousAt.mul ?_
  have d : Continuous (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) => p.1 ⬝ᵥ p.2) := by unfold dotProduct; fun_prop
  exact d.continuousAt.comp (hv.continuousAt.prodMk_nhds a)

private lemma bill_le {g g' v z : Tensor} {j η} (h : Integrable (bill g g' j η v z)) (G : Tensor) :
    |interaction G g' j η v z| ≤ |interaction G g j η v z| + |interaction g g' j η v z| := by
  change |∫ x, bill G g' j η v z x| ≤ |∫ x, bill G g j η v z x| + |∫ x, bill g g' j η v z x|
  by_cases hi : Integrable (bill G g' j η v z)
  · rw [show bill G g j η v z = fun x => bill G g' j η v z x - bill g g' j η v z x from by
      ext; rw [bill, bill, bill, ← mul_sub, ← dotProduct_sub, sub_sub_sub_cancel_right], integral_sub hi h]
    simpa using abs_sub_le (∫ x, bill G g' j η v z x) (∫ x, bill g g' j η v z x) 0
  · rw [integral_undef hi, abs_zero]; positivity

variable [Zoom] [Depth] [Early] [Slow] [Deep]

omit [Slow] [Deep] in
private lemma shell_weight {d : Setup} (hd : World d) {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    Ev (0 < d.w 100 k) ∧ d.w 100 k ≲ tau r k ^ (d.J+100+d.m) := by
  have hp : Ev (0 < tau (r/d.N) k ∧ tau (r/d.N) k ≤ tau r k) := by
    filter_upwards [hd.hw, hk, r_pos] with i hn hk hr
    unfold tau
    exact ⟨by positivity, add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (div_le_self hr.le hn) (by positivity))⟩
  have wpos : Ev (0 < d.w 100 k) := by
    filter_upwards [hp] with i h
    have := h.1.trans_le h.2
    exact mul_pos (Real.rpow_pos_of_pos this _) (Real.rpow_pos_of_pos h.1 _)
  refine ⟨wpos, .of_le (wpos.mono le_of_lt) ?_⟩
  · filter_upwards [hp] with i h
    unfold Setup.w wt tw
    rw [pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast]
    norm_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2 _)
      (pow_nonneg (h.1.le.trans h.2) _)

/-- Changes from the shell and trial bounds of Spaces. -/
theorem World.changes [Spaces.GravityAPI] {d : Setup} (h : World d) {g u : Hy Tensor}
    {θ : Hy ℝ} (hb : Backdrop d.ref g θ) (hu : Fine u)
    (he : Ev (d.g = g + u)) (hx : u ≲g[poly, Spaces.X (met d.ref) (d.w 200)] r ^ (1.79:ℝ)) :
    Changes d := by
  intro η hη j k m l n v z hK hv hz
  have hk := hv.mono Atom.k1
  have hl := hz.mono Atom.k1
  have it := (hb.trial h.hw ((by decide : 30 ≤ 1000).trans h.hj) d.m).pair hu hx hη j hv hz
  change PairCost _ _ _ _ _ (r ^ (0.25:ℝ) / d.w 100 (max k l)) at it
  have is := fun i => hb.shell.pair hη i j hv hz
  have hp : Ev (|changePair η (recenter j d.ref) (recenter j d.g) v z| ≤
      |interaction (g+u) g j η v z| + |interaction g d.ref j η v z|) := by
    filter_upwards [he, hb.good, hb.fine.isCd 2, hb.ref.sliced, hb.ref.base_mac.isCd 2,
      hv, hz] with i he gg gc gr rc hv hz
    rw [he]
    exact bill_le (bill_int hη _ gg gc gr rc hv.band.continuous hz.band.smooth) _
  have hm : Ev (1 ≤ max k l) := hk.mono (le_max_of_le_left ·)
  have ht : Ev (0 < tau r (max k l)) := by unfold tau; tempo [hm]
  have wt := shell_weight h hm
  constructor
  · intro e sl
    have td : tau r (max k l) ≲[subp] b ^ (-0.37:ℝ) := by
      have hem : Ev (max k l = k ∨ max k l = l) := .of_forall (max_choice ..)
      unfold tau; tempo [e, sl, hem, hk, hl]
    tempo [it.any, ((is 0).2 hK (by ugrow [e, hK])).any, hb.small, hp, td]
  · intro s
    have tp : Ev (0 < tau r (max k l) ^ (d.J+100+d.m)) := ht.mono fun h => pow_pos h _
    tempo [it.sep s, (is (d.J+100+d.m)).1.sep s, hb.small, hp, tp, wt]
  · intro s hl i
    have tp : Ev (0 < tau r (max k l) ^ (d.J+100+d.m)) := ht.mono fun h => pow_pos h _
    have ti : Ev (0 < tau r (max k l) ^ i) := ht.mono fun h => pow_pos h _
    have iv := ((is (d.J+100+d.m+i)).2 hK hl).sep s
    simp only [pow_add _ (d.J+100+d.m)] at iv
    tempo [it.sep s, iv, hb.small, hp, tp, ti, wt]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
