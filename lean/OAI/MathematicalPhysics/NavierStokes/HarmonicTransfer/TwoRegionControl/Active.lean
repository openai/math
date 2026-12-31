module

public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
import OAI.Analysis.AsymptoticField.NI
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Working with command windows and guesses

Elementary estimates for the workspace program (Paper II §24):
active pulses combine; the motor conditions really give us
closed ultrametric actuator boxes; the recoding of valid
return data fits the box.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.TwoRegionControl

open Program Set Metric Analysis.AsymptoticField
open scoped FastCol FastVJet

section
variable [Scale]

namespace Active

variable {d d' : ℕ} {a b a' b' : 𝓡} {u v : Wave d} {L L' : ℝ}

theorem norm_le (hu : Active a b u L) (t) : ‖u t‖ ≤ L := (hu.jet t).norm

theorem nonneg (hu : Active a b u L) : 0 ≤ L := (hu.jet 0).nonneg

theorem add (hu : Active a b u L) (hv : Active a b v L) : Active a b (u + v) L where
  reg := hu.reg.add hv.reg
  jet t := ((hu.jet t).add (hv.jet t)).mono (max_le le_rfl le_rfl)
  supp h := by
    by_contra hn
    exact h (by rw [Pi.add_apply, hu.eq_zero hn, hv.eq_zero hn, add_zero])

theorem zero (hL : 0 ≤ L) : Active a b (0 : Wave d) L where
  reg := .const 0
  jet _ := (JetBound.const 0).mono (norm_zero.trans_le hL)
  supp h := False.elim (h rfl)

theorem join (hu : Active a b u L) (hv : Active b b' v L)
    (h₁ : a ≤ b) (h₂ : b ≤ b') : Active a b' (u + v) L :=
  (hu.widen le_rfl h₂).add (hv.widen h₁ le_rfl)

/-- If we raise the rate, we still have jet control at old amplitude.
If the old rate were zero its inverse would be zero in our definitions;
but then the pulse is zero anyway. -/
theorem weaker_jet (hu : Active a b u L) (h : L ≤ L') (t) :
    JetBound (closedBall 0 L'⁻¹) u t L := by
  rcases hu.nonneg.eq_or_lt with hz | hp
  · have hz' : u = 0 := funext fun t =>
      norm_eq_zero.mp (le_antisymm ((hu.norm_le t).trans hz.ge) (norm_nonneg _))
    rw [hz']
    exact (JetBound.const 0).mono (norm_zero.trans_le hz.le)
  · exact (hu.jet t).mono_set (closedBall_subset_closedBall (inv_anti₀ hp h))

theorem weaken (hu : Active a b u L) (h : L ≤ L') : Active a b u L' :=
  ⟨hu.reg, fun t => (hu.weaker_jet h t).mono h, hu.supp⟩

theorem mono (hu : Active a b u L) (hl : a' ≤ a) (hr : b ≤ b') (h : L ≤ L') :
    Active a' b' u L' :=
  (hu.widen hl hr).weaken h

theorem clm (hu : Active a b u L)
    (M : Col (VJet d) →L[𝓡] Col
      (VJet d'))
    (h : L ≤ L') (h' : ‖M‖ * L ≤ L') :
    Active a b (fun t => M (u t)) L' where
  reg := hu.reg.clm M
  jet t := ((hu.weaker_jet h t).clm M).mono h'
  supp ht := hu.supp fun hz => ht (by rw [hz, map_zero])

theorem clear (hu : Active a b u L) (h : L ≤ step⁻¹) : Clear u L where
  reg := hu.reg
  jet t := by
    refine (hu.weaker_jet h t).mono_set (fun _ hv => mem_closedBall_zero_iff.mpr ?_)
    rw [inv_inv]
    exact hv

theorem playable (hu : Active a b u L) (h : L ≤ cost) : Playable u := by
  refine (hu.weaken h).clear ?_
  rw [step, ← Real.exp_neg, cost]
  exact Real.exp_le_exp.mpr (by norm_num [Ex.g])

/-- A pulse with derivative caps of every order, vanishing outside its
segment, also vanishes on an internal collar. -/
theorem supp_ball {x} (h : Active a b u L) (hx : u x ≠ 0) :
    ball x L⁻¹ ⊆ Ioo a b := by
  rw [← interior_Icc, isOpen_ball.subset_interior_iff]
  intro y hy
  by_contra hy'
  rw [mem_ball, dist_comm, dist_eq_norm] at hy
  refine hx (h.reg.taylor_zero isOpen_univ (fun t _ => h.jet t) (subset_univ _) hy ?_)
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy'] with z hz
  exact h.eq_zero fun hp => hz (Ioo_subset_Icc_self hp)

end Active

variable [Params]

theorem Breeze.norm_le {b} (h : Breeze b) {t x} (ht : t ∈ swTime) (hx : x ∈ swBall) :
    ‖b t x‖ ≤ mist :=
  (h.jet t ht x hx).norm

theorem breeze_zero : Breeze 0 where
  ni := .const _
  reg _ _ := .const _
  jet _ _ _ _ := (JetBound.const 0).mono (by trop [])
  div _ _ _ _ := cdiv_const univ 0 _

theorem Breeze.dist {b b'} (h : Breeze b) (h' : Breeze b') : BreezeDist b b' mist := by
  intro t ht x hx
  trop [h.norm_le ht hx, h'.norm_le ht hx]

end

/-! ## Motors and actuator box -/

open Function Filter Topology

section

variable [Scale] [Params]
variable {v w : Wind} {L A : ℝ}

namespace Motor

theorem atPoint (hv : Motor v L A) (t x) : RegularAt (v t) x :=
  (hv.reg.regAt univ_mem).comp ((RegularAt.const t).prod .id)

theorem zero (h : 0 ≤ A) : Motor 0 L A where
  reg := RegularOn.const 0
  jet _ := (JetBound.const 0).mono (by simpa)
  div _ _ := cdiv_const univ 0 _
  supp h' := (h' rfl).elim

theorem mono (hv : Motor v L A) {B : ℝ} (h : A ≤ B) : Motor v L B where
  __ := hv
  jet q := (hv.jet q).mono h

theorem add (hv : Motor v L A) (hw : Motor w L A) : Motor (v + w) L A where
  reg := hv.reg.add hw.reg
  jet q := ((hv.jet q).add (hw.jet q)).mono (max_le le_rfl le_rfl)
  div t x := ((hv.atPoint t x).cdiv_add (hw.atPoint t x)).trans (by rw [hv.div, hw.div, add_zero])
  supp {t x} h := by
    by_cases h' : v t x = 0
    · exact hw.supp (fun e => h (by simp [h', e]))
    · exact hv.supp h'

theorem smul (hv : Motor v L A) (a : 𝓡) : Motor (a • v) L (‖a‖ * A) where
  reg := (RegularOn.const a).smul hv.reg
  jet q := (JetBound.const _).smul (hv.jet q)
  div t x := by
    exact (cdiv_smul_post (v t) a x).trans (by rw [hv.div, smul_zero])
  supp {t x} h := hv.supp fun e => h (by simp [e])

theorem of_limit {V : ℕ → Wind} (hL : 0 < L) (h : ∀ n, Motor (V n) L A)
    (ht : TendstoUniformly (fun n => uncurry (V n)) (uncurry v) atTop) :
    Motor v L A := by
  obtain ⟨hr, hj, hc⟩ := regularOn_limit_cjet isOpen_univ
    (closedBall_mem_nhds _ (inv_pos.mpr hL)) JetThick.univ.step (fun n => (h n).reg)
    (fun n x _ => (h n).jet x) ht.tendstoUniformlyOn
  refine ⟨hr, fun q => hj q trivial, fun t x => ?_, fun {t x} hv => ?_⟩
  · apply tendsto_nhds_unique (f := fun n => cdiv univ (V n t) x) (l := atTop) _
      (tendsto_const_nhds.congr fun n => ((h n).div t x).symm)
    unfold cdiv
    refine tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp ?_ i
    have eq (w : Wind) (hw : Regular (uncurry w)) :
        dirDerivWithin univ (asymptoticUnitVec i)
          (w t) x = dirDerivWithin univ (0, asymptoticUnitVec i) (uncurry w) (t, x) :=
      (hw.regAt univ_mem).dirDerivWithin_right _
    simp only [eq v hr, eq _ (h _).reg]
    exact (hc [(0, asymptoticUnitVec i)]).tendsto_at (mem_univ _)
  · obtain ⟨n, hn⟩ := ((ht.tendsto_at (t, x)).eventually_ne hv).exists
    exact (h n).supp hn

end Motor

theorem norm_of_mem_handleBox {a : Handle} (ha : a ∈ handleBox A) : ‖a‖ ≤ A :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => (ha.jet x).norm

theorem isBox_handle (hA : 0 ≤ A) : IsBox (handleBox A) where
  zero := Motor.zero hA
  add _ _ hx hy := Motor.add hx hy
  smul a _ ha hx := (Motor.smul hx a).mono (mul_le_of_le_one_left hA ha)
  isClosed := by
    refine IsSeqClosed.isClosed fun V v h ht => ?_
    exact Motor.of_limit (V := fun n => (V n).wind) (Real.exp_pos _) h
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht)
  isBounded :=
    (isBounded_closedBall (x := 0) (r := A)).subset fun _ ha =>
      mem_closedBall_zero_iff.mpr (norm_of_mem_handleBox ha)

theorem isBox_anchor : IsBox anchorBox := by
  have h : IsBox (handleBox mist) := isBox_handle (Real.exp_pos _).le
  exact h.prod h

theorem anchor_norm {a : Anchor} (h : a ∈ anchorBox) : ‖a‖ ≤ mist :=
  max_le (norm_of_mem_handleBox h.1) (norm_of_mem_handleBox h.2)

theorem Recodes.mem [FarApart] {f l B}
    (h : Recodes f l) (hB : Cove l B) : f B ∈ anchorBox :=
  isBox_anchor.smul_subset (by trop []) (h.gain hB)

end

/-! ## Changing trajectory clocks -/

variable [Scale] {a z : 𝓡}

lemma ni_tick (a z) : NearlyInternal (tick a z) := by
  unfold tick; fun_prop

lemma regular_untick (a z) : Regular (untick a z) := by
  unfold untick; simp only [div_eq_mul_inv]; fun_prop

lemma ni_untick (a z) : NearlyInternal (untick a z) := (regular_untick a z).ni

lemma deriv_tick (a z t) : HasDerivAt (tick a z) (z - a) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (z - a)).const_add a)

lemma deriv_untick (a z t) : HasDerivAt (untick a z) (z - a)⁻¹ t := by
  rw [← one_div]
  exact (((hasDerivAt_id' t).sub_const a).div_const (z - a))

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {v : 𝓡 → X → X} {y : 𝓡 → X}

lemma ctraj_tick (h : a < z) :
    CTraj (fun t x => (z - a) • v (tick a z t) x) (fun t => y (tick a z t)) (Icc 0 1) ↔
      CTraj v y (Icc a z) := by
  have hm : MapsTo (tick a z) (Icc 0 1) (Icc a z) := fun _ => tick_mem h.le
  have hm' : MapsTo (untick a z) (Icc a z) (Icc 0 1) := fun _ => untick_mem h
  constructor <;> intro hy
  · refine ⟨(hy.ni.comp ((ni_untick a z).mono (subset_univ _)) hm').congr ?_, ?_⟩
    · intro t _; simp only [tick_untick h]
    · intro t ht
      have hd := (hy.deriv _ (hm' ht)).scomp t (deriv_untick a z t).hasDerivWithinAt hm'
      rw [inv_smul_smul₀ (sub_pos.mpr h).ne', tick_untick h] at hd
      simpa only [Function.comp_def, tick_untick h] using! hd
  · exact ⟨hy.ni.comp ((ni_tick a z).mono (subset_univ _)) hm,
      fun t ht => (hy.deriv _ (hm ht)).scomp t (deriv_tick a z t).hasDerivWithinAt hm⟩

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
