module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.SpatialJetAndRateCalculus
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Fine time smoothing on a closed interval

`blur` is a smoothing of the **derivative** of an input curve on
`times`, using a kernel near `t`, inset to stay in the interval
even at endpoints. It commutes with fixed linear operations.

Main estimates:

* `Fine.approx`: error near an affine germ; covers also Lipschitz bounds.
* `Fine.primitive`: recovers the input by integration with error bounded
  by kernel width times Lipschitz bound.

We use this to smooth velocity inputs of a scene.
`Film` gives a pair of fields, both vacuum and with controlled
spatial jets, tracking the predictions where applicable.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set Filter
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale]

/-! ## Kernel estimates -/

/-- A kernel width; smaller than macro times. -/
structure Fine (h : 𝓡) : Prop where
  pos : 0 < h
  small : ‖h‖ < 1

lemma jet_stepDot' (x : 𝓡) : JetBound {v | ‖v‖ ≤ 1} stepDot' x 1 := by
  rw [um_box_eq]
  exact (jetNorm_stepDot x).cd (by simp)

lemma silent {x : 𝓡} (hx : x ∉ Icc (0 : 𝓡) 1) :
    stepDot x = 0 ∧ stepDot' x = 0 := by
  have e : stepDot =ᶠ[𝓝 x] fun _ => 0 :=
    (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun _ hy =>
      stepDot_silent fun h => hy (Ioo_subset_Icc_self h)
  exact ⟨e.self_of_nhds, (dirDerivWithin_congr_near e _).trans (dirDerivWithin_const ..)⟩

lemma Fine.one {h : 𝓡} (d : Fine h) : h < 1 :=
  col_lt zero_le_one (d.small.trans_eq norm_one.symm)

variable [p : Params]

/-- Smoothing of values, not derivative. -/
def bell (h t s : 𝓡) := (slot h)⁻¹ * stepDot (phase h t s)

lemma norm_slot (h : 𝓡) : ‖slot h‖ = ‖h‖ := by rw [slot, norm_mul, times_length, mul_one]

namespace Fine

variable {h t s : 𝓡} (d : Fine h)
include d

lemma slot_pos : 0 < slot h := mul_pos d.pos (sub_pos.mpr approach_pack)

lemma left (ht : t ∈ times) : phase h t tApproach ≤ 0 := by
  have hl := mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr d.one.le)
  rw [phase, inset, div_le_iff₀ d.slot_pos, zero_mul, sub_nonpos, ← sub_le_iff_le_add,
    ← one_sub_mul]
  exact hl

lemma right (ht : t ∈ times) : 1 ≤ phase h t tPack := by
  rw [phase, le_div_iff₀ d.slot_pos, one_mul, le_sub_iff_add_le, slot,
    inset, mul_sub, add_left_comm, sub_add_cancel, ← le_sub_iff_add_le, ← one_sub_mul]
  exact mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr d.one.le)

lemma edge (ht : t ∈ times) : bell h t tApproach = 0 ∧ bell h t tPack = 0 :=
  ⟨mul_eq_zero_of_right _ (stepDot_silent fun w => (d.left ht).not_gt w.1),
   mul_eq_zero_of_right _ (stepDot_silent fun w => (d.right ht).not_gt w.2)⟩

lemma far (ht : t ∈ times) (hs : ‖h‖ < ‖s - t‖) :
    bell h t s = 0 ∧ weight h t s = 0 := by
  suffices phase h t s ∉ Icc (0 : 𝓡) 1 from
    ⟨mul_eq_zero_of_right _ (silent this).1, mul_eq_zero_of_right _ (silent this).2⟩
  intro hp
  have he : inset h t - t = h * (tApproach - t) := by
    rw [inset, one_sub_mul, mul_sub]; abel
  have hw := col_unit_le hp
  unfold phase at hw
  apply hs.not_ge
  rw [← sub_add_sub_cancel s (inset h t) t, he]
  trop [hw, times_diff approach_mem_times ht, norm_slot h, norm_pos_iff.mpr d.slot_pos.ne']

end Fine

section Estimates

variable (h : 𝓡)

lemma regular_phase : Regular (Function.uncurry (phase h)) := by
  unfold Function.uncurry phase inset
  simp only [div_eq_mul_inv]
  fun_prop

lemma regular_bell : Regular (Function.uncurry (bell h)) :=
  (.const _ : RegularOn ..).mul (regular_stepDot.after (regular_phase h))

lemma regular_weight : Regular (Function.uncurry (weight h)) :=
  (.const _ : RegularOn ..).mul ((regular_stepDot.gcd _).after (regular_phase h))

lemma ni_bell (t : 𝓡) (S : Set 𝓡) : NearlyInternalOn (bell h t) S :=
  (regular_bell h).ni.onSet.holdLeft (mem_univ t)

lemma ni_weight (t : 𝓡) (S : Set 𝓡) : NearlyInternalOn (weight h t) S :=
  (regular_weight h).ni.onSet.holdLeft (mem_univ t)

private lemma read {g : 𝓡 → 𝓡} (hg : Regular g) (t s : 𝓡) :
    HasDerivAt (fun u => g (phase h t u))
      ((slot h)⁻¹ * dirDerivWithin univ (1 : 𝓡) g (phase h t s)) s := by
  have hp : HasDerivAt (phase h t) (slot h)⁻¹ s := by
    simpa only [one_div] using! ((hasDerivAt_id' s).sub_const _).div_const _
  rw [mul_comm]
  exact (hasDerivAt_dirDerivWithin hg.atPoint.diff).comp s hp

lemma derive (t s : 𝓡) : HasDerivAt (bell h t) (-weight h t s) s := by
  unfold weight
  rw [neg_mul, neg_neg, sq, mul_assoc]
  exact (read h regular_stepDot t s).const_mul _

lemma vary (t s : 𝓡) :
    HasDerivAt (fun u => bell h u s) ((1 - h) * weight h t s) t := by
  have hp : HasDerivAt (fun u => phase h u s) ((-(1 - h)) / slot h) t :=
    (((hasDerivAt_const_mul _).add_const _).const_sub s).div_const _
  have hb := hasDerivAt_dirDerivWithin (regular_stepDot.atPoint (x := phase h t s)).diff
  refine ((hb.comp t hp).const_mul (slot h)⁻¹).congr_deriv ?_
  change (slot h)⁻¹ * (stepDot' (phase h t s) * _) = _
  unfold weight; ring

lemma norm_bell (t s : 𝓡) : ‖bell h t s‖ ≤ ‖h‖⁻¹ := by
  unfold bell
  trop [norm_slot h, (jetNorm_stepDot (phase h t s)).norm]

lemma norm_weight (t s : 𝓡) : ‖weight h t s‖ ≤ ‖h‖⁻¹ ^ 2 := by
  unfold weight
  trop [norm_slot h, (jet_stepDot' (phase h t s)).norm]

variable {h}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma mass (d : Fine h) {t : 𝓡} (ht : t ∈ times) (v : E) :
    intervalIntegral tApproach tPack (fun s => bell h t s • v) = v := by
  have hn : NearlyInternalOn (fun s => cstep (phase h t s) • v) (uIcc tApproach tPack) :=
    ((regular_phase h).ni.onSet.holdLeft (mem_univ t)).cstep.smul (.const _)
  rw [intervalIntegral_eq_sub hn, cstep_zero_of_nonpos (d.left ht), cstep_one_of_one_le (d.right ht),
    zero_smul, one_smul, sub_zero]
  intro s _
  exact ((read h regular_cstep t s).smul_const v).hasDerivWithinAt

lemma reproduce (d : Fine h) {t : 𝓡} (ht : t ∈ times) (u v : E) :
    blur h (fun s => u + (s - t) • v) t = v := by
  let f (s : 𝓡) := u + (s - t) • v
  have nf : NearlyInternalOn f (uIcc tApproach tPack) :=
    (NearlyInternalOn.const _).add ((NearlyInternalOn.id.sub (.const _)).smul (.const _))
  have df (s) : HasDerivWithinAt f v (uIcc tApproach tPack) s := by
    simpa only [one_smul] using!
      ((((hasDerivAt_id' s).sub_const t).smul_const v).const_add u).hasDerivWithinAt
  have ibp := intervalIntegral_parts (ni_bell h t _) (ni_weight h t _).neg nf (.const v)
    (fun s _ => (derive h t s).hasDerivWithinAt) (fun s _ => df s)
  rw [mass d ht, (d.edge ht).1, (d.edge ht).2] at ibp
  simpa only [zero_smul, sub_zero, neg_smul, intervalIntegral_neg ((ni_weight h t _).smul nf),
    zero_sub, neg_neg] using! ibp.symm

variable {f g : 𝓡 → E}

lemma blur_sub (hf : NearlyInternalOn f times) (hg : NearlyInternalOn g times) (h t : 𝓡) :
    blur h (f - g) t = blur h f t - blur h g t := by
  rw [← times_eq] at hf hg
  unfold blur
  rw [← intervalIntegral_sub ((ni_weight h t _).smul hf) ((ni_weight h t _).smul hg)]
  simp only [Pi.sub_apply, smul_sub]

lemma blur_clm {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 E]
    (hf : NearlyInternalOn f times) (L : E →L[𝓡] Y) (h t : 𝓡) :
    blur h (fun s => L (f s)) t = L (blur h f t) := by
  rw [← times_eq] at hf
  unfold blur
  rw [← intervalIntegral_clm ((ni_weight h t _).smul hf)]
  simp only [map_smul]

/-- After integration the kernel becomes a difference of two bells,
with a correction factor from the inset. -/
lemma intervalIntegral_blur (hf : NearlyInternalOn f times) (h s t : 𝓡) :
    (1 - h) • intervalIntegral s t (blur h f) =
      intervalIntegral tApproach tPack (fun r => bell h t r • f r) -
      intervalIntegral tApproach tPack (fun r => bell h s r • f r) := by
  rw [← times_eq] at hf
  have n : NearlyInternalOn (fun q => weight h q.1 q.2 • f q.2)
      (uIcc s t ×ˢ uIcc tApproach tPack) :=
    (regular_weight h).ni.onSet.smul hf.liftRight
  have l : NearlyInternalOn (fun r => intervalIntegral s t fun u => weight h u r • f r)
      (uIcc tApproach tPack) :=
    NearlyInternalOn.intervalIntegral_const n.swapPair
  rw [← intervalIntegral_sub ((ni_bell h _ _).smul hf) ((ni_bell h _ _).smul hf)]
  unfold blur
  rw [intervalIntegral_swap n, ← intervalIntegral_smul l]
  apply intervalIntegral_congr
  intro r hr
  have nb : NearlyInternalOn (fun u => bell h u r • f r) (uIcc s t) :=
    ((regular_bell h).ni.onSet.holdRight hr).smul (.const _)
  dsimp only
  rw [← intervalIntegral_smul (n.holdRight hr)]
  apply intervalIntegral_eq_sub nb
  intro u _
  rw [← mul_smul]
  exact ((vary h u r).smul_const _).hasDerivWithinAt

namespace Fine

section

variable {s t : 𝓡} {M : ℝ}

/-- Error near an affine germ, by affine reproduction and locality. -/
lemma approx (d : Fine h) (hf : NearlyInternalOn f times) (ht : t ∈ times) (hm : 0 ≤ M) (v : E)
    (ha : ∀ r ∈ times, ‖r - t‖ ≤ ‖h‖ →
      ‖f r - f t - (r - t) • v‖ ≤ M * ‖h‖) :
    ‖blur h f t - v‖ ≤ M := by
  have na : NearlyInternalOn (fun r => f t + (r - t) • v) times :=
    (NearlyInternalOn.const _).add ((NearlyInternalOn.id.sub (.const _)).smul (.const _))
  rw [← reproduce d ht (f t) v, ← blur_sub hf na]
  apply norm_intervalIntegral_le_of_center _ t
  · intro r hr
    simp only [Pi.sub_apply, ← sub_sub]
    rcases le_or_gt ‖r - t‖ ‖h‖ with hw | hw
    · rw [times_eq] at hr
      trop [ha r hr hw, hw, hm, norm_weight h t r]
    · simpa [(d.far ht hw).2]
  · rw [times_eq]
    exact (ni_weight h t _).smul (hf.sub na)

/-- A Lipschitz bound transfers to a velocity bound. -/
lemma norm_blur (d : Fine h) (hf : NearlyInternalOn f times) (ht : t ∈ times) (hm : 0 ≤ M)
    (ha : ∀ r ∈ times, ‖f r - f t‖ ≤ M * ‖r - t‖) :
    ‖blur h f t‖ ≤ M := by
  rw [← sub_zero (blur h f t)]
  apply d.approx hf ht hm
  intro r hr hw
  rw [smul_zero, sub_zero]
  exact (ha _ hr).trans (mul_le_mul_of_nonneg_left hw hm)

/-- Recovery in primitive norm. -/
lemma primitive (d : Fine h) (hf : NearlyInternalOn f times) (hm : 0 ≤ M)
    (hl : ∀ r ∈ times, ∀ u ∈ times, ‖f u - f r‖ ≤ M * ‖u - r‖)
    (hs : s ∈ times) (ht : t ∈ times) :
    ‖intervalIntegral s t (blur h f) - (f t - f s)‖ ≤ M * ‖h‖ := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have aux (x) (hx : x ∈ times) :
      ‖intervalIntegral tApproach tPack (fun r => bell h x r • f r) - f x‖ ≤ M * ‖h‖ := by
    rw [← times_eq] at hf
    have n := ni_bell h x (uIcc tApproach tPack)
    rw [← mass d hx (f x), ← intervalIntegral_sub (n.smul hf) (n.smul (.const _))]
    apply norm_intervalIntegral_le_of_center ((n.smul hf).sub (n.smul (.const _))) x
    intro r hr
    rw [← smul_sub]
    rcases le_or_gt ‖r - x‖ ‖h‖ with hw | hw
    · rw [times_eq] at hr
      trop [hl x hx r hr, norm_bell h x r, hw, hm]
    · simpa [(d.far hx hw).1] using mul_nonneg hm (norm_nonneg _)
  have one : ‖1 - h‖ = 1 := by trop [d.small]
  rw [← one_mul ‖_ - _‖, ← one, ← norm_smul, smul_sub, intervalIntegral_blur hf,
    sub_smul, one_smul, sub_sub_eq_add_sub, add_sub_right_comm,
    sub_sub_sub_comm]
  trop [hm, aux s hs, aux t ht, hl s hs t ht, times_diff ht hs]

end

lemma jet_weight (d : Fine h) (s t : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖h‖} (fun u => weight h u s) t (‖h‖⁻¹ ^ 2) := by
  have e (u) : (s - inset h u) / slot h =
      (s - h * tApproach) / slot h + (- (1 - h) / slot h) * u := by
    unfold inset; ring
  unfold weight phase
  simp_rw [e]
  refine ((JetBound.const _).mul (JetBound.comp_affine_one _ _ (jet_stepDot' _) ?_)).mono ?_
  · intro x hx
    change ‖_‖ ≤ _
    trop [show ‖x‖ ≤ ‖h‖ from hx, d.small, norm_slot h]
  · trop [norm_slot h]

omit p in
lemma nhds_zero (d : Fine h) : {v : 𝓡 | ‖v‖ ≤ ‖h‖} ∈ nhds 0 :=
  um_box_mem_nhds (norm_pos_iff.mpr d.pos.ne')

lemma regular_blur (d : Fine h) (hf : NearlyInternalOn f times) : Regular (blur h f) := by
  rw [← times_eq] at hf
  obtain ⟨M, hb⟩ := hf.interval_bounded
  refine (regularOn_intervalIntegral_cjet (S := univ)
    (f := fun t s => weight h t s • f s) ?_ ?_ d.nhds_zero
    .univ (fun s hs t _ =>
      (d.jet_weight s t).smul ((JetBound.const _).mono (hb _ hs)))).1
  · exact (regular_weight h).ni.onSet.smul hf.liftRight
  · exact fun _ _ => ((regular_weight h).after (.prod .id (.const _))).smul (.const _)

end Fine

end Estimates

/-! ## Specialization to the windows -/

section Windows

variable [FarApart]

lemma nearby {s : Stops} {i : Bool} {t r : 𝓡} (ht : t ∈ (win s i).span)
    (hr : ‖r - t‖ < ‖guardTime‖) : r ∈ buffer s i := by
  have ⟨lo, hi⟩ := abs_sub_le_iff.mp (col_abs_lt guard_pos.le hr).le
  rw [span] at ht
  exact ⟨(sub_le_sub ht.1 le_rfl).trans (sub_le_comm.mp hi),
    (sub_le_iff_le_add'.mp lo).trans (add_le_add ht.2 le_rfl)⟩

lemma nearby_of_small {s : Stops} {i : Bool} {t r : 𝓡} (ht : t ∈ (win s i).span)
    (hr : ‖r - t‖ ≤ V (-100)) : r ∈ buffer s i :=
  nearby ht (hr.trans_lt (by trop []))

variable [Capacity]

lemma Works.fine {e : Scene} {l : Lease} {ε : ℝ} {g : Lamp}
    (hg : Works e l ε g) : Fine g.h :=
  ⟨hg.h_pos, by trop [hg.h_bound]⟩

end Windows

/-! ## Producing smooth fields -/

/-! ### The piecewise prediction -/
section Predict

lemma to_preTime : Icc tApproach tTurn ⊆ preTime :=
  Icc_subset_Icc load_lt_approach.le le_rfl
lemma to_swTime : Icc tTurn tPack ⊆ swTime :=
  Icc_subset_Icc le_rfl watch.pack_back.le

section
variable [Capacity]

lemma Script.predicted_right {d : Script} {t : 𝓡} (ht : tTurn ≤ t) :
    d.predicted t = (stream d.wave + d.breeze) t :=
  funext fun _ => ite_eq_right ht.not_gt

lemma Script.Sound.predicted_left {d : Script} (h : d.Sound) {t : 𝓡} (ht : t ≤ tTurn) :
    EqOn (d.predicted t) (stream d.wave t) room := by
  intro x hx
  rcases ht.lt_or_eq with ht | rfl
  · exact ite_eq_left ht
  · rw [Script.predicted_right le_rfl, Pi.add_apply, Pi.add_apply, h.join _ hx, add_zero]

end

variable [FarApart]

lemma buffer_right (s : Stops) (i : Bool) : buffer s i ⊆ Icc tTurn tPack :=
  fun _ ht => ⟨(scan_inner (buffer_scan s i ht)).1, (buffer_times s i ht).2⟩

lemma buffer_swTime (s : Stops) (i : Bool) : buffer s i ⊆ swTime :=
  (buffer_right s i).trans to_swTime

variable [Capacity] {d : Script}

private lemma Script.Sound.predict (h : d.Sound) :
    Return.Sound times (fun _ => room) (wi 0.0085) old d.predicted := by
  have hw : wi 0.0085 ≤ 1 := by trop []
  have hb : e 139 ≤ old := by trop []
  refine Return.Sound.join (b := tTurn) ?_ ?_
  · exact (h.sweep.sound_pre.mono to_preTime (fun _ _ => room_swBall) hw hb).congr
      (fun _ ht => h.predicted_left ht.2) (fun _ _ => isOpen_room)
  · exact (h.sweep.sound_sw.mono to_swTime (fun _ _ => room_swBall) hw hb).congr
      (fun _ ht x _ => congrFun (Script.predicted_right ht.1) x)
      (fun _ _ => isOpen_room)

lemma Script.Sound.joint (h : d.Sound) : Joint times room d.predicted := h.predict.ni

lemma Scene.joint_model {e : Scene} (h : e.toScript.Sound)
    (hx : RegularOn (Function.uncurry e.extra) (buffer e.stops true ×ˢ room)) (i : Bool) :
    Joint (buffer e.stops i) room e.model := by
  have n : Joint (buffer e.stops i) room (stream e.wave) := by
    have k := prod_mono (buffer_swTime e.stops i) room_swBall
    apply ((h.sweep.sound_sw.ni.mono k).sub (h.breeze.ni.mono k)).congr
    exact fun _ _ => (add_sub_cancel_right ..).symm
  exact n.ni.add (hx.ni.mono (prod_mono (buffer_full e.stops i) Subset.rfl))

lemma Script.Sound.skin (h : d.Sound) {t} (ht : t ∈ times) :
    Skin room room (d.predicted t) old :=
  ⟨h.predict.reg _ ht, fun _ hx => (h.predict.jet _ ht _ hx).mono_set
    fun _ hv => mem_closedBall_zero_iff.mpr hv⟩

end Predict

/-! ### Spray a pool

The result is globally smooth; exact smoothed vacuum on the inner room.
-/

variable [FarApart]

lemma retract_room :
    ∃ r : AsymptoticVector3 → AsymptoticVector3, Regular r ∧ (∀ x, r x ∈ room) ∧ EqOn r id inner := by
  obtain ⟨χ, h⟩ := exists_ballMask (0 : AsymptoticVector3) (show 0 < wi 0.0085 from Real.exp_pos _)
  refine ⟨fun x => χ x • x, h.reg.smul .id, fun x => ?_, fun x hx => ?_⟩
  · change ‖χ x • x‖ ≤ _
    by_cases hh : χ x = 0
    · rw [hh, zero_smul, norm_zero]; exact Real.exp_nonneg _
    · trop [h.size hh, h.cost x]
  · dsimp only [id_eq]
    rw [h.one (lt_of_le_of_lt hx (by trop [])), one_smul]

private lemma k_room : ∃ K : Set AsymptoticVector3, KSet K ∧ inner ⊆ K ∧ K ⊆ room := by
  unfold inner room
  rw [um_box_eq, um_box_eq]
  obtain ⟨K, hk, hi, hr⟩ := exists_kSet_between_balls (0 : AsymptoticVector3)
    (show wi 0.009 < wi 0.0085 by trop [])
  exact ⟨K, hk, hi, hr.trans Metric.ball_subset_closedBall⟩

section Pool
omit [FarApart]

lemma Pool.skin {P} (h : Pool P) {t} (ht : t ∈ times) :
    Skin room room (P t) old :=
  ⟨h.reg _ ht, h.jet _ ht⟩

def softened (h : 𝓡) (P : Field) : Field :=
  fun t x => blur h (fun s => P s x) t

variable {P} (hp : Pool P) {h : 𝓡} (d : Fine h)
include hp

lemma Pool.joint : Joint times room P := hp.ni

include d

lemma reg_softened :
    RegularOn (Function.uncurry (softened h P)) (univ ×ˢ room) := by
  let S := (univ : Set 𝓡) ×ˢ room
  let B := {v : 𝓡 | ‖v‖ ≤ ‖h‖}
  have fs : Fits S (B ×ˢ room) :=
    fits (prod_mem_nhds d.nhds_zero room_nhds)
      (JetThick.univ.prod thick_room)
  let g (s) (p : 𝓡 × AsymptoticVector3) := weight h p.1 s • P s p.2
  have ng : Joint times S g :=
    ((regular_weight h).ni.after (f := fun x : 𝓡 × 𝓡 × AsymptoticVector3 => (x.2.1, x.1))
      (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)).smul
      (hp.joint.app (U := times ×ˢ S) NearlyInternalOn.id.fst
        NearlyInternalOn.id.snd.snd fun _ w => ⟨w.1, w.2.2⟩)
  have sg (s) (hs : s ∈ times) : Skin S (B ×ˢ room) (g s) (‖h‖⁻¹ ^ 2 * old) :=
    have w : Skin univ B (fun t => weight h t s) (‖h‖⁻¹ ^ 2) :=
      ⟨(regular_weight h).after (f := fun t => (t, s)) (.prod .id (.const s)),
       fun t _ => d.jet_weight s t⟩
    have l := w.linear (S := S) (P := B ×ˢ room)
      (ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3) (fun _ x => x.1) (fun _ x => x.1)
    have r := (hp.skin hs).linear (S := S) (P := B ×ˢ room)
      (ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3) (fun _ x => x.2) (fun _ x => x.2)
    l.smul r
  exact (ng.skin_intervalIntegral fs (times_sub approach_mem_times pack_mem_times)
    (fun s hs => sg s (times_sub approach_mem_times pack_mem_times hs))).reg

lemma soften_vacuum {t} (ht : t ∈ times) :
    Skin room room (softened h P t) old ∧ ∀ x ∈ room,
      (jacobianWithin univ (softened h P t) x).IsSymm ∧
        (jacobianWithin univ (softened h P t) x).trace = 0 := by
  let I := uIcc tApproach tPack
  have hi : I ⊆ times := times_sub approach_mem_times pack_mem_times
  let g (s) (x) := weight h t s • P s x
  have n : Joint I room g :=
    (ni_weight h t I).liftLeft.smul (hp.joint.mono hi Subset.rfl).ni
  have sg (s) (hs : s ∈ I) : Skin room room (g s) (‖h‖⁻¹ ^ 2 * old) :=
    ((Skin.const _).mono (norm_weight h t s)).smul (hp.skin (hi hs))
  constructor
  · exact (n.integrate fits_room sg).1.interp isOpen_room thick_room.step
      (fun x hx => d.norm_blur (hp.joint.curve hx) ht (Real.exp_nonneg _)
        fun _ hr => hp.lip _ ht _ hr _ hx)
  intro x hx
  have k : jacobianWithin univ (softened h P t) x = _ := n.jac_intervalIntegral fits_room sg hx
  have j := (n.jac fits_room sg).curve hx
  rw [k, trace_intervalIntegral j]
  constructor
  · unfold Matrix.IsSymm
    rw [transpose_intervalIntegral j]
    refine intervalIntegral_congr fun s hs => ?_
    dsimp only [g]
    rw [jacobianWithin_smul_left, Matrix.transpose_smul, hp.symm _ (hi hs) _ hx]
  · refine intervalIntegral_eq_zero_of_uIcc fun s hs => ?_
    dsimp only [g]
    rw [jacobianWithin_smul_left, Matrix.trace_smul, hp.div _ (hi hs) _ hx, smul_zero]

end Pool

/-- A smooth field given by blurred velocity data on the zone. -/
structure Sprayed (h : 𝓡) (P v : Field) : Prop where
  pool : Pool P
  fine : Fine h
  reg : Regular (Function.uncurry v)
  link : ∀ t ∈ times, EqOn (v t) (wind (softened h P) t) zone

lemma Pool.spray {P} (hp : Pool P) {h : 𝓡} (d : Fine h) : ∃ v, Sprayed h P v := by
  obtain ⟨r, hr, hm, hi⟩ := retract_room
  let g (p : 𝓡 × AsymptoticVector3) := (p.1, r (out p.2))
  have rg : Regular g := RegularOn.id.fst.prod (hr.after (regular_out.after RegularOn.id.snd))
  have reg := (reg_softened hp d).comp rg (fun _ _ => ⟨trivial, hm _⟩)
  refine ⟨(fun t y => axes *ᵥ softened h P t (r (out y))), hp, d,
    (RegularOn.const axes).mulVec reg, ?_⟩
  intro t _ y hy
  unfold wind
  dsimp only
  rw [hi hy]
  rfl

namespace Sprayed

variable {h : 𝓡} {P v} (hv : Sprayed h P v) {t : 𝓡}
include hv

omit [FarApart] in
lemma link_loc (ht : t ∈ times) {x} (hx : x ∈ inner) :
    v t (loc x) = axes *ᵥ blur h (fun s => P s x) t := by
  rw [hv.link _ ht (loc_zone hx), wind, out_loc]
  rfl

lemma skin (ht : t ∈ times) : Skin zone inner (v t) old :=
  let hh := (soften_vacuum hv.pool hv.fine ht).1
  hh.wind.congr isOpen_zone (hv.link _ ht)

lemma vacuum (ht : t ∈ times) {y} (hy : y ∈ zone) :
    (jacobianWithin univ (v t) y).IsSymm ∧ (jacobianWithin univ (v t) y).trace = 0 := by
  have hx := inner_room hy
  have ⟨hg, hi⟩ := soften_vacuum hv.pool hv.fine ht
  rw [jacobianWithin_congr (Filter.mem_of_superset (isOpen_zone.mem_nhds hy) (hv.link _ ht)),
    jacobianWithin_wind (hg.jet _ hx).reg]
  obtain ⟨s, d⟩ := hi _ hx
  constructor
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, s, mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, axes_ortho, one_mul, d]

lemma primitive {u} (ht : t ∈ times) (hu : u ∈ times) {y} (hy : y ∈ zone) :
    ‖intervalIntegral t u (fun s => v s y) - (wind P u y - wind P t y)‖ ≤ old * ‖h‖ := by
  let f := fun s => P s (out y)
  have hx := inner_room hy
  have hf : NearlyInternalOn f times := hv.pool.joint.curve hx
  have he : EqOn (fun s => v s y) (fun s => axes *ᵥ blur h f s) (uIcc t u) :=
    fun _ hs => hv.link _ (times_sub ht hu hs) hy
  rw [intervalIntegral_congr he, intervalIntegral_const_mulVec (hv.fine.regular_blur hf).ni.onSet,
    wind, wind, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, norm_axes_mulVec]
  exact hv.fine.primitive hf (Real.exp_nonneg _)
    (fun _ hr _ hs => hv.pool.lip _ hr _ hs _ hx) ht hu

end Sprayed

/-! ### Pick width to meet model targets -/

/-- For slots at enough distance from the ends of an agreement range,
the velocity of a sufficiently fine blur itself achieves the
accuracy budget. (When using the whole range this includes
both endpoints as well.) -/
private lemma Agrees.spray {I : Set 𝓡} {P g} {M : ℝ} (hp : Pool P)
    (hk : KSet I) (hc : I.OrdConnected) (hm : 0 < M)
    (hg : Joint I room g) (ha : Agrees I P g M) :
    ∀ᶠ h in 𝓝 (0 : 𝓡), ∀ {v}, Sprayed h P v →
      ∀ t ∈ times, (∀ u ∈ times, ‖u - t‖ ≤ ‖h‖ → u ∈ I) → ∀ y ∈ zone,
        ‖v t y - wind g t y‖ ≤ M := by
  obtain ⟨K, hK, hi, hr⟩ := k_room
  obtain ⟨δ, hd, hu⟩ := hg.ni.kuniform (hk.prod hK) (prod_mono Subset.rfl hr) hm
  filter_upwards [Metric.ball_mem_nhds 0 hd] with h hh v hv t ht hI y hy
  have ti := hI t ht (by simp)
  rw [hv.link _ ht hy, wind, wind, ← Matrix.mulVec_sub, norm_axes_mulVec]
  have hx := inner_room hy
  apply hv.fine.approx (hp.joint.curve hx) ht hm.le
  intro r tr hw
  have ri := hI r tr hw
  have n := (hg.curve hx).mono (hc.uIcc_subset ti ri)
  have hci := ha t ti r ri _ hx
  let x := out y
  have step (s) (hs : s ∈ uIcc t r) : ‖g s x - g t x‖ ≤ M := by
    have hs' : ‖s - t‖ < δ := lt_of_le_of_lt
      (col_step hs)
      (hw.trans_lt (mem_ball_zero_iff.mp hh))
    rw [← dist_eq_norm]
    refine (hu (t, x) ⟨ti, hi hy⟩ (s, x) ⟨hc.uIcc_subset ti ri hs, hx⟩ ?_).le
    simpa [Prod.dist_eq, dist_eq_norm]
  have k := norm_intervalIntegral_le (n.sub (.const (g t x))) step
  rw [intervalIntegral_sub n (.const _), intervalIntegral_const] at k
  rw [← sub_add_sub_cancel (_ - _) (intervalIntegral t r (fun s => g s (out y))) _]
  trop [hw, hm, hci, k]

variable [Capacity]

def Script.pred (d : Script) := wind d.predicted

lemma Script.Sound.skin_pred {d} (h : Script.Sound d) {t} (ht : t ∈ times) :
    Skin zone inner (d.pred t) old :=
  (h.skin ht).wind

lemma Script.Sound.joint_pred {d} (h : Script.Sound d) : Joint times zone d.pred :=
  h.joint.wind

/-- Common-width pair of smooth fields realizing a scene, including
both comparisons at the **velocity** level. -/
structure Film (e : Scene) where
  sound : e.Sound
  h : 𝓡
  v : Field
  dv : Field
  vel : Sprayed h e.U v
  variation : Sprayed h e.variation dv
  forecast : ∀ t ∈ times, ∀ y ∈ zone, ‖v t y - e.pred t y‖ ≤ V (-0.93)
  model : ∀ i, ∀ t ∈ (win e.stops i).span, ∀ y ∈ zone,
    ‖v t y - wind e.model t y‖ ≤ exp (-1.005 * gain i)

lemma Scene.Sound.film {e} (he : Scene.Sound e) {M} (hm : 0 < M) :
    ∃ f : Film e, ‖f.h‖ ≤ M := by
  have hf := he.tracking.spray he.pool kSet_Icc ordConnected_Icc
    (Real.exp_pos _) he.toSound.joint
  have hm' (i) := (he.agrees i).spray he.pool kSet_Icc ordConnected_Icc
    (Real.exp_pos _) (Scene.joint_model he.toSound he.extra_reg i)
  have b : ∀ᶠ h : 𝓡 in 𝓝 0, ‖h‖ < min M (V (-100)) := by
    exact (Metric.eventually_nhds_iff).mpr
      ⟨_, lt_min hm (Real.exp_pos _), fun _ hh => by simpa using hh⟩
  obtain ⟨h, hp, hb, hf, hw⟩ := ((frequently_gt_nhds (0 : 𝓡)).and_eventually
    (b.and (hf.and (eventually_all.mpr hm')))).exists
  rw [lt_min_iff] at hb
  have d : Fine h := ⟨hp, hb.2.trans (by trop [])⟩
  obtain ⟨v, hv⟩ := he.pool.spray d
  obtain ⟨dv, hdv⟩ := he.pool_variation.spray d
  exact ⟨⟨he, h, v, dv, hv, hdv, (fun t ht => hf hv t ht fun _ hu _ => hu),
    (fun i t ht => hw i hv t (span_times _ _ ht)
      (fun _ _ hr => nearby_of_small ht (hr.trans hb.2.le)))⟩, hb.1.le⟩

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
