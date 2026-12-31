module

public import Mathlib.Tactic.IrreducibleDef
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Request.UniquenessOfFlow
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Flow.Regularity
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Tiny steps

We use a local map `step` for trajectories staying within an
ultrametric ball. This is a small regime: the velocity amplitude
is strictly less than the spatial radius. Besides near internality
and spatial CJet control, this tracks external Disc parameters
(such as diagnosed fields in Paper II CW).

Main results: trajectories and uniqueness (`Tiny.Good.traj`,
`unique`), geometry (`step_jet`, `det_step`) and dependence
(`step_ni_param`, `regular_joint`, `lip_step`, `Tiny.disc_step`).

Two uses for harmonic synthesis:

* Small velocity suffices as input: `Fuel.request`.
* Sensitivity of outputs: `Works.lip` and `Works.disc`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Flow OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Small-field Picard iteration

This part handles Picard convergence, uniqueness, dependence,
and near internality. Although the intended time interval is the
unit interval, it is convenient also to have a global variant for
velocities supported in that time interval. The integral estimates
are the same.
-/

namespace HarmonicTransfer.Asymptotic.CW.Tiny

open Function Metric Set Filter
open scoped FastCol Topology

variable [Scale]

abbrev Wind := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Smallness hypotheses. The spatial domain `U` has room `r` everywhere;
the time interval `I` can be arbitrary, with motion confined in time to [0,1]. -/
structure Good (I : Set 𝓡) (U : Set AsymptoticVector3) (r A : ℝ) (v : Wind) : Prop where
  nonneg : 0 ≤ A
  small : A < r
  stable {x y} : x ∈ U → ‖y - x‖ < r → y ∈ U
  interval : I.OrdConnected
  time {t} : t ∈ I → t ∉ Icc 0 1 → ∀ x ∈ U, v t x = 0
  ni : NearlyInternalOn (uncurry v) (I ×ˢ U)
  reg (t) (ht : t ∈ I) : RegularOn (v t) U
  jet (t) (ht : t ∈ I) (x) (hx : x ∈ U) : JetBound (closedBall 0 r) (v t) x A

def picard (v : Wind) (s : 𝓡) (x : AsymptoticVector3) : ℕ → 𝓡 → AsymptoticVector3
  | 0, _ => x
  | n+1, t => x + intervalIntegral s t fun u => v u (picard v s x n u)

omit [Scale] in
/-- Two-time map computed by Picard iteration. -/
irreducible_def step (lemma := step_eq) (v : Wind)
  (s t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  limUnder atTop fun n => picard v s x n t

theorem norm_intervalIntegral {s t : 𝓡} {f : 𝓡 → AsymptoticVector3} {d : ℝ}
    (hf : NearlyInternalOn f (uIcc s t))
    (hs : ∀ u ∈ uIcc s t, u ∉ Icc (0 : 𝓡) 1 → f u = 0)
    (hd : ∀ u ∈ uIcc s t, ‖f u‖ ≤ d) :
    ‖intervalIntegral s t f‖ ≤ d := by
  refine norm_intervalIntegral_le_of_center hf 0 fun u hu => le_trans ?_ (hd u hu)
  by_cases h : u ∈ Icc (0 : 𝓡) 1
  · rw [sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (col_unit_le h)
  · rw [hs u hu h, norm_zero, mul_zero]

namespace Good

variable {I : Set 𝓡} {U : Set AsymptoticVector3}
  {r A : ℝ} {v : Wind} {s t : 𝓡} {x : AsymptoticVector3}
variable (hv : Good I U r A v)
include hv

theorem pos : 0 < r := hv.nonneg.trans_lt hv.small
theorem rate_nonneg : 0 ≤ A / r := div_nonneg hv.nonneg hv.pos.le
theorem rate_small : A / r < 1 := (div_lt_one hv.pos).mpr hv.small

theorem isOpen : IsOpen U :=
  Metric.isOpen_iff.mpr fun _ hx => ⟨r, hv.pos, fun _ hy =>
    hv.stable hx (mem_ball_iff_norm.mp hy)⟩

theorem norm (ht : t ∈ I) (hx : x ∈ U) : ‖v t x‖ ≤ A :=
  (hv.jet t ht x hx).norm

theorem lip_v {y : AsymptoticVector3} (ht : t ∈ I) (hx : x ∈ U) (hy : y ∈ U) :
    ‖v t y - v t x‖ ≤ ‖y - x‖ * (A / r) := by
  rcases lt_or_ge ‖y - x‖ r with h | h
  · exact (hv.reg t ht).lip_of_cjet hv.isOpen
      (fun _ hz => hv.stable hx (mem_ball_iff_norm.mp (step_ball h (col_unit_le hz))))
      hv.pos (hv.jet t ht)
  · calc
      _ ≤ A := um_sub (hv.norm ht hy) (hv.norm ht hx)
      _ = r * (A / r) := (mul_div_cancel₀ _ hv.pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h hv.rate_nonneg

structure Path (I : Set 𝓡) (U : Set AsymptoticVector3) (y : 𝓡 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn y I
  maps : MapsTo y I U

omit hv in
theorem path_const (hx : x ∈ U) : Path I U (fun _ => x) :=
  ⟨.const _, fun _ _ => hx⟩

variable {y z : 𝓡 → AsymptoticVector3}

theorem along (hy : Path I U y) : NearlyInternalOn (fun u => v u (y u)) I :=
  hv.ni.comp (NearlyInternalOn.id.prod hy.ni) fun _ h => ⟨h, hy.maps h⟩

theorem norm_intervalIntegral_v (hs : s ∈ I) (ht : t ∈ I) (hy : Path I U y) :
    ‖intervalIntegral s t (fun u => v u (y u))‖ ≤ A := by
  have h := hv.interval.uIcc_subset hs ht
  exact norm_intervalIntegral ((hv.along hy).mono h)
    (fun _ hu he => hv.time (h hu) he _ (hy.maps (h hu)))
    (fun _ hu => hv.norm (h hu) (hy.maps (h hu)))

theorem intervalIntegral_sub_le (hs : s ∈ I) (ht : t ∈ I)
    (hy : Path I U y) (hz : Path I U z)
    {d : ℝ} (hd : ∀ u ∈ I, ‖y u - z u‖ ≤ d) :
    ‖intervalIntegral s t (fun u => v u (y u)) -
      intervalIntegral s t (fun u => v u (z u))‖ ≤ d * (A / r) := by
  have h := hv.interval.uIcc_subset hs ht
  have hy' := (hv.along hy).mono h
  have hz' := (hv.along hz).mono h
  rw [← intervalIntegral_sub hy' hz']
  apply norm_intervalIntegral (hy'.sub hz')
  · intro u hu he
    have hut := hv.time (h hu) he
    rw [hut _ (hy.maps (h hu)), hut _ (hz.maps (h hu)), sub_self]
  · intro u hu
    exact (hv.lip_v (h hu) (hz.maps (h hu)) (hy.maps (h hu))).trans
      (mul_le_mul_of_nonneg_right (hd _ (h hu)) hv.rate_nonneg)

theorem path_picard (hs : s ∈ I) (hx : x ∈ U) (n : ℕ) :
    Path I U (picard v s x n) := by
  induction n with
  | zero => exact path_const hx
  | succ n ih =>
    constructor
    · exact (NearlyInternalOn.const x).add ((hv.along ih).intervalIntegral_right hv.interval hs)
    · intro t ht
      apply hv.stable hx
      rw [picard, add_sub_cancel_left]
      exact (hv.norm_intervalIntegral_v hs ht ih).trans_lt hv.small

theorem picard_small (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) (n : ℕ) :
    ‖picard v s x n t - x‖ ≤ A := by
  cases n with
  | zero => simpa only [picard, sub_self, norm_zero] using hv.nonneg
  | succ n =>
    rw [picard, add_sub_cancel_left]
    exact hv.norm_intervalIntegral_v hs ht (hv.path_picard hs hx n)

theorem picard_close (hs : s ∈ I) (hx : x ∈ U) (m n : ℕ) :
    ∀ t ∈ I, ‖picard v s x (m + n) t - picard v s x n t‖ ≤ A * (A/r)^n := by
  induction n with
  | zero =>
    intro t ht
    rw [pow_zero, mul_one]
    exact hv.picard_small hs ht hx m
  | succ n ih =>
    intro t ht
    rw [Nat.add_succ, picard, picard, add_sub_add_left_eq_sub,
      pow_succ, ← mul_assoc]
    exact hv.intervalIntegral_sub_le hs ht (hv.path_picard hs hx _) (hv.path_picard hs hx _) ih

theorem rate_lim : Tendsto (fun n : ℕ => A * (A/r)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hv.rate_nonneg hv.rate_small).const_mul A

theorem limit (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    Tendsto (fun n => picard v s x n t) atTop (𝓝 (step v s t x)) ∧
      ∀ n, ‖step v s t x - picard v s x n t‖ ≤ A * (A/r)^n := by
  rw [step_eq]
  apply limit_of_le hv.rate_lim
  intro n m h
  rw [← Nat.sub_add_cancel h]
  exact hv.picard_close hs hx _ _ t ht

theorem step_small (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    ‖step v s t x - x‖ ≤ A := by
  simpa only [picard, pow_zero, mul_one] using (hv.limit hs ht hx).2 0

theorem step_mem (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    step v s t x ∈ U :=
  hv.stable hx ((hv.step_small hs ht hx).trans_lt hv.small)

theorem step_mapsTo (hs : s ∈ I) (ht : t ∈ I) : MapsTo (step v s t) U U :=
  fun _ => hv.step_mem hs ht

omit hv in
theorem step_ni_param {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    {S : Set P} {v : P → Wind} (hv : ∀ p ∈ S, Good I U r A (v p))
    (hn : NearlyInternalOn (fun p : P × 𝓡 × AsymptoticVector3 => v p.1 p.2.1 p.2.2) (S ×ˢ I ×ˢ U)) :
    NearlyInternalOn (fun p : P × 𝓡 × 𝓡 × AsymptoticVector3 => step (v p.1) p.2.1 p.2.2.1 p.2.2.2)
      (S ×ˢ I ×ˢ I ×ˢ U) := by
  let f (n : ℕ) (p : P × 𝓡 × 𝓡 × AsymptoticVector3) := picard (v p.1) p.2.1 p.2.2.2 n p.2.2.1
  refine niOn_of_tendstoUniformlyOn (F := f) ?_ ?_
  · intro n
    induction n with
    | zero => exact NearlyInternalOn.id.snd.snd.snd
    | succ n ih =>
      let g (p : (P × 𝓡 × 𝓡 × AsymptoticVector3) × 𝓡) := (p.1.1, p.1.2.1, p.2, p.1.2.2.2)
      let D := {p : (P × 𝓡 × 𝓡 × AsymptoticVector3) × 𝓡 |
        p.1 ∈ S ×ˢ I ×ˢ I ×ˢ U ∧ p.2 ∈ uIcc p.1.2.1 p.1.2.2.1}
      have hm : MapsTo g D (S ×ˢ I ×ˢ I ×ˢ U) := fun p ⟨⟨hp, hs, ht, hx⟩, hu⟩ =>
        ⟨hp, hs, (hv _ hp).interval.uIcc_subset hs ht hu, hx⟩
      refine (NearlyInternalOn.id.snd.snd.snd.add
        (NearlyInternalOn.ci (S := S ×ˢ I ×ˢ I ×ˢ U) (F := fun p u => v p.1 u (f n (g (p, u))))
          ?_ NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd.fst) :)
      refine hn.comp
        (NearlyInternalOn.id.fst.fst.prod
          (NearlyInternalOn.id.snd.prod (ih.comp (by unfold g; fun_prop) hm))) ?_
      intro p hp
      obtain ⟨hp, hs, hu, hx⟩ := hm hp
      exact ⟨hp, hu, ((hv _ hp).path_picard hs hx n).maps hu⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact fun _ _ => Eventually.of_forall fun _ _ hp => hp.1.elim
    · exact squeeze_uniformlyOn (hv _ hp₀).rate_lim fun n _ hp =>
        ((hv _ hp.1).limit hp.2.1 hp.2.2.1 hp.2.2.2).2 n

theorem step_ni :
    NearlyInternalOn (fun p : 𝓡 × 𝓡 × AsymptoticVector3 => step v p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ U) :=
  (step_ni_param (v := fun _ : 𝓡 => v) (S := univ) (fun _ _ => hv)
    (hv.ni.comp NearlyInternalOn.id.snd fun _ hp => hp.2)).comp
    ((NearlyInternalOn.const 0).prod .id) fun _ hp => ⟨trivial, hp⟩

theorem path_step (hs : s ∈ I) (hx : x ∈ U) : Path I U (step v s · x) where
  ni := hv.step_ni.comp ((NearlyInternalOn.const s).prod (NearlyInternalOn.id.prod (.const x)))
    fun _ h => ⟨hs, h, hx⟩
  maps := fun _ h => hv.step_mem hs h hx

theorem step_intervalIntegral (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    step v s t x = x + intervalIntegral s t (fun u => v u (step v s u x)) := by
  refine tendsto_nhds_unique ((hv.limit hs ht hx).1.comp (tendsto_add_atTop_nat 1)) ?_
  apply squeeze_norm_sub (hv.rate_lim.comp (tendsto_add_atTop_nat 1))
  intro n
  rw [comp_apply, picard, add_sub_add_left_eq_sub, comp_apply, pow_succ, ← mul_assoc]
  exact hv.intervalIntegral_sub_le hs ht (hv.path_step hs hx) (hv.path_picard hs hx n)
    (fun _ hu => (hv.limit hs hu hx).2 n)

theorem traj (hs : s ∈ I) (hx : x ∈ U) : CTraj v (step v s · x) I where
  ni := (hv.path_step hs hx).ni
  deriv _ ht :=
    ((hasDerivWithinAt_intervalIntegral hv.interval
      (hv.along (hv.path_step hs hx)) hs ht).const_add x).congr
      (fun _ hu => hv.step_intervalIntegral hs hu hx) (hv.step_intervalIntegral hs ht hx)

theorem start (hs : s ∈ I) (hx : x ∈ U) : step v s s x = x := by
  rw [hv.step_intervalIntegral hs hs hx, intervalIntegral_same, add_zero]

theorem linear (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    ‖step v s t x - x - intervalIntegral s t (fun u => v u x)‖ ≤ A * (A / r) := by
  rw [hv.step_intervalIntegral hs ht hx, add_sub_cancel_left]
  exact hv.intervalIntegral_sub_le hs ht (hv.path_step hs hx) (path_const hx)
    (fun _ hu => hv.step_small hs hu hx)

end Good

/-- Maximum principle in the small-rate regime. -/
theorem final_le {y y' : 𝓡 → AsymptoticVector3} {s t : 𝓡} {a d : ℝ}
    (hy : NearlyInternalOn y (uIcc s t)) (hn : NearlyInternalOn y' (uIcc s t))
    (hd : ∀ u ∈ uIcc s t, HasDerivWithinAt y (y' u) (uIcc s t) u)
    (hs : ∀ u ∈ uIcc s t, u ∉ Icc (0 : 𝓡) 1 → y' u = 0)
    (ha : 0 ≤ a) (ha1 : a < 1) (h0 : ‖y s‖ ≤ d)
    (hb : ∀ u ∈ uIcc s t, ‖y' u‖ ≤ max (‖y u‖ * a) d) :
    ‖y t‖ ≤ d := by
  obtain ⟨u, hu, hm⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hy
  refine (hm _ right_mem_uIcc).trans ?_
  have sub := (ordConnected_uIcc (a := s) (b := t)).uIcc_subset left_mem_uIcc hu
  have h : ‖y u‖ ≤ max (‖y u‖ * a) d := by
    refine um_stay (h0.trans (le_max_right ..)) ?_
    rw [← intervalIntegral_eq_sub_of_derivWithin ordConnected_uIcc hy hd left_mem_uIcc hu]
    exact norm_intervalIntegral (hn.mono sub) (fun z hz => hs z (sub hz)) fun z hz =>
      (hb z (sub hz)).trans (max_le_max (mul_le_mul_of_nonneg_right (hm z (sub hz)) ha) le_rfl)
  by_contra! hh
  have hp := (norm_nonneg _).trans_lt (h0.trans_lt hh)
  exact h.not_gt (max_lt (mul_lt_of_lt_one_right hp ha1) hh)

namespace Good

variable {I : Set 𝓡} {U : Set AsymptoticVector3} {r A : ℝ}
  {v w : Wind} {s t : 𝓡} {x : AsymptoticVector3}
variable (hv : Good I U r A v)
include hv

theorem compare (hw : Good I U r A w) {J : Set 𝓡}
    (hJ : J.OrdConnected) (hJI : J ⊆ I)
    {y : 𝓡 → AsymptoticVector3} (hm : MapsTo y J U) (hy : CTraj v y J)
    {d} (hd : ∀ t ∈ I, ∀ x ∈ U, ‖v t x - w t x‖ ≤ d)
    (hs : s ∈ J) (ht : t ∈ J) (hx : x ∈ U) (hdx : ‖y s - x‖ ≤ d) :
    ‖y t - step w s t x‖ ≤ d := by
  have sub := hJ.uIcc_subset hs ht
  have sub' := sub.trans hJI
  have hz := hw.path_step (hJI hs) hx
  have zt := hw.traj (hJI hs) hx
  let z u := step w s u x
  have vy : NearlyInternalOn (fun u => v u (y u)) J :=
    hv.ni.comp (NearlyInternalOn.id.prod hy.ni) fun _ hu => ⟨hJI hu, hm hu⟩
  refine final_le (y := fun u => y u - step w s u x)
    ((hy.ni.mono sub).sub (hz.ni.mono sub'))
    ((vy.mono sub).sub ((hw.along hz).mono sub')) ?_ ?_ hv.rate_nonneg hv.rate_small ?_ ?_
  · exact fun u hu =>
      ((hy.deriv u (sub hu)).mono sub).sub ((zt.deriv u (sub' hu)).mono sub')
  · intro u hu he
    rw [hv.time (sub' hu) he _ (hm (sub hu)),
      hw.time (sub' hu) he _ (hz.maps (sub' hu)), sub_self]
  · rwa [hw.start (hJI hs) hx]
  · intro u hu
    have wz := hz.maps (sub' hu)
    exact (um_triangle _ (v u (z u)) _).trans
      (max_le_max (hv.lip_v (sub' hu) wz (hm (sub hu))) (hd u (sub' hu) _ wz))

theorem unique {J : Set 𝓡} (hJ : J.OrdConnected) (hJI : J ⊆ I)
    (y : 𝓡 → AsymptoticVector3) (hm : MapsTo y J U) (hy : CTraj v y J)
    (hs : s ∈ J) (ht : t ∈ J) :
    y t = step v s t (y s) :=
  sub_eq_zero.mp (norm_le_zero_iff.mp
    (hv.compare hv hJ hJI hm hy (by intros; rw [sub_self, norm_zero]) hs ht
      (hm hs) (by rw [sub_self, norm_zero])))

theorem back (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    step v t s (step v s t x) = x :=
  (hv.unique hv.interval (Subset.rfl) _ (hv.path_step hs hx).maps (hv.traj hs hx) ht hs).symm.trans
    (hv.start hs hx)

theorem lip_step (hw : Good I U r A w)
    {d} (hd : ∀ t ∈ I, ∀ x ∈ U, ‖v t x - w t x‖ ≤ d)
    (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    ‖step v s t x - step w s t x‖ ≤ d := by
  refine hv.compare hw hv.interval Subset.rfl
    (hv.path_step hs hx).maps (hv.traj hs hx) hd hs ht hx ?_
  rw [hv.start hs hx, sub_self, norm_zero]
  exact (norm_nonneg _).trans (hd s hs x hx)

theorem step_nonexpanding {y} (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) (hy : y ∈ U) :
    ‖step v s t x - step v s t y‖ ≤ ‖x - y‖ :=
  hv.compare hv hv.interval Subset.rfl (hv.path_step hs hx).maps (hv.traj hs hx)
    (by intros; rw [sub_self, norm_zero]; exact norm_nonneg _) hs ht hy
    (by rw [hv.start hs hx])

theorem step_iso {y} (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) (hy : y ∈ U) :
    ‖step v s t x - step v s t y‖ = ‖x - y‖ := by
  apply (hv.step_nonexpanding hs ht hx hy).antisymm
  have h := hv.step_nonexpanding ht hs (hv.step_mem hs ht hx) (hv.step_mem hs ht hy)
  rwa [hv.back hs ht hx, hv.back hs ht hy] at h

end Good

end HarmonicTransfer.Asymptotic.CW.Tiny

/-!
## Analyticity of tiny steps

Picard iterates preserve bounded discs. At each iteration we need
to evaluate a disc-varying velocity on a disc-varying point; use
the diagonal disc lemma. This covers both the spatial CJet estimate
and preservation of discs in an external parameter. (External
disc preservation here is purely pointwise: no joint NI.)
-/

namespace HarmonicTransfer.Asymptotic.CW

open Function Metric Set
open scoped FastCol

variable [Scale]

section

variable {U : Set AsymptoticVector3} {r A : ℝ}

theorem region (hr : 0 < r)
    (h : ∀ {x y}, x ∈ U → ‖y - x‖ < r → y ∈ U) :
    DiscRegion 𝓡 U (closedBall 0 r) where
  nhds := closedBall_mem_nhds _ hr
  add_smul _ _ hx hv _ ht :=
    h hx (mem_ball_iff_norm.mp (step_ball_small hr (mem_closedBall_zero_iff.mp hv) ht))

theorem varying {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hu : DiscRegion 𝓡 U (closedBall 0 r))
    (hf : ∀ z, ‖z‖ < 1 → DiscMap 𝓡 U (closedBall 0 r) (f z) A)
    (hd : ∀ x ∈ U, Disc (fun z => f z x))
    {p : 𝓡 → AsymptoticVector3} (hp : Disc p) (x : AsymptoticVector3)
    (hs : ∀ z, ‖z‖ < 1 → p z ∈ U) (hb : ∀ z, ‖z‖ < 1 → ‖p z - x‖ ≤ r) :
    BDisc (fun z => f z (p z)) A := by
  apply BDisc.diag (g := fun z w => f z (p w))
  · exact fun w hw => (hd _ (hs w hw)).bdisc fun _ hz => (hf _ hz).norm_le hu (hs w hw)
  · intro z hz
    have hp' := (hp.sub (.const x)).bdisc hb
    rw [← um_box_eq] at hu hf
    have hx : x + (p 0 - x) ∈ U := by
      rw [add_sub_cancel]
      exact hs 0 (by simp)
    simpa only [add_sub_cancel] using (hf z hz).bdisc_apply hu hp' hx

end

namespace Tiny

variable {U : Set AsymptoticVector3} {I : Set 𝓡} {r A : ℝ} {s t : 𝓡} {v : Wind}

theorem Good.region (hv : Good I U r A v) : DiscRegion 𝓡 U (closedBall 0 r) :=
  CW.region hv.pos hv.stable

theorem Good.dm (hv : Good I U r A v) (ht : t ∈ I) :
    DiscMap 𝓡 U (closedBall 0 r) (v t) A :=
  .of_cjet hv.region (hv.reg t ht) (hv.jet t ht)

theorem varying_step {v : 𝓡 → Wind}
    (hv : ∀ z, ‖z‖ < 1 → Good I U r A (v z))
    (hd : ∀ t ∈ I, ∀ y ∈ U, Disc (fun z => v z t y))
    (hs : s ∈ I) (ht : t ∈ I)
    {p : 𝓡 → AsymptoticVector3} (hp : Disc p) (x : AsymptoticVector3)
    (hm : ∀ z, ‖z‖ < 1 → p z ∈ U) (hb : ∀ z, ‖z‖ < 1 → ‖p z - x‖ ≤ r) :
    BDisc (fun z => step (v z) s t (p z) - p z) A := by
  have h0 := hv 0 (by simp)
  have iter (n : ℕ) : ∀ u ∈ I, Disc (fun z => picard (v z) s (p z) n u) := by
    induction n with
    | zero => exact fun _ _ => hp
    | succ n ih =>
      intro u hu
      have sub := h0.interval.uIcc_subset hs hu
      have c := BDisc.ci (a := s) (b := u) (A := A)
        (f := fun z a => v z a (picard (v z) s (p z) n a))
      apply hp.add
      intro r' hr'
      refine (c ?_ ?_).tate hr'
      · intro a ha
        refine varying h0.region (fun z hz => (hv z hz).dm (sub ha))
          (hd a (sub ha)) (ih a (sub ha)) x ?_ ?_
        · exact fun z hz => ((hv z hz).path_picard hs (hm z hz) n).maps (sub ha)
        · intro z hz
          exact um_via (p z) (((hv z hz).picard_small hs (sub ha) (hm z hz) n).trans h0.small.le)
            (hb z hz)
      · intro z hz
        exact ((hv z hz).along ((hv z hz).path_picard hs (hm z hz) n)).mono sub
  apply BDisc.of_pointwise_limit (l := Filter.atTop)
    (F := fun n z => picard (v z) s (p z) n t - p z)
  · exact Filter.Eventually.of_forall fun n =>
      ((iter n t ht).sub hp).bdisc fun _ hz => (hv _ hz).picard_small hs ht (hm _ hz) n
  · exact fun z hz => ((hv z hz).limit hs ht (hm z hz)).1.sub_const _

theorem disc_step {v : 𝓡 → Wind}
    (hv : ∀ z, ‖z‖ < 1 → Good I U r A (v z))
    (hd : ∀ t ∈ I, ∀ y ∈ U, Disc (fun z => v z t y))
    (hs : s ∈ I) (ht : t ∈ I) {x : AsymptoticVector3} (hx : x ∈ U) :
    Disc (fun z => step (v z) s t x) := by
  have h : Disc (fun z => step (v z) s t x - x) :=
    fun _ => (varying_step hv hd hs ht (.const x) x (fun _ _ => hx)
      (fun _ hz => by rw [sub_self, norm_zero]; exact (hv _ hz).pos.le)).tate
  simpa only [sub_add_cancel] using h.add (.const x)

namespace Good

variable (hv : Good I U r A v)
include hv

theorem step_dm (hs : s ∈ I) (ht : t ∈ I) :
    DiscMap 𝓡 U (closedBall 0 r) (fun y => step v s t y - y) A := by
  intro x hx d hd
  refine varying_step (fun _ _ => hv) (fun _ _ _ _ => .const _) hs ht
    ((Disc.const x).add (.smul .id (.const d))) x
    (fun _ hz => hv.region.add_smul hx hd hz) ?_
  intro z hz
  rw [add_sub_cancel_left]
  exact um_smul_left hz.le (mem_closedBall_zero_iff.mp hd)

theorem disp_ni (hs : s ∈ I) (ht : t ∈ I) :
    NearlyInternalOn (fun y => step v s t y - y) U :=
  (hv.step_ni.comp ((NearlyInternalOn.const s).prod ((NearlyInternalOn.const t).prod .id))
    (fun _ h => ⟨hs, ht, h⟩)).sub .id

theorem step_reg (hs : s ∈ I) (ht : t ∈ I) :
    RegularOn (step v s t) U := by
  simpa only [sub_add_cancel] using
    ((hv.step_dm hs ht).regOn hv.region (hv.disp_ni hs ht)).add .id

theorem step_jet (hs : s ∈ I) (ht : t ∈ I) {x : AsymptoticVector3} (hx : x ∈ U) :
    JetBound (closedBall 0 r) (fun y => step v s t y - y) x A :=
  (hv.step_dm hs ht).cjet hv.region (hv.disp_ni hs ht) hx

end Good
end Tiny

open scoped Matrix Matrix.Norms.Elementwise

theorem ni_jacobianWithin {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {U P : Set AsymptoticVector3} {A : ℝ} {f : X → AsymptoticVector3 → AsymptoticVector3}
    (hu : DiscRegion 𝓡 U P) (hn : NearlyInternalOn (uncurry f) (S ×ˢ U))
    (hr : ∀ x ∈ S, RegularOn (f x) U)
    (hj : ∀ x ∈ S, ∀ y ∈ U, JetBound P (f x) y A) :
    NearlyInternalOn (fun p => jacobianWithin univ (f p.1) p.2) (S ×ˢ U) :=
  hn.jacobianWithin_cjet hr hu.nhds (fun _ hx _ hv _ ht => hu.add_smul hx hv ht) hj

namespace Tiny.Good

variable {U : Set AsymptoticVector3} {I : Set 𝓡}
  {r A : ℝ} {s t : 𝓡} {x : AsymptoticVector3} {v : Wind}

section

variable (hv : Good I U r A v)
include hv

theorem jac_step (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    jacobianWithin univ (step v s t) x = jacobianWithin univ (fun y => step v s t y - y) x + 1 := by
  have h := ((hv.step_reg hs ht).diff x hx).differentiableAt (hv.isOpen.mem_nhds hx)
  change _ = jacobianWithin univ (step v s t - id) x + 1
  rw [jacobianWithin_sub h differentiableAt_id, jacobianWithin_id, sub_add_cancel]

theorem norm_jac_step (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    ‖jacobianWithin univ (step v s t) x‖ ≤ 1 := by
  rw [hv.jac_step hs ht hx]
  exact um_add (((hv.step_jet hs ht hx).cjac hv.pos Subset.rfl).norm.trans hv.rate_small.le)
    norm_one.le

private theorem diff : CNIDiff v I U :=
  .of_cjet hv.ni hv.reg hv.region.nhds (fun _ hx _ hd _ ht => hv.region.add_smul hx hd ht) hv.jet

theorem ni_jac_step (hs : s ∈ I) :
    NearlyInternalOn (fun p => jacobianWithin univ (step v s p.1) p.2) (I ×ˢ U) :=
  ((ni_jacobianWithin (f := fun t y => step v s t y - y) hv.region
      ((hv.step_ni.comp ((NearlyInternalOn.const s).prod .id)
        (fun _ h => ⟨hs, h⟩)).sub NearlyInternalOn.id.snd)
      (fun _ ht => (hv.step_reg hs ht).sub .id)
      (fun _ ht _ => hv.step_jet hs ht)).add (.const 1)).congr fun _ h =>
    hv.jac_step hs h.1 h.2

end

section

variable (hv : Good univ univ r A v)
include hv

theorem clin_ni {y : 𝓡 → AsymptoticVector3} (hy : NearlyInternal y) :
    NearlyInternal (uncurry (clin v y)) := by
  have h := hv.diff.clin_ni hy
  rwa [univ_prod_univ] at h

theorem clin_stable {y : 𝓡 → AsymptoticVector3} (hy : NearlyInternal y) :
    LinStable (clin v y) s t 1 where
  nonneg := zero_le_one
  ni := (hv.clin_ni hy).mono (subset_univ _)
  linear _ _ := ⟨_, rfl⟩
  bound a _ b _ z hz := by
    rw [one_mul]
    refine final_le hz.ni ((hv.clin_ni hy).comp (.prod .id hz.ni) (mapsTo_univ _ _)) hz.deriv ?_
      hv.rate_nonneg hv.rate_small le_rfl ?_
    · intro u _ he
      show clin v y u _ = 0
      rw [clin, show v u = fun _ => 0 from funext (fun x => hv.time trivial he x trivial)]
      simp
    · intro u _
      apply le_trans _ (le_max_left ..)
      have h := ((hv.jet u trivial (y u) trivial).dirDerivWithin_ball hv.pos (z u)).norm
      rwa [dirDerivWithin, fderivWithin_univ] at h

theorem stable_step : StableFlow v s t x :=
  ⟨_, (hv.traj trivial trivial).mono (subset_univ _), hv.start trivial trivial, 1,
    hv.clin_stable (hv.traj trivial trivial).ni⟩

theorem cflow_eq : cflow v s t x = step v s t x := by
  obtain ⟨y, hy, hx, e⟩ := cflow_spec (a := s) (b := t) (v := v) (x := x)
    ⟨_, (hv.traj trivial trivial).mono (subset_univ _), hv.start trivial trivial⟩
  rw [← e, hv.unique ordConnected_uIcc (subset_univ _) y (mapsTo_univ _ _) hy
    left_mem_uIcc right_mem_uIcc, hx]

theorem regular_joint (hr : Regular (uncurry v)) :
    Regular (fun p : 𝓡 × 𝓡 × AsymptoticVector3 => step v p.1 p.2.1 p.2.2) := by
  have h := RegOn.cflow_of_stable (I := univ) (hr.mono (subset_univ _))
    hv.interval (fun _ _ _ _ _ => hv.stable_step)
  rw [univ_prod_univ, univ_prod_univ] at h
  exact h.congr fun _ _ => hv.cflow_eq.symm

end

variable (hv : Good I U r A v)
include hv

private theorem chart_step (hs : s ∈ I) : CFlowChart v (step v s) I U := by
  have base : CNIDiff (step v s) I U := by
    refine ⟨hv.step_ni.comp ((NearlyInternalOn.const s).prod .id) (fun _ h => ⟨hs, h⟩),
      fun _ ht x hx => ((hv.step_reg hs ht).diff x hx).differentiableAt (hv.isOpen.mem_nhds hx),
      fun d => ?_⟩
    simpa only [jacobianWithin_mulVec, dirDerivWithin,
      fderivWithin_univ] using (hv.ni_jac_step hs).mulVec (.const d)
  exact hv.diff.chartOn base (fun _ ht _ => hv.step_mem hs ht) hv.isOpen
    (fun _ hx => (hv.traj hs hx).deriv)

theorem det_step (hd : ∀ t ∈ I, ∀ x ∈ U, cdiv univ (v t) x = 0)
    (hs : s ∈ I) (ht : t ∈ I) (hx : x ∈ U) :
    (jacobianWithin univ (step v s t) x).det = 1 := by
  have e : step v s s =ᶠ[nhds x] id := Filter.eventually_of_mem (hv.isOpen.mem_nhds hx)
    (fun _ hy => hv.start hs hy)
  rw [(hv.chart_step hs).det_eq hv.interval hx
      (fun u hu => hd u hu _ (hv.step_mem hs hu hx)) hs ht,
    jacobianWithin_congr e, jacobianWithin_id, Matrix.det_one]

end Tiny.Good

end HarmonicTransfer.Asymptotic.CW

namespace HarmonicTransfer.Asymptotic.CW.Tiny

open Set Metric Function
open scoped FastCol

/-! ## Small velocity as input for synthesis -/

open AsymptoticSynthesis
open Real (exp)
variable [Scale]

def travel (v : Wind) : Travel where
  v := v
  f := step v 0
  b t := step v t 0

/-- Data for synthesis via small velocity. `S` controls support. -/
structure Fuel (r A : ℝ) (S : 𝓡) (v : Wind) : Prop where
  small : A < r
  reg : Regular (uncurry v)
  jet (p) : JetBound (closedBall 0 r) (uncurry v) p A
  sol (t x) : cdiv univ (v t) x = 0
  supp (t) {x} : S < clen x → v t x = 0
  silent {t} : t ∉ Ioo 0 1 → v t = 0

variable {r A : ℝ} {S : 𝓡} {v : Wind}

theorem Fuel.good (h : Fuel r A S v) : Good univ univ r A v where
  nonneg := (h.jet 0).nonneg
  small := h.small
  stable _ _ := trivial
  interval := ordConnected_univ
  time _ ht x _ := congrFun (h.silent (fun hc => ht (Ioo_subset_Icc_self hc))) x
  ni := h.reg.ni.mono (subset_univ _)
  reg t _ := h.reg.after ((RegularOn.const t).prod RegularOn.id)
  jet t _ x _ := (h.jet (t, x)).right fun v hv => by
    simpa [Prod.norm_def, mem_closedBall_zero_iff] using hv

theorem Fuel.request (h : Fuel r A S v) {a} (ha : 1 ≤ exp a) (hr : r = (exp a)⁻¹) :
    Request a S (travel v) := by
  have j := h.good.regular_joint h.reg
  have s := h.good
  exact {
    regular_f := j.after ((RegularOn.const 0).prod RegularOn.id)
    regular_b := j.after (RegularOn.id.fst.prod ((RegularOn.const 0).prod RegularOn.id.snd))
    regular_v := h.reg
    start := funext fun _ => s.start trivial trivial
    left_inv _ _ := s.back trivial trivial trivial
    right_inv _ _ := s.back trivial trivial trivial
    ode t x := hasDerivWithinAt_univ.mp ((s.traj trivial (x := x) trivial).deriv t trivial)
    sol := h.sol
    supp := h.supp
    silent := h.silent
    rate_v p := by
      have hr' : r ≤ 1 := hr.trans_le (inv_le_one_of_one_le₀ ha)
      unfold Rate
      rw [Real.exp_neg, ← hr]
      exact ((h.jet p).mono (h.small.le.trans (hr'.trans ha))).mono_set
        (fun _ => mem_closedBall_zero_iff.mpr)
    jac_f _ x := (s.norm_jac_step trivial trivial (x := x) trivial).trans ha
    jac_b _ x := (s.norm_jac_step trivial trivial (x := x) trivial).trans ha }

end HarmonicTransfer.Asymptotic.CW.Tiny

end

/-!
## Sensitivity of harmonic synthesis

* Velocity and command are Lipschitz and preserve discs (interpolate, using
  the affine estimate).
* Forward maps preserve discs of sufficiently small input variation. Work in
  material coordinates of the central velocity: the ODE becomes tiny. This
  is where global workspace control matters; using travel only inside the
  workspace would impose an extra restriction on trajectories.
-/

namespace HarmonicTransfer.AsymptoticSynthesis

open Analysis.AsymptoticField Set Function
open Real (exp exp_pos exp_le_exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

variable {a h : ℝ} {r W : 𝓡}
local notation "A" => AsymptoticSynthesis.cost * h

/-! ### Relative motion

We work at the final cost `cost`; `A` below is the playback rate. -/

section material

open Asymptotic.CW

private theorem slice {a : ℝ} {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    {t x} (hf : AsymptoticSynthesis.Rate a f (t, x)) :
    AsymptoticSynthesis.Rate a (fun y => f (t, y)) x :=
  hf.right (fun v hv => by simpa [Prod.norm_def, (exp_pos _).le] using hv)

private theorem map {a : ℝ} (ha : 0 ≤ a)
    {f : AsymptoticVector3 → AsymptoticVector3} {x}
      (hf : AsymptoticSynthesis.Rate a (fun x => f x - x) x) :
    PositiveOrderJetBound {v | ‖v‖ ≤ exp (-a)} f x {v | ‖v‖ ≤ exp a} := by
  have le := exp_le_exp.mpr (neg_le_self ha)
  simpa using (hf.map.add (PositiveOrderJetBound.id_box x (exp_pos _).le)
    (R := {v | ‖v‖ ≤ exp a}) (fun _ hu _ hv => um_add hu (le_trans hv le)))

/-- New velocity of the relative motion. -/
private noncomputable def drift (g₀ g : AsymptoticSynthesis.Piece) (t) (x) :=
  let y := g₀.f t x
  jacobianWithin univ (g₀.b t) y *ᵥ (g.v t y - g₀.v t y)

section
variable {g₀ g : AsymptoticSynthesis.Piece} {m₀ m}
  (h₀ : AsymptoticSynthesis.Success AsymptoticSynthesis.cost a h r W m₀ g₀)
    (hg : AsymptoticSynthesis.Success AsymptoticSynthesis.cost a h r W m g)
include h₀ hg

/-- Coarse spatial jet bound to get the scale: pass through the original motion,
reducing directions to pay for expansion. -/
private theorem jet_drift (ha : 0 ≤ A) (t x) :
    JetBound {v | ‖v‖ ≤ exp (-3 * A)} (drift g₀ g t) x ((exp A / exp (-A)) * exp A) := by
  let y := g₀.f t x
  have j := map ha (slice (h₀.joint_b (t, y)))
  have J : JetBound {v | ‖v‖ ≤ exp (-A)} (jacobianWithin univ (g₀.b t)) y (exp A / exp (-A)) := by
    refine JetBound.of_entry (by positivity) fun i k => ?_
    simpa only [norm_asymptoticUnitVec, one_mul] using! (j.dirDerivWithin_ball
      (exp_pos _) (asymptoticUnitVec k)).apply i
  have v := (slice (hg.rate_v (t, y))).sub_same (slice (h₀.rate_v (t, y)))
  refine (J.mulVec v).comp ((map ha (slice (h₀.joint_f (t, x)))).narrow
    (exp_pos _) (exp_le_exp.mpr (by linarith)) ?_)
  rw [← Real.exp_sub, ← Real.exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- By interpolation we get the same jets down at the scale of the small variation. -/
private theorem tiny (ha : 0 ≤ A) {D : ℝ} (hs : exp A * D < exp (-3 * A))
    (hd : ∀ t x, ‖g.v t x - g₀.v t x‖ ≤ D) :
    Tiny.Good univ univ (exp (-3 * A)) (exp A * D) (drift g₀ g) := by
  have ny := (RegularOn.id (S := (univ : Set (𝓡 × AsymptoticVector3)))).fst.prod h₀.regular_f
  have R : Regular (uncurry (drift g₀ g)) :=
    ((h₀.regular_b.jacobianWithin_slice isOpen_univ).after ny).mulVec
      ((hg.regular_v.sub h₀.regular_v).after ny)
  have rt t : Regular (drift g₀ g t) := by
    simpa only [Function.uncurry] using R.after ((RegularOn.const t).prod .id)
  refine {
    nonneg := mul_nonneg (exp_pos _).le ((norm_nonneg _).trans (hd 0 0))
    small := hs
    stable := by intros; trivial
    interval := ordConnected_univ
    time := ?_
    ni := R.ni.mono (subset_univ _)
    reg t _ := rt t
    jet := ?_
  }
  · intro t _ hn x _
    have ht : t ∉ Ioo 0 1 := fun h => hn (Ioo_subset_Icc_self h)
    simp [drift, h₀.silent ht, hg.silent ht]
  · intro t _
    refine (rt t).interp isOpen_univ Subset.rfl JetThick.univ.step
      (fun x _ => (jet_drift h₀ hg ha t x).to_closedBall) ?_
    intro x _
    exact (norm_mulVec_le ..).trans
      (mul_le_mul (h₀.jac_b ..) (hd ..) (norm_nonneg _) (exp_pos _).le)

/-- The relative motion follows the drift, hence can be identified with the tiny step. -/
private theorem in_frame {R D : ℝ} (hv : Tiny.Good univ univ R D (drift g₀ g)) (t x) :
    g₀.f t (Tiny.step (drift g₀ g) 0 t x) = g.f t x := by
  let y t := g₀.b t (g.f t x)
  have init : y 0 = x := by simp [y, hg.start, h₀.b_start]
  have tr : CTraj (drift g₀ g) y univ := by
    have ni : NearlyInternal (fun t => g.f t x) :=
      hg.regular_f.ni.after (NearlyInternalOn.id.prod (.const x))
    refine ⟨h₀.regular_b.ni.after (NearlyInternalOn.id.prod ni), fun u _ => ?_⟩
    have e : g₀.f u (y u) = g.f u x := h₀.right_inv ..
    simp only [drift, e, jacobianWithin_mulVec]
    exact (h₀.pull_path (hg.ode u x)).hasDerivWithinAt
  have e := hv.unique ordConnected_univ Subset.rfl y (mapsTo_univ ..) tr
    (mem_univ 0) (mem_univ t)
  rw [init] at e
  rw [← e]
  exact h₀.right_inv ..

end

private theorem disc_maps {g : 𝓡 → AsymptoticSynthesis.Piece} {m : 𝓡 → AsymptoticSynthesis.Travel}
    (ha : 0 ≤ A) (hg : ∀ z, ‖z‖ < 1 →
      AsymptoticSynthesis.Success AsymptoticSynthesis.cost a h r W (m z) (g z))
    (vel : ∀ t x, Disc (fun z => (g z).v t x))
    {D : ℝ} (hs : exp A * D < exp (-3 * A))
    (hd : ∀ z, ‖z‖ < 1 → ∀ t x, ‖(g z).v t x - (g 0).v t x‖ ≤ D)
    (t x) :
    Disc (fun z => (g z).f t x) := by
  have zero : ‖(0 : 𝓡)‖ < 1 := by simp
  have h₀ := hg 0 zero
  have hv z hz := tiny h₀ (hg z hz) ha hs (hd z hz)
  let y z := Tiny.step (drift (g 0) (g z)) 0 t x
  have hy : Disc y := Tiny.disc_step hv
    (fun _ _ _ _ => (Disc.const _).mulVec ((vel _ _).sub (Disc.const _)))
    trivial trivial trivial
  have close z hz : ‖y z - x‖ ≤ exp (-A) :=
    ((hv z hz).step_small trivial trivial trivial).trans
      (hs.le.trans (exp_le_exp.mpr (by linarith)))
  have rf : Regular (fun x => (g 0).f t x - x) :=
    (h₀.regular_f.after ((RegularOn.const t).prod .id)).sub .id
  have comp := hy.compose_cjet (exp_pos (-A))
    (fun z hz => by simpa using um_sub (close z hz) (close 0 zero))
    (rf.mono (subset_univ _)) (fun x _ => slice (h₀.joint_f (t, x)))
  exact (comp.add hy).congr fun z hz =>
    (sub_add_cancel _ _).trans (in_frame h₀ (hg z hz) (hv z hz) t x)

end material

/-! ### Consequences for synthesis -/

namespace Works

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]
  {S : Set J} {m : J → AsymptoticSynthesis.Travel} {g : J → AsymptoticSynthesis.Piece}

variable (p : AsymptoticSynthesis.Works AsymptoticSynthesis.cost a h r W S m g)
include p

public theorem lip {j k : J} (hj : j ∈ S) (hk : k ∈ S) {D : ℝ}
    (hd : ∀ t x, ‖(m j).v t x - (m k).v t x‖ ≤ D) (t) :
    ‖(g j).cmd t - (g k).cmd t‖ ≤ exp A * D ∧
    ∀ x, ‖(g j).v t x - (g k).v t x‖ ≤ exp A * D := by
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using
    p.affine ![1, -1] ![j, k] (D := D) (by simp [Fin.sum_univ_two])
      (by intro i; fin_cases i; exact hj; exact hk)
      (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hd) t

variable (f : AsymptoticSynthesis.Family a h r W S m)
  (j : 𝓡 → J) (hj : ∀ z, ‖z‖ < 1 → j z ∈ S)
  (hd : ∀ t x, Disc (fun z => (m (j z)).v t x))
include f hj hd

private theorem disc_vel (t) :
    Disc (fun z => (g (j z)).cmd t) ∧ ∀ x, Disc (fun z => (g (j z)).v t x) := by
  have hb (q : 𝓡 × AsymptoticVector3) : BDisc (fun z => (m (j z)).v q.1 q.2) (exp a) :=
    (hd _ _).bdisc fun z hz => ((f.request _ (hj z hz)).rate_v q).norm
  refine ⟨fun _ => BDisc.affine (g := fun z => (g (j z)).cmd t) hb (exp_pos A).le ?_,
    fun x _ => BDisc.affine (g := fun z => (g (j z)).v t x) hb (exp_pos A).le ?_⟩
  · intro n z hz w hw b _ he
    exact (p.affine w (j ∘ z) hw (fun i => hj _ (hz i)) (fun t x => he (t, x)) t).1
  · intro n z hz w hw b _ he
    exact (p.affine w (j ∘ z) hw (fun i => hj _ (hz i)) (fun t x => he (t, x)) t).2 x

public theorem disc_cmd (t) :
    Disc (fun z => (g (j z)).cmd t) :=
  (Works.disc_vel p f j hj hd t).1

public theorem disc {b : ℝ} (hb : b < exp (-10 * A))
    (hvar : ∀ z, ‖z‖ < 1 → ∀ t x, ‖(m (j z)).v t x - (m (j 0)).v t x‖ ≤ b) (t x) :
    Disc (fun z => (g (j z)).f t x) := by
  have ha := mul_nonneg (zero_le_one.trans AsymptoticSynthesis.cost_ge) (f.nonneg.trans f.budget)
  refine disc_maps ha (fun z hz => p.success _ (hj z hz))
    (fun t => (Works.disc_vel p f j hj hd t).2) ?_
    (fun z hz t => (Works.lip p (hj _ hz) (hj _ (by simp)) (hvar z hz) t).2) t x
  rw [← mul_assoc, ← Real.exp_add]
  refine (mul_lt_mul_of_pos_left hb (exp_pos _)).trans_le ?_
  rw [← Real.exp_add]
  exact exp_le_exp.mpr (by linarith)

end Works

end HarmonicTransfer.AsymptoticSynthesis

end OAI.MathematicalPhysics.NavierStokes
