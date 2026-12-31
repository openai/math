module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Heater and departure kits

Tame parabolic estimates: we can warm up an evolution over a chamber
and recover derivatives at the end, for a cost polynomial in scale
and *linear* in the high price paid on the environment.

* `Stove.Sources.boost`: let velocity prices also depend on same-order
  prices of the unknown. Apply chamber theory to pay roughly the
  independent part. Gives high velocity bounds as well, on second half.
* Passive heat: use this with velocity prices given outright, after
  normalizing.
* Active heat: pay for high Biot-Savart contribution via the dependence
  allowed in `boost`. Then *reuse* passive heat on the second half, for
  an extra passenger — thus we can heat even if velocities don't
  meet that high price throughout.
* At low order we also want a version where ambient first derivatives
  are only paid for with a lingering loss; use active heat on a late
  window.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Caps.Heater
open scoped FastVector Finance ContDiff

/-!
## Warming a solution

Including order zero where we use the flux-form Hölder estimate.
-/

namespace Stove

open Chamber

abbrev R (c : Caps) := c.V ^ (1e8 : ℝ)

structure Sources (c : Caps) : Prop where
  static (k : ℕ) : 1 ≤ k → k ≤ c.depth → Chamber.TameStatic ℂ k (R c)
  tr (k : ℕ) : 1 ≤ k → k ≤ c.depth → Chamber.TameTr (lieTwo (𝕜 := ℂ)) k (R c)
  zero : Flux.HolderLaw ((R c) ^ 4)

abbrev Span (c : Caps) (a b : ℝ) := b - a ∈ Icc (c.V ^ (-1e6 : ℝ)) 1

structure Burner (c : Caps) (ν : ℝ → ℂ) (v : ℝ → VF) (I : Set ℝ) : Prop where
  cont : ContinuousOnR ν univ
  viscosity : ∀ t, ‖(c.V : ℂ) ^ 2 * ν t - 1‖ ≤ 1 / 2
  reg : CxRPer ∞ c.L v I
  speed : ∀ t ∈ I, SupLe (v t) (R c ^ 4)

variable {c : Caps} {ν : ℝ → ℂ} {v w : ℝ → VF} {k : ℕ} {a b C D : ℝ} {I J : Set ℝ}

theorem Burner.mono (h : Burner c ν v I) (hi : J ⊆ I) : Burner c ν v J :=
  ⟨h.cont, h.viscosity, h.reg.mono hi, fun t ht => h.speed t (hi ht)⟩

variable [fund : c.Funds]

theorem span_pos (h : Span c a b) : 0 < b - a := by pay [h.1]

theorem Burner.near (h : Burner c ν v I) : Chamber.Near ν I (c.V ^ 2)⁻¹ (1 / 2) :=
  (near_of_ζ (r := c.toRoom) (e := ⟨0, ν⟩) h.cont h.viscosity (by pay []) le_rfl).mono
    (subset_univ _)

omit fund in
theorem Burner.pace_zero (h : Burner c ν v I) : Pace I 0 (R c ^ 4) v :=
  fun t ht x _ => ⟨((h.reg.slice t ht).of_le (nat_le_infty 0)).smooth.contDiffAt,
    jetNorm_zero_order.trans_le (h.speed t ht x)⟩

theorem price (hk : k ≤ c.depth) :
    R c ^ (10000 * (k + 1)) ≤ c.tax k ^ (0.0001 : ℝ) := by
  rw [R, c.tax_eq hk, ← Real.rpow_natCast, ← Real.rpow_mul (by pay []),
    ← Real.rpow_mul (by pay [])]
  apply Real.rpow_le_rpow_of_exponent_le fund.V
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) k]

def Feed (c : Caps) (I : Set ℝ) (v w : ℝ → VF) (k : ℕ) (D : ℝ) : Prop :=
  1 ≤ k → ∀ t ∈ I, bcNorm k (v t) ≤ R c ^ 20 * (D + bcNorm k (w t))

theorem Sources.boost (s : Sources c) (vok : Burner c ν v (Icc a b)) (span : Span c a b)
    (hw : Kept c ν v w (Icc a b) C) (small : C ≤ R c ^ 4)
    (hk : k ≤ c.depth) (hd : 1 ≤ D) (feed : Feed c (Ico a b) v w k D) :
    Lift k D (c.tax k ^ (0.0001 : ℝ) * D) a b w ∧
    ∀ t ∈ Ico a b, (b - a) / 2 ≤ t - a → Jets k (c.tax k ^ (0.0001 : ℝ) * D) (v t) := by
  have pos := span_pos span
  have le := (sub_pos.mp pos).le
  have L : 0 < c.L := by pay []
  have reg := hw.reg.of_le (nat_le_infty k)
  rcases k.eq_zero_or_pos with rfl | hk'
  · have smooth := s.zero L fund.V (by pay []) vok.cont vok.viscosity le
      vok.reg vok.speed hw.toAdvects hw.size
    have low : 0 ≤ C := (hw.size b ⟨le, le_rfl⟩).nonneg
    have easy : R c ^ 4 ≤ c.tax 0 ^ (0.0001 : ℝ) * D := by pay [hd]
    refine ⟨⟨?_, fun _ t ht x _ => ⟨(reg.slice t ht).smooth.contDiffAt, ?_⟩⟩,
      fun t ht _ => (vok.pace_zero t (Ico_subset_Icc_self ht)).weaken easy⟩
    · rw [show (0.9 : ℝ) = 9 / 10 by norm_num]
      exact (smooth.late pos).weaken (by pay [hd, span.1, low, small])
    · exact jetNorm_zero_order.trans_le ((hw.size t ht x).trans (small.trans easy))
  · -- Can ignore the very last velocity. Pay the tame estimate with a
    -- clipped velocity; lower estimates go through unchanged.
    let v' := (Ico a b).indicator v
    have eq : EqOn v' v (Ico a b) := fun _ ht => indicator_of_mem ht _
    have vel : CxRPer k c.L v' (Icc a b) :=
      ((vok.reg.of_le (nat_le_infty k)).mono Ico_subset_Icc_self).indicator_Ico.mono
        (subset_univ _)
    have pde := hw.pde.congr_Ico (eqOn_refl ..) eq (eqOn_refl ..) (eqOn_refl ..)
    have speed (t) (ht : t ∈ Icc a b) : SupLe (v' t) (R c ^ 4) := by
      by_cases hj : t ∈ Ico a b
      · rw [eq hj]
        exact vok.speed _ ht
      · unfold v'
        rw [indicator_of_notMem hj]
        exact SupLe.zero.mono (by pay [])
    have feed' : Feed c (Icc a b) v' w k D := by
      intro _ t _
      by_cases hj : t ∈ Ico a b
      · rw [eq hj]
        exact feed hk' _ hj
      unfold v'
      rw [indicator_of_notMem hj]
      have low : 0 ≤ bcNorm k (w t) := jetSupNorm_nonneg ..
      exact (JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero) univ_nonempty).trans (by pay [low, hd])
    have zero : bcNorm (k - 1) (0 : VF) ≤ D :=
      JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero.weaken (by pay [hd])) univ_nonempty
    have gain := (s.tr k hk' hk).gain hd L vok.near.visc
      (fun t ht => le_trans (by pay []) (vok.near.lower t ht))
      vel .zero reg hw.reg₂ pde.trEq
      speed (fun _ ht => (hw.size _ ht).mono small) (fun _ _ => zero) (feed' hk')
    have priceD := mul_le_mul_of_nonneg_right (price hk) (show 0 ≤ D by pay [hd])
    refine ⟨⟨?_, fun h t ht => ?_⟩, fun t ht hd => ?_⟩
    · rw [show (0.9 : ℝ) = 9 / 10 by norm_num]
      exact (gain.after b ⟨le, le_rfl⟩ (by pay [span.1])).1.weaken priceD
    · exact ((reg.slice t ht).jetOn L).weaken
        ((gain.through (h.sup_le univ_nonempty) t ht).1.trans priceD)
    · have htI := Ico_subset_Icc_self ht
      rw [← eq ht]
      exact ((vel.slice t htI).jetOn L).weaken
        ((gain.after t htI (le_trans (by pay [span.1]) hd)).2.trans priceD)

end Stove

/-! ## Passive heating by normalization -/

section

variable {c : Caps} {ν : ℝ → ℂ} {v w : ℝ → VF} {k : ℕ} {a b A B C D : ℝ} {I J : Set ℝ}

namespace Caps.Heater

theorem Kept.mono (h : Kept c ν v w I C) (hi : J ⊆ I) : Kept c ν v w J C :=
  ⟨h.toAdvects.mono hi, fun t ht => h.size t (hi ht)⟩

theorem Kept.smul (h : Kept c ν v w I C) (z : ℂ) :
    Kept c ν v (z • w) I (‖z‖ * C) where
  toAdvects := h.toAdvects.smul z
  size t ht := (h.size t ht).smul z

theorem Kept.weaken (h : Kept c ν v w I C) (hd : C ≤ D) : Kept c ν v w I D :=
  { h with size := fun t ht => (h.size t ht).mono hd }

theorem Lift.mono (h : Lift k A B a b w) (ha : C ≤ A) (hb : B ≤ D) : Lift k C D a b w where
  endpt := h.endpt.weaken hb
  through hw := (h.through (hw.weaken ha)).weaken hb

end Caps.Heater

namespace Stove

theorem normalize (h : Kept c ν v w (Icc a b) C) (le : a ≤ b) (ha : 0 ≤ A)
    (hl : ∀ w, Kept c ν v w (Icc a b) 1 → Lift k A B a b w) :
    Lift k (A * C) (B * C) a b w := by
  have hb := right_mem_Icc.mpr le
  have hC := (h.size _ hb).nonneg
  let z := (C : ℂ)⁻¹
  have cost : ‖z‖ * C ≤ 1 := by
    rw [norm_inv, Complex.norm_of_nonneg hC]
    by_cases h : C = 0
    · simp [h]
    · exact (inv_mul_cancel₀ h).le
  have u := hl _ ((h.smul z).weaken cost)
  have recovers (t) (ht : t ∈ Icc a b) :
      w t = (C : ℂ) • ((z • w) t) := by
    by_cases hc : C = 0
    · subst C
      rw [Complex.ofReal_zero, zero_smul]
      exact funext fun x => norm_le_zero_iff.mp (h.size t ht x)
    rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hc), one_smul]
  have eq : B * C = ‖(C : ℂ)‖ * B := by rw [Complex.norm_of_nonneg hC, mul_comm]
  rw [eq]
  refine ⟨?_, fun hw t ht => ?_⟩
  · rw [recovers b hb]
    exact u.endpt.const_smul (C : ℂ)
  · have low : ‖z‖ * (A * C) ≤ A := by
      rw [mul_left_comm]
      exact mul_le_of_le_one_right ha cost
    rw [recovers t ht]
    exact (u.through ((hw.const_smul z).weaken low) t ht).const_smul (C : ℂ)

theorem Sources.passive [c.Funds] (s : Sources c)
    (vok : Burner c ν v (Icc a b)) (span : Span c a b) (hw : Kept c ν v w (Icc a b) C)
    (hk : k ≤ c.depth) (hd : 1 ≤ D) (hp : Pace (Ico a b) k D v) :
    Lift k (D * C) (c.tax k ^ (0.001 : ℝ) * D * C) a b w := by
  apply normalize hw (sub_pos.mp (span_pos span)).le (by pay [hd])
  intro w hw
  have feed : Feed c (Ico a b) v w k D := by
    intro _ t ht
    have nonneg : 0 ≤ bcNorm k (w t) := jetSupNorm_nonneg ..
    exact ((hp t ht).sup_le univ_nonempty).trans (by pay [nonneg, hd])
  exact (s.boost vok span hw (by pay []) hk hd feed).1.mono le_rfl (by pay [hd])

end Stove

end

/-!
## Active heating

Only a right-open ambient price is needed (`boost` above).
-/

namespace Stove

variable {c : Caps} {S : MotionSchedule} {e : Env} {F : VF}
variable {k : ℕ} {D t : ℝ}

variable [fund : c.Funds] (s : Sources c)

structure Fire (c : Caps) (S : MotionSchedule) (e : Env) (F : VF) : Prop extends Scene c S e F where
  rough : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t) (c.V ^ (1e7 : ℝ))

namespace Fire

variable (h : Fire c S e F)
include h

omit [c.Funds] in
theorem kept : Kept c e.ν (wind c.toRoom S e F) (run c.toRoom S e F) S.I (c.V ^ (1e7 : ℝ)) :=
  ⟨h.plays, h.rough⟩

include s

theorem speed (t) (ht : t ∈ S.I) : SupLe (wind c.toRoom S e F t) (R c ^ 4) :=
  (s.static 1 le_rfl (le_trans (by decide) fund.min_depth)).sup (by pay []) (by pay [])
    ((h.grade.drift_speed h.calm t ht).mono (by pay [])) ((h.rough t ht).mono (by pay []))

theorem burner [KernelTheory] : Burner c e.ν (wind c.toRoom S e F) S.I where
  cont := h.calm.ν
  viscosity := h.calm.viscosity
  reg := h.prefix.course.reg
  speed := h.speed s

theorem feed {a} (ha : S.a ≤ a) (hk : k ≤ c.depth) (hd : 1 ≤ D)
    (hp : Pace (Ico a S.b) k D e.w) :
    Feed c (Ico a S.b) (wind c.toRoom S e F) (run c.toRoom S e F) k
      (c.tax k ^ (0.002 : ℝ) * D) := by
  intro hk' t ht
  have htS : t ∈ S.I := ⟨ha.trans ht.1, ht.2.le⟩
  have r := h.grade.drift_reg h.calm.toRegular
  have j := h.grade.drift_jets htS hk (hp t ht)
  exact (s.static k hk' hk).induced (by pay [hd]) (by pay []) rfl
    ((r.slice t htS).of_le (nat_le_infty _))
    ((h.plays.reg.slice t htS).of_le (nat_le_infty _))
    ((j.sup_le univ_nonempty).trans (by pay [hd])) (h.speed s t htS)

end Fire

include s

theorem Fire.window [KernelTheory] (h : Fire c S e F) {a} (ha : S.a ≤ a)
    (dur : c.V ^ (-1e5 : ℝ) ≤ S.b - a) (hk : k ≤ c.depth) (hd : 1 ≤ D)
    (hp : Pace (Ico a S.b) k D e.w) :
    Warms c k D (c.tax k ^ (0.01 : ℝ) * D) a S.b e.ν (wind c.toRoom S e F)
      (run c.toRoom S e F) := by
  have hi := Icc_subset_Icc ha (le_refl S.b)
  have span : Span c a S.b :=
    ⟨by pay [dur], (sub_le_sub_left ha _).trans h.grade.length.2⟩
  obtain ⟨active, late⟩ := s.boost ((h.burner s).mono hi) span (h.kept.mono hi)
    (by pay []) hk (by pay [hd]) (h.feed s ha hk hd hp)
  refine ⟨active.mono (by pay [hd]) (by pay [hd]), ?_⟩
  intro z C hz
  have pos := span_pos span
  let t := a + (S.b - a) / 2
  have hat : a ≤ t := le_add_of_nonneg_right (by positivity)
  have hs := Icc_subset_Icc hat (le_refl S.b)
  have span' : Span c t S.b := by
    refine ⟨?_, (sub_le_sub_left hat _).trans span.2⟩
    rw [show S.b - t = (S.b - a) / 2 by dsimp [t]; ring]
    pay [dur]
  have pace : Pace (Ico t S.b) k (c.tax k ^ (0.003 : ℝ) * D) (wind c.toRoom S e F) :=
    fun r hr => (late r ⟨hat.trans hr.1, hr.2⟩ (le_sub_iff_add_le'.mpr hr.1)).weaken (by pay [hd])
  have low := (hz.size S.b ⟨(sub_pos.mp pos).le, le_rfl⟩).nonneg
  exact (s.passive (((h.burner s).mono hi).mono hs) span' (hz.mono hs) hk
    (by pay [hd]) pace).endpt.weaken (mul_le_mul_of_nonneg_right (by pay [hd]) low)

end Stove

/-! ## Packaged estimates -/

open Filter Stove Chamber Analysis.AsymptoticField

section

variable {c : Caps} {S : MotionSchedule} {e : Env}

/-- Late C¹ price under the lingering gradient estimate. -/
theorem Gentle.after [c.Funds] (g : Gentle ∅ c.V c.V S.I e.w)
    (he : e.Regular c.toRoom S.I) {t} (ht : t ∈ S.I)
    (late : c.V ^ (-1e5 : ℝ) ≤ t - S.a) :
    Jets 1 (c.V ^ (1e5 : ℝ)) (e.w t) := by
  have pos : 0 < t - S.a := by pay [late]
  have start : S.a ∈ S.I := ⟨le_rfl, ht.1.trans ht.2⟩
  intro x _
  refine ⟨((he.reg.slice t ht).of_le (nat_le_infty 1)).smooth.contDiffAt, ?_⟩
  rw [jetNorm_one, max_eq_right zero_le_one, one_mul]
  refine (add_le_add (g.speed t ht x) (g.grad start ht (sub_pos.mp pos) x)).trans ?_
  unfold linger
  pay [late]

theorem heat [KernelTheory] [fund : c.Funds] (s : Sources c) : c.Heater where
  passive hk hd hν hν' hv speed hD pace hw :=
    s.passive ⟨hν, hν', hv, fun t ht => (speed t ht).mono (by pay [])⟩ hd hw hk hD pace
  active grade calm plays rough hk hD pace :=
    Fire.window s ⟨⟨grade, calm, plays⟩, rough⟩ le_rfl (by pay [grade.length.1]) hk hD pace
  rough {S e F} grade calm plays rough gentle := by
    let t := S.a + c.V ^ (-1e5 : ℝ)
    have ha : S.a ≤ t := le_add_of_nonneg_right (by pay [])
    have dur : c.V ^ (-1e5 : ℝ) ≤ S.b - t := by
      dsimp [t]; rw [← sub_sub, le_sub_iff_add_le]; pay [grade.length.1]
    have hp : Pace (Ico t S.b) 1 (c.V ^ (1e5 : ℝ)) e.w :=
      fun r hr => gentle.after calm.toRegular ⟨ha.trans hr.1, hr.2.le⟩
        (le_sub_iff_add_le'.mpr hr.1)
    have warm := Fire.window s ⟨⟨grade, calm, plays⟩, rough⟩ ha dur
      (le_trans (by decide) fund.min_depth) (by pay []) hp
    refine ⟨warm.endpt.jetOn.weaken (by pay []), fun hz => ?_⟩
    have low := (hz.size S.b ⟨grade.lt.le, le_rfl⟩).nonneg
    exact (warm.passenger (hz.mono (Icc_subset_Icc ha le_rfl))).jetOn.weaken
      (mul_le_mul_of_nonneg_right (by pay []) low)

end

/-! ## Tickets and conclusion -/

namespace Fares

theorem economy [Scale] {c : RepresentativeSequence Caps} (h : CapsScale c) (k : ℕ) :
    PolyGrowth (fun i => reserve (c i) k) := by
  obtain ⟨b, hb⟩ := polyGrowth_iff_le_scalePower.mp h.poly
  obtain ⟨n, hn⟩ := h.depth
  refine polyGrowth_iff_le_scalePower.mpr
    ⟨b * (1e30 * ((min (k + 1) n : ℕ) + 1 : ℝ)), ?_⟩
  filter_upwards [hb, hn, h.funds] with i hi hn' csh
  have le : (c i).V ≤ scalePower b i := le_trans (le_abs_self _) hi
  rw [Real.norm_of_nonneg (by pay), reserve, Caps.tax, hn', scalePower,
    Real.rpow_mul (Scale.pos i).le]
  exact Real.rpow_le_rpow (by pay) le (by positivity)

theorem tickets [Passive.DepartureTheory] [Scale] {c : RepresentativeSequence Caps} (h : CapsScale c)
    (k : ℕ) :
    Ev i, Ticket k (c i).N (reserve (c i) k) := by
  -- Choose Q = N^(-a). This comfortably buys variance on a
  -- logarithmic scale, while Q^m only loses a tiny power.
  let m := 16 * (k + 1)
  have hm : m ≠ 0 := by unfold m; positivity
  let a := 1e-6 / (m : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let Q : RepresentativeSequence ℝ := fun i => (c i).N ^ (-a)
  have pos : Ev i, 0 < Q i :=
    (h.grows_N.tendsto.eventually (eventually_gt_atTop 0)).mono
      fun _ hi => Real.rpow_pos_of_pos hi _
  have dep := Passive.DepartureTheory.eventual k Q _ pos
    (h.grows_N.shrinks (neg_neg_of_pos ha)) (economy h k)
  have log := h.grows_N.tendsto.eventually
    ((isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h.funds, pos, dep, log,
    h.grows_N.huge (((k : ℝ) + 1) ^ k) (by norm_num : (0 : ℝ) < 0.0001)]
    with i _ qp depart hi quote
  have big : 1 ≤ (c i).N ^ a := Real.one_le_rpow (by pay) ha.le
  have qi : Q i = ((c i).N ^ a)⁻¹ := Real.rpow_neg (by pay) _
  have loss : (c i).N ^ (-1e-6 : ℝ) = Q i ^ m := by
    unfold Q a
    rw [← Real.rpow_mul_natCast (by pay), neg_mul, div_mul_cancel₀ _ (by positivity)]
  have small : Q i ≤ 1 := qi.trans_le (inv_le_one_of_one_le₀ big)
  refine ⟨quote, Q i, loss.trans_le (pow_le_of_le_one qp.le small hm), ?_, small, loss.le, depart⟩
  pay [big, qi, hi, Real.log_pos (by pay : 1 < (c i).N)]

public theorem fares [KernelTheory] [Chamber.TameTheory] [Chamber.ExistCore]
    [Passive.DepartureTheory] : ForCaps Fare := by
  intro _ c h
  obtain ⟨n, hn⟩ := h.depth
  have tame : ∀ᶠ r in atTop, ∀ k ∈ Icc 1 n,
      Chamber.TameStatic ℂ k r ∧ Chamber.TameTr (lieTwo (𝕜 := ℂ)) k r :=
    (eventually_all_finite (finite_Icc ..)).mpr fun _ hk =>
      (TameTheory.static ℂ hk.1).and (TameTheory.tr IsTransport.lieTwo hk.1)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1e8)).comp h.grows_V.tendsto
  have ht4 := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp ht
  have all : Ev i, ∀ k ∈ Iic n, Ticket k (c i).N (reserve (c i) k) :=
    (eventually_all_finite (finite_Iic n)).mpr fun k _ => tickets h k
  filter_upwards [hn, all, h.funds, ht.eventually tame, ht4.eventually Flux.eventually_holder]
    with i hi depart f active rough
  refine ⟨?_, fun k hk => depart k (le_trans (Nat.le_succ _) (hk.trans hi.le))⟩
  exact heat {
    static := fun k hk hd => (active k ⟨hk, hd.trans hi.le⟩).1
    tr := fun k hk hd => (active k ⟨hk, hd.trans hi.le⟩).2
    zero := rough
  }

end Fares

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
