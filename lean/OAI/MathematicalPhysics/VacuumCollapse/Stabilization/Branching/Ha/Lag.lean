module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Lag

open scoped Names

open_stabilization_methods

/-!
# Delayed actuation

Preliminaries to machine well-posedness. The lag term in a machine
is a sum of sender fields times scalar readings. Readings use integrals
of the sensor against the displacement first jet, so are regularizing.
On each cell of the lag schedule the reading uses only its first half
and the senders are active only on its second half.

* Bilinear form of the reading on sensor and displacement;
* explicit order-one price (time length × two norms, by Cauchy-Schwarz);
* delay forcing and difference bounds;
* evaluating the machine on classical fields;
* time translation through an aligned lag schedule.

Cf. Ha feedback, Hg (restoration).
-/

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter MeasureTheory Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {D E : Delay I} {c : Shop} {T T' : Set ℝ}
  {ℓ r s t p A B C : ℝ} {n : ℤ} {i : ℕ} {u v : Ground (I → ℝ)}

/-! ### Bilinear reading -/

abbrev J (I : Type) := Jet1 (I → ℝ)

def pairLin : J I →ₗ[ℝ] J I →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ Delay.dot ?_ ?_ ?_ ?_
  · intro a b c
    simp only [Delay.dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  · intro r a b
    simp only [Delay.dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_dotProduct,
      smul_add, Finset.smul_sum]
  · intro a b c
    simp only [Delay.dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  · intro r a b
    simp only [Delay.dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul,
      smul_add, Finset.smul_sum]

theorem dot_zero (x : J I) : Delay.dot x 0 = 0 := map_zero (pairLin x)

theorem zero_dot (x : J I) : Delay.dot 0 x = 0 := map_zero (pairLin.flip x)

def pairForm : J I →L[ℝ] J I →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ pairLin)

def firstJet (t : ℝ) : Ground (I → ℝ) →ₗ[ℝ] (V 3 → J I) :=
  total (fun u => u.Class 1 {t}) (fun u => u.j1 t)

theorem firstJet_eq (hu : u.Class 1 T) (ht : t ∈ T) : firstJet t u = u.j1 t := by
  rw [firstJet, total_eq]
  · intro u v hu hv
    exact ⟨hu.add hv, hu.j1_add hv (mem_singleton t)⟩
  · intro a u hu
    exact ⟨hu.smul a, congrFun (Ground.j1_smul a u) t⟩
  · exact hu.mono (singleton_subset_iff.mpr ht)

def integrand : Ground (J I) →ₗ[ℝ] Ground (I → ℝ) →ₗ[ℝ] Ground ℝ :=
  LinearMap.mk₂ ℝ (fun w u t x => pairLin (w t x) (firstJet t u x))
    (fun _ _ _ => funext fun _ => funext fun _ => by
      rw [Pi.add_apply, Pi.add_apply, map_add]; rfl)
    (fun _ _ _ => funext fun _ => funext fun _ => by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul]; rfl)
    (fun _ _ _ => funext fun _ => funext fun _ => by
      rw [map_add, Pi.add_apply, map_add]; rfl)
    (fun _ _ _ => funext fun _ => funext fun _ => by
      rw [map_smul, Pi.smul_apply, map_smul]; rfl)

def listen (ℓ : ℝ) (n : ℤ) : Ground (J I) →ₗ[ℝ] Ground (I → ℝ) →ₗ[ℝ] ℝ :=
  let L := total (sampleCont ℓ n) (sample ℓ n)
  LinearMap.compRight _ L ∘ₗ integrand

variable {w : Ground (J I)}

theorem listen_eq
    (hw : ContinuousOn w.uncurry {p | p 0 ∈ first ℓ n}) (hu : u.Class 1 (first ℓ n)) :
    listen ℓ n w u = sample ℓ n (fun t x => Delay.dot (w t x) (u.j1 t x)) := by
  have he {t} (ht : t ∈ first ℓ n) (x) :
      integrand w u t x = pairForm (w t x) (u.j1 t x) := by rw [← firstJet_eq hu ht]; rfl
  have hc : sampleCont ℓ n (integrand w u) := by
    have hu' : ContinuousOn u.j1.uncurry {p | p 0 ∈ first ℓ n} := fun p hp => by
      have h := (Class.j1 (k := 0) hu _ hp (sp p)).continuousAt
      rw [tx_sp] at h
      exact h.continuousWithinAt
    exact (((pairForm (I := I)).continuous.comp_continuousOn hw).clm_apply hu' |>.mono
      (show window ℓ n ⊆ _ from fun _ h => h.1)).congr fun _ h => he h.1 _
  exact (total_eq (fun _ _ hf hg => ⟨hf.add hg, sample_add hf hg⟩)
    (fun _ _ hf => ⟨hf.smul _, sample_smul ..⟩) hc).trans
      (sample_congr fun _ ht x _ => he ht x)

theorem listen_sensor
    (hw : ContinuousOn (D.sensor i).uncurry {p | p 0 ∈ first D.span n})
    (hu : u.Class 1 (first D.span n)) :
    listen D.span n (D.sensor i) u = D.readings u n i :=
  listen_eq hw hu

theorem readingL_eq
    (hw : ContinuousOn (D.sensor i).uncurry {p | p 0 ∈ first D.span n})
    (hu : u.Class 1 (first D.span n)) :
    D.readingL n i u = D.readings u n i := by
  unfold Delay.readingL
  refine total_eq ?_ ?_ hu
  · intro u v hu hv
    refine ⟨hu.add hv, ?_⟩
    rw [← listen_sensor hw hu, ← listen_sensor hw hv, ← listen_sensor hw (hu.add hv), map_add]
  · intro a u hu
    refine ⟨hu.smul a, ?_⟩
    rw [← listen_sensor hw hu, ← listen_sensor hw (hu.smul a), map_smul]

/-! ### Reading bound

Uniform constant, depending on the finite channel type.
-/

def fee (I : Type) [Fintype I] : ℝ :=
  ‖pairForm (I := I)‖ * (frameCost (J I)) ^ 2

theorem fee_nonneg : 0 ≤ fee I :=
  mul_nonneg (norm_nonneg (pairForm (I := I))) (sq_nonneg _)

private theorem half_moment {f : V 3 → J I} (hf : TorBall 1 f A) :
    (∫ x, ‖f x‖ ^ (2 : ℝ) ∂tvol) ^ (1/2 : ℝ) ≤ frameCost (J I) * A := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (frameCost_nonneg _) hf.nonneg, by simpa using hf.l2⟩

theorem pair_est {f g : V 3 → J I} (hf : TorBall 1 f B) (hg : TorBall 1 g A) :
    ‖∫ x in cube, Delay.dot (f x) (g x)‖ ≤ fee I * B * A := by
  have h : TPer (fun x => Delay.dot (f x) (g x)) :=
    fun x k => congrArg₂ Delay.dot (hf.per x k) (hg.per x k)
  rw [cube, h.integral_closedBall]
  let N := ‖pairForm (I := I)‖
  calc
    _ ≤ ∫ x, N * (‖f x‖ * ‖g x‖) ∂tvol := by
      apply norm_integral_le_of_norm_le
      · exact integrable_tvol (continuous_const.mul (hf.continuous.norm.mul hg.continuous.norm))
      · exact Eventually.of_forall fun x =>
          ((pairForm (I := I)).le_opNorm₂ (f x) (g x)).trans (mul_assoc ..).le
    _ ≤ N * ((frameCost (J I) * B) * (frameCost (J I) * A)) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (pairForm (I := I)))
      refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ => norm_nonneg _)
        (memLp_tvol hf.continuous.norm _) (memLp_tvol hg.continuous.norm _)).trans ?_
      refine mul_le_mul (half_moment hf) (half_moment hg) ?_
        (mul_nonneg (frameCost_nonneg _) hf.nonneg)
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_nonneg _
    _ = _ := by unfold N fee; ring

theorem listen_bound [RegAPI] (hl : 0 < ℓ) (hu : Wave 1 (first ℓ n) u A)
    (hw : WS 0 0 (first ℓ n) w B)
    (hc : ContinuousOn w.uncurry {p | p 0 ∈ first ℓ n}) :
    |listen ℓ n w u| ≤ fee I * (ℓ / 2) * B * A := by
  have hj : WS 0 0 (first ℓ n) u.j1 A := by
    obtain ⟨h, h₁, h₂⟩ := Wave_iff.mp hu
    exact WS_j1 (by rwa [zero_add]) (by rwa [sub_self] at h₂) h
  rw [listen_eq hc hu.smooth, sample, ← Real.norm_eq_abs]
  calc
    _ ≤ fee I * B * A * volume.real (first ℓ n) :=
      norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun t ht =>
        pair_est (sob_zero ▸ (WS_zero_iff.mp hw).2 t ht) (sob_zero ▸ (WS_zero_iff.mp hj).2 t ht)
    _ = _ := by
      rw [first, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left (half_pos hl).le]
      ring

/-! ### Local formula

To have a patch formula at *every* time `t` in a window, activate the
reading only if `t` is in the second half. Then we have a *fixed* bilinear
functional of sensor and displacement, bounded for fields on the window.
Scale the sender by that value. After summing the channels this gives a
field with the bounds we want, and which agrees with the true actuation
in a neighborhood of `t`.
-/

@[expose] def Hot (ℓ t : ℝ) : Prop := ℓ / 2 < t - slabNo ℓ t * ℓ

open Classical in
def pay (ℓ t : ℝ) : Ground (J I) →ₗ[ℝ] Ground (I → ℝ) →ₗ[ℝ] ℝ :=
  if Hot ℓ t then listen ℓ (slabNo ℓ t) else 0

@[expose] def patch (D : Delay I) (t : ℝ) (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  ∑ i ∈ Finset.range D.count, pay D.span t (D.sensor i) u • D.sender i

omit [Fintype I] in
theorem count_ne (hi : i < D.count) : D.count ≠ 0 := (i.zero_le.trans_lt hi).ne'

theorem span_pos (h : D.Runs c T) (hn : D.count ≠ 0) : 0 < D.span := by
  obtain ⟨⟨_, _, hr⟩, _⟩ := h
  exact hr.span_pos hn

omit [Fintype I] in
theorem listens (hl : 0 < D.span) (hn : D.count ≠ 0) (hw : D.Window T) :
    Listens D.span T := by
  intro t ht hh
  obtain ⟨a, ha, he, hs⟩ := hw t ht
  obtain ⟨m, rfl⟩ := he hn
  exact (Listens.Icc hl m t t ⟨ha, le_rfl⟩ hh).trans hs

theorem heard (h : D.Runs c T) (hn : D.count ≠ 0) (ht : t ∈ T) (hh : Hot D.span t) :
    first D.span (slabNo D.span t) ⊆ T :=
  listens (span_pos h hn) hn h.2 t ht hh

theorem sensor_cont (h : D.Runs c T) (hi : i < D.count) :
    ContinuousOn (D.sensor i).uncurry {p | p 0 ∈ T} := by
  obtain ⟨⟨_, _, hr⟩, _⟩ := h
  exact hr.cont i hi

theorem cold (h : D.Regular c r T C) (hn : D.count ≠ 0) (hh : ¬ Hot D.span t) (i : ℕ) :
    ∀ᶠ s in 𝓝 t, D.sender i s = 0 := by
  obtain ⟨hl, _, hp, h⟩ := h.schedule hn
  exact (h.sender i).eventually_zero hl hp (not_lt.mp hh)

theorem cold_runs (h : D.Runs c T) (hi : i < D.count) (hh : ¬ Hot D.span t) :
    ∀ᶠ s in 𝓝 t, D.sender i s = 0 := by
  obtain ⟨⟨_, _, hr⟩, _⟩ := h
  exact cold hr (count_ne hi) hh i

theorem actL_apply (D : Delay I) (u : Ground (I → ℝ)) (t : ℝ) :
    D.actL u t = ∑ i ∈ Finset.range D.count,
      D.readingL (slabNo D.span t) i u • D.sender i t := by
  rw [Delay.actL, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem hot_eq (h : D.Runs c T) (hi : i < D.count)
    (hu : u.Class 1 T) (ht : t ∈ T) (hh : Hot D.span t) :
    D.readingL (slabNo D.span t) i u = D.readings u (slabNo D.span t) i ∧
    pay D.span t (D.sensor i) u = D.readings u (slabNo D.span t) i := by
  have hs := heard h (count_ne hi) ht hh
  have hv : ContinuousOn (D.sensor i).uncurry {p | p 0 ∈ first D.span (slabNo D.span t)} :=
    (sensor_cont h hi).mono fun _ hp => hs hp
  rw [pay, ite_eq_left hh]
  exact ⟨readingL_eq hv (hu.mono hs), listen_sensor hv (hu.mono hs)⟩

theorem patch_eq (h : D.Runs c T) (hu : u.Class 1 T) (ht : t ∈ T) :
    D.actL u =ᶠ[𝓝 t] patch D t u := by
  have key : ∀ᶠ s in 𝓝 t, ∀ i ∈ Finset.range D.count,
      D.readingL (slabNo D.span s) i u • D.sender i s =
        pay D.span t (D.sensor i) u • D.sender i s := by
    rw [eventually_all_finset]
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hh : Hot D.span t
    · have hl := span_pos h (count_ne hi)
      filter_upwards [eventually_slabNo hl
        (sub_pos.mp ((half_pos hl).trans hh))] with s hs
      obtain ⟨h₁, h₂⟩ := hot_eq h hi hu ht hh
      rw [hs, h₁, h₂]
    · filter_upwards [cold_runs h hi hh] with s hs
      rw [hs, smul_zero, smul_zero]
  filter_upwards [key] with s hs
  rw [actL_apply, patch, Finset.sum_apply]
  exact Finset.sum_congr rfl hs

theorem act_apply (D : Delay I) (u : Ground (I → ℝ)) (t : ℝ) :
    D.act u t = ∑ i ∈ Finset.range D.count,
      D.readings u (slabNo D.span t) i • D.sender i t := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem act (h : D.Runs c T) (hu : u.Class 1 T) : EqOn (D.actL u) (D.act u) T := by
  intro t ht
  rw [actL_apply, act_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hh : Hot D.span t
  · rw [(hot_eq h hi hu ht hh).1]
  · rw [(cold_runs h hi hh).self_of_nhds, smul_zero, smul_zero]

theorem pay_bound [RegAPI] {L : ℝ} (h : D.Runs c T) (hn : D.count ≠ 0)
    (hl : D.Lengths T L) (ht : t ∈ T) (hu : Wave 1 T u A)
    (hw : WS 0 0 T w B) (hc : ContinuousOn w.uncurry {p | p 0 ∈ T}) :
    |pay D.span t w u| ≤ fee I * L * B * A := by
  have ha := hu.nonneg
  have hb := WS_valid.nonneg hw
  by_cases hh : Hot D.span t
  · have hs := heard h hn ht hh
    rw [pay, ite_eq_left hh]
    exact (listen_bound (span_pos h hn) (Wave_mono hu hs) (WS_mono hw hs)
      (hc.mono fun _ hp => hs hp)).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hl.2 hn _ hs) fee_nonneg) hb) ha
  · rw [pay, ite_eq_right hh, LinearMap.zero_apply, LinearMap.zero_apply, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg fee_nonneg hl.1) hb) ha

/-! ### Force estimates -/

theorem force_of_local {F : ℝ → Ground (I → ℝ)}
    (ha : 0 ≤ A)
    (hf : ∀ t ∈ T, c.force s T (F t) A)
    (he : ∀ t ∈ T, u =ᶠ[𝓝 t] F t) :
    c.force s T u A where
  safe t ht := (he t ht).eq_of_nhds ▸ (hf t ht).safe t ht
  cont t ht := ((hf t ht).cont t ht).congr_of_eventuallyEq
    ((he t ht).filter_mono nhdsWithin_le_nhds) (he t ht).eq_of_nhds
  ws := WS_zero_iff.mpr ⟨ha, fun t ht =>
    (he t ht).eq_of_nhds ▸ (WS_zero_iff.mp (hf t ht).ws).2 t ht⟩

theorem force_sum {f : ℕ → Ground (I → ℝ)} {n : ℕ}
    (ha : 0 ≤ A) (hb : n ≤ B) (hf : ∀ i < n, c.force s T (f i) A) :
    c.force s T (∑ i ∈ Finset.range n, f i) (B * A) := by
  refine Shop.force_valid.mono
    (Shop.force_valid.sum (b := fun _ => A) fun i hi => hf i (Finset.mem_range.mp hi)) ?_
  simpa using mul_le_mul_of_nonneg_right hb ha

theorem sender_force (h : D.Runs c T) (hi : i < D.count)
    (hb : WS (s-1) 0 T (D.sender i) B) :
    c.force s T (D.sender i) B := by
  obtain ⟨⟨_, _, hr⟩, _⟩ := h
  exact ⟨(hr.sender i hi).safe, (hr.sender i hi).cont, hb⟩

theorem scale_force {a : ℝ} (ha : |a| ≤ A) (hb : c.force s T v B) :
    c.force s T (a • v) (A * B) :=
  Shop.force_valid.mono (Shop.force_valid.smul a hb)
    (mul_le_mul_of_nonneg_right ha (Shop.force_valid.nonneg hb))

section

variable [RegAPI] {L δ : ℝ}

theorem force (hd : D.Runs c T) (hl : D.Lengths T L)
    (hb : D.Cost (s-1) T B) (hu : Wave 1 T u A) :
    c.force s T (D.actL u) (fee I * L * B^3 * A) := by
  rw [show fee I * L * B^3 * A = B * ((fee I * L * B * A)*B) by ring]
  have hp := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (fee_nonneg (I := I)) hl.1) hb.nonneg) hu.nonneg) hb.nonneg
  refine force_of_local (mul_nonneg hb.nonneg hp) ?_ (fun _ => patch_eq hd hu.smooth)
  exact fun t ht => force_sum hp hb.count fun i hi =>
    scale_force
      (pay_bound hd (count_ne hi) hl ht hu (hb.sensor i hi) (sensor_cont hd hi))
      (sender_force hd hi (hb.sender i hi))

theorem force_diff (hd : D.Runs c T) (he : E.Runs c T) (hl : D.Lengths T L)
    (hb : D.Cost (s-1) T B) (hb' : E.Cost (s-1) T B)
    (hδ : D.Change E (s-1) T δ) (hu : Wave 1 T u A) :
    c.force s T (D.actL u - E.actL u) (2 * fee I * L * B^2 * δ * A) := by
  rw [show 2 * fee I * L * B^2 * δ * A =
    B * ((fee I * L * B * A)*δ + (fee I * L * δ * A)*B) by ring]
  have h₁ := mul_nonneg (fee_nonneg (I := I)) hl.1
  have hp := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg h₁ hb.nonneg) hu.nonneg) hδ.nonneg)
    (mul_nonneg (mul_nonneg (mul_nonneg h₁ hδ.nonneg) hu.nonneg) hb.nonneg)
  refine force_of_local (F := fun t => patch D t u - patch E t u) (mul_nonneg hb.nonneg hp)
    ?_ (fun _ ht => (patch_eq hd hu.smooth ht).sub (patch_eq he hu.smooth ht))
  intro t ht
  rw [patch, patch, ← hδ.count, ← Finset.sum_sub_distrib]
  refine force_sum hp hb.count fun i hi => ?_
  have hn := count_ne hi
  have hi' : i < E.count := hδ.count ▸ hi
  have hs := sender_force he hi' (hb'.sender i hi')
  have hs' := Shop.force_valid.sub (sender_force hd hi (hb.sender i hi)) hs
  have hdiff : c.force s T (D.sender i - E.sender i) δ :=
    ⟨hs'.safe, hs'.cont, hδ.sender i hi⟩
  have hf := scale_force
    (pay_bound hd hn hl ht hu (hb.sensor i hi) (sensor_cont hd hi)) hdiff
  have hg := scale_force
    (pay_bound hd hn hl ht hu (hδ.sensor i hi) ((sensor_cont hd hi).sub (sensor_cont he hi'))) hs
  rw [← hδ.span hn]
  simpa only [map_sub, LinearMap.sub_apply, sub_smul, smul_sub, sub_add_sub_cancel]
    using Shop.force_valid.add hf hg

variable (I) in
theorem bounds : ∃ K : ℝ, 0 < K ∧ Delay.Bounds I K := by
  let K := 2 * fee I + 1
  have hk : 2 * fee I < K := lt_add_one _
  have h : 0 ≤ fee I := fee_nonneg
  have hk' : fee I < K := by linarith only [h, hk]
  refine ⟨K, h.trans_lt hk', ?_, ?_, ?_⟩
  · intro d u n i A B hl hu hv hc
    rw [← listen_sensor hc hu.smooth]
    exact (listen_bound hl hu hv hc).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'.le (half_pos hl).le)
        (WS_valid.nonneg hv)) hu.nonneg)
  · intro d c T s L A B u hd hl hb hu
    exact Shop.force_valid.mono (force hd hl hb hu) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'.le hl.1)
        (pow_nonneg hb.nonneg _)) hu.nonneg)
  · intro d e c T s L δ A B u hd he hl hb hb' hδ hu
    exact Shop.force_valid.mono (force_diff hd he hl hb hb' hδ hu) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk.le hl.1) (sq_nonneg _)) hδ.nonneg) hu.nonneg)

end

/-! ### Evaluation and congruence -/

variable {l : Machine I}

theorem op_eq (h : l.delay.Regular c r T C) (hw : l.Window T) (hu : u.Class 2 T) :
    EqOn (l.op u) (l.raw u) T := by
  intro t ht
  rw [Machine.op_def, LinearMap.add_apply, Pi.add_apply, Machine.now_apply l hu ht,
    act (h.runs hw) (hu.of_le (by decide)) ht]
  rfl

theorem act_congr (h : D.Runs c T) (he : EqOn u.j1 v.j1 T) :
    EqOn (D.act u) (D.act v) T := by
  intro t ht
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hh : Hot D.span t
  · have hs := heard h (count_ne hi) ht hh
    exact congrArg (· • D.sender i t) (sample_congr fun _ ht' x _ =>
      congrArg (Delay.dot _) (congrFun (he (hs ht')) x))
  · rw [(cold_runs h hi hh).self_of_nhds, smul_zero, smul_zero]

theorem pair_congr (hu : u.Class 1 T) (hv : v.Class 1 T) (ht : t ∈ T)
    (he : u.j1 t = v.j1 t) : u.pair t = v.pair t := by
  refine Prod.ext (funext fun x => congrArg Prod.fst (congrFun he x)) (funext fun x => ?_)
  have e := hu.grad ht x 0
  rw [he, hv.grad ht] at e
  exact e.symm

theorem raw_apply (l : Machine I) (u : Ground (I → ℝ)) (t : ℝ) :
    l.raw u t = l.choice.resid (l.lc t) (u.j2 t) +
      l.damp.pulse t • l.damp.step l.k (u.pair t) + l.delay.act u t := rfl

theorem op_congr (h : l.delay.Regular c r T C) (hw : l.Window T)
    (hu : u.Class 2 T) (hv : v.Class 2 T) (he : EqOn u.j2 v.j2 T) :
    EqOn (l.op u) (l.op v) T := by
  have he' : EqOn u.j1 v.j1 T := fun _ ht =>
    funext fun x => congrArg Prod.fst (congrFun (he ht) x)
  intro t ht
  rw [op_eq h hw hu ht, op_eq h hw hv ht, raw_apply, raw_apply, he ht,
    pair_congr (hu.of_le (by decide)) (hv.of_le (by decide)) ht (he' ht),
    act_congr (h.runs hw) he' ht]

/-! ### Time translation -/

omit [Fintype I] in
theorem timed_advance (hl : 0 < D.span) (n : ℤ) {pad : ℝ} (h : D.Timed pad) :
    (D.advance (n * D.span)).Timed pad := by
  have shift (t : ℝ) :
      (t + n * D.span) - slabNo D.span (t + n * D.span) * D.span =
        t - slabNo D.span t * D.span := by
    rw [slabNo_add hl, Int.cast_add, add_mul, add_sub_add_right_eq_sub]
  constructor
  · intro i
    simp only [Delay.advance]
    split
    · intro t x hn
      rw [← shift]
      exact h.sensor i _ x hn
    · exact h.sensor i
  · intro i
    simp only [Delay.advance]
    split
    · intro t x hn
      rw [← shift]
      exact h.sender i _ x hn
    · exact h.sender i

theorem delay_advance (h : D.Regular c r T C) (hp : D.Aligned p)
    (hm : MapsTo (· + p) T' T) :
    (D.advance p).Regular (c.advance p) r T' C where
  count := h.count
  schedule hn := by
    obtain ⟨hl, _, hpad, ht⟩ := h.schedule hn
    obtain ⟨n, rfl⟩ := hp hn
    exact ⟨hl, _, hpad, timed_advance hl n ht⟩
  sensor i hi := by
    rw [Delay.sensor_advance (d := D) p hi]
    exact WS_advance (h.sensor i hi) hm
  cont i hi := by
    rw [Delay.sensor_advance (d := D) p hi, advance_uncurry]
    refine (h.cont i hi).comp (continuous_id'.add continuous_const).continuousOn ?_
    intro z hz
    change (z + tx (n := 3) p 0) 0 ∈ T
    rw [Pi.add_apply, tx_zero]
    exact hm hz
  sender i hi := by
    rw [Delay.sender_advance (d := D) p hi]
    exact Shop.force_advance (h.sender i hi) hm

omit [Fintype I] in
theorem window_image (hp : D.Aligned p) (hw : D.Window T') :
    D.Window ((· + p) '' T') := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha, ha', hs⟩ := hw t ht
  refine ⟨a + p, add_le_add_left ha _, ha'.add hp, fun x hx => ?_⟩
  exact ⟨x - p, hs ⟨le_sub_iff_add_le.mpr hx.1, sub_le_iff_le_add.mpr hx.2⟩, sub_add_cancel ..⟩

theorem act_advance (h : D.count ≠ 0 → 0 < D.span) (hp : D.Aligned p)
    (u : Ground (I → ℝ)) (t : ℝ) :
    (D.advance p).act (advance p u) t = D.act u (t + p) := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < D.count := Finset.mem_range.mp hi
  obtain ⟨m, rfl⟩ := hp (count_ne hi')
  rw [Delay.sender_advance _ hi', slabNo_add (h (count_ne hi')),
    Delay.readings, Delay.readings, Delay.sensor_advance _ hi', j1_advance, sample_shift]
  rfl

omit [Fintype I] in
theorem step_advance (l : Machine I) (p k : ℝ) :
    (l.advance p).damp.step (I := I) k = l.damp.step k := by
  simp only [He.Damp.step, He.Damp.stepC_def, He.Damp.displacement_def, He.Damp.velocity_def]
  rfl

theorem advance_op (h : l.delay.Regular c r T C) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) (hw : l.Window T') (hu : u.Class 2 T) :
    EqOn ((l.advance p).op (advance p u)) (advance p (l.op u)) T' := by
  intro t ht
  rw [op_eq (l := l.advance p) (delay_advance h hp hm) hw (hu.advance hm) ht, advance_apply,
    op_eq (h.mono hm.image_subset) (window_image hp hw) (hu.mono hm.image_subset)
      (mem_image_of_mem _ ht),
    raw_apply, raw_apply, j2_advance, pair_advance, ← act_advance h.span_pos hp u t]
  rw [step_advance]
  rfl

omit [Fintype I] in
theorem past_advance {Ω : ℝ → Set (V 3)} (h : Shop.Past l.g T Ω)
    (hm : MapsTo (· + p) T' T) :
    Shop.Past (l.advance p).g T' (fun t => Ω (t+p)) := by
  have hz (z : V 4) : (z + tx (n := 3) p 0) 0 = z 0 + p := by rw [Pi.add_apply, tx_zero]
  have hs (z : V 4) : sp (z + tx p 0) = sp z := by
    funext i
    simp [sp]
  have hr : Shop.region (fun t => Ω (t+p)) = (· + tx p 0) ⁻¹' Shop.region Ω := by
    ext z
    simp only [Shop.region, mem_ofPred, mem_preimage, hz, hs]
  constructor <;> rw [hr]
  · exact h.isClosed.preimage (continuous_id'.add continuous_const)
  · intro z hz' ht v hp hv
    have he : (l.advance p).g z = l.g (z + tx p 0) := by
      simp only [Machine.g, Ground.uncurry, hz, hs]
      rfl
    rw [he] at hv
    filter_upwards [h.step _ hz' (by rw [hz]; exact hm ht) v hp hv] with r hr
    rwa [mem_preimage, sub_add_eq_add_sub]

theorem path_advance {w : ℝ → WC 3 I} (h : WC.PathReg T r C w)
    (hm : MapsTo (· + p) T' T) :
    WC.PathReg T' r C (fun t => w (t+p)) :=
  ⟨fun _ ht => h.hyp _ (hm ht), fun _ ht => h.tor _ (hm ht),
    fun x => (h.cont x).comp (continuous_id'.add continuous_const).continuousOn hm⟩

theorem principal_advance {w : ℝ → WC 3 I} (h : WC.PrincipalReg T r C w)
    (hm : MapsTo (· + p) T' T) :
    WC.PrincipalReg T' r C (fun t => w (t+p)) := by
  obtain ⟨v, h⟩ := h
  refine ⟨fun t => v (t+p), path_advance h.toPathReg hm, fun _ ht => h.tor' _ (hm ht),
    fun x => (h.cont' x).comp (continuous_id'.add continuous_const).continuousOn hm, ?_⟩
  intro x t ht
  simpa only [one_smul] using! (h.deriv x _ (hm ht)).scomp t
    (((hasDerivAt_id' t).add_const p).hasDerivWithinAt) hm

theorem advance_reg (h : l.Regular c r T C) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) :
    (l.advance p).Regular (c.advance p) r T' C where
  reg := h.reg
  path := path_advance h.path hm
  principal := principal_advance h.principal hm
  shop := h.shop.advance _
  out := past_advance h.out hm
  inner := past_advance h.inner hm
  choice := h.choice
  stencil _ _ e := ⟨(h.stencil _ _ e).1.advance p, (h.stencil _ _ e).2.advance p⟩
  damp := by
    obtain ⟨P, hP, hd⟩ := h.damp
    refine ⟨P, hP, hd.cp.comp (contDiff_id.add contDiff_const), hd.cc, hd.cv,
      ?_, hd.pc, hd.pv, fun t => hd.np (t+p), hd.nc⟩
    intro t
    change l.damp.pulse (t + P + p) = _
    rw [add_right_comm, hd.pp]
    rfl
  k := h.k
  pad hne := ⟨(h.pad hne).1, fun _ ht => (h.pad hne).2 _ (hm ht)⟩
  delay := delay_advance h.delay hp hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Lag
