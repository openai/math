module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadTrellis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Junction beats: exact Fourier analysis

We prove `FaintTheory` and `TrellisTheory` (ADS station tones).

* Exact pickout on the temporal mesh via the exact Fourier theory
  (`Clk.hol_iff_pick`, `Clk.pick_mul_ne`).
* Deriving beat support from screw symmetry and analytic widths in
  each variable (`round`).
* Exact extraction and synthesis using beat-index counting
  (`read_synth`, `synth_read`).
* Drift (`Speed`): velocity is supported on the slow beats only.
  **The exponential of phase needn't be controlled by the beat width**
  (too much winding), so we control separately
  * its width on shorter scales via integration,
  * its change in data via the slow period after
    exact cancellation of the constant beat increment, and
  * the exponential of a short-scale phase increment via exact beat support.
* Reassembly of beat-trellises with sparse pricing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

open ZoomCalc Classical
open scoped ComplexConjugate
namespace Speed.Valid

theorem row {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]
    {f : A → B → C} (h : Lifts (Function.uncurry f)) (x : A) : Lifts (f x) :=
  .post (p := Function.uncurry f) (.pair (.const x) .id) h

variable [Zoom] [IntegrationTheory]

theorem lift_primitive {A R : Type} [Reps A R] {f : A → K → K}
    (hf : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry fun a t => ∫ᶻ x in 0..t, f a x) :=
  liftsOn_boxZ (.const _) (.snd .id)
    (.post (p := Function.uncurry f) (.pair (.fst (.fst .id)) (.snd .id)) hf)

theorem hol_primitive {f : K → K} {q : ℝ}
    (hf : Lifts f) (h : ∀ x, Hol f (disc q x)) (x) :
    Hol (fun t => ∫ᶻ y in 0..t, f y) (disc q x) := by
  intro g hg ge
  refine arc_boxZ (.const _) hg (fun _ _ => hf.restrict _) ?_
  intro u hu
  rw [unitZ_set_k] at hu
  have pu : Price 0 u := Price.one.of_abs_le (by simpa [abs_of_nonneg hu.1] using hu.2)
  have e (z : K) : Cart.boxMap 0 z u = z * u := by
    apply Cart.coord.injective
    ext
    simp [Cart.boxMap]
    rfl
  simp only [e]
  refine (h (x * u)).arc (hg.mul (.const _)) (fun t ht => ?_)
  rw [mem_disc, ← sub_mul]
  simpa using (mem_disc.mp (ge ht)).mul_price pu

end Speed.Valid

variable [Zoom]

/-! ## Temporal frequency mesh -/
namespace Clk

variable {c : Clk} {ω ν : K} {f g : K → KC}

theorem phase_period (ω x : K) :
    KC.phase (ω * (c.period * x)) = KC.wave (ω / c.mesh * x) := by
  unfold KC.wave; congr 1; unfold period; ring

theorem grid_wave (h : c.onGrid ω) : c.Per (fun t => KC.phase (ω * t)) := by
  intro t k hk
  beta_reduce
  rw [mul_add, KC.phase_add, phase_period, (IntK.mul h hk).wave_eq_one, mul_one]

theorem pick_eq_fourier (f : K → KC) (ω) :
    c.pick f ω = fourierCoeffZ (fun x => f (c.period * x)) (ω / c.mesh) := by
  simp only [pick, fourierCoeffZ_apply, waveZ, pairZ_k, neg_mul, KC.phase_neg,
    KC.wave_neg, phase_period]

theorem lifts_scaled (c : Clk) (hf : Lifts f) :
    Lifts (fun x => f (c.period * x)) :=
  .post (.mul (.const _) .id) hf

theorem Per.periodicZ (hf : c.Per f) :
    PeriodicZ (fun x => f (c.period * x)) := by
  intro x k hk
  beta_reduce
  rw [mul_add, hf _ _ (cartInt_k.mp hk)]

theorem period_ne_zero (hm : c.mesh ≠ 0) : c.period ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero K.pi_pos.ne') hm

theorem mesh_surj (hm : c.mesh ≠ 0) : Function.Surjective (fun ω => ω / c.mesh) :=
  fun k => ⟨k * c.mesh, mul_div_cancel_right₀ _ hm⟩

theorem period_surj (hm : c.mesh ≠ 0) : Function.Surjective (c.period * ·) :=
  fun x => ⟨c.period⁻¹ * x, mul_inv_cancel_left₀ (period_ne_zero hm) _⟩

variable [FourierTheory]

theorem pick_translate (hm : c.mesh ≠ 0) (hf : Lifts f) (hp : c.Per f)
    (hw : c.onGrid ω) (a : K) :
    c.pick (fun x => f (x + a)) ω = KC.phase (ω * a) * c.pick f ω := by
  obtain ⟨a, rfl⟩ := period_surj hm a
  simpa only [mul_add, pick_eq_fourier, waveZ, pairZ_k, phase_period, smul_eq_mul] using
    fourierCoeffZ_translate (lifts_scaled _ hf) hp.periodicZ a (cartInt_k.mpr hw)

theorem pick_const (hm : c.mesh ≠ 0) (hw : c.onGrid ω) (z : KC) :
    c.pick (fun _ => z) ω = if ω = 0 then z else 0 := by
  rw [pick_eq_fourier, fourierCoeffZ_const z (cartInt_k.mpr hw)]
  simp [hm]

theorem pick_wave (hm : c.mesh ≠ 0) (hw : c.onGrid ω) (hn : c.onGrid ν) (z : KC) :
    c.pick (fun x => KC.phase (ν * x) * z) ω = if ω = ν then z else 0 := by
  simpa only [pick_eq_fourier, phase_period, waveZ, pairZ_k,
    div_left_inj' hm, smul_eq_mul] using
    fourierCoeffZ_waveZ_smul z (cartInt_k.mpr hn) (cartInt_k.mpr hw)

theorem pick_inj (hm : c.mesh ≠ 0) (hf : Lifts f) (hp : c.Per f)
    (hg : Lifts g) (hp' : c.Per g)
    (e : ∀ ω, c.onGrid ω → c.pick f ω = c.pick g ω) : f = g := by
  funext t
  obtain ⟨x, rfl⟩ := period_surj hm t
  refine congrFun (fourierCoeffZ_inj (lifts_scaled _ hf) hp.periodicZ
    (lifts_scaled _ hg) hp'.periodicZ ?_) x
  intro k hk
  obtain ⟨ω, rfl⟩ := mesh_surj hm k
  simpa only [pick_eq_fourier] using e ω (cartInt_k.mp hk)

theorem pick_mul_ne (hm : c.mesh ≠ 0) (hf : Lifts f) (hp : c.Per f)
    (hg : Lifts g) (hp' : c.Per g)
    (hw : c.onGrid ω) (h : c.pick (fun x => f x * g x) ω ≠ 0) :
    ∃ ν, c.onGrid ν ∧ c.pick f ν ≠ 0 ∧ c.pick g (ω - ν) ≠ 0 := by
  rw [pick_eq_fourier] at h
  obtain ⟨l, hl, hn⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
    (lifts_scaled _ hf) hp.periodicZ (lifts_scaled _ hg) hp'.periodicZ
    (cartInt_k.mpr hw) h
  obtain ⟨ν, rfl⟩ := mesh_surj hm l
  refine ⟨ν, cartInt_k.mp hl, ?_⟩
  rw [← mul_ne_zero_iff, pick_eq_fourier, pick_eq_fourier, sub_div]
  exact hn

omit [FourierTheory] in
theorem scaled_hol {a : K} {p q : ℝ} (ha : Price p a)
    (hf : ∀ x, Hol f (disc q x)) (x : K) :
    Hol (fun t => f (a * t)) (disc (q - p) x) := by
  refine (hf (a * x)).comp (.mul (.const _) .id) ?_
  intro y hy
  rw [mem_disc, ← mul_sub]
  simpa using ha.mul_high (mem_disc.mp hy)

theorem hol_iff_pick (hm : c.mesh ≠ 0) (hf : Lifts f) (hp : c.Per f)
    (q : ℝ) :
    (∀ t, Hol f (disc q t)) ↔
      ∀ ω, c.onGrid ω → c.pick f ω ≠ 0 → Price (-q) ω := by
  obtain ⟨p, pm⟩ := exists_exact hm
  have two : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) two_ne_zero
  have pp : ExactPrice (-p) c.period := by
    simpa [period] using (two.mul .pi_const).div pm
  have e : (∀ t, Hol f (disc q t)) ↔
      ∀ t, Hol (fun x => f (c.period * x)) (disc (q - -p) t) := by
    refine ⟨scaled_hol pp.price, fun h => ?_⟩
    simpa only [neg_neg, sub_neg_eq_add, add_sub_cancel_right, mul_inv_cancel_left₀ pp.ne_zero]
      using scaled_hol pp.inv.price h
  rw [e, hol_iff_fourierCoeffZ (lifts_scaled _ hf) hp.periodicZ,
    (mesh_surj hm).forall]
  simp only [cartInt_k, onGrid, pick_eq_fourier]
  refine forall_congr' fun ω => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    simpa [hm] using h.mul pm.price
  · exact fun h => by simpa [sub_eq_add_neg, add_comm] using h.div pm.low

omit [FourierTheory]

variable {I R : Type}

theorem phase_mul_integral (μ : MeasureZ I) (f : I → KC) (a : KC) :
    a * (∫ᶻ i, f i ∂μ) = ∫ᶻ i, a * f i ∂μ :=
  map_integralZ μ f (LinearMap.mul K KC a)

theorem conjugate_integral (μ : MeasureZ I) (f : I → KC) :
    conj (∫ᶻ i, f i ∂μ) = ∫ᶻ i, conj (f i) ∂μ :=
  map_integralZ μ f (starLinearEquiv K).toLinearMap

theorem pick_conj (f : K → KC) (ω : K) :
    c.pick (fun x => conj (f x)) ω = conj (c.pick f (-ω)) := by
  simp only [pick, smul_eq_mul, conjugate_integral, map_mul, KC.conj_phase, neg_mul, neg_neg]

variable [GenericTheory] [IntegrationTheory] [Reps I R]

theorem pick_integral {μ : MeasureZ I} [μ.Finite] {f : I → K → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (ω : K) :
    c.pick (fun x => ∫ᶻ i, f i x ∂μ) ω = ∫ᶻ i, c.pick (f i) ω ∂μ := by
  simp only [pick, smul_eq_mul, phase_mul_integral]
  apply integralZ_swap_finite
  exact .mul
    (.phase (.neg (.mul (.const _) (.mul (.const _) (.fst .id)))))
    (hf.comp (.pair (.snd .id) (.mul (.const _) (.fst .id))) (fun _ h => ⟨h.2, trivial⟩))

theorem liftsOn_pick {V : Set I} {f : I → K → KC} {w : I → K}
    (hf : LiftsOn (Function.uncurry f) (V ×ˢ Set.univ)) (hw : LiftsOn w V) :
    LiftsOn (fun i => c.pick (f i) (w i)) V := by
  apply LiftsOn.integralZ_finite
  exact .mul
    (.phase (.neg (.mul (hw.comp (.fst .id) (fun _ h => h.1))
      (.mul (.const _) (.snd .id)))))
    (hf.comp (.pair (.fst .id) (.mul (.const _) (.snd .id))) (fun _ h => ⟨h.1, trivial⟩))

omit [GenericTheory] in
theorem hol_pick {f : K → K → KC} {V : Set K}
    (hf : ∀ i ∈ V, Lifts (f i)) (ha : ∀ t, Hol (fun i => f i t) V) (ω) :
    Hol (fun i => c.pick (f i) ω) V := by
  apply hol_integralZ
  · exact fun _ _ => (.mul (.const _) (ha _))
  · exact fun i hi => LiftsOn.integrableZ (.mul
      (.phase (.neg (.mul (.const _) (.mul (.const _) .id))))
      (.post (.mul (.const _) .id) (hf i hi)))

end Clk

/-! ## Beats

Restrict from two variables (screw quotient) to obtain support on
allowed beat frequencies. Then for functions with such frequency
support, the specific guard suffices to reconstruct losslessly.
-/
section

variable [Request] [Design] [Forecast] [FourierTheory] [GenericTheory] [IntegrationTheory]

namespace Stage
namespace FaintProof

variable {s : Stage} (hs : s.Valid)

abbrev circle : Clk := ⟨0, 0, 0, 1⟩

section Screw

include hs

omit [FourierTheory] [GenericTheory] [IntegrationTheory] in
/-- An angular Fourier frequency and a temporal Fourier frequency give
a pair of beat indices via the screw motion. -/
theorem beat_of_pair {l : ℝ} {ω j : K} (hj : circle.onGrid j)
    (hw : Price (-(l - s.fy (s.b' / 10))) ω)
    (pj : Price (-l) j)
    (hi : IntK ((ω - j * s.slow) / s.fast)) :
    ∃ u, s.Allows l u ∧ ω = s.sound u := by
  let i := (ω - j * s.slow) / s.fast
  have h : ω = i * s.fast + j * s.slow := by
    rw [div_mul_cancel₀ _ hs.clk.fast_pos.ne', sub_add_cancel]
  have pi : Price (-l) i := by
    have hn := hw.sub ((pj.mul hs.clk.slow_price).mono (by eprice [s.weight_pos]))
    rw [show i = _ from div_eq_mul_inv ..]
    apply (hn.mul hs.clk.fast_inv_price).mono
    unfold Params.fy
    exact le_of_eq (by ring)
  by_cases hz : s.slow = 0
  · refine ⟨(⟨i, hi⟩, 0), ⟨fun _ => rfl, pi, Price.zero⟩, ?_⟩
    convert h using 1
    simp [sound, Clk.tone, hz]
  · have ij : IntK j := by simpa [Clk.onGrid, circle] using hj
    exact ⟨(⟨i, hi⟩, ⟨j, ij⟩), ⟨fun e => (hz e).elim, pi, pj⟩, h⟩

theorem round {l : ℝ} {f : K → K → KC}
    (hf : Lifts (Function.uncurry f))
    (h : ∀ t v a b, IntK (s.fast * a / (2 * K.pi)) →
      IntK ((b + s.slow * a) / (2 * K.pi)) → f (t + a) (v + b) = f t v)
    (ht : ∀ t v, Hol (fun x => f x v) (disc (l - s.fy (s.b' / 10)) t))
    (hv : ∀ t v, Hol (f t) (disc l v)) :
    s.Faint l (fun t => f t 0) := by
  have lf v : Lifts (fun t => f t v) := .post (.pair .id (.const _)) hf
  have pi : (2 : K) * K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
  have me := hs.clk.mesh_pos.ne'
  have ce : circle.mesh ≠ 0 := one_ne_zero
  have pf v : s.Per (fun t => f t v) := by
    intro t k hk
    beta_reduce
    have e (z : K) : z * (s.period * k) / (2 * K.pi) = z / s.mesh * k := by
      rw [div_eq_iff pi]
      unfold Clk.period
      ring
    simpa only [add_zero] using h t v (s.period * k) 0
      (by rw [e]; exact hs.clk.fast_mesh.mul hk)
      (by rw [zero_add, e]; exact hs.clk.slow_mesh.mul hk)
  refine ⟨lf _, pf _, fun ω hw hn => ?_⟩
  have pw := (Clk.hol_iff_pick me (lf 0) (pf 0) _).mp (fun t => ht t 0) ω hw hn
  -- A surviving temporal frequency must give a nonzero periodic
  -- function of the other variable, hence a joint frequency.
  let g := fun v => s.pick (fun t => f t v) ω
  have lg : Lifts g :=
    Clk.liftsOn_pick (.post (p := Function.uncurry f) (.pair (.snd .id) (.fst .id)) hf) (.const _)
  have hg v : Hol g (disc l v) :=
    Clk.hol_pick (fun z _ => lf z) (fun t => hv t v) ω
  have pg : circle.Per g := by
    intro v k hk
    have e t : f t (v + circle.period * k) = f t v := by
      simpa only [add_zero] using h t v 0 (circle.period * k)
        (by simp)
        (by
          rw [mul_zero, add_zero, show circle.period = 2 * K.pi by
            simp [Clk.period], mul_div_cancel_left₀ _ pi]
          exact hk)
    unfold g
    simp only [e]
  obtain ⟨j, hj, nz⟩ : ∃ j, circle.onGrid j ∧ circle.pick g j ≠ 0 := by
    by_contra! e
    have eg : g = fun _ => 0 :=
      Clk.pick_inj ce lg pg (.const _) (circle.per_const _) fun j hj => by
        rw [e j hj, Clk.pick_zero]
    exact hn (congrFun eg 0)
  apply beat_of_pair hs hj pw ((Clk.hol_iff_pick ce lg pg _).mp hg j hj nz)
  let a := 2 * K.pi / s.fast
  let b := -(s.slow * a)
  have screw v : KC.phase (ω * a) * g (v + b) = g v := by
    have e (t : K) := h t v a b
      (by rw [mul_div_cancel₀ _ hs.clk.fast_pos.ne', div_self pi]; exact IntK.one)
      (by rw [neg_add_cancel, zero_div]; exact IntK.zero)
    simpa only [e] using (Clk.pick_translate me (lf (v + b)) (pf _) hw a).symm
  rw [← KC.wave_eq_one_iff]
  apply mul_right_cancel₀ nz
  rw [one_mul, KC.wave, show 2 * K.pi * ((ω - j * s.slow) / s.fast)
    = ω * a + j * b from by unfold b a; ring]
  rw [KC.phase_add, mul_assoc, ← Clk.pick_translate ce lg pg hj, ← smul_eq_mul,
    ← Clk.pick_smul]
  simp only [smul_eq_mul, screw]

end Screw

section
omit [FourierTheory] [GenericTheory] [IntegrationTheory]

theorem guard_lifts : Lifts s.Guard := by
  change Lifts (fun i => s.Guard i)
  simp only [Guard, imp_iff_not_or]
  exact .and (Beat.lifts_box .id (.const _)) (.or (.const _) (.eq (.snd .id) (.const _)))

theorem guarded {l i} (hl : l ≤ s.fullWidth) (h : s.Allows l i) : s.Guard i :=
  ⟨h.mem_beats hl, h.1⟩

theorem allowance {i} (h : s.Guard i) : s.Allows (s.fy (100 * s.b')) i :=
  ⟨h.2, (price_mem_beats (s := s) h.1).mono (by eprice [s.weight_pos])⟩

include hs in
theorem guarded_inj {i j} (hi : s.Guard i) (hj : s.Guard j) :
    s.sound i = s.sound j → i = j :=
  hs.eq_of_sound (allowance hi) (allowance hj)
end

include hs

omit [GenericTheory] [IntegrationTheory] in
theorem mix {l : ℝ} {f g : K → KC} {ω : K} (hf : s.Faint l f)
    (hg : Lifts g) (hp : s.Per g) (hw : s.onGrid ω)
    (hn : s.pick (fun t => f t * g t) ω ≠ 0) :
    ∃ i, s.Allows l i ∧ s.pick f (s.sound i) ≠ 0 ∧ s.pick g (ω - s.sound i) ≠ 0 := by
  obtain ⟨ν, hν, h, h'⟩ := Clk.pick_mul_ne hs.clk.mesh_pos.ne' hf.lifts hf.periodic hg hp hw hn
  obtain ⟨i, hi, rfl⟩ := hf.support ν hν h
  exact ⟨_, hi, h, h'⟩

omit hs [FourierTheory] in
theorem faint_integral {l : ℝ} {I R : Type} [Reps I R]
    {μ : MeasureZ I} [μ.Finite] {f : I → K → KC}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (h : ∀ i ∈ μ.set, s.Faint l (f i)) :
    s.Faint l (fun t => ∫ᶻ i, f i t ∂μ) where
  lifts := .integralZ_finite (hf.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2, h.1⟩))
  periodic t k hk := integralZ_congr' (fun i hi => (h i hi).periodic _ _ hk)
  support ω hw hn := by
    rw [Clk.pick_integral hf] at hn
    contrapose hn
    exact (integralZ_congr' (fun i hi => not_ne_iff.mp (mt ((h i hi).support _ hw) hn))).trans
      (integralZ_zero _)

omit [GenericTheory] [IntegrationTheory] in
theorem faint_wave {l : ℝ} {i} {z : KC} (h : z ≠ 0 → s.Allows l i) :
    s.Faint l (fun t => KC.phase (s.sound i * t) * z) where
  lifts := .mul (.phase (.mul (.const _) .id)) (.const _)
  periodic := (Clk.grid_wave (hs.sound_mesh i)).postcomp (· * z)
  support ω hw hn := by
    rw [Clk.pick_wave hs.clk.mesh_pos.ne' hw (hs.sound_mesh _)] at hn
    split at hn
    · exact ⟨_, h hn, ‹_›⟩
    · contradiction

omit hs [GenericTheory] [IntegrationTheory] [FourierTheory] in
theorem lifts_synth_rows {f : Beat → KC} (hf : Lifts f) :
    Lifts (Function.uncurry fun u t => KC.phase (s.sound u * t) * f u) :=
  LiftsOn.mul (.phase (.mul (.post (.fst .id) (s.lifts_sound .id)) (.snd .id))) (.post (.fst .id) hf)

theorem faint_synth {l : ℝ} {f : Beat → KC} (hf : Lifts f)
    (h : ∀ i, f i ≠ 0 → s.Allows l i) : s.Faint l (s.synth f) := by
  unfold synth
  simp only [smul_eq_mul]
  exact faint_integral ((lifts_synth_rows hf).restrict _)
    (fun i _ => faint_wave hs (h i))

theorem read_synth {l : ℝ} {f : Beat → KC} (hl : l ≤ s.fullWidth)
    (hf : Lifts f) (h : ∀ i, f i ≠ 0 → s.Allows l i) :
    s.readBeat (s.synth f) = f := by
  funext i
  rw [readBeat]
  split
  · rename_i hi
    have hr := lifts_synth_rows (s := s) hf
    unfold synth
    simp only [smul_eq_mul]
    rw [Clk.pick_integral (hr.restrict _)]
    have diag j := Clk.pick_wave hs.clk.mesh_pos.ne' (hs.sound_mesh i) (hs.sound_mesh j) (f j)
    rw [s.counts_beats.single hi.1, diag, ite_eq_left rfl]
    intro j _ ne
    by_contra hj
    rw [diag] at hj
    split at hj
    · exact ne (guarded_inj hs (guarded hl (h _ hj)) hi (Eq.symm ‹_›))
    · contradiction
  · rename_i hi
    exact (not_ne_iff.mp fun hn => hi (guarded hl (h _ hn))).symm

omit [FourierTheory] [GenericTheory] [IntegrationTheory] in
theorem read_allowed {l : ℝ} {f : K → KC} {i} (hl : l ≤ s.fullWidth)
    (hf : s.Faint l f) (hn : s.readBeat f i ≠ 0) : s.Allows l i := by
  rw [readBeat] at hn
  split at hn
  · obtain ⟨j, hj, e⟩ := hf.support _ (hs.sound_mesh _) hn
    exact guarded_inj hs ‹_› (guarded hl hj) e ▸ hj
  · contradiction

omit [GenericTheory] [IntegrationTheory] in
theorem read_inj {l : ℝ} {f g : K → KC} (hl : l ≤ s.fullWidth)
    (hf : s.Faint l f) (hg : s.Faint l g) (e : s.readBeat f = s.readBeat g) : f = g := by
  apply Clk.pick_inj hs.clk.mesh_pos.ne' hf.lifts hf.periodic hg.lifts hg.periodic
  intro ω hw
  by_cases h : ∃ i, s.Allows l i ∧ ω = s.sound i
  · obtain ⟨i, hi, rfl⟩ := h
    simpa [readBeat, guarded hl hi] using congrFun e i
  rw [not_ne_iff.mp (mt (hf.support _ hw) h), not_ne_iff.mp (mt (hg.support _ hw) h)]

omit hs [FourierTheory] in
theorem lifts_read {f : K → KC} (hf : Lifts f) : Lifts (s.readBeat f) := by
  exact LiftsOn.if_then_else guard_lifts
    (Clk.liftsOn_pick (.post (p := f) (.snd .id) hf) (s.lifts_sound .id))
    (.const 0)

theorem synth_read {f : K → KC} {l : ℝ} (hl : l ≤ s.fullWidth) (hf : s.Faint l f) :
    s.synth (s.readBeat f) = f :=
  have h := lifts_read (s := s) hf.lifts
  have ha := fun i => read_allowed hs hl hf (i := i)
  read_inj hs hl (faint_synth hs h ha) hf (read_synth hs hl h ha)

theorem hearing : s.Hearing where
  grid_wave := Clk.grid_wave
  pick_translate a hf hp hw := Clk.pick_translate hs.clk.mesh_pos.ne' hf hp hw a
  pick_support h hp := (Clk.hol_iff_pick hs.clk.mesh_pos.ne' h.lifts hp _).mp h.hol _
  guard_lifts := guard_lifts
  read_allowed := read_allowed hs
  read_synth := read_synth hs
  synth_read := synth_read hs
  round := round hs
  mixed _ := mix hs
  integral := faint_integral
  uniform hf := by
    refine ⟨hf.lifts, (Clk.hol_iff_pick hs.clk.mesh_pos.ne' hf.lifts hf.periodic _).mpr ?_⟩
    intro ω hw hn
    obtain ⟨i, hi, rfl⟩ := hf.support ω hw hn
    simpa only [neg_add, sub_eq_add_neg] using hs.price_sound hi.2
  wave hi := by simpa using faint_wave hs (z := 1) (fun _ => hi)
  const l z := by
    simpa [s.sound_zero] using faint_wave hs (z := z) (fun _ => (allows_zero (s := s) (w := l)))
  add hf hg := by
    refine ⟨hf.lifts.add hg.lifts, (hf.periodic.pair hg.periodic).postcomp (fun z => z.1 + z.2), ?_⟩
    intro ω hw hn
    contrapose hn
    rw [Clk.pick_add, not_ne_iff.mp (mt (hf.support _ hw) hn),
      not_ne_iff.mp (mt (hg.support _ hw) hn), add_zero]
  conjugate hf := by
    refine ⟨hf.lifts.conj, hf.periodic.postcomp _, ?_⟩
    intro ω hw hn
    rw [Clk.pick_conj] at hn
    obtain ⟨i, hi, h⟩ := hf.support (-ω) hw.neg (by simpa using hn)
    exact ⟨_, hi.neg, by rw [s.sound_neg, ← h, neg_neg]⟩
  mul _ hf hg := by
    refine ⟨hf.lifts.mul hg.lifts, (hf.periodic.pair hg.periodic).postcomp (fun z => z.1 * z.2), ?_⟩
    intro ω hw hn
    obtain ⟨i, hi, -, hn⟩ := mix hs hf hg.lifts hg.periodic hw hn
    obtain ⟨j, hj, h⟩ := hg.support _ (hw.sub (hs.sound_mesh i)) hn
    exact ⟨_, hi.add hj, by rw [s.sound_add, ← h, add_sub_cancel]⟩
  translate a hf := by
    refine ⟨.post (.add .id (.const _)) hf.lifts, ?_, ?_⟩
    · intro t k hk
      beta_reduce
      rw [add_right_comm]
      exact hf.periodic _ _ hk
    · intro ω hw hn
      rw [Clk.pick_translate hs.clk.mesh_pos.ne' hf.lifts hf.periodic hw] at hn
      exact hf.support ω hw (right_ne_zero_of_mul hn)

end FaintProof
end Stage
end

/-! ## Motion

Since velocities use only slow beats, their widths in time are narrow
even relative to the beat width: thinner by the valuation of the slow
frequency. We exploit this width to establish beat support of an
exponential of a phase difference.
-/

namespace Speed
open Stage Stage.FaintProof

variable [Request] [Design] [Forecast]
variable {b : Book} {v : Speed b} {s : Stage} {l : ℝ}
variable (hs : s.Valid) (vl : v.Valid s l) (hl : l ≤ s.fullWidth)

namespace Valid

include hs in
theorem reset (t : K) :
    ∃ u, Price (s.fy (-s.v 235.5)) u ∧ IntK (s.slow * (t - u) / (2 * K.pi)) := by
  by_cases h : s.slow = 0
  · exact ⟨0, .zero, by simp [h]⟩
  let a := 2 * K.pi
  have pa : Price 0 a := by
    simpa only [a, map_ofNat, zero_add] using
      (ExactPrice.real two_ne_zero).price.mul ExactPrice.pi_const.price
  have ne : a ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
  let y := s.slow * t / a
  have py : Price 0 (y - y.floor) := Price.one.of_le
    (sub_nonneg.mpr y.floor_le) (by linarith [y.lt_floor_add_one])
  refine ⟨(y - y.floor) * a * s.slow⁻¹, ?_, ?_⟩
  · simpa using (py.mul pa).mul hs.clk.slow_inv_price
  · convert IntK.floor y using 1
    change _ / a = _
    unfold y
    field_simp
    ring

theorem lifts_part (vl : v.Valid s l) : Lifts (Function.uncurry v.part) := by
  apply LiftsOn.word_dot (.fst .id)
  exact .post (.pair (.snd .id) (.snd (.fst .id))) vl.lifts

theorem lifts_part_at (vl : v.Valid s l) (w : Word b.Wave) : Lifts (v.part w) :=
  .post (p := Function.uncurry v.part) (.pair (.const w) .id) vl.lifts_part

variable (w : Word b.Wave)

include vl in
theorem rate_period {a : K} (ha : IntK (s.slow * a / (2 * K.pi))) (t) :
    v.rate s w (t + a) = v.rate s w t := by
  unfold rate synth
  refine congrArg _ (integralZ_congr' (fun u _ => ?_))
  by_cases h : v.part w u = 0
  · simp [h]
  have e : KC.phase (s.sound u * a) = 1 := by
    have pi := K.pi_pos.ne'
    convert (u.2.int.mul ha).wave_eq_one using 1
    simp only [KC.wave, sound, Clk.tone, Beat.pair_fst, Beat.pair_snd, vl.part_slow _ _ h,
      Zed.val_zero, zero_mul, zero_add]
    congr 1
    field_simp
  rw [mul_add, KC.phase_add, e, mul_one]

include vl
variable [GenericTheory]

theorem rate_real (t : K) : (v.rate s w t : KC) = s.synth (v.part w) t := by
  let f := fun u => KC.phase (s.sound u * t) * v.part w u
  have lift : Lifts f := .mul (.phase (.mul (s.lifts_sound .id) (.const _))) (vl.lifts_part_at _)
  have star u : conj (f u) = f (-u) := by simp [f, s.sound_neg, vl.part_sym]
  have h : conj (s.synth (v.part w) t) = s.synth (v.part w) t := by
    unfold synth; simp only [smul_eq_mul]
    change conj (integralZ _ f) = _
    simp only [Clk.conjugate_integral, star]
    exact beats_neg (lift.restrict _)
  apply KC.ext
  · rw [rate, KC.ofK_re]
  · have k := congrArg KC.im h
    rw [KC.conj_im, neg_eq_self] at k
    rw [k, KC.ofK_im]

theorem lifts_rate : Lifts (Function.uncurry (v.rate s)) := by
  refine LiftsOn.re (.integralZ_finite ?_)
  simp only [smul_eq_mul]
  exact .mul (.phase (.mul (.post (.snd .id) (s.lifts_sound .id)) (.snd (.fst .id))))
    (.post (p := Function.uncurry v.part) (.pair (.fst (.fst .id)) (.snd .id)) vl.lifts_part)

theorem lifts_rate_at : Lifts (v.rate s w) :=
  row (f := v.rate s) (vl.lifts_rate) w

theorem rate_lip {v' : Speed b} (vl' : v'.Valid s l)
    {p : ℝ} (h : ∀ i u, Price p (v.entry i u - v'.entry i u))
    (t : K) :
    Price (-s.fy (70 * s.b') + p) (v.rate s w t - v'.rate s w t) := by
  have part (u : Beat) : Price p (v.part w u - v'.part w u) := by
    induction w using byWord with
    | zero => rw [part_zero, part_zero, sub_self]; exact .zero
    | one i => rw [part_one, part_one]; exact h i _
    | add _ _ a b =>
      rw [part_add, part_add, add_sub_add_comm]
      exact a.add b
    | neg _ a =>
      rw [part_neg, part_neg]
      simpa only [sub_eq_add_neg, neg_add] using a.neg
  rw [rate, rate, ← KC.sub_re, ← s.synth_sub]
  apply Price.re
  unfold synth
  simp only [smul_eq_mul]
  exact price_integralZ_finite s.price_beats_mass
    ((LiftsOn.mul (.phase (.mul (s.lifts_sound .id) (.const _)))
      ((vl.lifts_part_at w).sub (vl'.lifts_part_at w))).restrict _) fun u _ =>
    by simpa using (Price.phase (s.sound u * t)).mul (part u)

include hl in
theorem rate_weak (t : K) :
    Price (s.fy (s.v 231.29)) (v.rate s w t - v.dc w) := by
  let f := fun u => KC.phase (s.sound u * t) * v.part w u
  have lift : Lifts f := .mul (.phase (.mul (s.lifts_sound .id) (.const _))) (vl.lifts_part_at _)
  let g := fun u => if u = 0 then f u else 0
  have lg : Lifts g := .if_then_else (.eq .id (.const 0)) lift (.const _)
  have zero : g 0 = (v.dc w : KC) := by simp [g, f, s.sound_zero, vl.cast_dc]
  have d : (∫ᶻ u, g u ∂s.beats) = (v.dc w : KC) := by
    rw [s.counts_beats.single (Allows.zero.mem_beats hl), zero]
    exact fun _ _ h => ite_eq_right h
  have eq : v.rate s w t - v.dc w = (∫ᶻ u, f u - g u ∂s.beats).re := by
    rw [integralZ_sub, d, KC.sub_re, KC.ofK_re]
    unfold rate synth
    simp only [f, smul_eq_mul]
  have cheap u : Price (s.fy (s.v 231.3)) (f u - g u) := by
    unfold g; split
    · rw [sub_self]; exact .zero
    · rw [sub_zero]
      simpa only [f, zero_add] using (Price.phase (s.sound u * t)).mul (vl.part_weak w u ‹_›)
  rw [eq]
  exact ((price_integralZ_finite s.price_beats_mass ((lift.sub lg).restrict _)
    (fun u _ => cheap u)).re.mono (by eprice [s.weight_pos]))

include hl in
theorem rate_price (t : K) : Price (s.fy 100) (v.rate s w t) := by
  have h : Price (s.fy 100) (v.rate s w t - v.dc w) :=
    (vl.rate_weak hl w t).mono (by eprice [s.weight_pos])
  simpa only [sub_add_cancel] using h.add (vl.price_dc w)

variable [IntegrationTheory]

theorem lifts_phase : Lifts (Function.uncurry (v.phase s)) :=
  lift_primitive (f := v.rate s) (vl.lifts_rate)

theorem lifts_phase_at : Lifts (v.phase s w) :=
  row (f := v.phase s) (vl.lifts_phase) w

theorem slope (t : K) : difZ (v.phase s w) t 1 = v.rate s w t :=
  (hasDifZ_primitive (a := 0) (vl.lifts_rate_at w) (Set.subset_univ _) .univ).difZ

theorem phase_sub (t u : K) :
    v.phase s w u - v.phase s w t = ∫ᶻ x in t..u, v.rate s w x :=
  (sub_eq_iff_eq_add'.mpr (boxZ_add_k ((vl.lifts_rate_at w).restrict _)).symm)

theorem phase_push (a t : K) :
    v.phase s w (t + a) - v.phase s w t = ∫ᶻ x in 0..a, v.rate s w (x + t) := by
  rw [boxZ_translate ((vl.lifts_rate_at w).restrict _), zero_add, add_comm a,
    vl.phase_sub]

/-- The phase increment over a slow-frequency period
is constant; exchange the period with the other increment. -/
theorem phase_increment {a : K} (ha : IntK (s.slow * a / (2 * K.pi))) (t : K) :
    v.phase s w (t + a) - v.phase s w t = v.phase s w a := by
  rw [sub_eq_iff_eq_add', add_comm t, ← sub_eq_iff_eq_add]
  rw [vl.phase_push]
  simp only [vl.rate_period w ha]
  rfl

section Local

include hl in
theorem phase_cost {t u : K} {p : ℝ} (h : Price p (u - t)) :
    Price (p + s.fy 100) (v.phase s w u - v.phase s w t) := by
  rw [vl.phase_sub]
  exact price_integralZ_finite (by rwa [boxZ_mass_k]) ((vl.lifts_rate_at w).restrict _)
    fun _ _ => vl.rate_price hl _ _

variable [ElemTheory]

theorem hol_rate {q Y : ℝ} (ys : Price Y s.slow) (hq : l - Y ≤ q) (t) :
    Hol (v.rate s w) (disc q t) := by
  have hol : Hol (s.synth (v.part w)) (disc q t) := by
    unfold synth; simp only [smul_eq_mul]
    apply hol_integralZ
    · intro u _
      by_cases h : v.part w u = 0
      · simp only [h, mul_zero]
        exact .const _
      have al := vl.part_allowed _ _ h
      have us := vl.part_slow _ _ h
      have cheap : Price (-q) (s.sound u) := by
        simp only [sound, Clk.tone, Beat.pair_fst, us, Zed.val_zero, zero_mul, zero_add]
        exact (al.2.2.mul ys).mono (by linarith)
      refine Hol.mul ((hol_phase (s.sound u * t)).comp (.mul (.const _) .id) ?_) (.const _)
      intro x hx
      rw [mem_disc, ← mul_sub]
      simpa using cheap.mul_high (mem_disc.mp hx)
    · exact fun _ _ => LiftsOn.integrableZ
        ((LiftsOn.mul (.phase (.mul (s.lifts_sound .id) (.const _)))
          (vl.lifts_part_at w)).restrict _)
  exact hol.linear KC.reₗ

theorem hol_phase_range {q Y : ℝ} (ys : Price Y s.slow) (hq : l - Y ≤ q) (t) :
    Hol (v.phase s w) (disc q t) :=
  hol_primitive (vl.lifts_rate_at w) (vl.hol_rate w ys hq) t

include hs hl

theorem width : UniformZ (-s.fy 100) (v.phase s w) :=
  ⟨vl.lifts_phase_at w,
    vl.hol_phase_range w hs.clk.slow_price (by eprice [s.weight_pos, hl])⟩

theorem width_exp : UniformZ (-s.fy 100) (fun t => KC.phase (v.phase s w t)) := by
  refine ⟨(vl.lifts_phase_at w).phase, fun t =>
    (hol_phase (v.phase s w t)).comp ((vl.width hs hl w).hol _) ?_⟩
  intro u hu
  obtain ⟨p, hp, h⟩ := mem_disc.mp hu
  exact mem_disc.mpr ((vl.phase_cost hl w h).high (by linarith))

end Local

include hs hl

variable [FourierTheory]

theorem pick_rate (x : K) :
    s.pick (fun t => (v.rate s w (t + x) : KC)) 0 = ↑(v.dc w) := by
  simp only [vl.rate_real w]
  have lift := vl.lifts_part_at w
  have h := faint_synth hs lift (vl.part_allowed w)
  rw [Clk.pick_translate hs.clk.mesh_pos.ne' h.lifts h.periodic s.onGrid_zero, zero_mul,
    KC.phase_zero, one_mul, vl.cast_dc]
  simpa only [readBeat, s.sound_zero, ite_eq_left (guarded hl (allows_zero))] using
    congrFun (read_synth hs hl lift (vl.part_allowed w)) 0

/-- Identify that constant by picking at frequency zero. -/
theorem phase_period {a : K} (ha : IntK (s.slow * a / (2 * K.pi))) (t : K) :
    v.phase s w (t + a) - v.phase s w t = a * v.dc w := by
  rw [vl.phase_increment w ha]
  have constant :
      (fun _ : K => (v.phase s w a : KC)) = fun t =>
        ∫ᶻ x in 0..a, (v.rate s w (t + x) : KC) := by
    funext t
    rw [← vl.phase_increment w ha t, vl.phase_push]
    simp only [add_comm t]
    exact map_integralZ _ _ (Algebra.linearMap K KC)
  have e := congrArg (fun f => s.pick f 0) constant
  beta_reduce at e
  rw [Clk.pick_const hs.clk.mesh_pos.ne' s.onGrid_zero, ite_eq_left rfl,
    Clk.pick_integral] at e
  · simp only [vl.pick_rate hs hl, integralZ_const, boxZ_mass_k, sub_zero] at e
    have k := congrArg KC.re e
    simpa using k
  · exact LiftsOn.ofK (.post (.add (.snd .id) (.fst .id)) (vl.lifts_rate_at w))

theorem periodic : s.Per (fun t => KC.phase (v.phase s w t)) := by
  intro t k hk
  beta_reduce
  have h : IntK (s.slow * (s.period * k) / (2 * K.pi)) := by
    rw [show _ / (2 * K.pi) = s.slow / s.mesh * k from (div_eq_iff
      (mul_ne_zero two_ne_zero K.pi_pos.ne')).mpr (by unfold Clk.period; ring)]
    exact hs.clk.slow_mesh.mul hk
  rw [sub_eq_iff_eq_add.mp (vl.phase_period hs hl w h t), KC.phase_add,
    mul_comm _ (v.dc w), Clk.phase_period,
    (IntK.mul (vl.dc_mesh w) hk).wave_eq_one, one_mul]

theorem lip {v' : Speed b} (vl' : v'.Valid s l) {p : ℝ} (hd : v.dc w = v'.dc w)
    (hp : ∀ i u, Price p (v.entry i u - v'.entry i u)) (t : K) :
    Price (p - s.fy (s.v 235.51)) (KC.phase (v.phase s w t) - KC.phase (v'.phase s w t)) := by
  -- Recenter time by the slow period, cancelling out phase increments.
  obtain ⟨u, pu, h⟩ := reset hs t
  apply Price.phase_sub
  rw [← add_sub_cancel u t,
    sub_eq_iff_eq_add.mp (vl.phase_period hs hl w h u),
    sub_eq_iff_eq_add.mp (vl'.phase_period hs hl w h u),
    hd, add_sub_add_left_eq_sub]
  rw [phase, phase, ← integralZ_sub]
  apply (price_integralZ_finite (p := s.fy (-s.v 235.5)) (by rwa [boxZ_mass_k, sub_zero])
    (((vl.lifts_rate_at w).sub (vl'.lifts_rate_at w)).restrict _)
    (fun _ _ => vl.rate_lip w vl' hp _)).mono
  eprice [s.weight_pos]

variable [ElemTheory]

theorem delay (a : K) (ha : Price (-s.fy 10) a) :
    s.Faint l (fun t => KC.phase (v.phase s w (t + a) - v.phase s w t)) := by
  obtain ⟨Y, cheap, cheap', fast⟩ :
      ∃ Y, Price Y s.slow ∧ Price (-Y) s.slow⁻¹ ∧ s.fy (s.b' / 10) ≤ Y := by
    by_cases h : s.slow = 0
    · rw [h, inv_zero]
      exact ⟨_, .zero, .zero, le_rfl⟩
    obtain ⟨Y, hy⟩ := exists_exact h
    exact ⟨Y, hy.price, hy.low.inv, (hs.clk.slow_price.mono
      (by eprice [s.weight_pos])).le hy.low⟩
  let g := fun t => v.phase s w (t + a) - v.phase s w t
  let e := fun t => KC.phase (g t)
  have gg (t : K) : g t ∈ disc 0 0 := by
    rw [mem_disc, sub_zero]
    exact (vl.phase_cost hl w (by simpa using ha)).high (by eprice [s.weight_pos])
  have hg := vl.hol_phase_range w cheap le_rfl
  have he (t) : Hol e (disc (l - Y) t) := by
    refine (hol_phase 0).comp (f := g)
      (((hg (t + a)).comp (.add .id (.const a)) ?_).sub (hg _)) (fun x _ => gg x)
    intro x hx
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact hx
  have per t b (h : IntK (s.slow * b / (2 * K.pi))) : e (t + b) = e t := by
    simp only [e, g]
    rw [add_right_comm t b, sub_eq_iff_eq_add.mp (vl.phase_increment w h (t + a)),
      sub_eq_iff_eq_add.mp (vl.phase_increment w h t), add_sub_add_left_eq_sub]
  have lf := vl.lifts_phase_at w
  have le' : Lifts e := ((lf.comp (.add .id (.const _)) (fun _ _ => trivial)).sub lf).phase
  suffices h : s.Faint l (fun t => e (t + 0 * s.slow⁻¹)) by
    simpa only [zero_mul, add_zero, e, g] using h
  -- Vary a spectator angle to exhibit screw symmetry. All velocity
  -- beat frequencies are multiples of the slow frequency, so this is
  -- just another time shift. Its cost Y is exactly what is saved on
  -- the spectral width.
  apply round hs (f := fun t z => e (t + z * s.slow⁻¹))
  · exact le'.comp (.add (.fst .id) (.mul (.snd .id) (.const _))) (fun _ _ => trivial)
  · intro t z a b _ h
    rw [add_mul, add_add_add_comm]
    apply per
    by_cases hz : s.slow = 0
    · simp [hz]
    rw [mul_add, mul_comm b, mul_inv_cancel_left₀ hz, add_comm]
    exact h
  · intro t z
    refine (he (t + z * s.slow⁻¹)).comp (.add .id (.const _)) (fun x hx => ?_)
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact (mem_disc.mp hx).mono (sub_le_sub_left fast _)
  · intro t z
    refine (he (t + z * s.slow⁻¹)).comp (.add (.const _) (.mul .id (.const _))) (fun x hx => ?_)
    rw [mem_disc, add_sub_add_left_eq_sub, ← sub_mul, sub_eq_add_neg l]
    exact (mem_disc.mp hx).mul_price cheap'

theorem motion : v.Motion s l where
  lifts_part := vl.lifts_part
  lifts_rate := vl.lifts_rate
  lifts_phase := vl.lifts_phase
  rate_real w := vl.rate_real w
  weak w := vl.rate_weak hl w
  slope w := vl.slope w
  periodic w := vl.periodic hs hl w
  uniform_phase w := vl.width hs hl w
  uniform_exp w := vl.width_exp hs hl w
  delay w := vl.delay hs hl w
  lip hv' w := vl.lip hs hl w hv'

end Valid
end Speed

end
public section

open ZoomCalc

theorem makeFaintTheory [FourierTheory] [IntegrationTheory] [ElemTheory] [GenericTheory] :
    FaintTheory where
  hearing := Stage.FaintProof.hearing
  motion hs hv hl := hv.motion hs hl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeFaintTheory

end

/-!
# Mounting beat data

ADS jbelt and dstations. Sparsity is only needed when charging
for reassembling a high table over *many markers* simultaneously.
Products and equations at individual modes will be taken before
that reassembly. Modulations have good width, and removing DC from
a modulation is compatible with our bands.
-/

public section
noncomputable section

section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped ZoomCalc.Tablet

section

open Set

variable {T R B S : Type} [Reps T R]
  [Reps B S] [Arcs B]

/-- Uniform jointly liftable family. -/
structure Roll (w : ℝ) (f : T → K4 → B) : Prop where
  lifts : Lifts (Function.uncurry f)
  width (t) : UniformZ w (f t)

theorem sum_entry {U : Type} (μ : MeasureZ U) (f : U → Matrix (Fin 4) (Fin 4) KC) (i j) :
    integralZ μ f i j = ∫ᶻ u, f u i j ∂μ :=
  map_integralZ μ f (Matrix.entryLinearMap K KC i j)

namespace Roll

variable {w : ℝ} {f : T → K4 → B}

theorem pre {U V : Type} [Reps U V] (h : Roll w f) {p : U → T} (hp : Lifts p) :
    Roll w (fun u => f (p u)) :=
  ⟨((LiftsOn.id.fst.post hp).pair (.snd .id)).post h.lifts, fun _ => h.width _⟩

theorem slice (h : Roll w f) (x : K4) : Lifts (fun t => f t x) :=
  (LiftsOn.id.pair (.const x)).post h.lifts

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

variable [IntegrationTheory] [GenericTheory]

theorem sum (h : Roll w f) (μ : MeasureZ T) [μ.Finite] :
    UniformZ w (fun x => ∫ᶻ t, f t x ∂μ) := by
  constructor
  · exact LiftsOn.integralZ_finite ((LiftsOn.id.snd.pair (.fst .id)).post h.lifts)
  · intro x
    exact hol_integralZ (fun t _ => (h.width t).hol x)
      (fun y _ => ((h.slice y).restrict _).integrableZ)

theorem partialSum {U V : Type} [Reps U V] {f : U × T → K4 → B}
    (h : Roll w f) (μ : MeasureZ T) [μ.Finite] :
    Roll w (fun u x => ∫ᶻ t, f (u, t) x ∂μ) := by
  constructor
  · exact LiftsOn.integralZ_finite
      (((LiftsOn.id.fst.fst.pair (.snd .id)).pair LiftsOn.id.fst.snd).post h.lifts)
  · exact fun u => (h.pre ((LiftsOn.const u).pair .id)).sum μ

end Roll
end

variable [Request] [Design] [Forecast]

/-- Valid inputs through the last band. -/
structure Stand (s : Stage) {b : Book} (v : Speed b) : Prop where
  hs : s.Valid
  hb : b.Valid s
  hv : v.Valid s s.lastBand

variable {s : Stage} {b : Book} {v : Speed b}

theorem Stand.bark [BarkTheory] (t : Stand s v) : b.Bark s :=
  t.hb.bark t.hs

theorem Stand.motion [FaintTheory] (t : Stand s v) : v.Motion s s.lastBand :=
  FaintTheory.motion t.hs t.hv (by eprice [s.weight_pos])

theorem Stand.dc (t : Stand s v) (m : Ink b.Wave) : s.seed (v.dc m.word) :=
  (t.hv.price_dc m.word).mono (by eprice [s.weight_pos])

private theorem sound (hs : s.Valid) {u : Beat} (h : s.Allows s.lastBand u) :
    s.seed (s.sound u) :=
  (hs.price_sound h.2).mono (by eprice [s.weight_pos])

theorem Stand.dent (t : Stand s v) (m : Ink b.Wave) {u : Beat} (h : s.Allows s.lastBand u) :
    s.seed (v.dent s m u) :=
  (t.dc m).add (sound t.hs h)

/-- Short time variation on the working width disc. -/
theorem time_change (hs : s.Valid) {X Y} (hy : Y ∈ disc s.bandR X) :
    High 0 (s.frame.t Y - s.frame.t X) := by
  rw [show s.frame.t Y - s.frame.t X = s.frame.t (Y - X) from (map_sub s.frame.tLin Y X).symm]
  have h := mem_disc.mp hy
  have hd := hs.frame.drift
  have a : Price s.peel s.frame.α := Price.mon _
  exact .add (((a.mul hd.ct_price).mul_high (h.apply 0)).mono (by eprice [s.weight_pos]))
    ((hd.τ_price.mul_high (h.apply 3)).mono (by eprice [s.weight_pos]))

section

variable [FaintTheory] (t : Stand s v)
include t

private theorem phase_wide (m : Ink b.Wave) :
    UniformZ s.bandR (fun X => KC.phase (v.phase s m.word (s.frame.t X))) :=
  (t.motion.uniform_exp m.word).comp
    ⟨.linear .id s.frame.tLin, fun _ => .linear .id s.frame.tLin⟩
    fun _ _ h => mem_disc.mpr ((time_change t.hs h).mono (by eprice [s.weight_pos]))

theorem Stand.lifts_dc : Lifts (fun m : Ink b.Wave => v.dc m.word) :=
  ((LiftsOn.id.ink_word.pair (.const 0)).post t.motion.lifts_part).re

theorem Stand.lifts_swing :
    Lifts (fun z : Ink b.Wave × K4 => v.swing s z.1.word (s.frame.t z.2)) := by
  have r : Lifts (fun z : Ink b.Wave × K4 => s.frame.t z.2) :=
    LiftsOn.id.snd.linear s.frame.tLin
  exact ((LiftsOn.id.fst.ink_word.pair r).post t.motion.lifts_phase).sub
    ((LiftsOn.id.fst.post t.lifts_dc).mul r)

end

theorem Params.Misted.stored {A : Type} [Zero A] {r} {f : K4 → A}
    (hf : s.Misted r f) (hr : 0.1 * s.w ≤ r) : s.Stored f :=
  hf.mono hr

theorem Stand.width [BarkTheory] (t : Stand s v)
    {m : Ink b.Wave} {δ r} {f : MF} (hc : b.Cane s m δ f) (hf : s.Misted r f)
    (hr : 0.1 * s.w ≤ r) (hn : f ≠ 0 → s.seed δ ∧ m.card ≤ s.shelves) :
    UniformZ s.bandR f := by
  by_cases h : f = 0
  · rw [h]; exact .const _
  refine .matrix fun i j =>
    t.bark.uniform (t.bark.matrix.mp hc i j) (hn h).1 (hn h).2 ?_
  intro X hx
  exact hf.stored hr X (fun e => hx (congrArg (· i j) e))

theorem Stand.entry_width [BarkTheory] (t : Stand s v)
    {k r h} (f : v.Trellis s k r h) (hr : 0.1 * s.w ≤ r) (hk : k ≤ s.shelves) (m u) :
    UniformZ s.bandR (h m u) :=
  t.width (f.cane m u) (f.stored m u) hr fun hn =>
    ⟨t.dent m (f.support m u hn).2.2.2, (f.support m u hn).1.trans hk⟩

theorem Stand.toRoll [BarkTheory] (t : Stand s v)
    {k r h} (f : v.Trellis s k r h) (hr : 0.1 * s.w ≤ r) (hk : k ≤ s.shelves) :
    Roll s.bandR (Function.uncurry h) :=
  ⟨((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair (.snd .id)))).post f.lifts,
   fun i => t.entry_width f hr hk i.1 i.2⟩

namespace TrellisProof

open Speed

theorem pour_rinse (s : Stage) (v : Speed b) (m : Ink b.Wave) (f : Beat → MF) :
    v.pour s m (fun u => v.rinse s m (f u)) = v.pourDC s m f := by
  funext X
  simp only [pour, pourDC, rinse, integralZ_csmul, swing, sub_eq_add_neg, KC.phase_add, mul_smul]

section
variable [BarkTheory]
variable (t : Stand s v)
include t

private theorem shift {m : Ink b.Wave} {δ ε} (hm : m.card ≤ s.shelves)
    (hd : s.seed δ) (he : s.seed ε) {f : MF} (hf : b.Cane s m ε f) :
    b.Cane s m (δ + ε) (fun X => KC.phase (δ * s.frame.t X) • f X) := by
  refine t.bark.matrix.mpr fun i j => ?_
  have := t.bark.mul (t.bark.wave hd) (t.bark.matrix.mp hf i j) hd he (by rwa [zero_add])
  rw [zero_add] at this
  exact this

private theorem cane_rinse {m : Ink b.Wave} {u} {f : MF}
    (hm : m.card ≤ s.shelves) (hu : s.Allows s.lastBand u) :
    b.Cane s m (s.sound u) (v.rinse s m f) ↔ b.Cane s m (v.dent s m u) f := by
  constructor
  · intro h
    have := shift t hm (t.dc m) (sound t.hs hu) h
    simp only [rinse, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero,
      one_smul] at this
    exact this
  · intro h
    have := shift t hm (t.dc m).neg (t.dent m hu) h
    simp only [dent, neg_add_cancel_left, neg_mul] at this
    exact this

private theorem rinsed {k r h} (f : v.Trellis s k r h) (hk : k ≤ s.shelves) (m) :
    b.Spray s r s.lastBand m (fun u => v.rinse s m (h m u)) := by
  have hz u (e : h m u = 0) : v.rinse s m (h m u) = 0 := by
    funext X; simp [rinse, e]
  refine ⟨?_, fun u hn => (f.support _ _ (mt (hz u) hn)).2.2.2, ?_, ?_⟩
  · have e : Lifts (fun z : Beat × K4 => KC.phase (-(v.dc m.word * s.frame.t z.2))) :=
      (LiftsOn.mul (.const _) (.linear (.snd .id) s.frame.tLin)).neg.phase
    exact e.smul ((LiftsOn.pair (.const m) .id).post f.lifts)
  · intro u
    by_cases e : h m u = 0
    · rw [hz _ e]
      exact t.bark.matrix.mpr fun _ _ => t.bark.zero ..
    have g := f.support _ _ e
    exact (cane_rinse t (g.1.trans hk) g.2.2.2).mpr (f.cane m u)
  · intro u X hn
    exact f.stored m u X fun e => hn (by simp [rinse, e])

end

omit [Request] [Design] [Forecast] in
private theorem sym_sum {A : Type} (μ : MeasureZ A) {f : A → KM}
    (h : ∀ a, (f a).IsSymm) : (integralZ μ f).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply, sum_entry, sum_entry]
  exact integralZ_congr fun a _ => (h a).apply _ _

variable [GenericTheory]

private theorem beat_conj {f : Beat → KC} (h : Lifts f) :
    conj (∫ᶻ u, f u ∂s.beats) = ∫ᶻ u, conj (f (-u)) ∂s.beats := by
  rw [← Stage.beats_neg (h.restrict _), conj_integralZ]

private theorem unit_price {f : Beat → KM} {p} (a : K)
    (hf : Lifts f) (hp : ∀ u, Price p (f u)) :
    Price (p - s.fy 1) (KC.phase a • integralZ s.beats f) :=
  ((Price.phase a).smul (Stage.price_beats (hf.restrict _) (fun u _ => hp u))).mono
    (by eprice [s.weight_pos])

section
variable [IntegrationTheory] [BarkTheory] [FaintTheory] (t : Stand s v)
include t

private theorem report {m : Ink b.Wave} {h : Beat → MF} {r l}
    (hr : 0.1 * s.w ≤ r) (hl : l ≤ s.lastBand) (hm : m.card ≤ s.shelves)
    (f : b.Spray s r l m h) : v.PourReport s m h := by
  have u : Roll s.bandR h :=
    ⟨f.lifts, fun u => t.width (f.cane u) (f.stored u) hr fun hn =>
      ⟨sound t.hs ((f.allowed u hn).mono hl), hm⟩⟩
  refine ⟨(phase_wide t m).smul (u.sum s.beats), ?_, ?_, ?_⟩
  · intro p X
    exact unit_price _ (u.slice X)
  · exact fun g X => (sym_sum _ (fun i => g i X)).smul _
  · funext X
    apply Matrix.ext
    intro i j
    simp only [bar, pour, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Ink.word_flip, phase_neg, KC.conj_phase, sum_entry, beat_conj ((u.slice X).entry i j)]

private theorem outer {k r h} (f : v.Trellis s k r h)
    (hr : 0.1 * s.w ≤ r) (hk : k ≤ s.shelves) :
    Roll s.bandR (fun m => v.pourDC s m (h m)) := by
  have u := t.toRoll f hr hk
  refine ⟨t.lifts_swing.phase.smul (u.partialSum s.beats).lifts, ?_⟩
  intro m
  by_cases hm : m.card ≤ s.shelves
  · rw [← pour_rinse]
    exact (report t hr le_rfl hm (rinsed t f hk m)).uniform
  have hz : h m = 0 := funext fun i =>
    of_not_not fun hn => hm ((f.support _ i hn).1.trans hk)
  have : v.pourDC s m (h m) = fun _ => 0 := by
    rw [hz]
    exact funext (pourDC_zero v s m)
  rw [this]
  exact .const _

end

end TrellisProof

/-- Reassembly price for a sparse table. -/
theorem Book.Sparse.reassemble [GenericTheory] {A R : Type}
    [Reps A R] [Arcs A] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] {k} {f : Ink b.Wave → A}
    (h : b.Sparse s f) (hf : Lifts f) (supp : ∀ m, f m ≠ 0 → m.card ≤ k)
    {p} (hp : ∀ m, Price p (f m)) :
    Price (-s.fy 20 + p) (∫ᶻ m, f m ∂Ink.countZ b.Wave k) := by
  obtain ⟨I, _, ⟨r, hr, bnd⟩, covers⟩ := h
  have := bnd.tabular
  have e : (∫ᶻ m, f m ∂Ink.countZ b.Wave k) = ∫ᶻ m : I, f m ∂tabZ I := by
    erw [Ink.countZ, MeasureZ.integralZ_map]
    refine tabInt_rel (p := fun i j => i.val = j.val)
      (LiftsOn.id.fst.val.eq LiftsOn.id.snd.val) (LiftsOn.id.val.post hf)
      (fun _ _ _ h h' => Subtype.ext (h.trans h'.symm))
      (fun _ _ _ h h' => Subtype.ext (h.symm.trans h')) (fun _ _ => congrArg f) ?_ ?_
    · exact fun i n => of_not_not fun h => n ⟨⟨_, covers i h⟩, rfl⟩
    · exact fun j n => of_not_not fun h => n ⟨⟨_, supp j h⟩, rfl⟩
  rw [e]
  exact price_tabInt (hr.of_le tabCard_nonneg bnd.bound) (LiftsOn.id.val.post hf)
    (fun _ => hp _)

theorem Speed.Trellis.reassemble [GenericTheory] {k r h} (t : v.Trellis s k r h)
    {A R : Type}
    [Reps A R] [Arcs A] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : Ink b.Wave → A}
    (hf : Lifts f) (supp : ∀ m, h m = 0 → f m = 0) {p} (hp : ∀ m, Price p (f m)) :
    Price (-s.fy 20 + p) (∫ᶻ m, f m ∂Ink.countZ b.Wave k) := by
  refine (t.sparse.mono supp).reassemble hf ?_ hp
  intro m hm
  by_contra hc
  exact hm (supp m (funext fun i => of_not_not fun n => hc (t.support _ i n).1))

namespace TrellisProof
open Speed

variable [GenericTheory]

private theorem flipDC {k r h} (f : v.Trellis s k r h) (m X i j) :
    conj (v.pourDC s m (h m) X i j) = v.pourDC s m.flip (h m.flip) X i j := by
  have l : Lifts (fun u => h m u X i j) :=
    ((LiftsOn.pair (.const m) (LiftsOn.id.pair (.const X))).post f.lifts).entry i j
  have eq u : conj (h m (-u) X i j) = h m.flip u X i j := by
    change bar (h m (-u)) X i j = _
    rw [f.real, neg_neg]
  simp only [pourDC, Matrix.smul_apply, smul_eq_mul, sum_entry, map_mul, KC.conj_phase,
    Ink.word_flip, swing_neg, beat_conj l, eq]

variable [IntegrationTheory] [FaintTheory] [BarkTheory]

private theorem trellis (t : Stand s v) {k r h} (hr : 0.1 * s.w ≤ r) (hk : k ≤ s.shelves)
    (f : v.Trellis s k r h) : v.TrellisReport s k r h := by
  have u := outer t f hr hk
  refine ⟨rinsed t f hk, u.lifts, u.sum _, ?_, ?_, ?_⟩
  · funext X
    apply Matrix.ext
    intro i j
    simp only [bar, sumAll, Matrix.map_apply, sum_entry, conj_integralZ, flipDC f]
    exact Ink.countZ_flip (((u.slice X).entry i j).restrict _)
  · intro X
    exact sym_sum _ (fun m => (sym_sum _ (fun i => f.sym m i X)).smul _)
  · intro p X hp
    refine (f.reassemble (u.slice X) ?_ (p := p - s.fy 1) ?_).mono (by eprice [s.weight_pos])
    · intro m e
      rw [e]
      exact pourDC_zero ..
    · intro m
      exact unit_price _
        ((LiftsOn.pair (.const m) (LiftsOn.id.pair (.const X))).post f.lifts) (hp m)

private theorem garden {l : ℝ} (hs : s.Valid) (hb : b.Valid s)
    (hv : v.Valid s l) (hl : l ≤ s.lastBand) : v.Garden s :=
  let t : Stand s v :=
    ⟨hs, hb, { hv with allowed := fun i u h => (hv.allowed i u h).mono hl }⟩
  ⟨report t, trellis t, pour_rinse s v, cane_rinse t⟩

end TrellisProof

end

open ZoomCalc
theorem makeTrellisTheory [GenericTheory] [IntegrationTheory] [FaintTheory] [BarkTheory] :
    TrellisTheory where
  garden := TrellisProof.garden

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeTrellisTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
