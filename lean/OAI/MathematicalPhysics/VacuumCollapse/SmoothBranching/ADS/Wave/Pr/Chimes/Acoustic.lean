module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Pole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIExpanded
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# The acoustic estimate

Reflecting proof, ADS iprice. Compare physical forecasts with
flat scores on a full station:
* unwind each chime and return to cell times
* there, lamp is predicted by cell tide after scaling
* time integral thus predicted by packet Ward operator
* with near-identity pose the first-order shift gives the jab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Pose hypothesis -/

open Ext

def axisPart (h : Lever → K) := fun j => h (some j)

def pose (g : Lab.LabTen) (δ : KV 2) := getQ (centerConn g) * turntable (-δ 1)

/-- The shift has these four components to first order. -/
structure Swing (G : Grid) (Q : KMat 3 3) (d : K) (h : Lever → K) : Prop where
  small : Price pitch h
  clock : Price (2*pitch) (d / G.u 0 - h none)
  turn : Price (2*pitch) (Qᵀ - 1 - Lab.skewAxle (axisPart h))

def shifted (Q : KMat 3 3) (e : K) (χ : Signal) : Signal :=
  fun t => Spectrum.observe Qᵀ (χ (t+e))

namespace Swing

variable {G : Grid} {Q : KMat 3 3} {d : K} {h : Lever → K}
  (s : Swing G Q d h)
include s

theorem turn_small : Price pitch (Qᵀ - 1) := by
  have a : Price pitch (axisPart h) := fun _ => s.small _
  zprice [skew_price a, s.turn]

theorem price : Price 0 Q := by
  have t : Price 0 Qᵀ := by zprice [s.turn_small]
  exact fun i j => t j i

variable (F : Full G)
include F

theorem width : Price (Bb + Jj + pitch) d := by zprice [F.primary, s.clock, s.small none]

theorem freq (i : Site) : Price pitch (d / G.u i) := by zprice [s.width F, F.low i]

variable {χ : Signal} {p : ℝ}

theorem test (hχ : Tide.Test p χ) (i) :
    Tide.Test p (shifted Q (d / G.u i) χ) := by
  apply Tide.Test.observe
  refine ⟨fun {t} hn => ?_, ⟨(LiftsOn.id.add (.const _)).post hχ.reg.liftsOn, fun t _ => ?_⟩⟩
  · zprice [s.freq F i, hχ.cut hn]
  · apply (hχ.reg.hol (t+d/G.u i) (Set.mem_univ _)).comp (Hol.id.add (.const _))
    intro y hy
    change High p ((y + _) - (t + _))
    rwa [add_sub_add_right_eq_sub]

omit F in
theorem price_shift (hp : Price p χ) (e : K) : Price p (shifted Q e χ) :=
  fun _ => Spectrum.price_observe (fun i j => s.price j i) (hp _)

/-- Linear version. -/
def skew : (Fin 3 → K) →ₗ[K] KMat 3 3 where
  toFun := Lab.skewAxle
  map_add' x y := by
    ext i j
    rw [Lab.skewAxle, Matrix.of_apply, add_kcross3]; rfl
  map_smul' x y := by
    ext i j
    rw [Lab.skewAxle, Matrix.of_apply, smul_kcross3]; rfl

variable [ArcTheory]

omit s F in
private theorem gesture_sum (i) (χ) (t) :
    (∑ j, h j • nudge i χ j) t =
      h none • nudge i χ none t + Spectrum.dObs (Lab.skewAxle (axisPart h)) (χ t) := by
  rw [Finset.sum_apply, Fintype.sum_option]
  congr 1
  have e : axisPart h = ∑ j, h (some j) • pin j := by
    ext k
    simp [axisPart, pin, Finset.sum_apply, Pi.single_apply]
  change _ = Spectrum.dObsB.flip (χ t) (skew (axisPart h))
  simp only [e, map_sum, map_smul]
  rfl

theorem taylor (hχ : Tide.Test 1.1 χ) (hp : Price 0 χ) (i) :
    Price (2*pitch-4) (shifted Q (d/G.u i) χ - χ - ∑ j, h j • nudge i χ j) := by
  intro t
  let y := t + d/G.u i
  have hol := hχ.reg.hol t (Set.mem_univ _)
  have hy : Price pitch (y-t) := by simpa only [y, add_sub_cancel_left] using s.freq F i
  have mem : y ∈ disc 1.1 t := hy.high (by zprice [])
  have dy := hol.price_sub_disc (fun _ _ => hp _) mem mem_disc_self hy
  have lin := hol.price_sub_difZ_disc (fun _ _ => hp _) mem hy
  rw [(show HolAt χ t from ⟨_, hol⟩).difZ_eq_smul, ← Tide.grad] at lin
  have clk : Price (2*pitch-4) ((y-t) • Tide.grad χ t - h none • nudge i χ none t) := by
    simp only [y, add_sub_cancel_left, nudge]
    split
    · subst i; rw [← sub_smul]; zprice [s.clock, grad_price hχ hp t]
    · rename_i hi
      rw [Pi.zero_apply, smul_zero, sub_zero]
      zprice [s.width F, F.ordinary hi, grad_price hχ hp t]
  have rot := Spectrum.observe_quad (by zprice []) s.turn_small (hp y)
  rw [add_sub_cancel] at rot
  have a := Spectrum.price_dObs s.turn_small dy
  rw [← Spectrum.dObsB_apply, map_sub,
    Spectrum.dObsB_apply, Spectrum.dObsB_apply] at a
  have b := Spectrum.price_dObs s.turn (hp t)
  rw [← Spectrum.dObsB_apply, map_sub, LinearMap.sub_apply,
    Spectrum.dObsB_apply, Spectrum.dObsB_apply] at b
  rw [Pi.sub_apply, Pi.sub_apply, gesture_sum, shifted]
  change Price _ (Spectrum.observe Qᵀ (χ y) - _ - _)
  rw [← sub_sub, sub_right_comm]
  rw [← sub_add_sub_cancel (Spectrum.observe Qᵀ (χ y)) (χ y) (χ t),
    add_sub_right_comm, add_sub_assoc]
  exact ((rot.mono (by zprice [])).sub_trans
    ((a.mono (by zprice [])).sub_trans (b.mono (by zprice [])))).add
      ((lin.mono (by zprice [])).sub_trans clk)

theorem score [Tide] [FloodLaw] [TideDetail] [Degree.PairTheory] [KCartDiff]
    (hχ : Tide.Test 1.1 χ) (hp : Price 0 χ)
    {x : Sheaf} (hx : x.Plain) (px : Price (-c 40) x) (i) :
    Price (2*pitch-c 50) (flash 1 x (shifted Q (d/G.u i) χ)
      - flash 1 x χ - h ⬝ᵥ jab i 1 x χ) := by
  simp only [dotProduct, jab_flash hχ hx, ← smul_eq_mul, ← map_smul, ← map_sum, ← map_sub]
  exact (flash_price (((s.test F hχ _).sub hχ).sub
    (.sum fun _ _ => (nudge_test hχ ..).smul _)) (s.taylor F hχ hp _) .one hx px).mono
      (by rw [smul_eq_mul]; zprice [])

end Swing

/-! ## The scaled lamp -/

structure Hall [OptNorm] (w : Waterline) (v : Boat) (g : Lab.LabTen) : Prop where
  full : Full v.grid
  plain : v.x.Plain
  price : Price (-c 40) v.x
  cell (i) : ∃ U, Haze U (4*Jj) (v.grid.u i) (v.x i)
  freq (i a z) : v.x i a z ≠ 0 → High baseTier (erg z)⁻¹
  zero (q u t) : w.tide q u 0 t = 0
  view (t) : Price (0.48*lumen) (lamp g t - tideBank w v t)
  lifts : Lifts (lamp g)
  period (t) : lamp g (t + K.pi) = lamp g t
  dim : Price (-s 516) (lamp g)

section

variable [ExpandedTheory]

omit [Loom] in
private theorem far_energy {p r a z} (h : Tube p r a) (hr : RowGood p r) (ha : a z ≠ 0) :
    High p (erg z)⁻¹ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨φ, hφ⟩ := (ExpandedTheory.expanded h hr i).support z hi
  zprice [hr.lower, hr.sizeF φ, hφ.energy]

private theorem freq_tight {C e p x} (hx : Sheaf.Tight C e p x) (hc : C.Ready e p)
    {a z} (ha : x a z ≠ 0) : High p (erg z)⁻¹ := by
  have hi := hc.impact (hx.shot (w := a) (fun g => ha (by rw [g]; rfl)))
  obtain ⟨f, g, hf, hg, eq⟩ := hx.tube a
  by_cases hz : f z = 0
  · exact far_energy hg (hi _).1 (by rwa [eq, Pi.add_apply, hz, zero_add] at ha)
  exact far_energy hf (hi _).1 hz

variable [OptNorm] [SecNorm] [Tidy] [Portal] [FitTheory]
  [TidyTheory] [FrameTheory] [Connector] [HubTheory]

theorem casting {v : Boat} {C e p k m l}
    (hv : v.Port C e p) (hb : v.Berth C e p k m l)
    (hp : baseTier ≤ p) (F : Full v.grid) (px : Price (-c 40) v.x) :
    ∃ w, Hall w v (regular l v.actual v.target) := by
  obtain ⟨w, hz, hw⟩ := Connector.view
  have b := (hv.door hb).bell_lamp
  refine ⟨w, F, hv.plain, px, ?_, fun i _ _ hn =>
    (freq_tight (hv.tight.site i) (hv.ready i (F.ne i)) hn).mono hp,
    hz, hw hv hb, b.lifts, fun t => ?_, fun t => (b.price t).mono (by zprice [hb.max])⟩
  · intro i
    obtain ⟨U, hs⟩ := exists_exact (F.ne i)
    exact ⟨U, by zprice [hs, F.narrow i], by zprice [hs, F.low i], by zprice [],
      by zprice [], F.pos i, hs, hv.plain.site i, (hv.tight.site i).flip,
      (px i).mono (by zprice [])⟩
  · simpa only [mul_one] using! b.period t 1 IntK.one

end

def bellows (u : K) : Spectrum →ₗ[K] Spectrum where
  toFun := shrinkSpectrum u
  map_add' _ _ := by simp [shrinkSpectrum, smul_add]
  map_smul' c x := by
    simp only [shrinkSpectrum, Prod.smul_fst, Prod.smul_snd, smul_comm _ c]
    rfl

def tone (w : Waterline) (v : Boat) (i : Site) (a : Word) (t : K) : Spectrum :=
  w.tide (v.grid.q i) (v.grid.u i) (v.x i a) t

def tones (w : Waterline) (v : Boat) (i : Site) (t : K) : Spectrum :=
  ∫ᶻ a, tone w v i a t ∂readZ

def moment (v : Boat) (i : Site) (t : K) := v.grid.q i + v.grid.u i * t

variable [OptNorm] {w : Waterline} {v : Boat} {g : Lab.LabTen}

namespace Hall
variable (H : Hall w v g)
include H

theorem lifts_tone {X R : Type} [Reps X R] {S : Set X} {i : X → Site} {a : X → Word} {t : X → K}
    (hi : LiftsOn i S) (ha : LiftsOn a S) (ht : LiftsOn t S) (hw : ∀ x ∈ S, IntWord (a x)) :
    LiftsOn (fun x => tone w v (i x) (a x) (t x)) S :=
  w.lifts (fun x _ =>
    let ⟨_, h⟩ := H.cell (i x)
    ⟨_, h.hi, h.good _⟩)
    (hi.post H.full.lifts_q) (hi.post H.full.lifts_u)
    (H.plain.lifts.comp
      ((hi.comp LiftsOn.id.fst (fun _ h => h)).pair
        ((ha.comp LiftsOn.id.fst (fun _ h => h)).pair LiftsOn.id.snd))
      (fun p h => hw p.1 h)) ht

variable [IntegrationTheory]

theorem tide (t) :
    (2*K.real qOpt) • tideBank w v t = ∫ᶻ i, tones w v i t ∂siteZ := by
  rw [tideBank, smul_inv_smul₀ (by zprice [OptNorm.pos])]
  exact integralZ_congr fun i _ =>
    gridZ_eq_readZ (H.lifts_tone (.const i) .id (.const t) (fun _ h => h))
      fun a _ ha => (H.plain.site i).short (fun e => ha (by rw [e, H.zero]))

variable [GenericTheory]

theorem lifts_tones : Lifts (Function.uncurry (tones w v)) :=
  LiftsOn.integralZ_finite (μ := readZ) (s := Set.univ)
    (f := fun p : Site × K => fun a => tone w v p.1 a p.2)
    (H.lifts_tone LiftsOn.id.fst.fst LiftsOn.id.snd LiftsOn.id.fst.snd (fun _ h => int_readZ h.2))

theorem far {t : K} (ht : Price 0 t) {i j} (hne : i ≠ j) :
    Price (-(10^20*(4*Jj))) (tones w v j (moment v i t)) := by
  obtain ⟨_, h⟩ := H.cell j
  have apart := H.full.apart (H.full.ne i) (H.full.ne j) hne
  have dt : Price Vv ((moment v i t - v.grid.q j) - (v.grid.q i - v.grid.q j)) := by
    rw [moment, sub_sub_sub_cancel_right, add_sub_cancel_left]
    zprice [H.full.narrow i, ht]
  exact price_readZ (H.lifts_tone (.const j) .id (.const _) (fun _ => int_readZ))
    fun a => w.far (h.good a) (by zprice [apart.1, apart.2, dt.sin_sub])

variable [SiteTheory]

/-- On the support of a shifted probe, discard all other sites. -/
theorem near {t : K} (ht : Price 0 t) (i) :
    Price Vv
      (bellows (v.grid.u i) ((2*K.real qOpt) • lamp g (moment v i t))
        - bellows (v.grid.u i) (tones w v i (moment v i t))) := by
  let y := moment v i t
  have est : Price (-Vv) ((2*K.real qOpt) • lamp g y - tones w v i y) := by
    refine Price.sub_trans (b := (2*K.real qOpt) • tideBank w v y) ?_ ?_
    · rw [← smul_sub]
      zprice [H.view y]
    rw [H.tide, ← siteZ_spike i (tones w v i y), ← integralZ_sub]
    have ht' : Lifts (fun i => tones w v i y) := (LiftsOn.id.pair (.const y)).post H.lifts_tones
    refine (price_siteZ (p := -(10^20*(4*Jj)))
      (ht'.sub (lifts_cases ..)) ?_).mono
      (by zprice [])
    intro j
    by_cases hj : j = i
    · subst j; rw [ite_eq_left rfl, sub_self]; exact .zero
    · rw [ite_eq_right hj, sub_zero]; exact H.far ht (Ne.symm hj)
  rw [← map_sub]
  change Price _ (shrinkSpectrum _ ((2*K.real qOpt) • lamp g y - tones w v i y))
  rw [shrinkSpectrum]
  zprice [est, H.full.narrow i]

end Hall

/-! ## Time-integrated tide -/

/-- Scaled integrand (after the time change). -/
def hear (v : Boat) (i : Site) (χ : Signal) (t : K) : Spectrum →ₗ[K] K :=
  (Spectrum.dotB (χ t)).comp (bellows (v.grid.u i))

abbrev room := boxZ (-mon (-1)) (mon (-1))

structure Tap (χ : Signal) : Prop extends Tide.Test baseTier χ where
  price : Price 0 χ

namespace Tap

variable {χ : Signal} (T : Tap χ)
include T
omit [OptNorm]

theorem lifts_hear {X R : Type} [Reps X R] {S : Set X} {t : X → K} {x : X → Spectrum}
    (ht : LiftsOn t S) (hx : LiftsOn x S) (i) :
    LiftsOn (fun a => hear v i χ (t a) (x a)) S :=
  (ht.post T.reg.liftsOn).bilinear (hx.linear _) Spectrum.dotB

theorem off {t} (ht : ¬ Price 0 t) (i) : hear v i χ t = 0 := by
  have h : χ t = 0 := by_contra fun hn => ht (T.cut hn)
  rw [hear, h, map_zero, LinearMap.zero_comp]

theorem crop [IntegrationTheory] {x : K → Spectrum} (hx : Lifts x) (i) :
    (∫ᶻ t, hear v i χ t (x t)) = ∫ᶻ t, hear v i χ t (x t) ∂room := by
  have e : -mon (-1) ≤ mon (-1) := by zprice +sign []
  refine volumeZ_eq_boxZ (T.lifts_hear .id hx i) (fun _ => e) (fun t hn => ?_)
  have h : Price 0 t := by_contra fun ht => hn (by rw [T.off ht]; rfl)
  rw [boxZ_set_k, Set.uIcc_of_le e, Set.mem_Icc]
  zprice +sign [h]

end Tap

section

variable [IntegrationTheory] [GenericTheory]

namespace Hall
variable (H : Hall w v g) {χ : Signal} (T : Tap χ) (i : Site)
include H T

omit [IntegrationTheory] [GenericTheory] in
private theorem packet_lifts :
    LiftsOn (fun p : Word × K =>
      hear v i χ p.2 (tone w v i p.1 (moment v i p.2))) (readZ.set ×ˢ room.set) :=
  T.lifts_hear LiftsOn.id.snd (H.lifts_tone (.const _) LiftsOn.id.fst
    ((LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id.snd))
    (fun _ h => int_readZ h.1)) i

theorem exchange :
    (∫ᶻ a, ∫ᶻ t, hear v i χ t (tone w v i a (moment v i t)) ∂room ∂readZ)
     = ∫ᶻ t, hear v i χ t (tones w v i (moment v i t)) ∂room := by
  rw [integralZ_swap_finite (H.packet_lifts T i)]
  exact integralZ_congr fun t _ => (map_integralZ _ _ (hear v i χ t)).symm

variable [Tide] [FloodLaw] [Degree.PairTheory] [Damping]

theorem tones_flash :
    Price (3*pitch) (flash 1 (v.x i) χ -
      ∫ᶻ t, hear v i χ t (tones w v i (moment v i t)) ∂room) := by
  obtain ⟨U, h⟩ := H.cell i
  let f (a) := (kip2 (v.x i a) (Tide.op χ (v.x i a))).re
  have hf : LiftsOn f {a | IntWord a} :=
    (lifts_kip h.plain (FloodLaw.plain (T.toTest.mono (by zprice [])) h.plain)).re
  rw [← H.exchange T i, flash_one, gridZ_eq_readZ hf ?_, ← integralZ_sub]
  · have m : Price 0 readZ.mass := mass_readZ
    refine (price_integralZ_finite m
      ((hf.mono (fun _ => int_readZ)).sub
       (LiftsOn.integralZ_finite (H.packet_lifts T i))) (q := eGain*U/2) ?_).mono
        (by unfold eGain; zprice [h.lo])
    intro a ha
    rw [← T.crop]
    · exact Damping.damp_tide w (v.grid.q i) (h.good a) (by zprice [])
        T.toTest (H.freq i a) (T.price.mono (by zprice []))
    · exact H.lifts_tone (.const _) (.const _)
        ((LiftsOn.const _).add ((LiftsOn.const _).mul .id)) (fun _ _ => int_readZ ha)
  · exact fun a _ ha => h.plain.short fun e => ha
      (by unfold f; rw [e, kip2_zero_left, KC.zero_re])

variable [SiteTheory]

/-- The lamp pairing gives the flat flash, after pulse scaling. -/
theorem lamp_flash :
    Price (3*pitch) ((∫ᶻ t, hear v i χ t ((2*K.real qOpt) • lamp g (moment v i t))) -
      flash 1 (v.x i) χ) := by
  have lt : Lifts (moment v i) := (LiftsOn.const _).add ((LiftsOn.const _).mul .id)
  have l : Lifts (fun t => (2*K.real qOpt) • lamp g (moment v i t)) :=
    (LiftsOn.const _).smul (lt.post H.lifts)
  have r : Lifts (fun t => tones w v i (moment v i t)) :=
    ((LiftsOn.const i).pair lt).post H.lifts_tones
  have m : Price (-1) room.mass := by rw [boxZ_mass_k]; zprice []
  rw [T.crop l]
  refine Price.sub_trans ?_ (H.tones_flash T i).sub_symm
  rw [← integralZ_sub]
  refine (price_integralZ_finite m
    (((T.lifts_hear (v := v) .id l i).sub (T.lifts_hear (v := v) .id r i)).restrict _)
    (q := 0 + Vv) ?_).mono (by zprice [])
  intro t _
  by_cases ht : Price 0 t
  · simp only [hear, LinearMap.comp_apply, ← map_sub (Spectrum.dotB _)]
    exact Spectrum.price_dot (T.price t) (H.near ht i)
  rw [T.off ht, LinearMap.zero_apply, LinearMap.zero_apply, sub_self]
  exact .zero

end Hall

end

/-! ## Unwinding the forecast -/

omit [Loom] in
theorem push (Q x u a) :
    u * Spectrum.dot (Spectrum.observe Q x) (boost u a) =
    Spectrum.dot (Spectrum.observe Qᵀ a) (bellows u ((2*K.real qOpt) • x)) := by
  rw [Spectrum.dot_observe_left Qᵀ, transpose_transpose, map_smul,
    Spectrum.observe_smul, Spectrum.dot_smul, Spectrum.dot_comm a,
    boost_apply, Spectrum.dot_smul, mul_left_comm]
  congr 1
  have eq : Spectrum.observe Q (bellows u x) = bellows u (Spectrum.observe Q x) := by
    change Spectrum.observe Q (shrinkSpectrum u x) = shrinkSpectrum u (Spectrum.observe Q x)
    simp [Spectrum.observe, shrinkSpectrum, ← Finset.smul_sum, smul_comm _ (u ^ 5)]
    rfl
  rw [eq]
  generalize Spectrum.observe Q x = y
  change _ = Spectrum.dot (shrinkSpectrum u y) a
  simp only [Spectrum.dot, shrinkSpectrum, Pi.smul_apply, EE.pair_smul, EE.smul_pair,
    ← Finset.mul_sum]
  ring

omit [OptNorm] in
theorem fore_eq (δ χ) :
    fore g δ χ = ∫ᶻ t in 0..K.pi,
      Spectrum.dotB (Spectrum.observe (pose g δ) (lamp g t)) (χ (t + δ 0)) :=
  rfl

variable {δ : KV 2} {h : Lever → K} {β : Script} {b : ℝ}

omit [OptNorm] in
theorem fore_smul (r : K) (χ) :
    fore g δ (r • χ) = r * fore g δ χ := by
  simp only [fore_eq, Pi.smul_apply, map_smul, integralZ_const_mul, smul_eq_mul]

namespace Hall
variable (H : Hall w v g)
include H

theorem unwind [IntegrationTheory] (hd : High 0 (δ 0)) (hβ : Ink b β) (i) :
    fore g δ (probe v.grid β i) =
      ∫ᶻ t, hear v i (shifted (pose g δ) (δ 0 / v.grid.u i) (β i)) t
        ((2*K.real qOpt) • lamp g (moment v i t)) := by
  let f t a := Spectrum.dotB (Spectrum.observe (pose g δ) (lamp g t)) (boost (v.grid.u i) a)
  refine ((hβ.strike H.full i).unwind (H := f) (H.full.pos i) (v.grid.q i)
    hd (hβ.test i).reg.liftsOn ?_ ?_ ?_).trans ?_
  · exact (Spectrum.liftsOn_observe (.const _) (LiftsOn.id.fst.post H.lifts)).bilinear
      (LiftsOn.id.snd.linear _) Spectrum.dotB
  · intro t a
    simp only [f, H.period]
  · intro t
    simp only [f, map_zero]
  · rw [← integralZ_const_mul]
    exact integralZ_congr fun t _ => push _ _ _ _

variable [IntegrationTheory] [GenericTheory] [SiteTheory]

theorem mix (δ) (hβ : Ink b β) :
    Lifts (fun i => fore g δ (probe v.grid β i)) ∧
    fore g δ (embed v.grid β) = ∫ᶻ i, fore g δ (probe v.grid β i) ∂siteZ := by
  let f i t :=
    Spectrum.dotB (Spectrum.observe (pose g δ) (lamp g t)) (probe v.grid β i (t + δ 0))
  have hl : Lifts (Function.uncurry f) :=
    (Spectrum.liftsOn_observe (.const _) (LiftsOn.id.snd.post H.lifts)).bilinear
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _))).post (hβ.lifts_probe H.full))
      Spectrum.dotB
  refine ⟨LiftsOn.integralZ_finite (f := f) (hl.restrict _), ?_⟩
  refine Eq.trans ?_ (integralZ_swap_finite (f := f) (hl.restrict _)).symm
  exact integralZ_congr fun t _ =>
    map_integralZ siteZ (fun i => probe v.grid β i (t + δ 0)) (Spectrum.dotB _)

variable [ArcTheory]
  (swing : Swing v.grid (pose g δ) (δ 0) h)
include swing

theorem retick {G} (F : Full G) (e : Tick G v.grid) (hβ : Ink b β) :
    Price (b+3*pitch) (fore g δ (embed G β) - fore g δ (embed v.grid β)) := by
  rw [fore_eq, fore_eq, ← integralZ_sub]
  simp only [← map_sub]
  have m : Price 0 (boxZ 0 K.pi).mass := by rw [boxZ_mass_k]; zprice []
  exact (price_integralZ_finite m
    ((Spectrum.liftsOn_observe (.const _) (H.lifts.restrict _)).bilinear
      ((LiftsOn.id.add (.const _)).post ((hβ.lifts_embed F).sub (hβ.lifts_embed H.full)))
      Spectrum.dotB)
    (fun t _ => Spectrum.price_dot (Spectrum.price_observe swing.price (H.dim t))
      (hβ.price_embed_tick F H.full e _))).mono (by zprice [])

variable [Tide] [FloodLaw] [Degree.PairTheory] [Damping]
  [KCartDiff] [TideDetail]

theorem fore_site (hβ : Ink 0 β) (i) :
    Price (2*pitch-c 50) (fore g δ (probe v.grid β i) -
      (flash 1 (v.x i) (β i) + h ⬝ᵥ jab i 1 (v.x i) (β i))) := by
  rw [H.unwind (by zprice [swing.width H.full]) hβ]
  have tap : Tap (shifted (pose g δ) (δ 0 / v.grid.u i) (β i)) :=
    ⟨swing.test H.full (hβ.test i) i, swing.price_shift (hβ.price i) _⟩
  apply ((H.lamp_flash tap i).mono (by zprice [])).sub_trans
  rw [← sub_sub]
  exact swing.score H.full (hβ.coarse _) (hβ.price _) (H.plain.site i) (H.price i) i

variable [FitTheory]

theorem acoustic_base (hβ : Ink 0 β) :
    Price (1.9*pitch)
      (fore g δ (embed v.grid β) - (hit 1 v.x β + h ⬝ᵥ kick 1 v.x β)) := by
  have k : h ⬝ᵥ kick 1 v.x β = ∫ᶻ i, h ⬝ᵥ jab i 1 (v.x i) (β i) ∂siteZ := by
    simp only [dotProduct, kick_sum, Pi.one_apply, integralZ_sum, integralZ_const_mul]
  obtain ⟨hl, he⟩ := H.mix δ hβ
  rw [he, hit_sum, k, ← integralZ_add, ← integralZ_sub]
  exact (price_siteZ (hl.sub
    ((hβ.lifts_flash H.plain (.const 1)).add
     (LiftsOn.sum fun j _ => (LiftsOn.const _).mul (hβ.lifts_jab H.plain (.const 1) j))))
    (H.fore_site swing hβ)).mono (by zprice [])

/-- Forecast approximation, in absolute price.
Clock measured in primary pulse units; positive angular component
corresponds to the skew term of the *transpose* observer transform.
-/
theorem acoustic {G} (F : Full G) (e : Tick G v.grid) (hβ : Ink b β) :
    Price (b+1.9*pitch)
      (fore g δ (embed G β) - (hit 1 v.x β + h ⬝ᵥ kick 1 v.x β)) := by
  apply ((H.retick swing F e hβ).mono (by zprice [])).sub_trans
  have p : Price (-b) (mon (-b)) := by zprice []
  have hh := H.acoustic_base swing ((hβ.smul p).mono (by zprice []))
  rw [map_smul, fore_smul, map_smul, map_smul, dotProduct_smul, ← smul_add, smul_eq_mul,
    ← mul_sub] at hh
  zprice [hh]

end Hall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
