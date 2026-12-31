module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Torsion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

/-!
# Harmonic estimates for use in table construction

* Work out basic symbol estimates (`Spec` input). In particular
  `Spec.rough` gives overall scaled derivative bounds for the metric.
  This one is used outside the table construction as well.
* Signals of definite parity with extra regularity in the angular
  variables. In radar coordinates we will know that the fast metric
  is such a signal because we can use `RadialPhase`s: these are
  rotation-invariant and shift as desired under the half-period
  translation in time. Hence we can **almost** read off parity
  (even/odd modes) by translation.
* Smooth postcomposition results including on signals. (The fast
  part of the **operator** then has signal estimates too.)
* Leading approximation lemmas; in radar variables we will get
  that scaled jets are described by the "rays" tied to flat
  radial phases. This is important for cancellation.

So we are preparing three logically different things: size, parity
(and angular control), leading representation. Conormal estimates
play a role in all three.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est
open Radar

open ER

open scoped Accelerate FastAdditive Radar.Fly Radar.Weigh
set_option synthInstance.maxSize 512
open Corner (rad cost)
open Topology Filter
open scoped ContDiff Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {x : ℋ Pt}
variable {U : Set Pt} {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

namespace Radar
open scoped Price

/-! ## Estimates in axis coordinates -/

lemma out_book (h : Ev (x ∈ exterior k U)) :
    Ev (k⁻¹ < rad x ∧ k⁻¹ ≤ rho k x ∧ rho k x ≤ 2 * rad x ∧ rho k x ≤ 2) := by
  evt [h, radial K x] with h hr
  refine ⟨h.2, hr.1, ?_, hr.2⟩
  rw [two_mul]; exact add_le_add (min_le_right ..) h.2.le

lemma in_book (h : Ev (x ∈ core k U)) :
    Ev (k⁻¹ ≤ rho k x ∧ rho k x ≤ 101 / k) := by
  evt [h]
  refine ⟨rho_min _, ?_⟩
  rw [show 101/k = 100/k + k⁻¹ by ring]
  exact add_le_add ((min_le_right ..).trans h.2.le) le_rfl

lemma cost_out (h : Ev (x ∈ exterior k U)) (i : Fin 4) : G.Dom (cost x i) (con k x i) := by
  by_cases hi : i = 0 <;> simp only [cost, con, hi, ↓reduceIte]
  · exact .refl
  weigh [out_book h]

lemma cost_in (h : Ev (x ∈ core k U)) (i : Fin 4) : G.Dom (coreCost k i) (con k x i) := by
  by_cases hi : i = 0 <;> simp only [coreCost, con, hi, ↓reduceIte]
  · exact .refl
  weigh [in_book h]

variable (K) in
lemma split (h : Ev (x ∈ U)) : Ev (x ∈ core k U) ∨ Ev (x ∈ exterior k U) := by
  apply Ev.or_iff.mp
  evt [h]
  rcases lt_or_ge k⁻¹ (rad x) with hx | hx
  · exact .inr ⟨h, hx⟩
  · exact .inl ⟨h, by price only [hx, K.pos]⟩

lemma rad_over (K : Scale) (hr : ordinary.Dom (rad x) 1) :
    ordinary.Dom (rad x) (rho K.val x) := by
  by_cases h : Ev (rad x ≤ 1)
  · weigh [visible K h]
  have le : Ev (1 ≤ rho K.val x) := by
    evt [Ev.not_iff.mpr h] with h
    unfold rho; price only [h, K.pos]
  weigh [le, hr]

lemma sym_rad_outer (h : Ev (x ∈ exterior k U))
    (hr : ordinary.Dom (rad x) (rho k x)) :
    G.Sym ⊤ rad x (con k x) (rho k x) :=
  sym_rad_of (h.mono fun hy => hy.2.le) (by weigh [hr])

/-- Speed up all derivatives to k; if zero-th order isn't of interest,
we can also gain in size. -/
lemma con_drift {f : ℋ (Pt → E)} {r : ℋ ℝ} (hf : G.Drift ⊤ f x (con k x) r) :
    G.Drift ⊤ f x (fun _ => k) (r * k⁻¹ / rho k x) := by
  refine ⟨hf.uc, fun w hn hw hm => (hf.bound w hn hw hm).trans ?_⟩
  cases w with
  | nil => exact (hn rfl).elim
  | cons i w =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    refine .mul ?_ (.list_prod _ fun j _ => con_to_k K x j)
    weigh [con_to_inv (G := G) K x i]

lemma con_refine {f : ℋ (Pt → E)} (hf : G.Drift ⊤ f x (con k x) (rho k x)) :
    G.Drift ⊤ f x (fun _ => k) k⁻¹ :=
  (con_drift hf).mono (by weigh [rhoP K x])

/-! ### Ingredients for the fast perturbation -/

def tone (l : ℝ) (j : ℤ) (φ : ScalF) (x : Pt) : ℂ := cis (j * l * φ x)

variable (K) in
lemma time_drift (x : ℋ Pt) :
    G.Drift ⊤ (fun y : Pt => y 0) x (fun _ => k) k⁻¹ :=
  Gauge.Drift.coord_self 0 (by weigh)

lemma wave_drift {φ : ℋ ScalF}
    (hp : G.Sym ⊤ (fun y => φ y - y 0) x (con k x) (rho k x)) :
    G.Drift ⊤ φ x (fun _ => k) k⁻¹ := by
  simpa only [sub_add_cancel] using (con_refine hp.drift).add (time_drift K x)

lemma tone_bound {φ : ℋ ScalF} {c : ℋ (Fin 4 → ℝ)}
    (hp : G.Drift ⊤ φ x c k⁻¹) {j : ℋ ℤ} (hj : G.Dom (j : ℋ ℝ) 1) :
    G.Sym ⊤ (tone k j φ) x c 1 := by
  have hd : G.Dom ((j*k) • ContinuousLinearMap.id ℝ ℝ) k := by
    est; weigh
  exact ((hp.map hd).mono (by weigh)).phase

lemma sym_realPart {c : ℋ (Fin 4 → ℝ)} {r : ℋ ℝ}
    {u : ℋ CTenF} (hu : G.Sym ⊤ u x c r) :
    G.Sym ⊤ (fun y => realPart (u y)) x c r :=
  hu.clm realMap

lemma parity_up (K : Scale) (j : ℋ ℤ) :
    G.Dom (parityScale K.val j) (a K.val) := by
  unfold parityScale
  by_cases h : Ev (Even j)
  · apply reshape (y := a K.val ^ 2)
    · evt [h]; exact ite_eq_left h
    weigh
  · exact reshape ((Ev.not_iff.mpr h).mono fun h => ite_eq_right h) .refl

lemma parity_even (K : Scale) {j : ℋ ℤ} (h : Ev (Even j)) :
    Ev (parityScale K.val j = a K.val ^ 2) :=
  h.mono fun h => ite_eq_left h

/-- Fast part of the metric. -/
def flash (ax : Axis) (g : TenF) (F : Series) : TenF :=
  fun x => g (ax.lab x) - F.mean x

/-- Exterior amplitude, with geometric prefactor restored. -/
def packet (l : ℝ) (F : Series) (s : Bool) (j : ℤ) (x : Pt) : Ten ℂ :=
  p l x • F.amp s j x

lemma sym_p (h : Ev (x ∈ exterior k U))
    (hr : ordinary.Dom (rad x) (rho k x)) :
    G.Sym ⊤ (p k) x (con k x) (k⁻¹ / rho k x) := by
  simp only [div_eq_mul_inv]
  exact .mul (.const .refl)
    ((sym_rad_outer h hr).inv (by weigh [out_book h]) (by weigh [out_book h]))

end Radar

/-! ### Size estimates in axis coordinates -/

namespace Spec

variable {ax : Axis} {base : TenF} {g : ℋ TenF} {F : ℋ Series}
  {beam : ScalF → CTenF → Pt → Prop}
  (hs : Spec K U ax base g F beam)
include hs

lemma con_mean (hx : Ev (x ∈ U)) :
    K.g.Sym ⊤ (F.mean - base ∘ ax.lab) x (con k x) (ε ^ 2) := by
  rcases Radar.split K hx with h | h
  · exact (hs.core_mean x h).cost (cost_in h)
  · exact (hs.mean x h).cost (cost_out h)

lemma freq_bound {j : ℋ ℤ} (hj : Ev (j ∈ F.modes)) :
    K.g.Dom (j : ℋ ℝ) 1 := by simpa only [Real.rpow_zero] using (hs.freq j hj).dom

lemma card_bound : K.g.Dom (F.modes.card : ℋ ℝ) 1 := by
  simpa only [Real.rpow_zero] using hs.size.dom

section
variable (h : Ev (x ∈ exterior K.val U)) (hr : ordinary.Dom (rad x) (rho K.val x))
include h hr

lemma phase₀_shift (s) :
    ordinary.Sym ⊤ (F.phase₀ s - signedTime s) x (con k x) (rho k x ^ 2) :=
  ((hs.phase₀ s x h).cost (cost_out h)).mono (hr.pow _)

lemma phase_step (s) :
    K.g.Sym ⊤ (F.phase s - F.phase₀ s) x (con k x) (ε ^ 2 * rho k x) :=
  ((hs.phase s x h).cost (cost_out h)).mono (by weigh [hr])

lemma phase_size (s) :
    K.g.Sym ⊤ (fun y => F.phase s y - y 0) x (con k x) (rho k x) := by
  apply sym_reshape (f' := fun y => (F.phase s - F.phase₀ s) y +
    (F.phase₀ s - signedTime s) y + poleSign s * rad y)
  · evt []; ext; simp only [Pi.sub_apply, signedTime]; ring
  est [(hs.phase₀_shift h hr s).of_ordinary (P := K.g),
    hs.phase_step h hr s, sym_rad_outer (G := K.g) h hr]
  weigh [radial K x]

omit hr in
lemma con_A (s) : K.g.Sym ⊤ (F.A s) x (con k x) 1 :=
  (hs.A s x h).cost (cost_out h)

omit hr in
lemma con_harmonic (s) (j : ℋ ℤ) :
    K.g.Sym ⊤ (F.harmonic s j) x (con k x) 1 := by
  by_cases h₁ : Ev (j = 1)
  · apply (hs.con_A h s).congr
    evt [h₁]; exact Eventually.of_forall fun y => ite_eq_left h₁
  replace h₁ := Ev.not_iff.mpr h₁
  by_cases h₂ : Ev (j = -1)
  · apply sym_reshape (f' := fun y i => star (F.A s y i))
    · evt [h₁, h₂]; ext; rw [Series.harmonic, ite_eq_right h₁, ite_eq_left h₂]; rfl
    exact Gauge.Sym.pi fun i => ((hs.con_A h s).apply i).clm Complex.conjCLE.toContinuousLinearMap
  replace h₂ := Ev.not_iff.mpr h₂
  apply sym_reshape (f' := fun _ => 0)
  · evt [h₁, h₂]; ext; rw [Series.harmonic, ite_eq_right h₁, ite_eq_right h₂]
  exact .const .zero

lemma packet_error (s) {j : ℋ ℤ} (hj : Ev (j ∈ F.modes)) :
    K.g.Sym ⊤ (fun y => packet k F s j y - p k y • ε • F.harmonic s j y)
      x (con k x) (k⁻¹ / rho k x * parityScale k j * err k x) := by
  have hp := sym_p (G := K.g) h hr
  have hf := (hs.fast s j hj x h).cost (cost_out h)
  simp only [packet, ← smul_sub]
  apply (hp.smul hf).mono
  unfold p
  weigh [out_book h]

lemma packet_bound (s) {j : ℋ ℤ} (hj : Ev (j ∈ F.modes)) :
    K.g.Sym ⊤ (packet k F s j) x (con k x) (ε * k⁻¹ / rho k x) := by
  apply sym_reshape (f' := fun y =>
    (packet k F s j y - p k y • ε • F.harmonic s j y)
    + p k y • ε • F.harmonic s j y)
  · evt []; funext; rw [sub_add_cancel]
  est [hs.packet_error h hr s hj, hs.con_harmonic h s j, sym_p (G := K.g) h hr]
  weigh [out_book h, parity_up (G := K.g) K j]

lemma packet_even (s) {j : ℋ ℤ} (hj : Ev (j ∈ F.modes)) (he : Ev (Even j)) :
    K.g.Sym ⊤ (packet k F s j) x (con k x)
      (ε * k⁻¹ / rho k x * ε * err k x) := by
  apply ((hs.packet_error h hr s hj).mono (by weigh [parity_even K he])).congr
  evt [he]
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [Series.harmonic, ite_eq_right ?_, ite_eq_right ?_, smul_zero, smul_zero, sub_zero] <;>
    rintro h' <;> simp [h'] at he

end

lemma flash_exterior (hx : Ev (x ∈ interior U)) (h : Ev (x ∈ exterior k U)) :
    Ev (flash ax g F =ᶠ[𝓝 x] fun y =>
      realPart (∑ s, ∑ j ∈ F.modes, tone k j (F.phase s) y • packet k F s j y)) := by
  evt [hx, h, hs.repr] with hx h he
  filter_upwards [mem_interior_iff_mem_nhds.mp hx,
    near_lt_rad h.2] with y hy hr
  rw [flash, he y ⟨hy, hr⟩, Series.outer, add_sub_cancel_left, ← Radar.realPart_smul]
  simp only [tone, packet, Finset.smul_sum, smul_comm (p k y)]

lemma flash_core (hx : Ev (x ∈ interior U)) (h : Ev (x ∈ core k U)) :
    Ev (flash ax g F =ᶠ[𝓝 x] fun y =>
      realPart (∑ j ∈ F.modes, tone k j (fun y => y 0) y • F.coreAmp j y)) := by
  evt [hx, h, hs.core_repr] with hx h he
  filter_upwards [mem_interior_iff_mem_nhds.mp hx,
    near_rad_lt h.2] with y hy hr
  rw [flash, he y ⟨hy, hr⟩, Series.inner, add_sub_cancel_left]; rfl

/-- Rough estimate for fast part. -/
lemma flash_bound (hx : Ev (x ∈ interior U)) (hr : ordinary.Dom (rad x) (rho k x)) :
    K.g.Sym ⊤ (flash ax g F) x (fun _ => k) (ε * k⁻¹ / rho k x) := by
  rcases Radar.split K (hx.mono fun h => interior_subset h) with h | h
  · apply Gauge.Sym.congr _ (hs.flash_core hx h)
    apply sym_realPart
    apply Gauge.Sym.hsum_one hs.card_bound
    intro j hj
    have ht := tone_bound (time_drift K x) (hs.freq_bound hj)
    have ha := ((hs.core_fast j x hj h).cost (cost_in h)).con_fast
    apply (ht.smul ha).mono
    weigh [parity_up (G := K.g) K j, in_book h]
  · apply Gauge.Sym.congr _ (hs.flash_exterior hx h)
    apply sym_realPart
    apply Gauge.Sym.sum
    intro s _
    apply Gauge.Sym.hsum_one hs.card_bound
    intro j hj
    have ht := tone_bound (wave_drift (hs.phase_size h hr s)) (hs.freq_bound hj)
    exact (ht.smul (hs.packet_bound h hr s hj).con_fast).mono (by weigh)

/-- Rough estimate also for use in axis coordinates. -/
lemma rough (hx : Ev (x ∈ interior U)) (hr : ordinary.Dom (rad x) 1) :
    K.g.Sym ⊤ ((g - base) ∘ ax.lab) x (fun _ => k)
      (ε ^ 2 + ε / (1 + k * rad x)) ∧
    ∀ i : Fin 4, K.g.Sym ⊤ (pd i ((g - base) ∘ ax.lab)) x (fun _ => k)
      (ε / (rad x + k⁻¹)) := by
  have hm := hs.con_mean (hx.mono fun h => interior_subset h)
  have hf := hs.flash_bound hx (rad_over K hr)
  have he : Ev ((g - base) ∘ ax.lab = fun y => flash ax g F y + (F.mean - base ∘ ax.lab) y) := by
    evt []; ext y; simp [flash]
  constructor
  · apply sym_reshape he
    est [hm.con_fast]
    weigh [rad_over K hr, radial K x, rad_Ev x]
  intro i
  have hd := (con_drift hm.drift).mono (t := ε * k⁻¹ / rho k x) (by weigh)
  have h := (hf.drift.add hd).congr (he.mono fun h => h.eventuallyEq)
  exact (h.pd i le_top).mono (by weigh [rad_over K hr, radial K x, rad_Ev x])

end Spec

namespace Radar

/-! ## Signals of definite parity in radar coordinates -/

variable (K) in
/-- Estimates for a wave expected to have odd parity at top order. -/
structure Signal (f : ℋ (Pt → E)) (x : ℋ Pt) (r : ℋ ℝ) : Prop where
  fast : K.g.Sym ⊤ f x (fun _ => k) r
  angular (m : Rot) : K.g.Sym ⊤ (turn m f) x (fun _ => k) r
  parity : K.g.Sym ⊤ (both k f) x (fun _ => k) (r * ε * err k x)

private lemma near_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x} (h : CAt 1 f x) : ∀ᶠ y in 𝓝 x, CAt 1 f y :=
  h.ev (by simp)

variable {r : ℋ ℝ}

private lemma Signal.congr_slide {f g : ℋ (Pt → E)} (hf : Signal K f x r)
    (he : Ev (g =ᶠ[𝓝 x] f))
    (he' : Ev (slide k g =ᶠ[𝓝 x] slide k f)) : Signal K g x r := by
  refine ⟨hf.fast.congr he, fun m => (hf.angular m).congr ?_, hf.parity.congr ?_⟩
  · evt [he]
    exact he.eventuallyEq_nhds.mono fun _ h => turn_congr m h
  · evt [he, he']; exact he.add he'

lemma Signal.congr {f g : ℋ (Pt → E)} (hf : Signal K f x r)
    (he : Ev (g =ᶠ[𝓝 x] f)) (he' : Ev (g =ᶠ[𝓝 (back k x)] f)) :
    Signal K g x r := by
  apply hf.congr_slide he
  evt [he']
  have hc : ContinuousAt (back k) x := continuousAt_id.sub continuousAt_const
  exact he'.comp_tendsto hc

lemma Signal.real {f : ℋ CTenF} (hf : Signal K f x r) :
    Signal K (fun y => realPart (f y)) x r := by
  refine ⟨sym_realPart hf.fast, fun m => ?_, sym_realPart hf.parity⟩
  apply (sym_realPart (hf.angular m)).congr
  evt [hf.fast.uc 1 le_top] with h
  filter_upwards [near_one h] with y hy
  exact turn_clm m realMap hy

lemma Signal.hsum {I : Type} {s : ℋ (Finset I)} {f : ℋ (I → Pt → E)}
    (hs : K.g.Dom (s.card : ℋ ℝ) 1)
    (hf : ∀ i : ℋ I, Ev (i ∈ s) → Signal K (f i) x r) :
    Signal K (fun y => ∑ i ∈ s, f i y) x r := by
  refine ⟨Gauge.Sym.hsum_one hs (fun i hi => (hf i hi).fast), fun m => ?_, ?_⟩
  · apply (Gauge.Sym.hsum_one (f := fun i => turn m (f i))
      hs (fun i hi => (hf i hi).angular m)).congr
    have hr : Ev (∀ i ∈ s, CAt 1 (f i) x) :=
      Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (hf i hi).fast.uc 1 le_top
    evt [hr]
    have hn : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, CAt 1 (f i) y :=
      (eventually_all_finset _).mpr (fun i hi => near_one (hr i hi))
    filter_upwards [hn] with y hy
    simp only [turn_fderiv, fderiv_fun_sum (fun i hi => (hy i hi).diff1),
      sum_apply]
  · apply (Gauge.Sym.hsum_one (f := fun i => both k (f i))
      hs (fun i hi => (hf i hi).parity)).congr
    evt []
    exact Eventually.of_forall fun y => by simp only [both_apply, Finset.sum_add_distrib]

lemma Signal.bool {f : ℋ (Bool → Pt → E)}
    (hf : ∀ i : Bool, Signal K (f i) x r) :
    Signal K (fun y => ∑ i, f i y) x r := by
  apply Signal.hsum (.const _)
  intro i _
  obtain ⟨j, hj⟩ : ∃ j : Bool, Ev (i = j) := Ultrafilter.eventually_exists_iff.mp (Ev.all ⟨_, rfl⟩)
  apply (hf j).congr <;> (evt [hj]; rw [hj])

/-! ### Minting signals -/

variable (K) in
/-- A phase with radial symmetry and temporal shift. -/
structure RadialPhase (x : ℋ Pt) (φ : ℋ ScalF) : Prop where
  drift : K.g.Drift ⊤ φ x (fun _ => k) k⁻¹
  turn (m : Rot) : Ev (turn m φ =ᶠ[𝓝 x] 0)
  shift : Ev (∀ y, k * φ (back k y) = k * φ y - π)

variable (K) in
lemma RadialPhase.time (x : ℋ Pt) : RadialPhase K x (fun y => y 0) := by
  refine ⟨time_drift K x, fun m => ?_, ?_⟩
  · evt []
    refine Eventually.of_forall fun y => ?_
    rw [turn_fderiv]
    let L : Pt →L[ℝ] ℝ := .proj 0
    change fderiv ℝ L y _ = _
    rw [L.fderiv]
    exact omega_zero m y
  · evt []
    intro y
    rw [back, Pi.sub_apply, X.cons_zero]
    field_simp [K.pos.ne']

lemma RadialPhase.signed (s) (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    RadialPhase K x (signedTime s) := by
  refine ⟨wave_drift ?_, fun m => ?_, Ev.all (signedTime_back _ K.pos.ne' _)⟩
  · simp only [signedTime, add_sub_cancel_left]
    est [sym_rad (G := K.g) hx]
    weigh
  · evt [bulk_pos hx] with hr
    filter_upwards [near_lt_rad hr] with y hy
    exact turn_signed s hy m

lemma cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp [cis, add_mul, Complex.exp_add]

lemma tone_back (l : ℝ) (j : ℤ) (φ : ScalF) (y : Pt)
    (h : l * φ (back l y) = l * φ y - π) :
    tone l j φ (back l y) = (-1 : ℂ)^j * tone l j φ y := by
  have : cis (j * -π) = (-1 : ℂ)^j := by
    unfold cis
    push_cast
    rw [mul_assoc, Complex.exp_int_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  unfold tone
  rw [mul_assoc, h, ← this, ← cis_add]
  congr 1; ring

lemma turn_tone (l : ℝ) (j : ℤ) {φ : ScalF} {A : CTenF} {y : Pt}
    (hp : CAt 1 φ y) (ha : CAt 1 A y)
    (m : Rot) (ht : turn m φ y = 0) :
    turn m (fun z => tone l j φ z • A z) y = tone l j φ y • turn m A y := by
  simp only [turn_fderiv] at ht ⊢
  let f (w : ℝ) := cis (j*l*w)
  have hf : DifferentiableAt ℝ f (φ y) :=
    (cis_deriv _).differentiableAt.comp _ (differentiableAt_id.const_mul _)
  rw [show tone l j φ = f ∘ φ from rfl,
    fderiv_fun_smul (hf.comp _ hp.diff1) ha.diff1, fderiv_comp _ hf hp.diff1]
  simp [ht]

/-- Signal from modes on a radial phase. At even frequencies must
supply extra smallness of the amplitude; at odd frequencies
exploit cancellation. -/
lemma RadialPhase.signal {φ : ℋ ScalF} (hp : RadialPhase K x φ)
    (hx : Ev (rad x ≤ 2)) {j : ℋ ℤ} (hj : K.g.Dom (j : ℋ ℝ) 1)
    {A : ℋ CTenF}
    (ha : ∀ y : ℋ Pt, Ev (nextTo k x y) →
      K.g.Sym ⊤ A y (con k x) r ∧
      (Ev (Even j) → K.g.Sym ⊤ A y (con k x) (r * ε * err k x))) :
    Signal K (fun y => tone k j φ y • A y) x r := by
  have hxA := ha x (next_here _ _)
  have ht := tone_bound hp.drift hj
  refine ⟨(ht.smul hxA.1.con_fast).mono (by weigh), fun m => ?_, ?_⟩
  · apply ((ht.smul (sym_turn hxA.1 hx m).con_fast).mono (by weigh)).congr
    evt [hp.drift.uc 1 le_top, hxA.1.uc 1 le_top, hp.turn m] with h₁ h₂ h₃
    filter_upwards [near_one h₁, near_one h₂, h₃] with y h₁ h₂ h₃
    exact turn_tone _ _ h₁ h₂ m h₃
  rcases Ev.or_iff.mp (show Ev (Even j ∨ Odd j) from Ev.all (Int.even_or_odd _)) with he|ho
  · have hs := sym_slide ((ha _ (next_back k x)).2 he)
    apply ((ht.smul ((hxA.2 he).add hs).con_fast).mono (by weigh)).congr
    evt [hp.shift, he] with hh he
    refine Eventually.of_forall fun y => ?_
    rw [both_apply]
    dsimp only [slide, Function.comp_apply]
    rw [tone_back _ _ _ _ (hh y), he.neg_one_zpow, one_mul, smul_add]
  · have hs := sym_gap k (fun y hy => (ha y hy).1)
    apply ((ht.smul hs.con_fast).mono (by weigh [radial K x])).congr
    evt [hp.shift, ho] with hh ho
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [both_apply, gap_apply]
    rw [tone_back _ _ _ _ (hh y), ho.neg_one_zpow, neg_one_mul, neg_smul, smul_sub]
    rfl

/-! ### Signal jet formation -/

namespace Signal

variable {f : ℋ (Pt → E)}

lemma mono {s : ℋ ℝ} (hf : Signal K f x r) (hs : K.g.Dom r s) : Signal K f x s :=
  ⟨hf.fast.mono hs, fun m => (hf.angular m).mono hs, hf.parity.mono (by weigh [hs])⟩

lemma shifted (hf : Signal K f x r) :
    K.g.Sym ⊤ (slide k f) x (fun _ => k) r := by
  apply sym_reshape (f' := fun y => both k f y - f y)
  · evt []; funext y; rw [both_apply, add_sub_cancel_left]; rfl
  exact (hf.parity.mono (by weigh [radial K x])).sub hf.fast

lemma pd' (hf : Signal K f x r) (i : Fin 4) : Signal K (pd i f) x (r * k) := by
  have h (j) := hf.fast.pd (l := ⊤) j le_top
  refine ⟨h i, fun m => ?_, ?_⟩
  · apply Gauge.Sym.congr (f := fun y => pd i (turn m f) y - ∑ j, spin m j i • pd j f y)
    · est [hf.angular m] <;> weigh
    evt [hf.fast.uc 2 le_top] with hy
    filter_upwards [ContDiffAt.eventually hy (by norm_num)] with y hy
    exact turn_pd m hy i
  · apply ((hf.parity.pd i le_top).mono (by weigh)).congr
    evt [hf.fast.uc 1 le_top, hf.shifted.uc 1 le_top] with h₁ h₂
    filter_upwards [near_one h₁, near_one h₂] with y hh hg
    change pd i f y + slide k (pd i f) y = pd i (fun z => f z + slide k f z) y
    rw [pd_add i hh.diff1 hg.diff1, pd_slide]

lemma pi {I : Type} [Fintype I] {u : ℋ (Pt → I → E)}
    (hu : ∀ i, Signal K (fun y => u y i) x r) : Signal K u x r := by
  have h : K.g.Sym ⊤ u x (fun _ => k) r := .pi fun i => (hu i).fast
  refine ⟨h, fun m => .pi fun i => ((hu i).angular m).congr ?_, .pi fun i => (hu i).parity⟩
  evt [h.uc 1 le_top] with hx
  filter_upwards [near_one hx] with y hy
  exact (turn_app m hy i).symm

private lemma turn_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℋ (Pt → F)}
    {m} (hf : K.g.Sym ⊤ f x (fun _ => k) r) (hg : K.g.Sym ⊤ g x (fun _ => k) r)
    (hf' : K.g.Sym ⊤ (turn m f) x (fun _ => k) r) (hg' : K.g.Sym ⊤ (turn m g) x (fun _ => k) r) :
    K.g.Sym ⊤ (turn m (fun y => (f y, g y))) x (fun _ => k) r := by
  apply (hf'.prodMk hg').congr
  evt [hf.uc 1 le_top, hg.uc 1 le_top] with hf hg
  exact ((near_one hf).and (near_one hg)).mono fun _ h => turn_prod m h.1 h.2

lemma pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℋ (Pt → F)}
    (hf : Signal K f x r) (hg : Signal K g x r) :
    Signal K (fun y => (f y, g y)) x r :=
  ⟨hf.fast.prodMk hg.fast, fun m => turn_pair hf.fast hg.fast (hf.angular m) (hg.angular m),
    hf.parity.prodMk hg.parity⟩

lemma zero (K : Scale) (x : ℋ Pt) (r : ℋ ℝ) :
    Signal K (fun _ => (0 : E)) x r := by
  refine ⟨.const .zero, fun m => ?_, ?_⟩
  · apply sym_reshape
    · evt []; exact funext (turn_const _ _)
    exact .const .zero
  · apply sym_reshape (f' := fun _ => 0)
    · evt []; funext y; rw [both_apply, add_zero]
    exact .const .zero

lemma scale (hf : Signal K f x r) (a : ℋ ℝ) :
    Signal K (fun y => a • f y) x (a * r) := by
  refine ⟨.smul (.const .refl) hf.fast, fun m => ?_, ?_⟩
  · apply Gauge.Sym.congr (Gauge.Sym.smul (.const (Gauge.Dom.refl (a := a))) (hf.angular m))
    evt [hf.fast.uc 1 le_top] with hh
    filter_upwards [near_one hh] with y hy
    exact turn_clm m (a • ContinuousLinearMap.id ℝ E) hy
  · apply sym_reshape (f' := fun y => a • both k f y)
    · evt []; funext y; simp only [both_apply, smul_add]
    exact (.mono (.smul (.const .refl) hf.parity) (by weigh))

lemma jets (hf : Signal K f x r) : Signal K (jet k f) x r := by
  have h₁ : Signal K (grad4 f) x (r * k) := pi fun i => hf.pd' i
  have h₂ : Signal K (hes4 f) x (r * k * k) :=
    pi fun i => pi fun j => (hf.pd' j).pd' i
  exact pair hf (pair ((h₁.scale _).mono (by weigh)) ((h₂.scale _).mono (by weigh)))

end Signal

/-! ## Smooth postcomposition near a standard value

Workhorse: factor a difference `f(v+d)-f(v)` into a smooth slope
in `(v,d)` times `d`. This is useful in ordinary difference
estimates as well as to keep track of parity.
-/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : E} {f : E → F}

/-- Linearize the difference in values to leading order about a nearby
model point. Gauges on all spaces the same. -/
lemma post_first [CompleteSpace F] (hf : CAt ⊤ f e)
    {u v z d : ℋ E} {h : ℋ ℝ}
    (hu : Cv u e) (hv : Cv v e) (hz : Cv z e)
    (hd : G.Dom (u-v) r)
    (hu' : G.Dom (u-v) h) (hv' : G.Dom (v-z) h)
    (he : G.Dom (u-v-d) (r*h)) :
    G.Dom (f u - f v - fderiv ℝ f z d) (r*h) := by
  have hc : Cv (v, u-v) (e, 0) := hv.prodMk_nhds (by simpa using hu.sub hv)
  have hz' : Cv (z, 0) (e, (0 : E)) := hz.prodMk_nhds tendsto_const_nhds
  have sm : CAt 1 (slopeMap f) (e, 0) := CAt.slope_smooth (hf.lower le_top)
  have hs : G.Dom (slopeMap f (z, 0)) 1 :=
    (hz'.post sm.continuousAt).dom.of_ordinary
  have hl : G.Dom (slopeMap f (v, u-v) - slopeMap f (z, 0)) h := by
    apply Gauge.Dom.post_cv _ sm hc hz'
    simp only [Prod.mk_sub_mk, sub_zero]
    exact hv'.prodMk hu'
  apply reshape (y := (slopeMap f (v, u-v) - slopeMap f (z, 0)) (u-v) +
    slopeMap f (z, 0) (u-v-d))
  · evt [hc.ev (hf.lower le_top).slope_germ] with he
    simp only [add_sub_cancel] at he
    rw [slopeMap_zero, sub_apply, he, map_sub _ (u-v)]
    abel
  exact .add ((hl.eval hd).trans (by weigh)) ((hs.eval he).trans (by weigh))

omit [NormedSpace ℝ E] in
lemma tiny_cv {u : ℋ E} (h : K.g.Dom u ε) : Cv u 0 := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  change Ev (dist u 0 < δ)
  simp only [dist_zero_right]
  weigh [h, hδ]

omit [NormedSpace ℝ E] in
lemma cv_like {u v : ℋ E} (h : Cv v e) (hd : K.g.Dom (u-v) ε) : Cv u e := by
  simpa using (tiny_cv hd).add h

private lemma post_turn [FiniteDimensional ℝ E] {u : ℋ (Pt → E)} {m}
    (hf : CAt ⊤ f e) (hu : K.g.Sym ⊤ u x (fun _ => k) 1) (hc : Cv (u x) e)
    (ha : K.g.Sym ⊤ (turn m u) x (fun _ => k) 1) :
    K.g.Sym ⊤ (turn m (fun y => f (u y))) x (fun _ => k) 1 := by
  have h := hu.drift.post_smooth_cv hc (hf.fderiv_c le_top)
  apply ((h.eval ha).mono (by weigh)).congr
  evt [hu.uc 1 le_top, hc.ev (near_one (hf.lower le_top))] with hu he
  filter_upwards [near_one hu, hu.continuousAt.eventually (near_one he)] with y hu hv
  rw [turn_fderiv, fderiv_fun_comp _ (CAt.diff1 hv) hu.diff1, turn_fderiv]
  rfl

/-- Modulate amplitude by an approximately even multiplier. -/
private lemma Signal.filter {d : ℋ (Pt → E)} (hd : Signal K d x r)
    {L : ℋ (Pt → E →L[ℝ] F)}
    (h : K.g.Sym ⊤ L x (fun _ => k) 1)
    (ha : ∀ m, K.g.Sym ⊤ (turn m L) x (fun _ => k) 1)
    (hg : K.g.Sym ⊤ (gap k L) x (fun _ => k) (ε * err k x)) :
    Signal K (fun y => L y (d y)) x r := by
  refine ⟨(h.eval hd.fast).mono (by weigh), fun m => ?_, ?_⟩
  · apply ((((ha m).eval hd.fast).add (h.eval (hd.angular m))).mono (by weigh)).congr
    evt [h.uc 1 le_top, hd.fast.uc 1 le_top] with h hd
    filter_upwards [near_one h, near_one hd] with y h hd
    exact (turn_bilin m (.id ..) h hd :)
  · apply (((h.eval hd.parity).mono (by weigh)).sub ((hg.eval hd.shifted).mono (by weigh))).congr
    evt []
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [both_apply, both_apply, gap_apply, sub_apply, map_add]
    dsimp only [slide, Function.comp_apply]
    abel

/-- Adding a small parity signal to otherwise slow data produces,
after smooth postcomposition, a perturbation that is still a signal.
The size hypothesis ensures quadratic errors are affordable. -/
lemma post_signal [CompleteSpace F] [FiniteDimensional ℝ E]
    (hf : CAt ⊤ f e) {v d : ℋ (Pt → E)}
    (hv : ∀ y : ℋ Pt, Ev (nextTo k x y) → K.g.Sym ⊤ v y (con k x) 1)
    (hc : Cv (v x) e) (hd : Signal K d x r)
    (hr : K.g.Dom r (ε * err k x)) (hx : Ev (rad x ≤ 2)) :
    Signal K (fun y => f (v y + d y) - f (v y)) x r := by
  have hrε : K.g.Dom r ε := by weigh [hr, radial K x]
  have hr₁ : K.g.Dom r 1 := by weigh [hrε]
  have cvd : Cv (d x) 0 := tiny_cv (hd.fast.val.trans hrε)
  have vx := hv x (next_here _ _)
  have vv := vx.con_fast
  -- Estimate the multiplier and its shift difference, using slope maps.
  have vg : K.g.Sym ⊤ (fun y => v y - slide k v y) x (fun _ => k) k⁻¹ := by
    simpa only [mul_one] using! (sym_gap k hv).con_fast
  have vb : K.g.Sym ⊤ (slide k v) x (fun _ => k) 1 :=
    (sym_slide (hv _ (next_back k x))).con_fast
  have cb : Cv (slide k v x) e := by
    have hb := tiny_cv (K := K) (vg.val.trans (by weigh))
    simpa using hc.sub hb
  have cd : Cv (slide k d x) 0 := tiny_cv (hd.shifted.val.trans hrε)
  have pair := vv.prodMk (hd.fast.mono hr₁)
  have late := vb.prodMk (hd.shifted.mono hr₁)
  have hdiff : K.g.Sym ⊤ (fun y => (v y, d y) - (slide k v y, slide k d y)) x
      (fun _ => k) (ε * err k x) :=
    (vg.mono (by weigh [radial K x])).prodMk ((hd.fast.sub hd.shifted).mono hr)
  have pk := hc.prodMk_nhds cvd
  have lk := cb.prodMk_nhds cd
  have hs : CAt ⊤ (slopeMap f) (e, 0) := CAt.slope_smooth (hf.lower le_top)
  have hg := hdiff.compare_cv pair.drift late.drift pk lk (hs.lower le_top)
  refine (hd.filter (pair.drift.post_smooth_cv pk hs) ?_ hg).congr_slide
    (pair.uc.slope_factor pk (hf.lower le_top)) (late.uc.slope_factor lk (hf.lower le_top))
  intro m
  exact post_turn hs pair pk (Signal.turn_pair vv (hd.fast.mono hr₁)
    (sym_turn vx hx m).con_fast ((hd.angular m).mono hr₁))

/-! ## Leading approximations -/

/-- Fundamental harmonic in the series' own coordinates. -/
def monody (l : ℝ) (F : Series) (x : Pt) : Val :=
  (a l * l⁻¹) • ∑ s, carrier l (F.phase s) (F.radiation s) x

lemma melody (l : ℝ) (F : Series) (h : 1 ∈ F.modes ∧ -1 ∈ F.modes) (s) (x : Pt) :
    realPart (∑ j ∈ F.modes, tone l j (F.phase s) x • F.harmonic s j x) =
      osc (l * F.phase s x) (F.A s x) := by
  have hs : ({1, -1} : Finset ℤ) ⊆ F.modes := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact h.1
    · exact h.2
  rw [← Finset.sum_subset hs]
  · have hc (w : ℝ) : cis (-w) = star (cis w) := by simp [cis, ← Complex.exp_conj]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tone, Series.harmonic, Int.cast_neg, Int.cast_one, one_mul, neg_mul, hc,
      ite_eq_left, ite_eq_right (by decide : (-1 : ℤ) ≠ 1), ← star_smul,
      osc, realPart_add, two_smul ℝ]
    rfl
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [Series.harmonic, hj]

lemma monody_eq (l : ℝ) (F : Series) (h : 1 ∈ F.modes ∧ -1 ∈ F.modes) (x : Pt) :
    monody l F x =
      realPart (∑ s, ∑ j ∈ F.modes,
        tone l j (F.phase s) x • p l x • a l • F.harmonic s j x) := by
  have hr (f : Bool → Ten ℂ) : realPart (∑ s, f s) = ∑ s, realPart (f s) :=
    map_sum realMap f Finset.univ
  rw [monody, Finset.smul_sum, hr]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [carrier, Series.radiation, osc_smul, ← melody l F h]
  simp only [smul_comm (tone _ _ _ _) (p l x), smul_comm (tone _ _ _ _) (a l),
    ← Finset.smul_sum, realPart_smul]
  rw [smul_smul, smul_smul (p l x)]
  rw [show p l x * a l = a l * l⁻¹ * (rad x)⁻¹ by unfold p; ring]

lemma monody_error
    {ax : Axis} {base : TenF} {g : ℋ TenF} {F : ℋ Series}
    {beam : ScalF → CTenF → Pt → Prop}
    (hs : Spec K U ax base g F beam)
    (hx : Ev (x ∈ interior U)) (h : Ev (x ∈ exterior k U)) (hr : ordinary.Dom (rad x) (rho k x)) :
    K.g.Sym ⊤ (flash ax g F - monody k F) x (fun _ => k)
      (ε * k⁻¹ / rho k x * err k x) := by
  apply Gauge.Sym.congr (f := fun y => realPart (∑ s, ∑ j ∈ F.modes,
    tone k j (F.phase s) y • (packet k F s j y - p k y • ε • F.harmonic s j y)))
  swap
  · evt [hs.flash_exterior hx h, hs.modes] with he hm
    filter_upwards [he] with y he
    rw [Pi.sub_apply, he, monody_eq k F hm]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rfl
  apply sym_realPart
  apply Gauge.Sym.sum
  intro s _
  apply Gauge.Sym.hsum_one hs.card_bound
  intro j hj
  have ht := tone_bound (wave_drift (hs.phase_size h hr s)) (hs.freq_bound hj)
  apply (ht.smul (hs.packet_error h hr s hj).con_fast).mono
  weigh [parity_up (G := K.g) K j]

/-- Targeted leading jets in radar coordinates. -/
def rays (l : ℝ) (A : Bool → CTenF) (x : Pt) : Jet Val :=
  (a l * l⁻¹) • ∑ s, oscJet (l * signedTime s x) (ray s x) (A s x)

/-- Associated waves whose jets these approximately are. -/
def pattern (l : ℝ) (A : Bool → CTenF) (x : Pt) : Val :=
  (a l * l⁻¹) • ∑ s, carrier l (signedTime s) (A s) x

lemma pattern_jet {x : Pt} (l : ℝ) {A : Bool → CTenF}
    (hr : 0 < rad x) (ha : ∀ s, CAt 2 (A s) x)
    {f : TenF} (hf : CAt 2 (f - pattern l A) x) :
    jet l f x - rays l A x = jet l (f - pattern l A) x +
      (a l * l⁻¹) • (∑ s, (jet l (carrier l (signedTime s) (A s)) x -
        oscJet (l * signedTime s x) (ray s x) (A s x))) := by
  have hc (s) := carrier_reg l (cAt_signed s hr) (ha s)
  have hp : CAt 2 (pattern l A) x := by unfold pattern; est
  have hj := jet_add l hf hp
  simp only [Pi.sub_apply, sub_add_cancel] at hj
  rw [hj, add_sub_assoc, rays, Finset.sum_sub_distrib, smul_sub]
  have h : jet l (pattern l A) x =
      (a l * l⁻¹) • (∑ s, jet l (carrier l (signedTime s) (A s)) x) := by
    unfold pattern
    rw [jet_smul l (by est)]
    simp only [Fintype.sum_bool]
    rw [jet_add l (hc true) (hc false)]
  rw [h]

/-- Agreement to leading order in symbol sense suffices for agreement of jets. -/
lemma pattern_error (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2))
    {A : ℋ (Bool → CTenF)}
    (ha : ∀ s, K.g.Sym ⊤ (A s) x (con k x) (rho k x)⁻¹)
    {f : ℋ TenF}
    (hf : K.g.Sym ⊤ (f - pattern k A) x (fun _ => k) (ε * k⁻¹ / rho k x * err k x)) :
    K.g.Dom (jet k f x - rays k A x) (ε * k⁻¹ / rho k x * err k x) := by
  have hc (s) := carrier_error (ha s) s hx
  have hr : Ev (∀ s, CAt 2 (A s) x) := ev_bool fun s => (ha s).uc 2 le_top
  apply reshape
  · evt [bulk_pos hx, hr, hf.uc 2 le_top] with hx hr hf
    exact pattern_jet k hx hr hf
  have hj : K.g.Dom (jet k (f - pattern k A) x) (ε * k⁻¹ / rho k x * err k x) :=
    dom_jet hf.val (hf.iso_grad4.val.trans (by weigh)) (hf.iso_hes4.val.trans (by weigh))
  est
  weigh [radial K x]

end Radar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
