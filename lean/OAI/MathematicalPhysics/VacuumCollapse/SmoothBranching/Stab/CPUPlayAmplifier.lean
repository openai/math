module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.CPUPlayPower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSimple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.SeamLoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Amplification on the playback channels

* Convert exponentially bounded words and forces into seam budgets.
* Obtain a package `Power` at a fixed stable station with explicit costs from a
  list of seam estimates. The response theorem gives bounds at *all*
  exponential envelopes and two levels of regularity. For example we
  recover high wave order of the **remainder** for smoother forces; for the
  full field we recover many spacetime derivatives on wide slabs, sacrificing
  order for faster-growing tapes.
* Prove uniformity in a transmission, using also station convergence and
  continuity of the seam estimates.
* Prove continuity in the station of the response to a fixed word sequence
  (at strictly interior growth rate).

See Cg and Vq.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

noncomputable section
open scoped Ultra.UPar
section
namespace Take

open Set Weyl Filter EAlg Ultra
open scoped FastInstances Weyl.Fast

local notation "Word" => WOp (Fin 2) (Fin 2)

variable {θ : Turf} {τ : Take θ}

/-! ## Wide slabs -/

variable {k : ℕ} {p : ℤ} {e l R M : ℝ}

lemma wide_iff_span (τ : Take θ) (p : ℤ) (t : ℝ) :
    t ∈ wide τ.P ↔ t + p * τ.P ∈ τ.span p := by
  rw [wide, span, mem_Icc, mem_Icc, add_mul, sub_mul, one_mul, sub_eq_add_neg,
    add_comm _ (-_), add_le_add_iff_right, add_comm _ (2*_ : ℝ), add_le_add_iff_right]

lemma span_wide {t : ℝ} (ht : t ∈ τ.span p) :
    t + -(p * τ.P) ∈ wide τ.P :=
  (wide_iff_span τ p _).mpr (by simpa)

lemma span_lt (h : 0 < τ.P) (p : ℤ) : (p - 1 : ℝ) * τ.P < (p + 2 : ℝ) * τ.P :=
  mul_lt_mul_of_pos_right (by linarith) h

lemma span_cover (h : 0 < τ.P) (t : ℝ) : ∃ p, t ∈ interior (τ.span p) := by
  refine ⟨⌊t/τ.P⌋, ?_⟩
  rw [span, interior_Icc, mem_Ioo, ← lt_div_iff₀ h, ← div_lt_iff₀ h]
  exact ⟨(sub_one_lt _).trans_le (Int.floor_le _),
    (Int.lt_floor_add_one _).trans (by linarith)⟩

section
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] {T U : Set ℝ} {a : ℝ} {f : Ground E}

lemma slide_iso (h : Ground.Iso k T f M) (ht : MapsTo (· + a) U T) :
    Ground.Iso k U (fun t => f (t+a)) M := by
  change Gauge.ofNorm.cube k _ f.uncurry M at h
  change Gauge.ofNorm.cube k _ (Ground.uncurry _) M
  rw [show Ground.uncurry (fun t => f (t+a)) = fun z => f.uncurry (z + tx a 0)
      by funext; simp only [Ground.uncurry_apply, sp_add, sp_tx, add_zero]; rfl]
  exact Gauge.cube_translate h (fun _ ht' => ht ht')

lemma return_iso (h : Ground.Iso k (wide τ.P) (fun t => f (t + p * τ.P)) M) :
    Ground.Iso k (τ.span p) f M := by
  simpa using slide_iso h (fun _ => span_wide (τ := τ) (p := p))

lemma return_cube {g : ℝ → E}
    (h : Gauge.ofNorm.cube k (wide τ.P) (fun t => g (t + p * τ.P)) M) :
    Gauge.ofNorm.cube k (τ.span p) g M := by
  simpa using Gauge.cube_translate h (fun _ => span_wide (τ := τ) (p := p))

variable [NormedSpace ℝ E] [CompleteSpace E] {cost : ℤ → ℝ}

lemma field_cd (hp : 0 < τ.P) (h : ∀ p, Ground.Iso (k+1) (τ.span p) f (cost p)) :
    f.Class k univ := by
  intro t _
  obtain ⟨p, ht⟩ := span_cover hp t
  exact Ground.Iso_class (Ground.Iso_mono (h p) interior_subset) isOpen_interior _ ht

lemma field_bound (hp : 0 < τ.P) (h : ∀ p, Ground.Iso (k+1) (τ.span p) f (cost p))
    {z : V 4} (hz : z 0 ∈ τ.span p) : jnorm k f.uncurry z ≤ cost p :=
  ((Ground.Iso_jnorm_iff (.Icc (span_lt hp p))
    ((field_cd hp h).mono (subset_univ _))).mp (Ground.Iso_of_le (h p) (Nat.le_succ _))).2 z hz

variable {g : ℝ → E}

lemma slots_cd (hp : 0 < τ.P) (h : ∀ p, Gauge.ofNorm.cube (k+1) (τ.span p) g (cost p)) :
    ContDiff ℝ k g := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  obtain ⟨p, ht⟩ := span_cover hp t
  exact (Ground.cube_contDiffOn (Gauge.cube_mono (h p) interior_subset)
    isOpen_interior).contDiffAt (isOpen_interior.mem_nhds ht)

lemma slots_bound (hp : 0 < τ.P) (h : ∀ p, Gauge.ofNorm.cube (k+1) (τ.span p) g (cost p))
    {t : ℝ} (ht : t ∈ τ.span p) : jnorm k g t ≤ cost p := by
  have hc : Continuous (jnorm k g) :=
    continuous_iff_continuousAt.mpr fun _ => (slots_cd hp h).contDiffAt.continuousAt_jnorm
  have b : interior (τ.span p) ⊆ {t | jnorm k g t ≤ cost p} :=
    fun _ => Ground.cube_jnorm (Gauge.cube_mono (h p) interior_subset) isOpen_interior
  apply closure_minimal b (isClosed_le hc continuous_const)
  rwa [span, interior_Icc, closure_Ioo (span_lt hp p).ne]

end

/-! ## Loading tapes -/

open Green (weight)

lemma amp_eq :
    τ.amp e l p = l * weight (e * τ.rates.κ * τ.P) p := by
  rw [amp, Green.weight]; ring_nf

variable {page : Page} {w : ℤ → Word}

/-- Printing cost for words of depth at most B. -/
structure InkReady (θ : Turf) (page : Page) (R M : ℝ) : Prop where
  nonneg : 0 ≤ M
  turn (a : Word) (ha : a.depth ≤ θ.B) :
    Page.ink (θ.S ^ 4) R (a.turn θ.L page) (M * ‖a‖)

lemma InkReady.mono (h : InkReady θ page R M) {M'} (hle : M ≤ M') :
    InkReady θ page R M' :=
  ⟨h.nonneg.trans hle, fun a ha => (Page.ink_valid ..).mono (h.turn a ha)
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

lemma printing_cost (hv : θ.Valid) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {R page c}, Mom θ.B page → Page.ink (Page.cost θ) R page c →
      InkReady θ page R (D*c) := by
  obtain ⟨D, hD, hd⟩ := WOp.size_turn (Fin 2) (Fin 2) (θ.S ^ 4) θ.B θ.L
  have lt : θ.S ^ 4 + 2 * θ.B + 3 * θ.L ≤ Page.cost θ := by
    unfold Page.cost; upar at hv.tower
  refine ⟨D, hD, fun {R page c} hm hc =>
    ⟨mul_nonneg hD ((Page.ink_valid ..).nonneg hc), fun a ha => ?_⟩⟩
  have thick : Thick (Page.ann R) :=
    .angular {y | R⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  refine ⟨a.support_turn θ.L (Page.isClosed_ann _) thick (hm.mono ha) hc.1,
    (hd _ _ ha (hm.mono ha)).trans ?_⟩
  rw [mul_right_comm D c]
  exact mul_le_mul_of_nonneg_left ((size_mono lt _).trans hc.2) (by positivity)

lemma InkReady.tape (h : InkReady θ page R M) {P g r : ℝ}
    (hw : ∀ p, (w p).depth ≤ θ.B) (hl : 0 ≤ l)
    (hw' : ∀ p, ‖w p‖ ≤ l * weight (r * P) p) (hg : |r| ≤ g) (p : ℤ) :
    Cusp.tape θ P g R (fun i => (w (i+p)).turn θ.L page)
      (M * l * weight (r * P) p) := by
  intro i
  refine (Page.ink_valid ..).mono (h.turn _ (hw (i+p)))
    ((mul_le_mul_of_nonneg_left (hw' (i+p)) h.nonneg).trans ?_)
  rw [add_comm i p, Green.w_add, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg h.nonneg hl) (Green.w_nn ..))
  rw [Green.weight, Real.exp_le_exp, mul_left_comm]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

/-! ## Rates -/

section

variable [Cusp.Engine]

lemma kpos (h : τ.Golden) : 0 < τ.rates.κ :=
  h.reg.bright.valid.κ_pos

lemma kgain (h : τ.Golden) : θ.B * τ.rates.κ ≤ θ.gain := by
  have m := h.reg.bright.near
  change |τ.rates.κ⁻¹ + 1/2 - θ.Splan| < _ at m
  have m := (abs_lt.mp m).1
  have h₁ : (θ.S : ℝ) ≤ τ.rates.κ⁻¹ * 40 := by upar at h.valid.tower [m]
  rw [inv_mul_eq_div, le_div_iff₀ (kpos h), mul_comm] at h₁
  rw [Turf.gain, le_div_iff₀ (by upar at h.valid.tower), mul_assoc, mul_comm 40]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

lemma emin (h : τ.Golden) (he : Slope θ e) : -τ.γ ≤ e * τ.rates.κ := by
  rw [γ, ← neg_mul]
  exact mul_le_mul_of_nonneg_right he.1 (kpos h).le

lemma egain (h : τ.Golden) (he : Slope θ e) : |e * τ.rates.κ| ≤ θ.gain := by
  have lo : -(θ.B : ℝ) ≤ -(θ.α ^ 9) := by upar at h.valid.tower
  rw [abs_mul, abs_of_pos (kpos h)]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨lo.trans he.1, he.2⟩)
    (kpos h).le).trans (kgain h)

lemma emax (h : τ.Golden) (he : Slope θ e) (hek : e ≤ k) :
    |e * τ.rates.κ| ≤ (max k 1 : ℕ) * τ.rates.κ := by
  rw [abs_mul, abs_of_pos (kpos h)]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, hek.trans
    (Nat.cast_le.mpr (le_max_left ..))⟩) (kpos h).le
  have lo : -(1 : ℕ) ≤ -(θ.α ^ 9) := by upar at h.valid.tower
  exact (neg_le_neg (Nat.cast_le.mpr (le_max_right ..))).trans (lo.trans he.1)

end

/-! ## Amplification at a station

We account costs in units of a single allowance `M`, harmlessly large.
Count a factor each for
1. converting the input prices (word and forcing),
2. seam response,
3. returning the price to the slab origin, and
4. estimating the whole slab.
-/

abbrev low (θ : Turf) := θ.S + 1000
abbrev high (θ : Turf) := θ.S + 2 * θ.B
abbrev wave (θ : Turf) : ℝ := θ.S + 1.8 * θ.B

/-- Estimate converting classical periodic force into seam budget. -/
def Pays (θ : Turf) (j : ℕ) (M : ℝ) : Prop :=
  ∀ {T} {f : Ground (Ten ℝ)} {l}, f.Per T → Ground.Iso j T f l →
    DrumForce θ j T f (M * l)

variable {j : ℕ}

lemma Pays.mono (h : Pays θ j M) {M'} (hle : M ≤ M') : Pays θ j M' :=
  fun hp hf => drum_valid.mono (h hp hf)
    (mul_le_mul_of_nonneg_right hle (Ground.Iso_valid.nonneg hf))

lemma payment [Ground.RegAPI] (hj : θ.S + 80 ≤ j) : ∃ M, Pays θ j M := by
  cases j with
  | zero => omega
  | succ n =>
    obtain ⟨_, _, h⟩ := drum_of_iso (j := (n+1 : ℕ)) (θ := θ) (n := n)
      (by omega) (by simp)
    exact ⟨_, h⟩

section
variable [Cusp.Engine] [Tracks]

structure RangeGain (τ : Take θ) (j : ℕ) (R M : ℝ) : Prop where
  pays : Pays θ j M
  amp (e : ℝ) (he : Slope θ e) :
    ∃ A ≤ M, τ.Amp τ.response (e * τ.rates.κ) R j A

/-- Checklist of reserve budgets sufficient for Power. -/
structure Allowance (τ : Take θ) (R M : ℝ) : Prop where
  one : 1 ≤ M
  radius : 0 < R
  step : Real.exp (θ.gain * τ.P) ≤ M
  golden : τ.Golden
  stable : τ.Stable
  ready : τ.Ready
  image : brightness θ τ.image M
  ink : InkReady θ τ.tape R M
  bass : RangeGain τ (low θ) R M
  top : RangeGain τ (high θ) R M
  sharp (k : ℕ) (hk : k ≤ θ.B) :
    ∃ A ≤ M, τ.SharpEuler (-τ.P) (2 * τ.P) k R A
  desk : ∃ A ≤ M, τ.Desk true (-τ.P) (2 * τ.P) (wave θ) R A

variable {d : Drive}

namespace Allowance

variable (h : Allowance τ R M)
include h

lemma nn : 0 ≤ M := zero_le_one.trans h.one

lemma valid : θ.Valid := h.golden.valid

lemma pos : 0 < τ.P := h.golden.pos

lemma up {x : ℝ} (hx : 0 ≤ x) : x ≤ M * x :=
  le_mul_of_one_le_left hx h.one

lemma tape {g : ℝ} (hd : τ.Load e l d) (hg : |e * τ.rates.κ| ≤ g) (p : ℤ) :
    Cusp.tape θ τ.P g R (Drive.shift τ.P p d).tape (τ.amp e (M*l) p) := by
  obtain ⟨w, hw, ht⟩ := hd.word
  rw [Drive.tape_shift, ht, amp_eq]
  exact h.ink.tape hw.depth hd.nonneg (fun p => amp_eq ▸ hw.norm p) hg p

lemma loud (hr : RangeGain τ j R M)
    (hd : τ.Load e l d) (hf : τ.Fee j e l d.force) :
    τ.loud j R (e * τ.rates.κ) d (M * l) := by
  intro p
  rw [← amp_eq]
  refine ⟨?_, h.tape hd (egain h.golden hd.slope) _, ?_⟩
  · rw [amp_mul]
    exact hr.pays (fun _ _ => hd.per _ trivial)
      (slide_iso (hf p) (fun _ => (wide_iff_span _ _ _).mp))
  · change ‖d.rates‖ ≤ _
    rw [hd.rates, norm_zero]
    exact amp_nonneg (mul_nonneg h.nn hd.nonneg)

lemma admit (hd : τ.Load e l d) : τ.Admit (low θ) d :=
  .of_ball h.radius (h.loud h.bass hd hd.fee)

lemma response (hd : τ.Load e l d) : τ.Streams (e * τ.rates.κ) d (τ.response d) :=
  let ⟨_, _, ha⟩ := h.bass.amp e hd.slope
  ha.streams ⟨_, h.loud h.bass hd hd.fee⟩

lemma spool (hd : τ.Load e l d) : τ.Spool (τ.response d).tape := by
  rw [Song.tape, (h.response hd).drive]
  exact (h.admit hd).spool

lemma adjust (he : Slope θ e) (hl : 0 ≤ l) (p : ℤ) :
    τ.amp e l (p-1) ≤ τ.amp e (M*l) p := by
  rw [amp_eq, amp_eq, sub_eq_add_neg, add_comm p, Green.w_add,
    ← mul_assoc, mul_comm M l]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl) (Green.w_nn ..)
  apply le_trans _ h.step
  rw [Green.weight, Real.exp_le_exp, Int.cast_neg, Int.cast_one, neg_one_mul, ← neg_mul]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (egain h.golden he)) h.pos.le

lemma start : τ.Start true (-τ.P) := by
  simpa using h.ready.start (-1)

lemma third (hl : 0 ≤ l) : M*l ≤ M^3*l :=
  mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide)) hl

lemma fourth {A : ℝ} (hle : A ≤ M) (hl : 0 ≤ l) (p : ℤ) :
    A * τ.amp e (M^3*l) p ≤ τ.amp e (M^4*l) p := by
  rw [pow_succ' M 3, mul_assoc M, amp_mul _ _ M]
  exact mul_le_mul_of_nonneg_right hle
    (amp_nonneg (mul_nonneg (pow_nonneg h.nn _) hl))

variable [StateAPI]

/-- Drive and initial prices, all returned to the fixed wide slab. -/
lemma sent (hr : RangeGain τ j R M) (hd : τ.Load e l d)
    (hf : τ.Fee j e l d.force) {r : ℝ} (hj : r ≤ j - 0.01) (p : ℤ) :
    let s := Song.shift τ.P p (τ.response d)
    let c := τ.amp e (M^3*l) p
    τ.FlowOn true (wide τ.P) s ∧ τ.vol r (wide τ.P) R s.drive c ∧
      stGauge θ r (τ.slice (-τ.P) s) c := by
  dsimp only
  obtain ⟨A, hA, ha⟩ := hr.amp e hd.slope
  have b := h.response hd
  have d' := h.loud hr hd hf
  refine ⟨h.ready.restrict (h.ready.shift b.plays.1 _) (subset_univ _) .univ
    h.start.stage, ?_, ?_⟩
  · have v := d' p
    rw [← amp_eq] at v
    rw [Song.drive_shift, b.drive]
    exact volume_valid.mono (volume_down v (hj.trans (by linarith only)))
      (amp_mono (h.third hd.nonneg))
  · rw [h.ready.slice_shift b.plays.1 (h.spool hd),
      show -τ.P + p * τ.P = ((p-1 : ℤ) : ℝ)*τ.P by push_cast; ring,
      ← slices_apply]
    have x := st_down (Green.full_at (ha.slices.2 d') (p-1)) hj
    rw [← amp_eq] at x
    rw [show M ^ 3 * l = M * (M * (M * l)) by ring]
    have nn' := mul_nonneg h.nn hd.nonneg
    exact st_valid.mono x ((amp_mono (mul_le_mul_of_nonneg_right hA nn')).trans
      (h.adjust hd.slope (mul_nonneg h.nn nn') p))

lemma bass_output (hd : τ.Load e l d) (hk : k ≤ θ.B) (hek : e ≤ k) (p : ℤ) :
    Ground.Iso (rating θ k + 1) (τ.span p) (τ.response d).u (τ.amp e (M^4*l) p) ∧
    Gauge.ofNorm.cube (lead θ + 1) (τ.span p) (τ.response d).slots (τ.amp e (M^4*l) p) := by
  have hj : θ.mid ≤ low θ - 0.01 := by
    unfold low Turf.mid
    push_cast
    linarith only
  obtain ⟨hs, hd', hx⟩ := h.sent h.bass hd hd.fee hj p
  let s := Song.shift τ.P p (τ.response d)
  have eq : s.drive = Drive.shift τ.P p d := by rw [Song.drive_shift, (h.response hd).drive]
  have ht := h.tape hd (emax h.golden hd.slope hek) p
  rw [← eq] at ht
  have hf : Ground.Iso (low θ) (wide τ.P) s.force (τ.amp e l p) := by
    rw [Song.force, eq]
    exact slide_iso (hd.fee p) (fun _ => (wide_iff_span _ _ _).mp)
  obtain ⟨A, hA, ha⟩ := h.sharp k hk
  have less := h.third hd.nonneg
  obtain ⟨hu, hq⟩ := ha.bound hs hx ((Cusp.tape_valid ..).mono ht (amp_mono less))
    hd'.2.2 hd'.1.1 (Ground.Iso_valid.mono (Ground.Iso_of_le hf (by unfold low; omega))
      (amp_mono ((h.up hd.nonneg).trans less)))
  have km : rating θ k + 1 ≤ θ.S - 400 - k := by
    have : θ.B + 1000 ≤ θ.S := by upar at h.valid.tower
    unfold rating; omega
  have tm : lead θ + 1 ≤ θ.pitch := by
    unfold Turf.pitch Turf.sound Turf.cash
    upar at h.valid.tower
  exact ⟨return_iso (Ground.Iso_valid.mono (Ground.Iso_of_le hu km)
    (h.fourth hA hd.nonneg p)), return_cube ((Gauge.ofNorm_valid.cube ..).mono
      (Gauge.cube_of_le hq tm) (h.fourth hA hd.nonneg p))⟩

lemma top_output [LawAPI] (hd : τ.Load e l d) (hf : τ.Fee (high θ) e l d.force) (p : ℤ) :
    Ground.Wave (wave θ) (τ.span p) (τ.drem (τ.response d)) (τ.amp e (M^4*l) p) := by
  have hj : wave θ ≤ high θ - 0.01 := by
    unfold wave high; upar at h.valid.tower
  obtain ⟨hs, hd', hx⟩ := h.sent h.top hd hf hj p
  obtain ⟨A, hA, ha⟩ := h.desk
  have b := h.golden.toBasic
  have f := (h.response hd).plays.1
  have t := f.tune b
  have hp := h.spool hd
  refine ⟨amp_nonneg (mul_nonneg (pow_nonneg h.nn _) hd.nonneg),
    (LawAPI.drem_class b t hp).mono (subset_univ _), fun _ hx' => ?_⟩
  have y := (ha.bound hs hd' hx).2 _ (span_wide hx')
  rw [h.ready.slice_shift f hp, neg_add_cancel_right] at y
  exact ((t.slice_iff b hp .univ trivial).mp (st_valid.mono y (h.fourth hA hd.nonneg p))).1

lemma load [LawAPI] (hd : τ.Load e l d) :
    τ.PlaysBack e (M^4*l) d (τ.response d) := by
  have g {k} (hk : k ≤ θ.B) (he : e ≤ k) (p) := (h.bass_output hd hk he p).1
  have q (p) := (h.bass_output hd le_rfl hd.slope.2 p).2
  obtain ⟨_, _, a⟩ := h.bass.amp e hd.slope
  exact {
    drive := (h.response hd).drive
    spool := (h.admit hd).spool
    tune := (h.response hd).plays.1.tune h.golden.toBasic
    shift := fun p => (a.shift ⟨_, h.loud h.bass hd hd.fee⟩ p).symm
    u_cd := fun hk he => field_cd h.pos (g hk he)
    u_iso := fun hk he p => Ground.Iso_of_le (g hk he p) (Nat.le_succ _)
    u_bound := fun hk he _ => field_bound h.pos (g hk he)
    slots_cd := slots_cd h.pos q
    slots_cube := fun p => Gauge.cube_of_le (q p) (Nat.le_succ _)
    slots_bound := fun _ => slots_bound h.pos q
  }

lemma early {f} (hf : τ.Pulse p f) (t) (ht : t ≤ p * τ.P) :
    (τ.response (Drive.accel f)).u t = 0 ∧ (τ.response (Drive.accel f)).slots t = 0 := by
  obtain ⟨_, hd⟩ := hf.load
  have hm : (Drive.accel f).Mute (Iic t) := Drive.mute_accel.mpr fun _ ha =>
    hf.zero ((mem_Iic.mp ha).trans ht)
  have hj : θ.floor ≤ low θ := by unfold low Turf.floor; upar at h.valid.tower
  have ha := (h.admit hd).down hj
  rw [h.ready.response_ret h.stable ha hm.early]
  exact ((h.ready.playedBack h.ready.floor ha hm.early).zero t hm).2

theorem power [LawAPI] [LawMajor] : τ.Power (M^4) := by
  have hb := (brightness_valid θ).mono h.image (le_self_pow₀ h.one (show 4 ≠ 0 by decide))
  have u := Ground.Iso_of_le hb.1 (show rating θ 0 + 1 ≤ θ.S - 100 by
    have : 1000 ≤ θ.S := by upar at h.valid.tower
    unfold rating; omega)
  have s := Gauge.cube_of_le hb.2.1 (show lead θ + 1 ≤ θ.pitch by
    unfold Turf.pitch Turf.sound Turf.cash; upar at h.valid.tower)
  refine {
    one := one_le_pow₀ h.one
    golden := h.golden
    image := hb
    u_cd := Ground.Iso_class u isOpen_univ
    u_bound := fun _ => Ground.Iso_jnorm u isOpen_univ trivial
    slots_cd := contDiffOn_univ.mp (Ground.cube_contDiffOn s isOpen_univ)
    slots_bound := fun _ => Ground.cube_jnorm s isOpen_univ trivial
    load := h.load
    high := h.top_output
    echo := ?_
    early := h.early
    disk := ?_
  }
  · intro e l w he hw f hd ht hs hm
    have hp : τ.Spool f.tape := by
      rw [Song.tape, hd]
      exact (h.admit (.wordDrive he hw)).spool
    have b := h.golden.toBasic
    rw [← hd]
    exact h.ready.response_echo h.stable (emin h.golden he)
      ⟨ht.flow b .univ, (ht.slice_mem b hp .univ trivial).mpr hm⟩ hp hs
  · intro p f g hf hg r hr hfg
    have hp := hf.sub hg
    obtain ⟨_, hd⟩ := hp.load
    have b := h.response hd
    obtain ⟨z, hz⟩ := LawMajor.disk h.golden.toBasic b.plays.1
      (by rw [Song.rates, b.drive]; rfl)
      (fun _ ht => (h.early hp _ ht).1) (fun _ ht => (h.early hp _ ht).2) hr
      (fun t x hx => by rw [Song.force, b.drive]; exact sub_eq_zero.mpr (hfg t x hx))
    rw [map_sub, map_sub] at z hz
    exact ⟨fun t x hx => sub_eq_zero.mp (hz t x hx), sub_eq_zero.mp z⟩

end Allowance

/-! ## Uniformity along a converging family -/

open scoped Topology

/-- The hypotheses supplied by a transmission (together with the
extra cancellation on pages), for a hyperstation tending to a station.
Absolute, i.e., with a fixed ordinary turf. -/
structure Broadcast (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  golden : τ.Golden
  stable : τ.Stable
  mom : Mom θ.B τ.tape
  near : τ.Near σ
  limit : τ.Limit σ
  goldens : Ev σ.Golden
  stables : Ev σ.Stable
  moms : Ev (Mom θ.B σ.tape)
  check : ∃ p C, CheckB p τ C ∧ Ev (CheckB p σ C)

variable {σ : Hy (Take θ)}

namespace Broadcast

variable (h : Broadcast τ σ)
include h

lemma rate : Ultra.Near (𝓝 τ.rates.κ) σ.rates.κ := by
  have h' : Ultra.Near (𝓝 τ.rates) σ.rates :=
    near_nhds_iff.mpr (by simpa only [dist_eq_norm] using little_one_iff.mp h.near.rates)
  exact h'.map (continuous_fst.tendsto _)

lemma valid : θ.Valid := h.golden.valid

omit [Cusp.Engine] [Tracks] h in
lemma small_le_one {d : Hy ℝ} (hd : d ≺₀ 1) : Ev (d ≤ 1) :=
  (little_one_iff.mp hd).lt.mono (fun a => (le_abs_self _).trans (a.le.trans_eq abs_one))

lemma image : ∃ C : ℝ, Ev (brightness θ σ.image C) := by
  obtain ⟨A, hA⟩ := h.golden.iso
  obtain ⟨B, hB⟩ := h.golden.pitch
  obtain ⟨C, hC⟩ := h.golden.crown
  have hi : brightness θ τ.image (max A (max B C)) :=
    ⟨Ground.Iso_valid.mono hA (le_max_left ..),
      (Gauge.ofNorm_valid.cube ..).mono hB ((le_max_left ..).trans (le_max_right ..)),
      Ground.Wave_valid.mono hC ((le_max_right ..).trans (le_max_right ..))⟩
  have g := brightness_valid θ
  refine ⟨1 + max A (max B C), ?_⟩
  obtain ⟨_, he, hd⟩ := h.near.image
  filter_upwards [he, small_le_one (Budget.little_base.mp hd)] with _ he hle
  simpa only [sub_add_cancel] using g.add (g.mono he hle) hi

lemma paper : ∃ R C : ℝ, 0 < R ∧ InkReady θ τ.tape R C ∧
    (∃ D : ℝ, Ev (InkReady θ σ.tape R D)) ∧
    (∃ d : Hy ℝ, d ≺₀ 1 ∧ Ev (InkReady θ (σ.tape - τ.tape) R d)) := by
  obtain ⟨S, hS, ht⟩ := h.golden.tape
  obtain ⟨r, hr, d, hd, hs⟩ := h.near.tape
  let R := max S r
  let c := size (Page.cost θ) τ.tape
  have hc : Page.ink (Page.cost θ) R τ.tape c := ⟨ht.mono hS (le_max_left ..), le_rfl⟩
  have he : Ev (Page.ink (Page.cost θ) R (σ.tape - τ.tape) d) :=
    hd.mono fun e => ⟨e.1.mono hr (le_max_right ..), e.2⟩
  obtain ⟨A, _, ha⟩ := printing_cost h.valid
  have hs := Budget.little_base.mp hs
  refine ⟨R, _, hS.trans_le (le_max_left ..), ha h.mom hc, ⟨A*(1+c), ?_⟩, A*d, ?_, ?_⟩
  · filter_upwards [he, h.moms, small_le_one hs] with _ he hm hle
    have g := Page.ink_valid (Page.cost θ) R
    apply ha hm
    simpa only [sub_add_cancel] using g.add (g.mono he hle) hc
  · simpa only [one_mul] using (Bound.const A).mul_little hs
  · filter_upwards [he, h.moms] with _ he hm
    exact ha (hm.sub h.mom) he

/- We pay the fixed station estimates with an unlimited allowance.
More precisely we prove whenever the allowance is unlimited, the
performance predicate holds with its fourth power. This will give a
finite allowance uniformly along a countably generated filter. -/

section

variable {m : Hy ℝ} (hm : ∀ C : ℝ, Ev (C ≤ m))
include hm

lemma desk (hR : 0 < R) :
    Ev (∃ A ≤ m, σ.Desk true (-σ.P) (2 * σ.P) (wave θ) R A) := by
  have hx := h.limit.priced
  have haz : -τ.P < 2 * τ.P := by linarith only [h.golden.pos]
  have hs : Ev (σ.Start true (-τ.P)) := by
    filter_upwards [hx.period, hx.venue] with _ e v
    simpa [e] using v.start (-1)
  have hl : θ.Level θ.roof (wave θ) := by
    unfold Turf.Level Turf.bottom wave; upar at h.valid.tower
  obtain ⟨A, hA, hd⟩ := hx.desk haz hs hl hR
  obtain ⟨C, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp hA)
  filter_upwards [hd, hx.period, hc, hm C] with _ hd e c hle
  rw [e]
  exact ⟨_, (le_abs_self _).trans (c.trans hle), hd⟩

lemma sharp [Loom] (hR : 0 < R) :
    Ev (∀ k ≤ θ.B, ∃ A ≤ m, σ.SharpEuler (-σ.P) (2 * σ.P) k R A) := by
  obtain ⟨_, _, hc, hc'⟩ := h.check
  apply (eventually_all_finite (finite_Iic θ.B)).mpr
  intro k hk
  obtain ⟨M, hM⟩ := Loom.sharp_near h.golden ⟨_, hc⟩ h.near
    (h.goldens.mono fun g => g.toBasic) hc' hk hR
  filter_upwards [hM, hm M] with _ hM hle using ⟨_, hle, hM⟩

variable [Ground.RegAPI] [StateAPI] [MotionAPI] [Green.Cold] [Green.Dichotomy]

lemma gain (lo : θ.S + 80 ≤ j) (hi : j ≤ θ.roof) (hR : 0 < R) :
    Ev (RangeGain σ j R m) := by
  have ha : Ev (∀ e, Slope θ e → ∃ A ≤ m,
      σ.Amp σ.response (e * σ.rates.κ) R j A) := by
    refine ev_forall.mpr fun e => ev_imp.mpr fun he => ?_
    obtain ⟨e₀, he₀, he'⟩ := near_of_isCompact isCompact_Icc he
    have hu : e * σ.rates.κ - e₀ * τ.rates.κ ≺₀ 1 := by
      rw [little_one_iff, ← near_zero_iff]
      exact sub_self (e₀ * τ.rates.κ) ▸ (he'.tendsto.mul h.rate.tendsto).sub tendsto_const_nhds
    have hr : Ev (-σ.γ ≤ e * σ.rates.κ) := by
      filter_upwards [h.goldens, he] with _ g using emin g
    obtain ⟨A, _, ha⟩ := h.limit.response_uniform h.stable (emin h.golden he₀)
      hu hr hR (by omega) hi
    filter_upwards [ha, hm A] with _ ha hle using ⟨_, hle, ha⟩
  obtain ⟨C, hc⟩ := payment lo
  filter_upwards [ha, hm C] with _ ha hle using ⟨hc.mono hle, ha⟩

lemma power [LawAPI] [LawMajor] [Loom] :
    Ev (σ.Power (m^4)) := by
  obtain ⟨R, _, hR, _, ⟨D, ink⟩, _⟩ := h.paper
  obtain ⟨C, hc⟩ := h.image
  have g : θ.S + 80 ≤ low θ ∧ low θ ≤ θ.roof ∧
      θ.S + 80 ≤ high θ ∧ high θ ≤ θ.roof := by
    unfold low high; upar at h.valid.tower
  have step := hm (Real.exp (θ.gain * τ.P))
  filter_upwards [hm 1, h.near.period, step, h.goldens, h.stables, h.limit.priced.venue,
    hc, hm C, ink, hm D, h.gain hm g.1 g.2.1 hR, h.gain hm g.2.2.1 g.2.2.2 hR,
    h.sharp hm hR, h.desk hm hR] with
    _ one per step gold sta v im c ink d bass top sh dk
  exact Allowance.power ⟨one, hR, by rwa [per], gold, sta, v,
    (brightness_valid θ).mono im c, ink.mono d, bass, top, sh, dk⟩

end
end Broadcast

end

/-! ## A fixed sequence of words -/

variable {r : ℝ}

local notation "Field" => Ground (Ten ℝ)

@[expose] public section

/-- The output field corresponding to a sequence of word operators. -/
def music [Tracks] (τ : Take θ) : (ℤ → Word) →ₗ[ℝ] Field :=
  Body.u ∘ₗ Song.body ∘ₗ τ.response ∘ₗ τ.wordDrive

/-- Qualification at a given rate. -/
structure Lyrics (θ : Turf) (P r : ℝ) (w : ℤ → Word) (l : ℝ) : Prop where
  depth (p : ℤ) : (w p).depth ≤ θ.B
  norm (p : ℤ) : ‖w p‖ ≤ l * Real.exp (r * (p * P))

theorem Lyrics.nonneg {P : ℝ} (h : Lyrics θ P r w l) : 0 ≤ l :=
  by simpa using (norm_nonneg _).trans (h.norm 0)

/-- Coarse conclusion: C¹ and a jet bound, allowing exponential growth in both directions. -/
structure Sound (u : Field) (l : ℝ) : Prop where
  cd : u.Class 1 univ
  jet (z : V 4) : jnorm 1 u.uncurry z ≤ l * Real.exp |z 0|

theorem Sound.mono {u : Field} (hu : Sound u l) (hle : l ≤ M) : Sound u M :=
  ⟨hu.cd, fun z => (hu.jet z).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩

theorem Sound.add {u v : Field} (hu : Sound u l) (hv : Sound v M) : Sound (u + v) (l + M) :=
  ⟨hu.cd.add hv.cd, fun z => (jnorm_add (hu.cd.at trivial) (hv.cd.at trivial)).trans
    ((add_le_add (hu.jet z) (hv.jet z)).trans_eq (add_mul ..).symm)⟩

end

public abbrev Register (τ : Take θ) (r : ℝ) : Prop :=
  r ∈ Ioo (-τ.γ) (θ.B * τ.rates.κ)

lemma gain_le_one (hv : θ.Valid) : θ.gain ≤ 1 := by
  unfold Turf.gain; upar at hv.tower

lemma Register.slope [Cusp.Engine] (hr : τ.Register r) (h : τ.Golden) :
    ∃ e, Slope θ e ∧ e * τ.rates.κ = r :=
  ⟨r / τ.rates.κ, ⟨(le_div_iff₀ (kpos h)).mpr (by rw [neg_mul]; exact hr.1.le),
    (div_le_iff₀ (kpos h)).mpr hr.2.le⟩, div_mul_cancel₀ _ (kpos h).ne'⟩

lemma Register.gain [Cusp.Engine] (hr : τ.Register r) (h : τ.Golden) : |r| ≤ θ.gain :=
  let ⟨_, he, he'⟩ := hr.slope h
  he' ▸ egain h he

lemma Lyrics.bound {P : ℝ} (h : Lyrics θ P r w l) (p) :
    ‖w p‖ ≤ l * weight (r * P) p := by
  rw [Green.weight, mul_left_comm]
  exact h.norm p

lemma soft_span (hp : 0 < τ.P) (hr : |r| ≤ 1) (t : ℝ) :
    ∃ p, t ∈ τ.span p ∧ weight (r * τ.P) p ≤ Real.exp |t| := by
  have h : r * t ≤ |t| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hr)
  simp only [span, mem_Icc, ← le_div_iff₀ hp, ← div_le_iff₀ hp, Green.weight, Real.exp_le_exp]
  rcases le_total 0 r with h0|h0
  · refine ⟨⌊t/τ.P⌋, ⟨(sub_one_lt _).le.trans (Int.floor_le _),
      (Int.lt_floor_add_one _).le.trans (by linarith)⟩, ?_⟩
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp (Int.floor_le _)) h0).trans h
  · refine ⟨⌈t/τ.P⌉, ⟨sub_le_iff_le_add.mpr (Int.ceil_lt_add_one _).le,
      (Int.le_ceil _).trans (by linarith)⟩, ?_⟩
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonpos_left ((div_le_iff₀ hp).mp (Int.le_ceil _)) h0).trans h

public theorem Power.music [Cusp.Engine] [Tracks] (h : τ.Power M) (hr : τ.Register r)
    (hw : Lyrics θ τ.P r w l) : Sound (τ.music w) (M*l) := by
  obtain ⟨e, he, rfl⟩ := hr.slope h.golden
  have b := h.load (.wordDrive he (show τ.WordLoad e l w from ⟨hw.depth, hw.norm⟩))
  have v := h.golden.valid
  have hk : 1 ≤ rating θ θ.B := by
    have : 901 + 2*θ.B < θ.S := by upar at v.tower
    unfold rating; omega
  refine ⟨(b.u_cd le_rfl he.2).of_le hk, fun z => ?_⟩
  obtain ⟨p, hz, hp⟩ := soft_span h.golden.pos ((hr.gain h.golden).trans (gain_le_one v)) (z 0)
  have hz' := (jnorm_mono hk).trans (b.u_bound le_rfl he.2 p hz)
  rw [amp_eq] at hz'
  exact hz'.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg (by exact zero_le_one.trans h.one)
    hw.nonneg))

public theorem Power.shift_music [Cusp.Engine] [Tracks] (h : τ.Power M) (hr : τ.Register r)
    (hw : Lyrics θ τ.P r w l) (p : ℤ) (t : ℝ) :
    τ.music (fun q => w (q + p)) t = τ.music w (t + p * τ.P) := by
  obtain ⟨e, he, rfl⟩ := hr.slope h.golden
  have b := h.load (.wordDrive he (show τ.WordLoad e l w from ⟨hw.depth, hw.norm⟩))
  exact congrArg (fun s : Song θ => s.u t) (b.shift p)

lemma soft_sound (hv : θ.Valid) (hp : 0 < τ.P) (hr : |r| ≤ 1) {b : Body θ}
    (h : Body.sound θ τ.P r b M) : Sound b.u M := by
  have i (p) : Ground.Iso (1+1) (τ.span p) b.u (M * weight (r * τ.P) p) :=
    return_iso (Ground.Iso_of_le (Body.sound_at h p).1 (by upar at hv.tower))
  refine ⟨field_cd hp i, fun z => ?_⟩
  obtain ⟨_, hz, hw⟩ := soft_span hp hr (z 0)
  exact (field_bound hp i hz).trans (mul_le_mul_of_nonneg_left hw h.1)

lemma InkReady.loud (h : InkReady θ page R M) (hw : Lyrics θ τ.P r w l)
    (hr : |r| ≤ θ.gain) :
    τ.loud (low θ) R r (Drive.signal (fun p => (w p).turn θ.L page)) (M*l) := by
  intro p
  have nn := mul_nonneg (mul_nonneg h.nonneg hw.nonneg) (Green.w_nn (r * τ.P) p)
  exact ⟨drum_valid.zero_of_nonneg nn, h.tape hw.depth hw.nonneg hw.bound hr p,
    (norm_zero (E := Frame.Rates)).le.trans nn⟩

open scoped Topology

lemma word_delta (τ σ : Take θ) (w : ℤ → Word) :
    σ.wordDrive w - τ.wordDrive w =
      Drive.signal (fun p => (w p).turn θ.L (σ.tape - τ.tape)) := by
  rw [wordDrive_apply, wordDrive_apply, ← map_sub]
  exact congrArg Drive.signal (funext fun _ => (map_sub _ _ _).symm)

variable [Cusp.Engine] [Tracks] {σ : Hy (Take θ)}

lemma Broadcast.register (h : Broadcast τ σ) (hr : τ.Register r) :
    Ev (σ.Register r) := by
  have a : Ev (-σ.γ < r) :=
    ((tendsto_const_nhds.mul h.rate.tendsto).neg).eventually (gt_mem_nhds hr.1)
  have b : Ev (r < θ.B * σ.rates.κ) :=
    (tendsto_const_nhds.mul h.rate.tendsto).eventually (lt_mem_nhds hr.2)
  exact a.and b

variable [StateAPI] [MotionAPI] [Green.Cold] [Green.Dichotomy]

lemma Broadcast.music (h : Broadcast τ σ) (hr : τ.Register r)
    (hw : Lyrics θ τ.P r w l) {ε : ℝ} (hε : 0 < ε) :
    Ev (Sound (σ.music w - τ.music w) ε) := by
  obtain ⟨R, C, hR, hc, _, d, hd, hv⟩ := h.paper
  have he : Ev (-σ.γ ≤ r) := (h.register hr).mono fun e => e.1.le
  have lo : θ.S + 80 ≤ low θ := by unfold low; omega
  have hi : low θ ≤ θ.roof := by unfold low; upar at h.valid.tower
  obtain ⟨A, _, ha⟩ := h.limit.response_uniform h.stable hr.1.le
    (by simp only [sub_self]; exact .zero) he hR (by omega) hi
  obtain ⟨b, hb, hs⟩ := (h.limit.response_follows h.stable hr.1.le he hR lo hi).body
  have sm : A*(d*l) + b*(C*l) ≺₀ 1 := by
    have m := (Bound.const A).mul_little (hd.mul_bound (Bound.const l))
    have n := (Budget.little_base.mp hs).mul_bound (Bound.const (C*l))
    simp only [one_mul] at m n
    exact m.add n
  have hg := hr.gain h.golden
  filter_upwards [hv, ha, hb, h.near.period, (little_one_iff.mp sm).lt_mul hε] with
    _ hv ha hb per small
  have le := (le_abs_self _).trans small.le
  rw [abs_one, mul_one] at le
  have x : σ.loud (low θ) R r (σ.wordDrive w - τ.wordDrive w) (d*l) := by
    rw [word_delta]
    exact hv.loud (by rw [per]; exact hw) hg
  have y : τ.loud (low θ) R r (τ.wordDrive w) (C*l) := hc.loud hw hg
  have hx := ha.body.2 x
  beta_reduce at hx
  rw [per, map_sub, map_sub] at hx
  have hz := Body.sound_valid.add hx (hb.2 y)
  beta_reduce at hz
  rw [sub_add_sub_cancel] at hz
  exact soft_sound h.valid h.golden.pos (hg.trans (gain_le_one h.valid))
    (Body.sound_valid.mono hz le)

end Take
end

/-! ## Transmission -/

section

open Cal Filter Ultra Weyl
open scoped FastInstances Weyl.Fast

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]

namespace Transmission

variable {e : Env} {s : Console e.θ} {a : Req} {L : Filter (Console e.θ × Req)}
  (h : Transmission e s a L) (hm : Mom e.θ.B s.tape)

include h hm

lemma broadcast {x : Hy (Console e.θ × Req)} (hx : Near L x)
    (hm' : Ev (Mom e.θ.B x.1.tape)) : s.Broadcast x.1.toTake :=
  ⟨h.base.golden, h.base.stable, hm, (h.close hx).near, h.limit hx,
    (hx.ev h.live).mono (fun t => t.golden), (hx.ev h.live).mono (fun t => t.stable), hm',
    let ⟨_, _, hc, he⟩ := h.check; ⟨_, _, hc, hx.ev he⟩⟩

variable [StateAPI] [MotionAPI] [Green.Cold] [Green.Dichotomy]

/-- Continuity at a qualified word, always restricting to stations with the
extra page cancellation. -/
public theorem music {r w l ε} (hr : s.Register r) (hw : Take.Lyrics e.θ s.P r w l)
    (hε : 0 < ε) : ∀ᶠ x in L, Mom e.θ.B x.1.tape →
      x.1.Register r ∧ Take.Sound (x.1.music w - s.music w) ε := by
  have := h.cg
  refine eventually_iff_near.mpr fun x hx => ev_imp.mpr fun hm' => ?_
  have b := h.broadcast hm hx hm'
  exact (b.register hr).and (b.music hr hw hε)

variable [Ground.RegAPI] [LawAPI] [Take.LawMajor] [Take.Loom]

/-- Uniformity over all loads. -/
public theorem power : ∃ C : ℝ, ∀ᶠ x in L, Mom e.θ.B x.1.tape → x.1.Power C := by
  have := h.cg
  have hx : ∀ᶠ x in (atTop : Filter ℝ) ×ˢ L,
      Mom e.θ.B x.2.1.tape → x.2.1.Power (x.1^4) :=
    eventually_iff_near.mpr fun _ hx => ev_imp.mpr fun hm' =>
      (h.broadcast hm (hx.map tendsto_snd) hm').power (near_atTop.mp (hx.map tendsto_fst))
  obtain ⟨m, hm⟩ := hx.curry.exists
  exact ⟨m^4, hm⟩

end Transmission

end

/-! ## Playback on tiny requests -/

section

open Cal Filter Ultra Weyl Param
open scoped FastInstances Weyl.Fast

variable [Bench] [Stock] [Scope] [Device] [Program]

/-- Extra cancellation on the reference page and tiny-request pages. -/
public class TapeMoments : Prop where
  generic : Ev (Mom turf.B (Scope.tape generic))
  ticket {q : Hy Req} : IsTiny q → Ev (Mom turf.B (Scope.tape (factory q)))

variable [Venue] [Display] [Cusp.Engine] [Tracks]

public class MusicChannel : Prop where
  power : ∃ C : Hy ℝ, Std YY C ∧ Ev ((view generic turf).Power C) ∧
    ∀ q : Hy Req, IsTiny q → Ev ((view (factory q) turf).Power C)
  music {q : Hy Req} {w : Hy (ℤ → WOp (Fin 2) (Fin 2))} {r l ε : Hy ℝ} :
    IsTiny q → Std YY r → Std YY w → Std YY ε →
    Ev ((view generic turf).Register r) →
    Ev (Take.Lyrics turf (view generic turf).P r w l) → Ev (0 < ε) →
    Ev ((view (factory q) turf).Register r ∧
      Take.Sound ((view (factory q) turf).music w - (view generic turf).music w) ε)

public theorem power_channel [MusicChannel] : PowerChannel :=
  let ⟨_, s, _, h⟩ := MusicChannel.power
  ⟨_, s, h⟩

variable [SiteCore] [SiteData] [Stage] [Gear.Climate] [Channel] [ChannelOK] [CoreSeed]
  [TransmissionChannel] [TapeMoments] [StockOK]
variable [Ground.RegAPI] [StateAPI] [MotionAPI] [Green.Cold] [Green.Dichotomy]
  [LawAPI] [Take.LawMajor] [Take.Loom]

public theorem music_channel : MusicChannel := by
  have st : Std YY turf := std_turf.mono (by decide)
  constructor
  · let P (θ : Turf) (c : ℝ) (x : Station × Req) :=
      Mom θ.B (Scope.tape x.1) → (view x.1 θ).Power c
    let cost (θ : Turf) (L : Stream) := Classical.epsilon fun c => ∀ᶠ x in L, P θ c x
    let C : Hy ℝ := cost turf current
    have s : Std YY C := st.map₂ ChannelOK.current_std cost
    have e : Ev (∀ᶠ x in current, P turf C x) := by
      filter_upwards [TransmissionChannel.now, TapeMoments.generic] with _ h hm
      exact Classical.epsilon_spec (p := fun c => ∀ᶠ x in current, P turf c x) (h.power hm)
    refine ⟨C, s, ?_, fun q hq => ?_⟩
    · filter_upwards [e, ChannelOK.current_center, TapeMoments.generic] with _ h le hm
      have hc : P turf C (generic, baseReq) := h.filter_mono le
      exact hc hm
    · have he := (ChannelOK.current_near hq).ev (st.map₂ s P) e
      filter_upwards [he, TapeMoments.ticket hq] with _ h hm using h hm
  · intro q w r l ε hq sr sw se hr hw he
    let P (ref : Turf × Station) (args : ℝ × (ℤ → WOp (Fin 2) (Fin 2)) × ℝ)
        (x : Station × Req) :=
      Mom ref.1.B (Scope.tape x.1) →
      (view x.1 ref.1).Register args.1 ∧
      Take.Sound ((view x.1 ref.1).music args.2.1 - (view ref.2 ref.1).music args.2.1) args.2.2
    have h : Ev (P (turf, generic) (r,w,ε) (factory q,q)) := by
      refine (ChannelOK.current_near hq).ev ((st.map₂ StockOK.std_generic Prod.mk).map₂
        (sr.map₂ (sw.map₂ se Prod.mk) Prod.mk) P) ?_
      filter_upwards [TransmissionChannel.now, TapeMoments.generic, hr, hw, he] with _ h hm hr hw he
      exact h.music hm hr hw he
    filter_upwards [h, TapeMoments.ticket hq] with _ h hm using h hm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.music_channel SmoothBranching.Stab.power_channel

/-! ## Page moments in the actual press -/

section

open Cal Filter Ultra Weyl Param
open scoped FastInstances Weyl.Fast

variable [Page.Alphabet] [DeskService] [Cusp.Engine]

lemma ticket_moments {θ : Turf} {p : Press θ} (h : p.Packed)
    (a : ∀ n, (p.series n).Simple p.desk.B p.desk.n) :
    ∀ᶠ x in p.roll, Mom θ.B (p.ticket x.1 x.2).tape := by
  obtain ⟨_, _, footprint⟩ := h.footprint
  refine eventually_iff_near.mpr fun x hx => ?_
  filter_upwards [(h.flow hx).cast] with _ c
  rw [Press.ticket, c.tape]
  obtain ⟨_, pos, band⟩ := (a x.1).band
  exact (band.band_play _ _).mom ((footprint x.1).in_play _ _) pos _

variable [Studio] [Pressing] [DeskAPI] [Ha.Recorder] [MasterSimple]
variable [Bench] [Scope] [Venue] [Display] [Device] [Program] [Stock] [Master]

public theorem tape_moments : TapeMoments where
  generic := by
    have l : Ev (turf.B ≤ turf.μ) := by upar
    filter_upwards [Master.generic, Pressing.packed, l] with _ g h le
    change Mom _ (view generic turf).tape
    rw [g]
    have s := Recipe.Tapes.seed h.built
    rw [DeskAPI.seed h.works] at s
    obtain ⟨_, _, w, _, e⟩ := s
    exact (show Mom turf.μ press.base.tape from ⟨w, e.symm⟩).mono le
  ticket {q} hq := by
    have e : Ev (Mom turf.B (press.ticket Studio.issue q).tape) :=
      (Master.tiny hq).ev
        (Master.std_turf.map₂ Master.std_machine
          fun θ m (x : ℕ × Req) => Mom θ.B ((m θ).ticket x.1 x.2).tape)
        ((Pressing.packed.and MasterSimple.simple).mono fun h => ticket_moments h.1 h.2)
    filter_upwards [Master.factory, e] with _ f h
    change Mom _ (view (factory q) turf).tape
    rw [f]
    exact h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.tape_moments

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
