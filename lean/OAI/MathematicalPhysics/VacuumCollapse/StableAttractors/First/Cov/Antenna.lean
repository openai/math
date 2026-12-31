module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Console
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Flight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Reverb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatNoiseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Realize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core

/-!
# Hearing line statistics

[V] D8 at zero input.
Use corrected waves normalized (frequency times `release`). A
`Programme` means their covariance is right on large offsets
(up to exponent .46 in wavelength units), and they have positive
white smallness. Verify by short-plane tests and our stronger
calibration at zero (thus tiny correction even in sup after
Bernstein).

A `Ride`: parameters of a moment test (on a line, at offsets).
The fare is the allowable error, a negative power of one plus the
length. `Runs.fixed`: right expectation and small variance give
the test on a fixed ride, for typical noise (`safe` filter), using
covariance decay (`Reverb`).

Make uniform by nets: thanks to whiteness we can use strong
bounds on the actual waveform (normalized jets subpower).
This controls interpolation error; to transfer even the *target*
from the nearby ride, simply interpolate on one such waveform that
passes both tests.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance
open Beam hiding step
open Gauge Filter Stat MeasureTheory
open scoped ComplexConjugate Accelerate
attribute [local instance] Run.curr slot_nonempty

variable [Run] {k : ℕ}

/-! ## Comparing moments -/

/-- Small error size from the covariance comparison (absorbed even by squared fare). -/
abbrev hum : ℋ ℝ := N.val ^ (-0.08 : ℝ)

/-- Both quantities subpower, difference affordable. -/
structure Sync (x y : ℋ ℝ) : Prop where
  error : N.g.Dom (x-y) hum
  target : N.g.Dom y 1

namespace Sync

variable {x y v w : ℋ ℝ}

lemma actual (h : Sync x y) : N.g.Dom x 1 := by
  simpa using (h.error.trans (by unfold hum; dominance only)).add h.target

lemma one : Sync 1 1 := ⟨by simp only [sub_self]; exact .zero, .refl⟩

lemma mul (h : Sync x y) (h' : Sync v w) : Sync (x*v) (y*w) := by
  refine ⟨?_, by simpa using h.target.mul h'.target⟩
  exact (Delta.mul h.error h'.error h.actual h'.target).dom.trans (by dominance only)

lemma prod {ι : Type} {f g : ℋ (ι → ℝ)} (h : ∀ i, Sync (f i) (g i)) (t : Finset ι) :
    Sync (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one
  | @insert i t hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

lemma sum {ι : Type} [Fintype ι] {f g : ℋ (ι → ℝ)} (h : ∀ i, Sync (f i) (g i)) :
    Sync (∑ i, f i) (∑ i, g i) := by
  refine ⟨?_, Dom.sum _ fun i _ => (h i).target⟩
  exact (Delta.sum _ fun i _ => (h i).error).dom

lemma moment {ι : Type} {f g : ℋ (ι → ι → ℝ)} (h : ∀ i j, Sync (f i j) (g i j)) (l : List ι) :
    Sync (PairMom f l) (PairMom g l) := by
  induction l using PairMom.induct with
  | case1 => simpa using one
  | case2 i l ih =>
      simp only [PairMom_cons]
      exact sum fun j => (h i l[j]).mul (ih j)

end Sync

/-! ## Listening to the covariance -/

/-- Normalized read as a noise row (real version). -/
def duet [Trial] {J : Type} (a : J → Met) (x : X 4) (p : JetProbe) (b : X 4) :=
  fun i => p.read freq (a i) x b

variable {I : ℋ Type} [∀ [Cur], Fintype I] {s : ℋ Spectrum}

/-- The estimates we use at zero input. Positive-white on normalized waves;
frozen spectrum and covariance comparison even out to large offsets. -/
structure Programme (s : ℋ Spectrum) (a : ℋ (I → Met)) : Prop where
  few : Few N I
  white : VoiceD 1 1 .pos (-1.5) a
  spectre {x : ℋ (X 4)} : Ev (x ≠ 0) → Spectre s x
  duo {x b c : ℋ (X 4)} (p q : JetProbe) : Near x b → Near x c →
    Sync (duet a x p b ⬝ᵥ duet a x q c) (s.cov x p b q c)

namespace Spectre
open Coh.Freeze

def doubled (z : ℂ) : ℂ := 2 * z.re

omit [Run] in
lemma cov_doubled (s : Spectrum) (x : X 4)
    (p : JetProbe) (b : X 4) (p' : JetProbe) (c : X 4) :
    (s.cov x p b p' c : ℂ) =
      ∑ a, ∫ ξ, (s.d x ξ : ℂ) * doubled (rang s x p b p' c a ξ) := by
  simp [cov_rang, doubled, ← integral_complex_ofReal]

omit [Run] in
lemma pair_doubled {J : Type} [Fintype J] (s : Spectrum) (x : X 4) (q : PlaneList J)
    (p : JetProbe) (b : X 4) (p' : JetProbe) (c : X 4) :
    (pair (q.row s x p b) (q.row s x p' c) : ℂ) =
      ∑ i, (q.amp i : ℂ)^2 * doubled (rang s x p b p' c (q.pol i) (q.xi i)) := by
  rw [look_row, look_row, pair, doublet_pair, Complex.ofReal_re,
    Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [look, look, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  simp only [doubled, rang, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

variable {x : ℋ (X 4)} (hs : Spectre s x)
  {f a : ℋ (I × Bool → Met)} {q : ℋ (PlaneList I)} {U : ℋ (MatC (I × Bool))}
  (ht : PlaneList.Test N s x f U q)
include hs ht

/-- Quadrature on the plane reads. -/
lemma pair_dom (p p' : JetProbe) {b c : ℋ (X 4)} (hb : Near x b) (hc : Near x c) :
    N.g.Dom (pair (q.row s x p b) (q.row s x p' c) - s.cov x p b p' c) hum := by
  suffices N.g.Dom ((pair (q.row s x p b) (q.row s x p' c) : ℂ) -
      (s.cov x p b p' c : ℂ)) hum by simpa using this.clm Complex.reCLM
  simp only [pair_doubled, cov_doubled]
  refine (ht.quadrature (fun j ξ => doubled (rang s x p b p' c j ξ))
    0.46 0 (by norm_num) (fun j ξ hξ => ?_) (-0.08)).dom
  simp only [Real.rpow_zero, doubled]
  exact mulUnit (Sym.fixed (2 : ℂ))
    (((hs.rang_sym p p' j (by dominance only) hb.bd.dom hc.bd.dom hξ).clm
      Complex.reCLM).clm Complex.ofRealCLM)

/-- Covariance comparison survives a correction of the waves. -/
lemma duo (ha : ∀ (p : JetProbe) {b : ℋ (X 4)}, Near x b →
      Budget 0 (duet a x p b) ∧ Budget (-0.08) (duet a x p b - duet f x p b))
    (p p' : JetProbe) {b c : ℋ (X 4)} (hb : Near x b) (hc : Near x c) :
    Sync (duet a x p b ⬝ᵥ duet a x p' c) (s.cov x p b p' c) := by
  have hu : Ev (Orth U) := ht.circular.mono fun h => h.fidelity
  have read (p : JetProbe) {b : ℋ (X 4)} (hb : Near x b) :
      Read U 0 0.08 (duet a x p b) (q.row s x p b) := by
    obtain ⟨hc, he⟩ := ha p hb
    refine Read.of_actual (by norm_num) hu hc ?_
    have hd : Budget (-0.08) (rotate U (duet a x p b - duet f x p b)) :=
      he.bd.congr (hu.mono fun h => (Orth.rss_rotate h _).symm)
    have ht' := (test_error ht p (by norm_num) le_rfl hb.bd).up
      (show _ ≤ -0.08 by norm_num)
    rw [zero_sub]
    refine (hd.add ht').congr ?_
    evt []
    change rotate U (duet a x p b - duet f x p b) +
      (rotate U (duet f x p b) - q.row s x p b) = _
    rw [← add_sub_assoc, ← rotate_add]
    simp only [Pi.sub_apply, sub_add_cancel]
  refine ⟨?_, hs.bounded p b p' c⟩
  simpa only [dotProduct, sub_add_sub_cancel] using
    (pair_error hu (read p hb) (read p' hc)).dom.add (hs.pair_dom ht p p' hb hc)

end Spectre

/-! ### Checking it for our radiation -/

variable [∀ [Cur], Nonempty I] {a : ℋ (I → Met)}

open Coh.Freeze (Budget)

/-- Read budget from sup price. -/
lemma voice_duet {e : ℝ} (few : Few N I) (hf : VoiceD 1 1 .sup e a)
    (p : JetProbe) {x b : ℋ (X 4)} (hb : Near x b) :
    Budget e (duet a x p b) := by
  let y : ℋ (X 4) := hop x b
  have hs := (Price.sup_iff.mp (hf.pds few (Few.const _) p.w)).2 () y
  simp only [rss_prod, rss_unique, rss_norm] at hs
  have hd : Row (fun j => note p.w (a j) y) (N.val ^ e) := by
    simp only [note, mul_pow, mul_smul]
    refine (Row.mul (Scale.bd_iff_dom.mp hs) Dom.refl).up ?_
    dominance only [tick_mag]
  have hr : N.g.Dom ((len x / len y)^p.w.length) 1 := by
    unfold y; dominance only [hb.ratio]
  have hh := ((hd.entry p.i).entry p.j).mul hr
  simp only [one_mul] at hh
  exact .of_dom (hh.cong <| hb.positive_end.mono fun hy =>
    funext fun j => (note_ratio p _ _ _ hy).symm)

omit [∀ [Cur], Fintype I] in
lemma duet_sub {a' : ℋ (I → Met)} (ha : ∀ j : ℋ I, Packet 1 1 (a j))
    (ha' : ∀ j : ℋ I, Packet 1 1 (a' j)) (p : JetProbe)
    {x b : ℋ (X 4)} (hb : Near x b) :
    Ev (duet (a - a') x p b = duet a x p b - duet a' x p b) := by
  evt [hb.smooth ha p.w.length, hb.smooth ha' p.w.length] with h h'
  funext j
  have he := pds_sub p.w (h j) (h' j)
  change pds _ (a j - a' j) _ = _ at he
  simp only [hop] at he
  simp only [duet, JetProbe.read, Pi.sub_apply, he, mul_sub]

namespace Tuned
variable [Cut] {τ : ℝ} {σ : ℋ (Studio τ)}

def band (s : ℋ (Studio τ)) : ℋ (Channel → Met) := fun j => freq • release s j 0

variable (h : Tuned σ 0 (-3))
include h

/-- The extra precision here at zero input matters: normalized correction at
slice cost −2, so even sup small. -/
lemma correction :
    VoiceD 1 1 .sup (-0.5) (band σ - music (whole σ 0)) := by
  have hc := (h.difference.field.smul N.val_mag.bd).bern
    channel_few (Few.const _) zero_le_one
  refine (hc.up (by norm_num)).congr ?_
  evt []
  funext _ j _ y
  simp only [Pi.sub_apply, smul_sub]
  rfl

lemma outgoing {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) : Spectre (spectrum σ.b) x :=
  ⟨spectrum_regular h.ready.bg, hx, σ.b.g x, h.ready.bg.climate.banked hx,
    Ev.all (funext (spectrum_k σ.b x))⟩

/-- The covariance and price tests hold for our normalized radiation. -/
lemma programme : Programme (spectrum σ.b) (band σ) where
  few := channel_few
  white := ((h.party.released (cables Unit).1).field.smul N.val_mag.bd).up (by norm_num)
  spectre := h.outgoing
  duo {x b c} p p' hb hc := by
    obtain ⟨ps, ht⟩ := h.short.picture x hb.ne
    refine (h.outgoing hb.ne).duo ht (fun p b hb => ?_) p p' hb hc
    have ha : VoiceD 1 1 .sup 0 (band σ) :=
      (h.corrected.field.smul N.val_mag.bd).up (by norm_num)
    have he := duet_sub (fun j => ha.packet () j ())
      (fun j => h.airplay.loud.packet () j ()) p hb
    exact ⟨voice_duet channel_few ha p hb,
      ((voice_duet channel_few h.correction p hb).congr he).up (by norm_num)⟩

end Tuned

/-! ## Waves and reads -/

/-- The random wave. -/
def song {J : Type} [Fintype J] (a : J → Met) (z : J → ℝ) : Met :=
  ∑ j, z j • a j

/-- Wave at typical cost. -/
abbrev Audible (f : ℋ Met) := Cost 1 1 .sup 0 f

lemma Programme.audible (h : Programme s a) :
    ∀ᶠ z : ℋ (I → ℝ) in safe N I, Audible (song a z) := by
  filter_upwards [wick1_ok.realize h.few h.white] with z hz
  exact (hz ()).up (by norm_num)

variable {x b c y : ℋ (X 4)} {f : ℋ Met}

lemma Audible.read (h : Audible f) (p : JetProbe) (hb : Near x b) :
    N.g.Dom (p.read freq f x b) 1 := by
  have hu : VoiceD 1 1 .sup 0 (fun _ : Unit => f) := h
  have hr := (voice_duet (Few.const _) hu p hb).bd.dom
  simp only [rss_unique, Real.rpow_zero, duet] at hr
  dominance only [hr]

lemma read_slope (p : JetProbe) (hf : Packet 1 1 f)
    {t : ℋ ℝ} (ht : Near x (b + t • y)) :
    Ev (HasDerivAt (fun s : ℝ => p.read freq f x (b + s • y))
      (∑ i, y i * (advance i p).read freq f x (b + t • y)) t) := by
  evt [hf.reg.cAt (p.w.length+1), ht.target] with h ht
  apply read_deriv p _ (h _ ht)
  simpa using ((hasDerivAt_id' t).smul_const y).const_add b

lemma Audible.shift (h : Audible f) (p : JetProbe) (hb : Near x b) (hy : N.g.Dom y hum) :
    N.g.Dom (p.read freq f x (b+y) - p.read freq f x b) hum := by
  suffices N.g.Dom (p.read freq f x (b + (1 : ℝ) • y) -
      p.read freq f x (b + (0 : ℝ) • y)) ((1-0) * hum) by
    simpa using this
  refine Dom.mvt_gap (f := fun t => p.read freq f x (b+t • y)) fun t ht => ?_
  have hn : Near x (b + t • y) := ⟨hb.ne, by
    unfold hum at hy; dominance only [hb.bd, hy, Near.span_unit ht]⟩
  exact ⟨_, read_slope p h.packet hn,
    Dom.sum _ fun i _ => by simpa using (hy.entry i).mul (h.read (advance i p) hn)⟩

/-- Transfer even to a slightly shifted basepoint; just express the second
read in offsets from the first. -/
lemma Audible.sync (h : Audible f) (p : JetProbe) (hb : Near x b) (hc : Near y c)
    (hxy : N.g.Dom (y-x) (N.val ^ (-2 : ℝ) * len x))
    (hbc : N.g.Dom (c-b) hum) :
    Sync (p.read freq f y c) (p.read freq f x b) := by
  let z : ℋ (X 4) := (freq / len x) • (y-x) + (len y / len x - 1) • c + (c-b)
  have hw := ratio_change hb.positive hxy (by dominance only)
  have hz : N.g.Dom z hum := by
    have hw := hw 1
    simp only [pow_one] at hw
    unfold z hum
    unfold hum at hbc
    dominance only [nfreq, hxy, hb.positive, hw, hc.bd, hbc]
  have rwgt : Sync ((len y / len x)^p.w.length) 1 :=
    ⟨(hw _).trans (by unfold hum; dominance only), .refl⟩
  have recentered := rwgt.mul ⟨h.shift p hb hz, h.read p hb⟩
  simp only [one_mul] at recentered
  refine ⟨recentered.error.congr ?_, recentered.target⟩
  evt [hb.positive] with hp
  have := freq_pos
  have he : y + (len y / freq) • c = x + (len x / freq) • (b+z) := by
    unfold z
    match_scalars <;> field_simp <;> ring
  simp only [JetProbe.read, he]
  rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hp.ne']

omit [Run] in
lemma read_sum [Trial] {J : Type} [Fintype J] {b : J → Met} {x y : X 4}
    (p : JetProbe) (ha : ∀ j, CAt p.w.length (b j) (hop x y)) (z : J → ℝ) :
    p.read freq (song b z) x y = duet b x p y ⬝ᵥ z := by
  let L (j : J) := z j • ContinuousLinearMap.id ℝ (Mat 4)
  rw [show song b z = fun w => ∑ j, L j (b j w) from Finset.sum_fn .., JetProbe.read]
  simp only [hop] at ha
  rw [pds_sum p.w (fun j _ => (ha j).clm (L j)), Finset.sum_apply,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pds_clm (L j) p.w (ha j)]
  simp [duet, JetProbe.read, L, mul_assoc, mul_comm (z j)]

/-! ## Line rides -/

/-- Base event, displacement, offsets. -/
structure Ride (k : ℕ) where
  x : X 4
  y : X 4
  b : Fin k → X 4

namespace Ride

def atTime (r : Ride k) (i : Fin k) (t : ℝ) := r.b i + t • r.y

def ideal (r : Ride k) (s : Spectrum) (p : Fin k → JetProbe) :=
  s.moment r.x p r.b

def fare (r : Ride k) := limitLine r.y

variable [Trial]

/-- One factor of our monomial. -/
def pick (r : Ride k) (f : Met) (p : Fin k → JetProbe) (i : Fin k) (t : ℝ) :=
  (p i).read freq f r.x (r.atTime i t)

/-- Same, read as a row against the noise. -/
def track {J : Type} (r : Ride k) (a : J → Met) (p : Fin k → JetProbe) (i : Fin k) (t : ℝ) :=
  duet a r.x (p i) (r.atTime i t)

/-- Observed moment, averaging a monomial along the ride. -/
def obs (r : Ride k) (p : Fin k → JetProbe) (f : Met) :=
  ∫ t in (0 : ℝ)..1, ∏ i, r.pick f p i t

end Ride

/-- Passing the line moment test at this ride. -/
def Passes (r : ℋ (Ride k)) (s : ℋ Spectrum) (p : Fin k → JetProbe) (f : ℋ Met) : Prop :=
  N.g.Dom (r.obs p f - r.ideal s p) r.fare

/-- Allowed ride. -/
def Runs (r : ℋ (Ride k)) : Prop :=
  Ev (r.x ≠ 0 ∧ ‖r.y‖ ≤ N.val ^ (0.21 : ℝ) ∧ ‖r.b‖ ≤ N.val ^ (0.46 : ℝ))

lemma unit_dom {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) : N.g.Dom t 1 :=
  Near.span_unit (ht.mono fun h => Set.Icc_subset_uIcc h)

namespace Runs
variable {r : ℋ (Ride k)} (h : Runs r)
include h

lemma ne : Ev (r.x ≠ 0) := h.mono And.left

lemma length : N.Bd 0.21 r.y := by dominance only [h.mono fun h => h.2.1]

lemma near (i : Fin k) {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    Near r.x (r.atTime i t) := by
  have hd : N.Bd 0.46 r.b := by dominance only [h.mono fun h => h.2.2]
  refine ⟨h.ne, ?_⟩
  unfold Ride.atTime
  dominance only [hd.dom.entry i, h.length, unit_dom ht]

lemma fare_lo : N.Lo (-0.021) r.fare := by
  unfold Ride.fare limitLine
  dominance only [h.length]

lemma hum_fare : N.g.Dom hum r.fare := by
  unfold hum
  dominance only [h.fare_lo]

variable (p : Fin k → JetProbe)

lemma continuous (hf : Packet 1 1 f) (i : Fin k) :
    Ev (ContinuousOn (r.pick f p i) (Set.Icc 0 1)) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
    (read_slope (p i) hf (h.near i ht)).mono fun hd => hd.continuousAt.continuousWithinAt

lemma integrable (hf : Audible f) :
    Ev (IntervalIntegrable (fun t => ∏ i, r.pick f p i t) volume 0 1) := by
  evt [Ev.forall_finite.mpr (h.continuous p hf.packet)] with h
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_finsetProd _ fun i _ => h i

/-! ## Fixed ride -/

variable (hs : Programme s a)
include hs

lemma track_continuous :
    Ev (∀ i, ContinuousOn (r.track a p i) (Set.Icc 0 1)) := by
  simp only [continuousOn_pi]
  exact Ev.forall_finite.mpr fun i => Ev.forall_dep.mpr fun j =>
    h.continuous p (hs.white.packet () j ()) i

lemma track_obs (z : ℋ (I → ℝ)) :
    Ev ((∫ t in (0 : ℝ)..1, ∏ i, (r.track a p i t ⬝ᵥ z)) = r.obs p (song a z)) := by
  have he : Ev (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      r.pick (song a z) p i t = (r.track a p i t ⬝ᵥ z)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => Ev.forall_finite.mpr fun i => ?_
    exact ((h.near i ht).smooth (fun j => hs.white.packet () j ()) (p i).w.length).mono
      fun h => read_sum _ h _
  evt [he] with he
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact Finset.prod_congr rfl fun i _ => (he t ht i).symm

section
omit [∀ [Cur], Nonempty I]

lemma track_pair (i j : Fin k) {t u : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1))
    (hu : Ev (u ∈ Set.Icc 0 1)) :
    Sync (r.track a p i t ⬝ᵥ r.track a p j u)
      (s.cov r.x (p i) (r.atTime i t) (p j) (r.atTime j u)) :=
  hs.duo _ _ (h.near i ht) (h.near j hu)

/-- Gain from a cross covariance in the double average: integrate absolute
value in one variable, gaining even squared fare. -/
lemma dot_cross (i j : Fin k) {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    N.g.Dom (∫ u in (0 : ℝ)..1, |r.track a p i t ⬝ᵥ r.track a p j u|) (r.fare^2) := by
  refine cross_bound (r.atTime i t - r.b j) r.y
    (g := fun u => s.cov r.x (p i) (r.atTime i t) (p j) (r.atTime j u)) ?_ ?_
  · intro u _
    simpa only [Ride.atTime, sub_add_eq_sub_sub] using
      (hs.spectre h.ne).decay (p i) (r.atTime i t) (p j) (r.atTime j u)
  intro u hu
  have hh : N.g.Dom hum (r.fare^2) := by unfold hum; dominance only [h.fare_lo]
  exact (h.track_pair p hs i j ht hu).error.trans hh

/-- Right expectation at each sample: pairings and joint translation invariance. -/
lemma aim {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    N.g.Dom (PairMom (fun i j => r.track a p i t ⬝ᵥ r.track a p j t) (List.finRange k) -
      r.ideal s p) r.fare := by
  have hm := Sync.moment (fun i j => h.track_pair p hs i j ht ht) (List.finRange k)
  simp only [Ride.atTime, cov_both] at hm
  exact hm.error.trans h.hum_fare

end

/-- Expected moments match; variance gains by crossed pairings; overwhelming
probability version by fixed-degree Gaussian polynomial tail bounds. These
steps are packaged by `safe_line`. -/
lemma fixed :
    ∀ᶠ z : ℋ (I → ℝ) in safe N I, Passes r s p (song a z) := by
  have bound : N.Bd 0 r.fare := by unfold Ride.fare limitLine; dominance only
  obtain ⟨d, hd⟩ := bound.modt.mag h.fare_lo.not_negl
  refine (safe_line (r.track a p) (r.ideal s p) d (h.track_continuous p hs)
    (fun i j _ _ ht hu => by dominance only [(h.track_pair p hs i j ht hu).actual])
    (fun i j _ ht => .of_dom ((h.dot_cross p hs i j ht).trans (by dominance only [hd])))
    (fun _ ht => .of_dom ((h.aim p hs ht).trans (by dominance only [hd])))).mono ?_
  intro z hz
  exact (hz.dom.trans (by dominance only [hd])).congr
    ((h.track_obs p hs z).mono fun he => congrArg (· - _) he)

/-- To transfer a pass from a nearby ride, we need only compare the
observables on waves at typical cost. Indeed, to compare targets, pick
a noise passing both and compare its observables. -/
lemma transfer {r' : ℋ (Ride k)} (h' : Runs r') (hc : N.g.Dom r'.fare r.fare)
    (hd : ∀ g : ℋ Met, Audible g → N.g.Dom (r'.obs p g - r.obs p g) r.fare)
    (hf : Audible f) (hp : Passes r' s p f) : Passes r s p f := by
  obtain ⟨z, hz, hz', ha⟩ := ((h.fixed p hs).and ((h'.fixed p hs).and hs.audible)).exists
  unfold Passes at hp hz hz' ⊢
  have hi : N.g.Dom (r'.ideal s p - r.ideal s p) r.fare := by
    simpa using ((hd _ ha).add hz).sub (hz'.trans hc)
  simpa using ((hp.trans hc).add hi).sub (hd _ hf)

end Runs

/-! ## Nearby rides -/

structure Matches (r r' : ℋ (Ride k)) : Prop where
  start : N.g.Dom (r'.x - r.x) (N.val ^ (-2 : ℝ) * len r.x)
  travel : N.g.Dom (r'.y - r.y) hum
  step (i : Fin k) : N.g.Dom (r'.b i - r.b i) hum

variable {r r' : ℋ (Ride k)}

lemma Matches.fare (m : Matches r r') : N.g.Dom r'.fare r.fare := by
  have hd := m.travel
  unfold hum at hd
  unfold Ride.fare limitLine
  dominance only [hd]

lemma Matches.obs (m : Matches r r') (h : Runs r) (h' : Runs r') (p : Fin k → JetProbe)
    (hf : Audible f) : N.g.Dom (r'.obs p f - r.obs p f) r.fare := by
  refine Dom.congr ?_ (((h'.integrable p hf).and (h.integrable p hf)).mono fun hh =>
    intervalIntegral.integral_sub hh.1 hh.2)
  refine (Dom.intervalIntegral ?_).trans (by simpa using h.hum_fare)
  intro t ht
  simp only [Set.uIcc_of_le zero_le_one] at ht
  refine Sync.error ?_
  refine Sync.prod (fun i => hf.sync (p i) (h.near i ht) (h'.near i ht) m.start ?_) _
  simp only [Ride.atTime, add_sub_add_comm, ← smul_sub]
  dominance only [m.step i, m.travel, unit_dom ht]

/-! ## Grid on echo shells -/

def echo (r : Ride k) (d : ℝ) : Ride k := { r with x := d • r.x }

namespace Stops

open Stat.CubeNet

abbrev Index [Cur] := Code (-2)

abbrev Grid (k : ℕ) [Cur] := ClassId × Index × Index × (Fin k → Index)

lemma grid_few : Few N (Grid k) :=
  let h := few (-2)
  Few.echo.prod (h.prod (h.prod (h.vec k)))

section
variable [Cur]

def radius (c : ClassId) : ℝ := 2 * 2^(c.val : ℤ)

lemma radius_pos (c : ClassId) : 0 < radius c := by unfold radius; positivity

/-- Scale preserving all waves, e.g. any DSS echo factor. -/
def Replayed (d : ℝ) : Prop :=
  0 < d ∧ ∀ a : Met, DSS.Per per a → (fun y => a (d • y)) = a

lemma shell {x : X 4} (hx : x ≠ 0) :
    ∃ d c, Replayed d ∧ ‖d • x‖ ≤ radius c ∧ radius c ≤ 2 * len (d • x) := by
  obtain ⟨j, h1, h2⟩ := exists_mem_Ico_zpow (len_pos.mpr hx) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨q, hq⟩ := (Int.mod_modEq j per).symm.dvd
  let d : ℝ := 2 ^ (q * per)
  have hd : 0 < d := zpow_pos (by norm_num) _
  have hr : radius (label j) = 2 * (d * 2^j) := by
    rw [radius, label_val, sub_eq_iff_eq_add.mp hq, mul_comm _ q,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨d, label j, ⟨hd, ?_⟩, (norm_le_len _).trans ?_, ?_⟩
  · intro a ha
    simpa using! ha.patch_periodic.zsmul q 0
  · rw [len_smul, abs_of_pos hd, hr, mul_left_comm]
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at h2
    exact mul_le_mul_of_nonneg_left h2.le hd.le
  · rw [len_smul, abs_of_pos hd, hr]
    gcongr

lemma Replayed.obs {d : ℝ} (hd : Replayed d) (r : Ride k) (p : Fin k → JetProbe)
    {f : Met} (hf : DSS.Per per f) :
    (echo r d).obs p f = r.obs p f := by
  simp only [Ride.obs, Ride.pick, echo, JetProbe.read_echo hd.1 (hd.2 f hf), Ride.atTime]

/-- Grid ride, at one of the annulus indices needed modulo echo. -/
def car (g : Grid k) : Ride k where
  x := point (radius g.1) g.2.1
  y := point (step 0.21) g.2.2.1
  b i := point (step 0.46) (g.2.2.2 i)

end

lemma cars (g : ℋ (Grid k)) : Runs (car g) :=
  Ev.all ⟨(info (radius_pos _) _).1, (info (pos _) _).2,
    (pi_norm_le_iff_of_nonneg (pos _).le).mpr (fun _ => (info (pos _) _).2)⟩

lemma snag {R : ℋ ℝ} (hp : ∀ [Cur], 0 < R) (hx : Ev (‖x‖ ≤ R)) :
    ∃ j : ℋ Index, N.g.Dom (point R j - x) (N.val ^ (-2 : ℝ) * R) := by
  obtain ⟨j, hj⟩ := Ev.exists_dep.mp (hx.mono fun hx => net (-2) hp hx)
  exact ⟨j, Dom.of_le (hj.mono fun h => h.trans (le_abs_self _))⟩

/-- Any ride, up to echo, nearly matches a grid ride. -/
lemma nearest (h : Runs r) :
    ∃ (d : ℋ ℝ) (g : ℋ (Grid k)), Ev (Replayed d) ∧ Matches (echo r d) (car g) := by
  obtain ⟨d, hd⟩ := Ev.exists_iff.mp (h.ne.mono fun hx => shell hx)
  obtain ⟨c, hc⟩ := Ev.exists_dep.mp hd
  obtain ⟨x, hx⟩ := snag (radius_pos c) (hc.mono fun h => h.2.1)
  obtain ⟨y, hy⟩ := snag (pos 0.21) (h.mono fun h => h.2.1)
  choose b hb using fun i => snag (pos 0.46)
    (h.mono fun h => (norm_le_pi_norm _ i).trans h.2.2)
  refine ⟨d, ⟨c, x, y, fun i => b i⟩, hc.mono And.left,
    hx.trans ?_, hy.trans ?_, fun i => (hb i).trans ?_⟩
  · simp only [echo]
    dominance only [hc.mono fun h => h.2.2, Ev.all (radius_pos c)]
  · unfold step hum; dominance only
  · unfold step hum; dominance only

end Stops

open Stops

/-! ## Uniform line moment test -/

omit [∀ [Cur], Nonempty I] in
/-- Uniformize over polynomially many tests (allowed to be countable intersections
of internal predicates). -/
lemma many {J : ℋ Type} [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J] (few : Few N J)
    (P : (ℋ J) → (ℋ (I → ℝ)) → Prop) (hp : Sat fun v : ℋ (J × (I → ℝ)) => P v.1 v.2)
    (h : ∀ j : ℋ J, ∀ᶠ z : ℋ (I → ℝ) in safe N I, P j z) :
    ∀ᶠ z : ℋ (I → ℝ) in safe N I, ∀ j : ℋ J, P j z := by
  obtain ⟨tests, ht⟩ := hp
  have hall : ∀ᶠ z : ℋ (I → ℝ) in safe N I, ∀ n, Ev (∀ j, tests n (j, z)) :=
    eventually_countable_forall.mpr fun n =>
      safe_few few (fun j z => tests n (j, z)) fun j =>
        (h j).mono fun z hz => (ht (j, z)).mp hz n
  exact hall.mono fun z hz j => (ht (j, z)).mpr fun n => (hz n).mono fun h => h j

namespace Programme
open scoped Sat.Tactic

variable (hs : Programme s a)
include hs

lemma uniform (p : Fin k → JetProbe) :
    ∀ᶠ z : ℋ (I → ℝ) in safe N I, ∀ r : ℋ (Ride k), Runs r → Passes r s p (song a z) := by
  -- Uniform on grid, and typical wave cost.
  filter_upwards [many grid_few (fun g z => Passes (car g) s p (song a z))
    (by unfold Passes; sati) (fun g => (cars g).fixed p hs), hs.audible] with z hz ha
  -- Transfer any ride.
  intro r h
  obtain ⟨d, g, hd, m⟩ := nearest h
  refine h.transfer p hs (cars g) m.fare (fun f hf => ?_) ha (hz g)
  have he : Runs (echo r d) := by
    unfold Runs at h ⊢
    evt [hd, h] with hd h
    exact ⟨smul_ne_zero hd.1.ne' h.1, h.2⟩
  refine (m.obs he (cars g) p hf).congr ?_
  evt [hd, hf.packet.echo] with hd hf
  rw [hd.obs _ _ hf]

/-- Uniform even in the discrete choices (in the filter sense — any
fixed monomial), giving `GoodLine`. -/
theorem heard : ∀ᶠ z : ℋ (I → ℝ) in safe N I,
    Spectrum.GoodLine N s (song a z) := by
  have : Countable JetProbe :=
    Function.Injective.countable (f := fun p : JetProbe => (p.w, p.i, p.j))
      (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)
  unfold Spectrum.GoodLine
  refine eventually_countable_forall.mpr fun k =>
    eventually_countable_forall.mpr fun p => ?_
  filter_upwards [hs.uniform p] with z hz
  intro x y b hx hy hb
  exact hz ⟨x, y, b⟩ (hx.and (hy.and hb))

end Programme

/-- Line moments at zero input. See [V] D8. -/
public theorem Tuned.line [Cut] {τ : ℝ} {σ : ℋ (Studio τ)} (h : Tuned σ 0 (-3)) :
    ClearsLine σ := by
  filter_upwards [h.programme.heard] with z hz
  have he : (fun [Cur] => freq • ∑ j, z j • release σ j 0) =
      (fun [Cur] => song (band σ) z) := by
    funext κ
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm freq (z j) (release σ j 0)
  rw [he]; exact @hz

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
