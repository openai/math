module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint.CurvatureSignal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Curvature tests from line moments ([V] C8.5, Swing.4)

The interface is theorem `Spectrum.curvature` at the end.

`Curvature.Moment`: moment transfer, spectral span.
`Curvature.Signal`: leading-order signal polynomials.
Here we use the null frequencies and reduced TT polarizations
to verify the required properties:

1. On every contributing spectral mode, normalized Kretschmann Q vanishes.
2. On at least one input reachable in the spectral span, both Q and
   the full witness determinant test P are nonvanishing at subpower size
   (explicit four-tone example, with a boosted frame to localize).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- begin internal

section
open scoped Entries
open scoped Accelerate FastAdditive

/-! ## Null modes and explicit signal -/

section
namespace Glint
open scoped TensRing

open Spectrum
open scoped EstAuto
variable {g : Mat 4} {k : X 4}

lemma char_of_cov (hg : Temporal g) {ξ : X 3} (hne : ξ ≠ 0) :
    Root.Char g (Ray.cov g 0 ξ) :=
  ⟨hg, fun h => hne (by simpa [Ray.cov] using congrArg X.tail h),
    by simpa [Root.q] using Ray.inv_bil_cov hg (Ray.radicand_nonneg hg le_rfl ξ)⟩

/-- A single null mode has vanishing quadratic curvature pairing. -/
lemma kernel_null (hk : Root.Char g k) {p : Mat 4} (hp : Tay.lsym g k p = 0) :
    g.pair4 (symb k p) (symb k p) = 0 := by
  obtain ⟨hs, _, he, _⟩ := hk.kernel_iff.mp hp
  have h (i) : p.mv (g.inv.mv k) i = 0 := congrFun he i
  have hn := hk.null
  unfold Root.q Mat.bil at hn
  unfold Mat.mv at h
  unfold Mat.pair4 Mat.pair symb
  tens_ring [hk.temp.lorentz.inv.symm, hs, h, hn]

/-- Polarization from two screen directions. -/
def tt (e f : X 4) : Mat 4 := fun i j => e i * e j - f i * f j

/-- Euclidean gauge adjustment along k. -/
def trim (k e : X 4) : X 4 := e - ((e ⬝ᵥ k)/(k ⬝ᵥ k)) • k

def plus (k e f : X 4) : Mat 4 := tt (trim k e) (trim k f)

/-- −½ times the tensor square of k∧e. -/
def blade (k e : X 4) : Arr4 4 :=
  fun a b i j => -(1/2) * (k a * e b - k b * e a) * (k i * e j - k j * e i)

lemma plus_symb (k e f : X 4) :
    symb k (plus k e f) = fun a b i j => blade k e a b i j - blade k f a b i j := by
  funext a b i j
  simp only [symb, plus, tt, trim, blade, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

def Screen (g : Mat 4) (k e : X 4) : Prop :=
  g.inv.bil e k = 0 ∧ g.inv.bil e e = 1

lemma Screen.trimmed (hk : Root.Char g k) {e : X 4} (he : Screen g k e) :
    Screen g k (trim k e) ∧ trim k e ⬝ᵥ k = 0 := by
  have hn : g.inv.bil k k = 0 := hk.null
  have hd : k ⬝ᵥ k ≠ 0 := mt dotProduct_self_eq_zero.mp hk.ne
  have hex : g.inv.bil k e = 0 := (hk.temp.lorentz.inv.symm.bil k e).trans he.1
  simp [Screen, trim, Mat.bil_sub_left, Mat.bil_sub_right, he.1, he.2, hn, hex,
    sub_dotProduct, smul_dotProduct, div_mul_cancel₀ _ hd]

lemma tt_mv (e f v : X 4) :
    (tt e f).mv v = (e ⬝ᵥ v) • e - (f ⬝ᵥ v) • f := by
  entries (defs := [tt])

lemma tt_trace (g : Mat 4) (e f : X 4) :
    g.trace (tt e f) = g.inv.bil e e - g.inv.bil f f := by
  entries (defs := [tt])

lemma plus_kernel (hk : Root.Char g k) {e f : X 4}
    (he : Screen g k e) (hf : Screen g k f) :
    Tay.lsym g k (plus k e f) = 0 := by
  obtain ⟨⟨he₁, he₂⟩, he₃⟩ := he.trimmed hk
  obtain ⟨⟨hf₁, hf₂⟩, hf₃⟩ := hf.trimmed hk
  unfold plus
  refine hk.kernel_iff.mpr ⟨fun i j => by unfold tt; ring, ?_, ?_, ?_⟩
  · simp [tt_mv, he₃, hf₃]
  · simp [tt_mv, ← Mat.bil_eq_dot, he₁, hf₁]
  · simp [tt_trace, he₂, hf₂]

def area (m : Mat 4) (k l e f : X 4) : ℝ :=
  m.bil k l * m.bil e f - m.bil k f * m.bil e l

lemma blade_pair (g : Mat 4) (k l e f : X 4) :
    g.pair4 (blade k e) (blade l f) = area g.inv k l e f ^ 2 := by
  unfold Mat.pair4 Mat.pair blade area Mat.bil
  tens_ring

lemma plus_pair (g : Mat 4) (k l e f e' f' : X 4) :
    g.pair4 (symb k (plus k e f)) (symb l (plus l e' f')) =
      area g.inv k l e e'^2 - area g.inv k l e f'^2 -
      area g.inv k l f e'^2 + area g.inv k l f f'^2 := by
  simp only [plus_symb, ← blade_pair]
  unfold Mat.pair4 Mat.pair
  tens_ring

/-! ## Boosted chart

Use a null co-frame F whose zeroth column is along a bright frequency.
Write k(y) for the frame frequency with coordinates

    (a, y₁, y₂, -|y|²/(2a))

(i.e., boost by a). For large a, even far-apart y's remain near the
bright direction. The polarizations are built from the y tangents.
-/

def chart (F : Mat 4) (a : ℝ) (y : X 2) : X 4 :=
  F.mv ![a, y 0, y 1, -((y 0)^2+(y 1)^2)/(2*a)]

def east (F : Mat 4) (a : ℝ) (y : X 2) : X 4 := F.mv ![0, 1, 0, -y 0/a]
def north (F : Mat 4) (a : ℝ) (y : X 2) : X 4 := F.mv ![0, 0, 1, -y 1/a]

def pol (F : Mat 4) (a : ℝ) (y : X 2) : Mat 4 :=
  plus (chart F a y) (east F a y) (north F a y)

/-- Frequency square for pair. -/
def q (y z : X 2) : ℝ :=
  -((y 0-z 0)^2+(y 1-z 1)^2)

/-- Mixed curvature pairing. -/
def mix (y z : X 2) : ℝ :=
  ((y 0-z 0)^4+(y 1-z 1)^4-6*(y 0-z 0)^2*(y 1-z 1)^2)/2

structure Setup (g F : Mat 4) : Prop where
  temp : Temporal g
  frame : NullFrame g.inv F
  future : Future g dtCov (g.inv.mv (F.col 0))

namespace Setup
variable {F : Mat 4} {a : ℝ} (h : Setup g F)
include h

lemma bil (ha : 0 < a) (y z : X 2) :
    2 * g.inv.bil (chart F a y) (chart F a z) = q y z := by
  unfold chart
  rw [h.frame.bil_mv]
  entries (defs := [nullMink, q]) [ha.ne']

lemma null (ha : 0 < a) (y : X 2) :
    g.inv.bil (chart F a y) (chart F a y) = 0 := by
  simpa [q] using h.bil ha y y

lemma square (ha : 0 < a) (y z : X 2) :
    g.inv.bil (chart F a y + chart F a z) (chart F a y + chart F a z) = q y z := by
  rw [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right,
    h.null ha, h.null ha, h.temp.lorentz.inv.symm.bil (chart F a z), ← h.bil ha]
  ring

lemma cross (y : X 2) :
    g.inv.bil (F.col 3) (chart F a y) = a := by
  unfold chart
  have e : F.col 3 = F.mv ![0, 0, 0, 1] := by entries (defs := [Mat.col])
  rw [e, h.frame.bil_mv]
  entries (defs := [nullMink])

lemma char (ha : 0 < a) (y : X 2) : Root.Char g (chart F a y) :=
  ⟨h.temp, fun e => ha.ne (by simpa [e] using h.cross (a := a) y), h.null ha y⟩

lemma future_chart (ha : 0 < a) (y : X 2) :
    Future g dtCov (g.inv.mv (chart F a y)) := by
  have h3 : Future g dtCov (-g.inv.mv (F.col 3)) := by
    apply h.temp.future_of_neg h.future <;>
      simp [h.temp.isMetric.bil_inv_mv, h.frame.bil_col, nullMink]
  apply h.temp.future_of_neg h3
  · rw [h.temp.isMetric.bil_inv_mv, h.null ha]
  · rw [Mat.bil_neg_left, h.temp.isMetric.bil_inv_mv, h.cross]
    simpa

lemma frequency (ha : 0 < a) (y : X 2) (t : ℝ) (ht : 0 ≤ t) :
    Ray.cov g 0 (X.tail (t • chart F a y)) = t • chart F a y := by
  apply Ray.cov_tail h.temp
  · simp [h.null ha]
  · simpa [dtCov] using ((h.future_chart ha y).smul ht).2

lemma kernel (ha : 0 < a) (y : X 2) :
    Tay.lsym g (chart F a y) (pol F a y) = 0 := by
  apply plus_kernel (h.char ha y) <;>
    simp only [Screen, east, north, chart, h.frame.bil_mv] <;>
    entries (defs := [nullMink]) [ha.ne']

lemma pairing (ha : 0 < a) (y z : X 2) :
    g.pair4 (symb (chart F a y) (pol F a y)) (symb (chart F a z) (pol F a z)) = mix y z := by
  rw [pol, pol, plus_pair]
  simp only [area, east, north, chart, h.frame.bil_mv]
  entries (defs := [nullMink, mix]) [ha.ne']

end Setup

/-! ## Four-tone test

On a sum of four exponential tones, the quadratic curvature signal
is a sum of exponentials with pair-sum frequencies and coefficients
given by mixed pairings. Applying Box multiplies each coefficient
by the corresponding `q`. This gives row n of the witness panel
from a vector of coefficients; we simplify it by evaluating the four
gradient columns on `2 g⁻¹ kₛ` for each of these four frequencies.
See `goalPanel` for the resulting (constant) matrix. This matrix is independent
of boost (and of g).
-/

def spots : Fin 4 → X 2 := ![![0, 0], ![1, 0], ![0, 1], ![1, 2]]

def target (F : Mat 4) (a : ℝ) : Data :=
  ∑ i, tone (chart F a (spots i)) (pol F a (spots i))

def coeff (n : ℕ) (i j : Fin 4) : ℝ :=
  q (spots i) (spots j)^n * mix (spots i) (spots j)

def goalPanel : Mat 5 := fun n =>
  X.cons (-(witPower true n : ℝ) * ∑ i, ∑ j, coeff n i j)
    (fun s => ∑ i, ∑ j,
      (q (spots i) (spots s) + q (spots j) (spots s)) * coeff n i j)

lemma four_Q : ∑ i, ∑ j, coeff 0 i j = 3 := by
  entries (defs := [coeff, mix, q, spots])

lemma four_det : goalPanel.det = 2861236224 := by
  entries (defs := [goalPanel, coeff, mix, q, spots, witPower])

/-- Post-process gradient columns by the vectors `2 g⁻¹ kₛ`. -/
def basis (g F : Mat 4) (a : ℝ) : Mat 5 :=
  Fin.cons (X.cons 1 0)
    (fun i => X.cons 0 (fun s => 2 * g.inv.mv (chart F a (spots s)) i))

namespace Setup
variable {F : Mat 4} {a : ℝ} (h : Setup g F)
include h

lemma readout (ha : 0 < a) (n : ℕ) (w : Word) (hw : w.length + 2*n ≤ 9) :
    signal g (target F a) n w = ∑ i, ∑ j,
      mn w (chart F a (spots i) + chart F a (spots j)) * coeff n i j := by
  rw [target, signal_tones _ _ _ _ _ hw]
  simp only [h.square ha, h.pairing ha, coeff, mul_assoc]

lemma Q_target (ha : 0 < a) : Q g (target F a) = 3 := by
  rw [Q, h.readout ha 0 [] (by decide)]
  simpa [mn] using four_Q

lemma panel_target (ha : 0 < a) :
    (panel g (target F a)).mm (basis g F a) = goalPanel := by
  funext n s
  have h0 := h.readout ha n [] (by simp; omega)
  have h1 (i) := h.readout ha n [i] (by simp; omega)
  simp only [mn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one]
    at h0 h1
  rw [Mat.mm, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r => ?_) s
  · simp [panel, basis, h0, goalPanel]
  · simp only [panel, basis, goalPanel, Fin.cons_zero, Fin.cons_succ, X.cons_succ,
      h1, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add, ← h.bil ha]
    unfold Mat.mv Mat.bil
    tens_ring

lemma P_target (ha : 0 < a) :
    P g (target F a) * (basis g F a).det = 3 * 2861236224 := by
  rw [P, mul_assoc, h.Q_target ha, ← Mat.det_mm, h.panel_target ha, four_det]

end Setup

end Glint
end

/-! ## Reaching the target via a boosted chart -/

namespace Glint

open Spectrum
open scoped EstAuto

lemma get_frame {G : Gauge} {g : ℋ (Mat 4)} {k : ℋ (X 4)}
    (hg : G.Safe {g | IsLorentz g} g)
    (hk : Ev (g.bil k k = 0)) (hu : Ev (len k = 1)) :
    ∃ F : ℋ (Mat 4), G.Dom F 1 ∧ Ev (NullFrame g F ∧ F.col 0 = k) := by
  obtain ⟨n, hn, s, hs, he⟩ := hg
  have hc (i) : ContinuousOn Mat.inv (s i) := fun _ hx =>
    (Mat.continuousAt_inv (IsLorentz.det ((hs i).2 hx))).continuousWithinAt
  choose C hC using fun i => (hs i).1.exists_bound_of_continuousOn
    (continuousOn_id.norm.add (hc i).norm)
  choose B hB using fun i => exists_nullFrame_bounded (C i)
  have h : Ev (∃ F, (NullFrame g F ∧ F.col 0 = k) ∧ ‖F‖ ≤ ‖B n‖) := by
    evt [he, hk, hu]
    obtain ⟨F, f, e, _, hb⟩ := hB n g ((hs n).2 he)
      ((le_abs_self _).trans (hC n _ he)) k hk hu
    exact ⟨F, ⟨f, e⟩, (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hb.trans (le_abs_self _))⟩
  obtain ⟨F, hf, hb⟩ := Ev.exists_and.mp h
  exact ⟨F, (hn B).mono_left hb, hf⟩

/-- Regular spectrum with the specified metric, frequency and polarization laws. -/
structure Polarized (N : Scale) (s : ℋ Spectrum) (x : ℋ (X 4)) (g : ℋ (Mat 4))
    : Prop extends Base N s x where
  safe : N.g.Safe {p | Temporal p} g
  freq : Ev (s.k x = Ray.cov g 0)
  polar : Ev (∀ ξ, s.pol x ξ = Root.pol g (s.k x ξ))

namespace Polarized
open scoped Dominance Est EvRW Sat.Tactic
variable {N : Scale} {s : ℋ Spectrum} {x : ℋ (X 4)} {g : ℋ (Mat 4)}
  {ξ : ℋ (X 3)} (h : Polarized N s x g)
include h

lemma temp : Ev (Temporal g) := h.safe.mem

lemma inv_safe : N.g.Safe {g | IsLorentz g} g.inv :=
  h.safe.map (fun _ hg => (Mat.continuousAt_inv
    (Oriented.lorentz hg).det).continuousWithinAt)
    (fun _ hg => (Oriented.lorentz hg).inv)

lemma inv_bd : N.Bd 0 g.inv := Scale.Bd.zero_iff.mpr h.inv_safe.dom

lemma char (hn : Ev (s.d x ξ ≠ 0)) : Ev (Root.Char g (s.k x ξ)) := by
  have hm := h.reg.d_hard x h.hx ξ hn
  evt [h.temp, h.freq, hm.lo.ne_zero] with ht hk hne
  rw [hk]
  exact char_of_cov ht hne

lemma tail (ξ : ℋ (X 3)) : Ev (X.tail (s.k x ξ) = ξ) := by
  evt [h.freq] with he
  simp [he, Ray.cov]

lemma zero : Ev (∀ ξ, s.d x ξ ≠ 0 → ∀ a b, Q g (noteMode s x a b ξ) = 0) := by
  refine Ev.forall_imp.mpr fun ξ hn => ?_
  evt [h.char hn, h.polar] with hk hp
  intro a b
  rw [noteMode, Q_chord, hp]
  rw [kernel_null hk (Root.polar_spec.kernel hk a), mul_zero]

lemma k_mag (hξ : N.Lo 0 (s.d x ξ)) : N.Mag 0 (s.k x ξ) := by
  have hm := h.toBase.hard hξ
  refine ⟨Scale.Bd.zero_iff.mpr (h.toBase.k_sym hm).val, ?_⟩
  have : Ev (‖ξ‖ ≤ ‖s.k x ξ‖) := by
    evt [h.tail ξ] with he
    exact (congrArg norm he.symm).le.trans (X.norm_tail_le _)
  dominance only [hm, this]

/-- Reachability of any reduced polarization at a bright frequency,
by the Parseval resolution. -/
lemma chord_reach (hξ : N.Lo 0 (s.d x ξ)) {p : ℋ (Mat 4)}
    (hp : N.Bd 0 p) (he : Ev (Tay.lsym g (s.k x ξ) p = 0)) (b : Bool) :
    Reach N (covar s x) (chord (s.k x ξ) p b) := by
  have hb := Scale.Bd.zero_iff.mpr (h.toBase.pol_sym (h.toBase.hard hξ)).val
  have hr (i) : N.Bd 0 (Root.dw g (s.pol x ξ i) p) := by
    unfold Root.dw Mat.pair Mat.trace
    est [h.inv_bd]
  refine (Reach.sum (s := Finset.univ) (fun i =>
    Reach.smul (hr i) (h.toBase.reach hξ i b))).congr ?_
  evt [h.char hξ.ne_zero, h.polar, he] with hk hp he
  unfold noteMode
  rw [← chord_span, hp, Root.polar_spec.parseval hk he]

lemma setup (hξ : N.Lo 0 (s.d x ξ)) :
    ∃ r : ℋ ℝ, Ev (0 < r) ∧ N.Mag 0 r ∧
    ∃ F : ℋ (Mat 4), N.Bd 0 F ∧ Ev (Setup g F ∧ r • F.col 0 = s.k x ξ) := by
  have hk := h.k_mag hξ
  have hc := h.char hξ.ne_zero
  let r : ℋ ℝ := len (s.k x ξ)
  have hp : Ev (0 < r) := hc.mono fun h => len_pos.mpr h.ne
  let u : ℋ (X 4) := r⁻¹ • s.k x ξ
  have hu : Ev (len u = 1) := by
    evt [hp]
    simpa [u, len_smul, abs_of_pos hp] using inv_mul_cancel₀ hp.ne'
  have hn : Ev (g.inv.bil u u = 0) := by
    evt [hc]
    have he := hc.null
    unfold Root.q at he
    simp [u, he]
  obtain ⟨F, hb, hf⟩ := get_frame h.inv_safe hn hu
  refine ⟨r, hp, ?_, F, Scale.Bd.zero_iff.mpr hb, ?_⟩
  · exact hk.len
  · evt [hp, hc, hf, h.freq] with hp hc hf he
    refine ⟨⟨hc.temp, hf.1, ?_⟩, by rw [hf.2]; exact smul_inv_smul₀ hp.ne' _⟩
    rw [hf.2]
    unfold u
    rw [Mat.mv_smul, he]
    exact (Ray.future_vel hc.temp le_rfl ξ).smul (by positivity)

/-- Frequency multipliers used for exponential interpolation in `reach_tone`. -/
def shift (δ : ℝ) (j : Fin (11+1)) := δ*(1+δ*Poly.node 11 j)

variable {F : ℋ (Mat 4)} {r δ a : ℋ ℝ}

/-- For tiny positive `δ`, boost like `1/δ`; scale frequencies by δ(1+O(δ)).
Such tones of the boosted chart stay near a bright frequency, thus bright.
In `rich` we spill to a subpower non-tiny δ retaining brightness,
so the boost is subpower too. -/
lemma near (hξ : N.Lo 0 (s.d x ξ))
    (hf : N.Bd 0 F) (hr : N.Mag 0 r) (he : Ev (r • F.col 0 = s.k x ξ))
    (hp : Ev (0 < δ)) (hd : Tiny N δ) (y : X 2) (j) :
    N.Lo 0 (s.d x (X.tail (shift δ j • chart F (r/δ) y))) := by
  let t := Poly.node 11 j
  let b : ℋ ℝ := 1+δ*t
  let u : ℋ (X 4) := F.mv ![r*t, b*y 0, b*y 1, b*(-((y 0)^2+(y 1)^2)/r*δ/2)]
  have hu : N.Bd 0 u := by unfold u b; est [hd.bd, hr.bd, hr.lo]
  apply h.toBase.bright_near hξ
  apply Tiny.congr (show Tiny N (δ • u.tail) by dominance only [hd, hu.tail])
  evt [hp, he, h.tail ξ] with hp he ht
  have hx : δ • u = shift δ j • chart F (r/δ) y - r • F.col 0 := by
    entries (defs := [u, b, t, shift, chart, Mat.col]) [hp.ne']
  rw [← X.tail_smul, hx, X.tail_sub, he, ht]

/-- Reachability of the real exponential probe at the chosen boost.
Interpolate from the oscillatory probes (`reach_tone` of Moment),
exploiting their brightness and the polarization law (`chord_reach`). -/
lemma reach_boosted
    (hf : N.Bd 0 F) (hs : Ev (Setup g F)) (ha : N.Mag 0 a) (ha' : Ev (0 < a))
    (hp : Ev (0 < δ)) (hd : N.Mag 0 δ) (y : X 2)
    (hn : ∀ j, N.Lo 0 (s.d x (X.tail (shift δ j • chart F a y)))) :
    N.Mag 0 (chart F a y) ∧
    Reach N (covar s x) (tone (chart F a y) (pol F a y)) := by
  let k : ℋ (X 4) := chart F a y
  let η : ℋ (Fin (11+1) → X 3) := fun j => X.tail (shift δ j • k)
  have he (j) : Ev (s.k x (η j) = shift δ j • k) := by
    evt [h.freq, hs, ha', hp] with hf hs ha hp
    rw [hf]
    exact hs.frequency ha y _ (by unfold shift; have := (Poly.node_mem 11 j).1; positivity)
  have hk : N.Mag 0 k := by
    have hz : N.Mag 0 (s.k x (η 0)) := h.k_mag (hn 0)
    evrw [he 0] at hz
    have e : Ev (shift δ 0 = δ) := by evt []; simp [shift, Poly.node]
    evrw [e] at hz
    dominance only [hz, hd]
  have hlo : N.Lo 0 (k ⬝ᵥ k) := by
    simp only [← len_sq_dot]
    dominance only [hk.len]
  have hb : N.Bd 0 (pol F a y) := by
    change N.Bd 0 (plus k _ _)
    unfold plus tt trim east north
    est [hk.bd, ha.lo]
  refine ⟨hk, reach_tone hd (fun j b => ?_)⟩
  change Reach _ _ (chord (shift δ j • k) _ _)
  evrw [← he j]
  apply h.chord_reach (hn j) hb
  evt [hs, ha', he j] with hs ha he
  rw [he, Tay.lsym_smul hs.temp.isMetric, hs.kernel ha, smul_zero]

lemma basis_bd (hk : ∀ i, N.Bd 0 (chart F a (spots i))) :
    N.Bd 0 (basis g F a) := by
  change N.Bd 0 (Matrix.vecCons _ _)
  refine Scale.Bd.vecCons (by est) ?_
  refine .pi (fun i => .cons .zero (.pi (fun j => ?_)))
  est [h.inv_bd, hk j]

lemma rich (bright : Bright N s x) :
    ∃ v : ℋ Data, Reach N (covar s x) v ∧ N.Lo 0 (Q g v) ∧ N.Lo 0 (P g v) := by
  obtain ⟨ξ, hξ⟩ := bright
  obtain ⟨r, hr', hr, F, hf, he⟩ := h.setup hξ
  obtain ⟨hs, he⟩ := Ev.and_iff.mp he
  obtain ⟨δ, hp, hd, hn⟩ := spill (K := N) (P := fun δ => ∀ i j,
    N.Lo 0 (s.d x (X.tail (shift δ j • chart F (r/δ) (spots i))))) (by sati)
    (fun δ hp hd i => h.near hξ hf hr he hp hd _)
  let a : ℋ ℝ := r/δ
  have ha : N.Mag 0 a := by unfold a; dominance only [hr, hd]
  have ha' : Ev (0 < a) := by evt [hr', hp]; exact div_pos hr' hp
  have hu i := h.reach_boosted hf hs ha ha' hp hd (spots i) (hn i)
  refine ⟨target F a, Reach.sum (fun i => (hu i).2), ?_, ?_⟩
  · have : Ev (Q g (target F a) = 3) := by evt [hs, ha']; exact hs.Q_target ha'
    dominance only [this]
  · have : Ev (P g (target F a) * (basis g F a).det = 3 * 2861236224) := by
      evt [hs, ha']; exact hs.P_target ha'
    dominance only [this, (h.basis_bd (fun i => (hu i).1.bd)).det₀]

end Polarized

end Glint
end

-- end internal

namespace Spectrum

/-- Suppose that:
* Along lines as in `HasLine`, the leading perturbation `a` has the moments
  of a wave spectrum that is regular and bright at `x`, with frequencies
  and polarizations from the frozen metric `m x`.
* The physical metric `g` satisfies `N•(g-m) ≈ a`.
Then along any stick `z(t)` accurately modeled by the line with base `x`
and increment `len x / N • y`, we find both signs of curvature and a full
scaling witness. -/
public theorem curvature
    {N : Scale} {s : ℋ Spectrum} {m g a : ℋ (X 4 → Mat 4)}
    {x y : ℋ (X 4)} {z : ℋ (ℝ → X 4)}
    (line : HasLine N s a) (regular : Regular N s)
    (hx : Ev (x ≠ 0)) (bright : Bright N s x)
    (safe : N.g.Safe {p | Temporal p} (m x))
    (freq : Ev (s.k x = Ray.cov (m x) 0))
    (polar : Ev (∀ ξ, s.pol x ξ = Root.pol (m x) (s.k x ξ)))
    (macroBound : ∀ p : ℋ (X 4), Ev (p ≠ 0) →
      N.g.Sym 12 m p (fun _ => (len p)⁻¹) 1)
    (waveBound : ∀ p : ℋ (X 4), Ev (p ≠ 0) →
      N.g.Sym 12 a p (fun _ => N.val / len p) 1)
    (remainder : ∀ p : ℋ (X 4), Ev (p ≠ 0) → ∃ b : ℝ, b < 0 ∧
      N.g.Sym 11 (N.val • (g - m) - a) p (fun _ => N.val / len p) (N.val ^ b))
    (size : N.Mag 0.001 y)
    (close : ∀ t : ℋ ℝ, Ev (t ∈ Set.Ioo (0 : ℝ) 1) →
      ¬ N.Lo 0 ((N.val / len x) • (z t - x) - t • y)) :
    Ev ((∃ t ∈ Set.Ioo (0 : ℝ) 1, 0 < kretsch g (z t)) ∧
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, kretsch g (z t) < 0) ∧
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, HasWitness g (z t))) := /-impl-/ by
  have hp : Glint.Physical N m g a x y z :=
    ⟨hx, safe.mono (fun _ hg => (Oriented.lorentz hg).det),
      macroBound, waveBound, remainder, size, close⟩
  have hs : Glint.Polarized N s x (m x) :=
    ⟨⟨regular, hx⟩, safe, freq, polar⟩
  exact hp.curvature line hs.toBase hs.zero (hs.rich bright)

end Spectrum

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
