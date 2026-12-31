module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic.IrisOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Microscope for the annular transition

For a transition packet in either of two solves, we need an optical
microscope (`Lucid.Scope`). Here is the data interface for that construction.

In boosted meridian coordinates (matrix `axes`), we're interested
in a momentum cone where the opening angle can itself be very tiny.
Thus except at zero momentum there's a distinguished, counter-ray
component of the Hamilton vector field. The local criterion simply
tests a phase gradient against the counter-ray, in these boosted coordinates.
See ADS `dann` (optical splice multiplier and through readings).

This file also contains:

* `Legal.ready`, connecting local readings to calibration of an actual
  optical scope,
* handling of switches and rotations (with exact matching),
* the local readings for pure transition waves (`Glocal`),
* perturbation criteria (`Legal.alignment`) for the input metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Ultra ZoomCalc Avg Geo Lucid
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable (i : Issue)

abbrev depth := i.y.f * db i.menu
abbrev pitch := i.y.nextDialPrices.pi
abbrev scale := i.y.x * c 65
abbrev width := i.y.x * c 66
abbrev radial := i.y.x * c 65.5
abbrev aperture := i.y.f / i.menu.v 241.25
abbrev toll := i.y.f / i.menu.v 243.5
abbrev gain := i.y.f / i.menu.v 244

/-- Matrix in Cartesian coordinates. Its first two columns
are ray-like and counter-ray-like respectively. -/
def axes (u : K4) : Geo.Mat K :=
  (T.Glide.jac i.ann.pocketChart u * Geo.frame (i.ann.gPocket u) false) *
    Matrix.diagonal ![1, i.d.pi ^ 2, i.d.pi, i.d.pi]

def close (n : K) (x : K4) : Prop :=
  ∀ e : ℝ, 0 < e → |i.h.level x| ≤ (n + K.real e) * i.d.Hdiam

/-- Cone condition (the level b will control radial size). -/
def narrow (b a : ℝ) (q : K4) : Prop :=
  ExactPrice b (q 0) ∧ ∀ j, j ≠ 0 → High (b + a) (q j)

def region (n : K) (r a : ℝ) : Port :=
  {z | close i n z.1 ∧
    ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = z.1 ∧
      ∃ b, |b| ≤ r ∧ narrow b a ((axes i u)ᵀ *ᵥ z.2)}

def zone : Port := region i 200 (radial i) (aperture i)
def core : Port := region i 100 (0.99 * radial i) (3 * aperture i)

/-- Momentum scaling by `d` on `p`. Our working range is
around valuation zero; we also allow parity at arbitrary radius. -/
def Dilation (d : K) (p : K4) : Prop :=
  d = 1 ∨ d = -1 ∨
    Price (-scale i) p ∧ Low (scale i) p ∧
    ∃ D, ExactPrice D d ∧ |D| ≤ scale i

/-- The frame in Cartesian coordinates, evaluated where there
is a pocket representative. -/
def axesAt (x : K4) : Geo.Mat K :=
  axes i (Classical.epsilon fun u => u ∈ i.ann.pocketBand ∧ i.ann.pocketChart u = x)

def gram : K := (i.ann.pocketUnit * i.d.pi)^2

/-- Scale separation; geometry certification and properties
of the working momentum zone. -/
structure Light : Prop where
  gain_pos : 0 < gain i
  gain_le : gain i ≤ toll i
  toll_le : toll i ≤ aperture i
  aperture_le : aperture i ≤ pitch i
  pitch_small : 100 * pitch i ≤ scale i
  scale_small : 100 * scale i ≤ radial i
  radial_small : 100 * radial i ≤ width i
  width_small : 100000 * width i ≤ depth i
  factor : Price 0 (gram i)
  diam_pos : 0 < i.d.Hdiam
  pocket {x} : close i 500 x → ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = x
  axes_pocket {x u} : close i 500 x → u ∈ i.ann.pocketBand → i.ann.pocketChart u = x →
    axesAt i x = axes i u
  fit {x} : close i 500 x →
    Fit (axesAt i x) (i.ann.gCart x) (gram i) (pitch i)
  nominal {x} : close i 500 x →
    HolAt (Lyre.nominal i.ann) x ∧
    ∀ j, Price (-0.001 * depth i) (difZ (Lyre.nominal i.ann) x (Pi.single j 1))
  scene {x} : close i 500 x →
    Slit.Scene (radial i) (axesAt i) x
  axes_az {x} (a b : K) : close i 500 x →
    axesAt i ((Rotate.Iso.az a b).pos x) = (Rotate.Iso.az a b).m * axesAt i x

/-! ## Aperture factors -/

structure Haze where
  χ : OH
  s : OH

open OpticK (Phase)

/-- Haze requirements. Including azimuth, homogeneity and parity
through `scale`, and angular arcs through the depth plateau. -/
structure Haze.Ready (h : Haze) : Prop extends Light i where
  wide : Wide (width i) (zone i)
  move {φ : Rotate.Map} {z d} :
    (∃ a b, φ.iso = .az a b) → Dilation i d z.2 →
    (φ.lift d z ∈ zone i ↔ z ∈ zone i)
  width_χ : UniformZ (width i) h.χ
  width_s : UniformZ (width i) h.s
  real_χ : star h.χ = h.χ
  real_s : star h.s = h.s
  price_χ (z) : Price 0 (h.χ z)
  price_s (z) : Price (-2 * radial i) (h.s z)
  off : Set.EqOn h.χ 0 (zone i)ᶜ
  plateau : Set.EqOn h.χ 1 (core i)
  reciprocal {z u} : z ∈ zone i → u ∈ i.ann.pocketBand → i.ann.pocketChart u = z.1 →
    h.s z = ((((axes i u)ᵀ *ᵥ z.2) 0 : K) : KC)⁻¹
  covariance {φ : Rotate.Map} {z : Phase 4} {d : K} :
    (∃ a b, φ.iso = .az a b) → Dilation i d z.2 →
    h.χ (φ.lift d z) = h.χ z ∧ h.s (φ.lift d z) = d⁻¹ • h.s z
  arc {z : K → Phase 4} {q : K → K4} {b : ℝ} :
    (∀ t ∈ delta, close i 100 (z t).1) →
    (∀ t ∈ delta, ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = (z t).1 ∧
      (axes i u)ᵀ *ᵥ (z t).2 = q t) →
    Arc q →
    (∀ t ∈ delta, ExactPrice b (q t 0)) →
    (∀ t ∈ delta, ∀ j, j ≠ 0 → Price (b + 2 * aperture i) (q t j - q 0 j)) →
    Arc (fun t => h.χ (z t)) ∧ Arc (fun t => h.s (z t))

/-! ## The microscope -/

/-- Data local at each mode `k` and point `x`. -/
structure Local (ι : Type) where
  seen : Set (Clock ι)
  lit : Clock ι → K4 → Prop
  fee : Clock ι → K4 → ℝ
  /-- Wave period against the counter-ray (signed, inverse radians). -/
  per : Clock ι → K4 → K
  /-- Phase factor at nearby points. -/
  phase : Clock ι → K4 → K4 → KC

def sign {α : Type} [Neg α] (b : Bool) (v : α) : α := bif b then -v else v

namespace Local

variable {ι : Type} [Finite ι] (l : Local ι)

structure Hit (k : Clock ι) (x : K4) : Prop where
  int : CartInt k
  ne : k ≠ 0
  seen : k ∈ l.seen
  lit : l.lit k x

structure Focus (k : Clock ι) (x : K4) : Prop where
  close : close i 10 x
  scan : 2.15 * depth i ≤ l.fee k x
  price : Price (l.fee k x + 0.01 * depth i) (l.per k x)
  unit {z} : z ∈ disc (l.fee k x) x → star (l.phase k x z) * l.phase k x z = 1
  hol : HolAt (l.phase k x) x
  momentum (u) : u ∈ i.ann.pocketBand → i.ann.pocketChart u = x →
    ∃ m : K4,
      (∀ v : K4, difZ (l.phase k x) x (axes i u *ᵥ v) =
        KC.I * ((m ⬝ᵥ v : K) : KC) * l.phase k x x) ∧
      Price 0 (l.per k x • m) ∧
      Price (toll i) (l.per k x * m 1 - 1)

structure Legal (w : ℝ) : Prop where
  weight : Clock.Weight l.seen w
  lifts : Clock.LiftsSeq l.per
  dc : l.per 0 = 0
  focus {k x} : l.Hit k x → l.Focus i k x

def factor (h : Haze) : OH :=
  fun z => KC.I * ((gram i / 2 : K) : KC) * h.s z

def multiplier (h : Haze) (k : Clock ι) : OH :=
  fun z => factor i h z * l.per k z.1

/-- No trace term here. -/
def device (h : Haze) : Device ι := Scope.device (l.multiplier i h) h.χ 0

def scope : Scope ι where
  freq := l.seen
  miss k := {z | ¬ l.lit k z.1}
  test k z := {p |
    z ∈ zone i ∧
    Set.MapsTo p.γ delta (disc (l.fee k z.1) z) ∧
    p.u = fun t => star (l.phase k z.1 (p.γ t).1) * l.phase k z.1 z.1}

def guard (Ω : Port) : Guard ι := (l.scope i).guardOn (zone i) Ω

/-- Testing scalar factors on the base. -/
structure Exam (f : Clock ι → K4 → KC) : Prop where
  spectrum {k x} : CartInt k → k ≠ 0 → f k x ≠ 0 → l.Hit k x
  clear {k x} : l.Hit k x → Hol (star (l.phase k x) * f k) (disc (l.fee k x) x)

/-- Additional hits are allowed where the old scope had a blind spot.
With a suitable guard, switching purposes on such modes leaves the device
unchanged on its domain. -/
structure Switch (l' : Local ι) : Prop where
  hit {k x} : l.Hit k x → l'.Hit k x
  phase {k x} : l.Hit k x → l.phase k x = l'.phase k x
  fee {k x} : l.Hit k x → l.fee k x = l'.fee k x
  per {k x} : l.Hit k x → l.per k x = l'.per k x
  blind {k x} : l'.Hit k x → ¬l.Hit k x →
    ∀ y ∈ disc (l'.fee k x) x, ¬l.Hit k y

/-- Nominal metric retains accuracy on testing sites. -/
structure Alignment (g : MF) : Prop where
  hol {k x} : l.Hit k x → HolAt g x
  close {k x} : l.Hit k x → Price (1000 * pitch i) (g x - (i.ann.gCart x).map fun t => (t : KC))
  deriv {k x} : l.Hit k x → ∀ j, Price (-0.001 * depth i) (difZ g x (Pi.single j 1))

/-- We only need agreement of periods when the two microscopes
indicate hits at matching points. Hit sets need not match. -/
def Rotation (l' : Local ι) (φ : Rotate.Map) (U : Set K4) : Prop :=
  ∀ ⦃k x⦄, x ∈ U → l.Hit k x → l'.Hit (sign φ.star k) (φ.iso.pos x) →
    l'.per (sign φ.star k) (φ.iso.pos x) = sign φ.star (l.per k x)

end Local
end

section

open Ultra ZoomCalc Avg Geo Lucid
open OpticK (Phase)

variable [Request] [Design] [Forecast] [Zoom] {i : Issue}

/-! ## Passing through local tests -/

namespace Local

variable {ι : Type} [Finite ι] {l l' : Local ι}
variable {Ω : Port}

theorem hit_scope {z : Phase 4} {k} :
    (l.scope i).Hit Ω k z ↔ z ∈ Ω ∧ l.Hit k z.1 := by
  constructor
  · intro h
    exact ⟨h.here, h.int, h.ne, h.freq, not_not.mp h.not_miss⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, h.int, h.ne, h.seen, not_not.mpr h.lit⟩

theorem Exam.pass {f} (h : l.Exam f) (i : Issue) (Ω : Port) :
    (l.scope i).Pass Ω (fun k z => f k z.1) where
  vanish {_ _} _ hk hn hh := by
    by_contra ne
    have hit := h.spectrum hk hn ne
    exact hh.elim (· hit.seen) (· hit.lit)
  arc {z k p} hz hp hv := by
    have a := h.clear (hit_scope.mp hz).2 hv.arc.fst (fun _ ht =>
      mem_disc.mpr (mem_disc.mp (hp.2.1 ht)).fst)
    rw [hp.2.2]
    exact (a.mul (Arc.const _)).congr (fun _ _ => mul_right_comm ..)

private theorem spot {m : Clock ι → OH} (hm : (l.scope i).Pass Ω m)
    {z k} (hz : z ∈ Ω) (hk : CartInt k) (hn : k ≠ 0) (hv : m k z ≠ 0) : l.Hit k z.1 :=
  ⟨hk, hn, by_contradiction fun e => hv (hm.vanish hz hk hn (.inl e)),
    by_contradiction fun e => hv (hm.vanish hz hk hn (.inr e))⟩

namespace Switch

variable (h : l.Switch l')
include h

theorem pass {m : Clock ι → OH} (hm : (l.scope i).Pass Ω m) : (l'.scope i).Pass Ω m where
  vanish {_ _} hz hk hn hh := by
    by_contra ne
    have hit := h.hit (spot hm hz hk hn ne)
    exact hh.elim (· hit.seen) (· hit.lit)
  arc {z k p} hz hp hv := by
    have hit := (hit_scope.mp hz).2
    by_cases old : l.Hit k z.1
    · refine hm.arc (hit_scope.mpr ⟨hz.here, old⟩) ⟨hp.1, ?_, ?_⟩ hv
      · rw [h.fee old]; exact hp.2.1
      · rw [h.phase old]; exact hp.2.2
    · refine (Arc.const 0).congr ?_
      intro t ht
      have q := h.blind hit old _ (mem_disc.mpr (mem_disc.mp (hp.2.1 ht)).fst)
      have e : m k (p.γ t) = 0 := by
        by_contra ne
        exact q (spot hm (hv.stays ht) hit.int hit.ne ne)
      dsimp only
      rw [e, mul_zero]

theorem good {f} (hf : (l.scope i).Good Ω f) : (l'.scope i).Good Ω f :=
  ⟨hf.regular, hf.periodic, h.pass hf.pass⟩

theorem admit {f} (hf : (l.guard i Ω).Admit Ω f) : (l'.guard i Ω).Admit Ω f :=
  ⟨h.good hf.good, hf.hard.mean, hf.hard.support⟩

theorem paint {f} (hf : (l.scope i).Good Ω f)
    (dc : l.per 0 = l'.per 0) (a : Haze) :
    Set.EqOn ((l.device i a).J f) ((l'.device i a).J f) (over Ω) := by
  rintro ⟨θ, z⟩ hz
  apply congrFun (synthZ_congr _) θ
  intro k hk
  change l.multiplier i a k z * Clock.mode f k z = l'.multiplier i a k z * Clock.mode f k z
  by_cases hv : Clock.mode f k z = 0
  · rw [hv, mul_zero, mul_zero]
  rw [multiplier, multiplier]
  by_cases hn : k = 0
  · rw [hn, dc]
  · rw [h.per (spot hf.pass hz hk hn hv)]

omit [Request] [Design] [Forecast] in
theorem exam {f} (hf : l.Exam f) : l'.Exam f where
  spectrum hk hn hv := h.hit (hf.spectrum hk hn hv)
  clear {k x} hx := by
    by_cases e : l.Hit k x
    · rw [← h.fee e, ← h.phase e]
      exact hf.clear e
    · apply (Hol.const 0).congr
      intro y hy
      have hv : f k y = 0 := by
        by_contra ne
        exact h.blind hx e y hy (hf.spectrum hx.int hx.ne ne)
      rw [Pi.mul_apply, hv, mul_zero]

end Switch
end Local

/-! ## Calibration -/

namespace Light

variable (h : Light i)
include h

theorem aperture_pos : 0 < aperture i :=
  (h.gain_pos.trans_le h.gain_le).trans_le h.toll_le

theorem pitch_pos : 0 < pitch i := h.aperture_pos.trans_le h.aperture_le

theorem pitch_le : pitch i ≤ scale i := by linarith only [h.pitch_pos, h.pitch_small]

theorem scale_pos : 0 < scale i := h.pitch_pos.trans_le h.pitch_le

theorem scale_le : scale i ≤ radial i := by linarith only [h.scale_pos, h.scale_small]

theorem radial_pos : 0 < radial i := h.scale_pos.trans_le h.scale_le

theorem radial_le : radial i ≤ width i := by linarith only [h.radial_pos, h.radial_small]

theorem width_pos : 0 < width i := h.radial_pos.trans_le h.radial_le

theorem width_le : width i ≤ depth i := by linarith only [h.width_pos, h.width_small]

theorem depth_pos : 0 < depth i := h.width_pos.trans_le h.width_le

theorem price_gram : Price 0 ((gram i / 2 : K) : KC) := by
  have b : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) two_ne_zero
  simpa using (h.factor.div b.low).ofK

theorem close_mono {x n m} (hx : close i n x) (hn : n ≤ m) : close i m x :=
  fun _ he => (hx _ he).trans (mul_le_mul_of_nonneg_right (by gcongr) h.diam_pos.le)

theorem dilation {p : K4} {d} (hd : ExactPrice 0 d) (hp : ExactPrice 0 p) :
    Dilation i d p :=
  .inr (.inr ⟨hp.price.mono (neg_nonpos.mpr h.scale_pos.le),
    hp.low.mono h.scale_pos.le, 0, hd, (abs_zero (α := ℝ)).symm ▸ h.scale_pos.le⟩)

open scoped Matrix

theorem zone_iff {z : Phase 4} :
    z ∈ zone i ↔ close i 200 z.1 ∧
      ∃ b, |b| ≤ radial i ∧ narrow b (aperture i) (Slit.cov (axesAt i) z) := by
  unfold Slit.cov
  constructor
  · rintro ⟨hz, u, hu, e, k⟩
    rwa [h.axes_pocket (h.close_mono hz (by norm_num)) hu e, and_iff_right hz]
  · rintro ⟨hz, k⟩
    have a := h.close_mono hz (show (200 : K) ≤ 500 by norm_num)
    obtain ⟨u, hu, e⟩ := h.pocket a
    rw [h.axes_pocket a hu e] at k
    exact ⟨hz, u, hu, e, k⟩

theorem zone_stable [ArcTheory] {z y} (hz : z ∈ zone i) (hy : y ∈ disc (width i) z) :
    High (10 * radial i) (Slit.cov (axesAt i) y - Slit.cov (axesAt i) z) := by
  obtain ⟨hz, b, hb, he, g⟩ := h.zone_iff.mp hz
  have le : -2 * radial i ≤ b := by linarith only [(abs_le.mp hb).1, h.radial_pos]
  apply (h.scene (h.close_mono hz (by norm_num))).stability
    (by linarith only [h.radial_pos, h.radial_small]) _ hy
  intro j
  by_cases hj : j = 0
  · exact hj.symm ▸ he.price.mono le
  · exact (g j hj).price.mono (le.trans (le_add_of_nonneg_right h.aperture_pos.le))

end Light

namespace Local.Legal
variable {ι : Type} [Finite ι] {l : Local ι} {Ω : Port} {w : ℝ} {a : Haze}

theorem mono (h : l.Legal i w) {w'} (hw : w ≤ w') : l.Legal i w' :=
  ⟨fun _ hu => h.weight _ (hw.trans_lt hu), h.lifts, h.dc, h.focus⟩

theorem multiplier_zero (h : l.Legal i w) : l.multiplier i a 0 = 0 := by
  funext z
  rw [multiplier, h.dc, Pi.zero_apply, KC.ofK_zero, mul_zero, Pi.zero_apply]

theorem multiplier_lifts (h : l.Legal i w) (ha : a.Ready i) :
    Clock.LiftsSeq (l.multiplier i a) :=
  ((LiftsOn.const _).mul (LiftsOn.id.snd.post ha.width_s.lifts)).mul
    (h.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ hx => hx)).ofK

theorem fees (h : l.Legal i w) (ha : a.Ready i) (hw : 0 ≤ w) :
    (l.scope i).Fees Ω (l.multiplier i a) w where
  nonneg := hw
  weight := h.weight
  lifts z _ := (h.multiplier_lifts ha).comp (LiftsOn.id.pair (LiftsOn.const z)) fun _ hx => hx
  dc := fun _ _ => congrFun h.multiplier_zero _
  price {k z} hz := by
    have f := h.focus (hit_scope.mp hz).2
    exact ((((Price.I.mul ha.toLight.price_gram).mul (ha.price_s z)).mul f.price.ofK)).mono
      (by linarith only [hw, f.scan, ha.toLight.radial_le, ha.width_small, ha.toLight.depth_pos])

open scoped Matrix

/-- Calibration on any domain compatible with the local fees.
For the window hypothesis, for example, `Wide (2.15 * depth i) Ω`
suffices by `Focus.scan`. -/
theorem ready [ArcTheory] {g}
    (h : l.Legal i w) (ha : a.Ready i) (hg : l.Alignment i g)
    (hw : width i ≤ w) (hΩ : Wide w Ω)
    (window : ∀ z ∈ Ω ∩ zone i, ∀ k, l.Hit k z.1 → disc (l.fee k z.1) z ⊆ Ω) :
    (l.scope i).Ready (zone i) Ω (l.multiplier i a) a.χ 0 (Score.Q g) w (gain i) := by
  have b := ha.toLight
  have hw0 := b.width_pos.le.trans hw
  refine ⟨h.fees ha hw0, ?_, fun _ hz => ha.off hz.2,
    fun z _ => (ha.price_χ z).mono (neg_nonpos.mpr hw0), fun _ _ _ _ => Price.zero, ?_⟩
  · rintro z ⟨hz, hz'⟩ y hy
    refine ⟨hΩ z hz hy, fun e => hz' (ha.wide _ e (mem_disc.mpr
      ((mem_disc.mp hy).sub_symm.mono hw)))⟩
  intro k z hz he
  have hit := (hit_scope.mp hz).2
  have f := h.focus hit
  obtain ⟨cl, u, hu, hu', r, hr, hx, hq⟩ := (id he)
  obtain ⟨m, hm, hm₁, hm₂⟩ := f.momentum _ hu hu'
  have cl' := b.close_mono cl (show (200:K) ≤ 500 by norm_num)
  have p : Point (axes i u) _ _ _ g z r (depth i) (gain i) :=
    ⟨b.axes_pocket cl' hu hu' ▸ b.fit cl',
      hg.hol hit, hg.close hit,
      fun j => (hg.deriv hit j).mono (by linarith only),
      hx, fun j hj => (hq j hj).price.mono
        (by linarith only [b.gain_le, b.toll_le]),
      b.gain_pos, b.gain_le.trans (b.toll_le.trans b.aperture_le),
      by linarith only [b.pitch_le, b.scale_le, b.radial_le, b.width_small],
      by linarith only [hr, b.radial_le, b.width_small]⟩
  have wave : Mic.Wave (l.phase k z.1) z.1 (l.fee k z.1) (axes i u) m := by
    refine ⟨?_, f.hol, hm⟩
    intro y hy
    have e := congrArg KC.abs (f.unit hy)
    rw [KC.abs_mul, ← starRingEnd_apply, KC.abs_conj, KC.abs_one] at e
    nlinarith only [e, KC.abs_nonneg (l.phase k z.1 y)]
  rw [multiplier, factor, ha.reciprocal he hu hu', ← KC.ofK_inv, mul_assoc KC.I,
    ← KC.ofK_mul]
  exact p.target wave (window _ ⟨hz.here, he⟩ k hit)
    (fun _ t => ⟨he, fun _ ht => t.near _ ht, funext t.mode⟩) rfl
    (f.price.mono (by linarith only)) hm₁ (hm₂.mono b.gain_le)

end Local.Legal

/-! ## Symmetry of devices -/

theorem Dilation.ne {p d} (h : Dilation i d p) : d ≠ 0 := by
  rcases h with rfl|rfl|⟨_, _, _, hd, _⟩
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact hd.ne_zero

end

section
open ZoomCalc Avg Lucid

variable [Zoom] {ι : Type} [Finite ι]

private def warp (φ : Rotate.Map) (t : K) (x : Clock ι × K → KC) : Clock ι × K → KC :=
  fun q => t • φ.scalar (x q)

private theorem warp_mode (φ : Rotate.Map) (t : K) (x : Clock ι × K → KC)
    (j : Clock ι) (u : K) :
    Clock.mode (warp φ t x) (sign φ.star j) u = t • φ.scalar (Clock.mode x j u) := by
  unfold Clock.mode warp
  rw [fourierCoeffZ_smul_k]
  simp only [Rotate.Map.scalar_apply, sign]
  cases φ.star
  · rfl
  · exact congrArg (t • ·) (conj_fourierCoeffZ _ _).symm

private theorem sign_int (b : Bool) {j : Clock ι} (hj : CartInt j) :
    CartInt (sign b j) := by
  cases b
  · exact hj
  · exact hj.neg

private theorem paint_warp [ClockTheory] (φ : Rotate.Map) (t : K)
    (x y : Clock ι → K → KC)
    {s s' : Set (Clock ι)} (hs : Clock.Bounded s) (hs' : Clock.Bounded s')
    (hx : Clock.LiftsSeq x) (hy : Clock.LiftsSeq y)
    (xs : Clock.Supported s x) (ys : Clock.Supported s' y)
    (h : ∀ k, CartInt k → ∀ u, y (sign φ.star k) u = t • φ.scalar (x k u)) :
    Clock.paint y = warp φ t (Clock.paint x) := by
  have xok := ClockTheory.band_paint hx hs xs
  have yok := ClockTheory.band_paint hy hs' ys
  apply ClockTheory.ext_mode yok.lifts yok.periodic
  · apply (LiftsOn.const t).smul
    exact xok.lifts.linear φ.scalar.toLinearMap
  · intro u θ k hk
    exact congrArg (t • φ.scalar ·) (xok.periodic u θ k hk)
  · intro j hj
    obtain ⟨k, hk, rfl⟩ : ∃ k, CartInt k ∧ j = sign φ.star k :=
      ⟨_, sign_int φ.star hj, by cases φ.star <;> simp [sign]⟩
    funext u
    rw [warp_mode, ClockTheory.mode_paint hx hs xs hk, ClockTheory.mode_paint hy hs' ys hj]
    exact h k hk u

variable [Request] [Design] [Forecast]
namespace Local

open OpticK (Phase)

/-- Extended constantly in a dummy argument. -/
private def ink (i : Issue) (l : Local ι) (a : Haze) (F : OP ι)
    (z : Phase 4) (k : Clock ι) (_ : K) : KC :=
  l.multiplier i a k z * Clock.mode F k z

variable {i : Issue} {l l' : Local ι} {a : Haze} {w w' : ℝ} {Ω Ω' : Port}

private theorem ink_support (h : l.Legal i w) {F} (hf : (l.scope i).Good Ω F)
    {z} (hz : z ∈ Ω) : Clock.Supported l.seen (ink i l a F z) := by
  intro k hk hn
  funext _
  rw [ink, Pi.zero_apply]
  by_cases e : k = 0
  · rw [e, h.multiplier_zero, Pi.zero_apply, zero_mul]
  · rw [hf.pass.vanish hz hk e (.inl hn), mul_zero]

private theorem ink_lifts [ClockTheory] (h : l.Legal i w) {F} (hf : (l.scope i).Good Ω F)
    (ha : a.Ready i) {z} (hz : z ∈ Ω) : Clock.LiftsSeq (ink i l a F z) := by
  obtain ⟨v, hv, _⟩ := hf.regular z hz
  have lift : Lifts (fun p : Clock ι × K => F (p.1, z)) :=
    hv.comp (LiftsOn.id.fst.pair (LiftsOn.const z)) (fun _ _ => mem_disc_self)
  exact ((h.multiplier_lifts ha).comp
    (LiftsOn.id.fst.pair (LiftsOn.const z)) (fun _ hx => hx)).mul
    (ClockTheory.lifts_mode_seq lift)

namespace Rotation
variable {φ : Rotate.Map} {U : Set K4} {d : K}

theorem multiplier_covariant
    (hr : l.Rotation l' φ U) (ha : a.Ready i) (haz : ∃ t b, φ.iso = .az t b)
    {z : Phase 4} (hu : z.1 ∈ U) (hd : Dilation i d z.2) {k}
    (hk : l.Hit k z.1) (hk' : l'.Hit (sign φ.star k) (φ.iso.pos z.1)) :
    l'.multiplier i a (sign φ.star k) (φ.lift d z) =
      d⁻¹ • φ.scalar (l.multiplier i a k z) := by
  rw [multiplier, multiplier, factor, factor, (ha.covariance haz hd).2,
    show (φ.lift d z).1 = φ.iso.pos z.1 from rfl, hr hu hk hk']
  have hs : φ.scalar (a.s z) = a.s z := by
    rw [Rotate.Map.scalar_apply]
    cases φ.star
    · rfl
    · exact congrFun ha.real_s z
  simp only [map_mul, Rotate.Map.scalar_ofK, hs]
  rw [Rotate.Map.scalar_apply]
  cases φ.star <;> simp [sign, KC.smul_def] <;> ring

/-- Devices match under translation/rotation, dilation and
conjugation. This is exact on full profiles, not just in cores or on hits. -/
theorem deviceMatch [ClockTheory] {Y : Port}
    (hr : l.Rotation l' φ U) (h : l.Legal i w) (h' : l'.Legal i w') (ha : a.Ready i)
    (haz : ∃ t b, φ.iso = .az t b)
    (hy : Y ⊆ Ω) (hy' : Set.MapsTo (φ.lift d) Y Ω')
    (hu : ∀ z ∈ Y, z.1 ∈ U) (hd : ∀ z ∈ Y, Dilation i d z.2) :
    Rotate.DeviceMatch φ Y d false Ω Ω' (l.guard i Ω) (l'.guard i Ω')
      (l.device i a) (l'.device i a) where
  χ {z} hz := by
    refine (ha.covariance haz (hd z hz)).1.trans (Eq.symm ?_)
    rw [Rotate.Map.scalar_apply]
    cases φ.star
    · rfl
    · exact congrFun ha.real_χ z
  M {_} _ := (map_zero φ.mat).symm
  J {F F'} hf hf' hm := by
    intro θ θ' et z hz
    obtain rfl := Rotate.mirror_false.mp et
    rw [pow_one]
    have nz := (hd z hz).ne
    refine congrFun (paint_warp φ d (ink i l a F z)
      (ink i l' a F' (φ.lift d z))
      (ClockTheory.weight_bounded h.weight) (ClockTheory.weight_bounded h'.weight)
      (ink_lifts h hf.admit.good ha (hy hz)) (ink_lifts h' hf'.admit.good ha (hy' hz))
      (ink_support h hf.admit.good (hy hz)) (ink_support h' hf'.admit.good (hy' hz)) ?_) (θ', 0)
    intro k hk u
    have e : (fun p : Clock ι × K => F' (p.1, φ.lift d z)) =
        warp φ (d^2) (fun p => F (p.1, z)) := funext fun _ => hm rfl hz
    have eq : Clock.mode F' (sign φ.star k) (φ.lift d z) =
        d^2 • φ.scalar (Clock.mode F k z) := by
      have g := warp_mode φ (d^2) (fun p => F (p.1, z)) k u
      rw [← e] at g
      exact g
    rw [ink, ink, map_mul, eq]
    by_cases hv : Clock.mode F k z = 0
    · rw [hv, map_zero, smul_zero, mul_zero, mul_zero, smul_zero]
    by_cases hn : k = 0
    · have eb : sign φ.star k = 0 := by cases φ.star <;> simp [sign, hn]
      rw [eb, hn, h.multiplier_zero, h'.multiplier_zero, Pi.zero_apply, zero_mul, Pi.zero_apply,
        map_zero, zero_mul, smul_zero]
    have hv' : Clock.mode F' (sign φ.star k) (φ.lift d z) ≠ 0 :=
      eq.symm ▸ smul_ne_zero (pow_ne_zero _ nz) ((map_ne_zero φ.scalar).mpr hv)
    have hn' : sign φ.star k ≠ 0 := by cases φ.star <;> simp [sign, hn]
    have hit := spot (show (l.scope i).Good Ω F from hf.admit.good).pass (hy hz) hk hn hv
    have hit' := spot (show (l'.scope i).Good Ω' F' from hf'.admit.good).pass
      (hy' hz) (sign_int _ hk) hn' hv'
    rw [hr.multiplier_covariant ha haz (hu _ hz) (hd z hz) hit hit', smul_mul_assoc,
      mul_smul_comm, smul_smul, sq, inv_mul_cancel_left₀ nz]

end Rotation
end Local
end

/-! ## The transition local

Here is one instance of this construction, for pure G waves. It is
important that this same multiplier can be used throughout a change
of wave packet prescription, from a long-only family without extra
clocks to the whole apparatus. Hence we check also the switch criterion.
-/

open ZoomCalc Ultra Geo Lyre Head T.Glide

variable [Request] [Design] [Forecast] [E.Size] {m : Menu}

/-- Through reciprocal for the transition packet.
Defined on the entire mode space and in both worlds. -/
def period {R : Type} [Field R] [LinearOrder R]
    (b : Roll m R) (k : Mode m R) : R :=
  clipInv 1 (b.eye (score k))

variable [Zoom]

abbrev widthG (s : Skin m) := s.f * (db m * c 6)

/-- Local wave prescription. We use tones for both parts of a mode,
even when the leading momentum is determined by a hard tone. -/
def Glocal (s : Skin m) : Local (Fin (dim m)) where
  seen := s.plan.range
  lit k x := x ∈ s.plan.face k
  fee _ _ := widthG s
  per k _ := period s.b k
  phase k _ x := s.b.tone (score k) true x * s.b.tone (score k) false x

theorem period_neg (b : Roll m K) (k : Mode m K) :
    period b (-k) = -period b k := by
  have e : b.eye (score (-k)) = -b.eye (score k) := by
    simp only [show score (-k) = -(score k) from rfl,
      Roll.eye, Head.Score.horns_neg, Head.Score.pegs_neg, Head.Score.anchor_neg,
      Head.Score.mask_neg, Roll.pitchNormal_neg, Roll.pitchExc_neg]
    split
    · rw [Pi.neg_apply, mul_neg]
    split
    · rw [Pi.neg_apply, mul_neg]
    · rw [neg_mul]
  rw [period, period, clipInv, clipInv, e, neg_sq, neg_div]

theorem period_zero (b : Roll m K) : period b 0 = 0 := by
  have e := period_neg b 0
  rw [neg_zero] at e
  linarith only [e]

theorem Glocal.rotation {s t : Skin m} (h : t.b = s.b)
    (φ : Rotate.Map) (U : Set K4) : (Glocal s).Rotation (Glocal t) φ U := by
  intro k _ _ _ _
  change period t.b (sign φ.star k) = sign φ.star (period s.b k)
  rw [h]
  cases φ.star
  · rfl
  · exact period_neg _ _

theorem reads_period {b : Roll m K} {r : Hy (Roll m ℝ)} (h : b.Copy r)
    {k : Mode m K} {t : Hy (Mode m ℝ)} (ht : ∀ j, Keyed (k j) (t j)) :
    Reads (period b k) (period r t) := by
  have e := h.eye (Head.Score.key_readDial ht)
  exact e.div ((e.pow 2).max (Reads.one.pow 2))
    (ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right ..)))

omit [Request] [Design] [Forecast] [E.Size] in
/-- Snap to the clock lattice without ambiguity. -/
private theorem keyed_floor {x : K} {r : Hy ℝ} (hx : IntK x) (hr : Reads x r) :
    Keyed x (↑⌊r + 1 / 2⌋) := by
  obtain ⟨n, hn⟩ := hx
  have g := hr.add (Reads.one.div (Reads.ofNat 2) two_ne_zero)
  refine ⟨n, hn, ((hn.ev_lt g ?_).and (g.ev_lt (hn.add Reads.one) ?_)).mono ?_⟩
  · linarith
  · linarith
  · rintro _ ⟨l, u⟩
    exact congrArg _ (Int.floor_eq_iff.mpr ⟨l.le, u⟩).symm

theorem lifts_period {b : Roll m K} {r : Hy (Roll m ℝ)} (h : b.Copy r) :
    LiftsOn (period b) (Clock.lattice _) := by
  refine ⟨fun x => period r (fun j => ↑⌊x j + 1 / 2⌋), ?_⟩
  intro k hk t ht
  exact reads_period h (fun j => keyed_floor (hk ⟨j, ()⟩) (ht j))

section

open scoped BandPrice

omit [E.Size]
section
omit [Zoom]

theorem le_softFee {f : ℝ} (hf : 0 < f) (h : Hue m) :
    f * (db m * c 6) + 0.01 * (f * db m) ≤ Roll.softFee f h := by
  eprice [hf]

theorem softFee_pos {f : ℝ} (hf : 0 < f) (h : Hue m) : 0 < Roll.softFee f h :=
  lt_of_lt_of_le (by eprice [hf]) (le_softFee hf h)

end

theorem le_hardFee {f : ℝ} (hf : 0 < f) (r : Head.Score m K) :
    f * (db m * c 6) + 0.01 * (f * db m) ≤ Roll.hardFee f r := by
  unfold Roll.hardFee
  split <;> eprice [hf]

omit [Request] [Design] [Forecast] in
private theorem clip_eq {x : K} {p : ℝ} (h : Low (-p) x) (hp : 0 < p) :
    clipInv 1 x = x⁻¹ := by
  apply clipInv_of_le
  by_contra! hlt
  exact (h.of_abs_le hlt.le) (Price.one.high (neg_neg_of_pos hp))

theorem eye_low {b : Roll m K} {r} {f : ℝ} (hf : 0 < f) (h : b.Seen f r) :
    Low (-(f * (db m * c 6) + 0.01 * (f * db m))) (b.eye r) :=
  if hr : r.pegs.Nonempty then
    (h.hard hr).low.mono (neg_le_neg (le_hardFee hf r))
  else (h.soft (Finset.not_nonempty_iff_eq_empty.mp hr)).1.mono
    (neg_le_neg (le_softFee hf r.anchor))

private def slot (b : Roll m K) (h : Hue m) :=
  b.turn * b.soft h * b.pitch^2

private theorem slot_price {b : Roll m K} {f : ℝ} (r : b.Register f) (h : Hue m) :
    ExactPrice (-Roll.softFee f h) (slot b h) := by
  have turn : ExactPrice 0 b.turn := by
    rw [r.turn]
    simpa only [map_mul, map_ofNat, K.pi] using ExactPrice.real (c := 2 * Real.pi) (by positivity)
  rw [slot, r.soft, r.pitch, sq]
  convert (turn.mul (ExactPrice.mon _)).mul ((ExactPrice.mon _).mul (ExactPrice.mon _)) using 1
  unfold Roll.softFee
  ring

end

omit [Request] [Design] [Forecast] [E.Size] in
private theorem low_int {x : K} (hx : IntK x) (hne : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases hne.lt_or_gt with h|h
  · rw [abs_of_neg h]
    linarith only [hx.add_one_le IntK.zero h]
  · rw [abs_of_pos h]
    linarith only [IntK.zero.add_one_le hx h]

/-- Sector behavior of the wave period. For use e.g. in
`Partial.multiply` of the tensor clause: the result is in K and
embeds directly into KC. -/
theorem period_alike {b : Roll m K} {f} (r : b.Register f) (k : Mode m K) :
    (∃ a, ∀ l, CartInt l → Cipher.Alike (score l) (score k) → period b l = a) ∨
    (∃ (a : K), ∃ h, h ∉ (score k).pegs ∧ ∀ l, CartInt l →
      Cipher.Alike (score l) (score k) → period b l = a / (score l).mask h) := by
  by_cases hk : (score k).pegs.Nonempty
  · refine .inl ⟨period b k, fun l _ hl => ?_⟩
    simp only [period, Roll.eye, hl.pitchNormal, hl.pitchExc, hl.horns, hl.pegs, ite_eq_left hk]
  · let h := (score k).anchor
    refine .inr ⟨(slot b h)⁻¹, h, fun e => hk ⟨_, e⟩, ?_⟩
    intro l il hl
    have hh : ¬(score k).horns.Nonempty :=
      fun ⟨_, e⟩ => hk ⟨_, (Finset.mem_filter.mp e).1⟩
    rw [period, Roll.eye, hl.horns, hl.pegs, ite_eq_right hh, ite_eq_right hk, hl.anchor]
    change clipInv 1 ((score l).mask h * slot b h) = _
    by_cases e : (score l).mask h = 0
    · rw [e, zero_mul, clipInv, zero_div, div_zero]
    · have i : IntK ((score l).mask h) := il ⟨dial m (.inl (h, .mask)), ()⟩
      have low := (low_int i e).mul (slot_price r h).low
      rw [zero_add] at low
      rw [clip_eq low (softFee_pos r.pos h), mul_inv_rev, div_eq_mul_inv]

namespace Glocal

variable {s : Skin m}

theorem has {k x} (hk : (Glocal s).Hit k x) : s.plan.Has k := ⟨hk.int, hk.seen⟩

omit [E.Size] in
theorem base_le (hf : 0 < s.f) : s.baseWidth ≤ widthG s := by
  eprice [hf]

theorem nearby (hf : 0 < s.f) (hi : s.Issued) {k x y}
    (hk : (Glocal s).Hit k x) (hy : y ∈ disc (widthG s) x) :
    (Glocal s).Hit k y :=
  ⟨hk.int, hk.ne, hk.seen, (hi.responds k (has hk)).face hk.lit
    (mem_disc.mpr ((mem_disc.mp hy).mono ((hi.width _ _).trans (base_le hf))))⟩

theorem switch (hf : 0 < s.f) (hi : s.Issued) {u U}
    (h : Skin.Upgrade u s U) : (Glocal s).Switch (Glocal u) where
  hit hk := ⟨hk.int, hk.ne, h.range hk.seen, h.face (has hk) hk.lit⟩
  phase _ := by unfold Glocal; dsimp only [Skin.b]; rw [h.roll]
  fee _ := by unfold Glocal; dsimp only [widthG]; rw [h.freq]
  per _ := by unfold Glocal; dsimp only [Skin.b]; rw [h.roll]
  blind _ hmiss _ hy hit := by
    apply hmiss (nearby hf hi hit (mem_disc.mpr ?_))
    change _ ∈ disc (widthG u) _ at hy
    rw [widthG, h.freq] at hy
    exact (mem_disc.mp hy).sub_symm

theorem exam (hf : 0 < s.f) (hi : s.Issued)
    (xi : ∀ k, s.plan.Has k → ∀ x ∈ s.plan.face k,
      s.xi (whistle k) x * star (s.xi (whistle k) x) = 1 ∧
      Hol (s.xi (whistle k)) (disc s.baseWidth x))
    {f} (h : s.plan.Fine f) : (Glocal s).Exam (Clock.mode f) where
  spectrum {k x} hk hn hv := by
    have seen : k ∈ s.plan.range :=
      by_contradiction fun hn => hv (congrFun (h.band.spectrum k hk hn) x)
    exact ⟨hk, hn, seen, by_contradiction fun hn => hv ((h.face k ⟨hk, seen⟩).eq_zero hn)⟩
  clear {k x} hk := by
    have breadth : s.breadth (score k) (whistle k) (Clock.mode f k) :=
      h.extra k hk.int hk.seen
    have hol : Hol (s.xi (whistle k)) (disc (widthG s) x) :=
      (xi k (has hk) x hk.lit).2.mono (fun _ hz =>
        mem_disc.mpr ((mem_disc.mp hz).mono (base_le hf)))
    refine (hol.mul ((breadth x hk.lit).mono ?_)).congr ?_
    · exact fun _ hz => mem_disc.mpr ((mem_disc.mp hz).mono
        ((hi.width _ _).trans (base_le hf)))
    intro y hy
    simp only [Skin.strip, star_mul, ← mul_assoc, (xi k (has hk) y (nearby hf hi hk hy).lit).1,
      one_mul]
    rw [← star_mul]; rfl

omit [E.Size] in
private theorem active_play (r : Head.Score m K) {h red} (hr : h ∈ r.active red) :
    (r h).play := by
  cases red
  · have ne : r.mask h ≠ 0 := by
      simpa only [Head.Score.masks, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show h ∈ r.masks from hr)
    unfold Row.play
    simp [show (r h).mask ≠ 0 from ne]
  · have yes := (Finset.mem_filter.mp (show h ∈ r.pegs from hr)).2
    unfold Row.play
    simp [show (r h).hard.play from yes]

theorem site {k x} (hk : (Glocal s).Hit k x) : x ∈ s.site := by
  have hl : s.Legal k := hk.seen
  obtain ⟨hx, _, hf⟩ := hk.lit
  suffices ∃ h, (score k h).play by
    obtain ⟨h, hh⟩ := this
    exact ⟨hx, h, hl.enjoys h hh, hf h hh⟩
  rcases (decide_eq_true_eq.mp hl.play) with ⟨h, hp⟩|⟨h, hp⟩
  · exact ⟨h, active_play _ (red := true) hp⟩
  · exact ⟨h, active_play _ (red := false) hp⟩

private theorem live
    (pad : ∀ h, s.enjoys h → ∀ x ∈ s.footprint h, Stave.Bright ((s.b.chart h).pad x))
    {k x} (hk : (Glocal s).Hit k x) (red) : s.b.Live (score k) red x := by
  intro h hh
  have play := active_play _ hh
  exact pad h ((show s.Legal k from hk.seen).enjoys h play) x (hk.lit.2.2 h play)

end Glocal

variable {i : Issue}

omit [E.Size] in
theorem close_area {x} (hx : x ∈ i.area) : close i 10 x := by
  have hw : 0 ≤ i.d.W := (mon_pos _).le
  have h : (1 : ℝ) ≤ c 42 := by eprice []
  have n : 1 ≤ c 42 := by exact_mod_cast h
  have hk : (1:K) ≤ c 42 := by exact_mod_cast n
  intro e he
  refine (hx.2 1 one_pos).trans ?_
  rw [map_one, Dial.Hdiam, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  have p : 0 < K.real e := by simpa only [map_zero] using K.real_strictMono he
  nlinarith only [hk, p]

namespace Glocal
variable [Camera] [Pen.Press] [Flute] [Heads] [ArcTheory]
open scoped Matrix

/-- Legality of pure transition waves from the roll certificate.
The shutter and pad assumptions are geometric only. -/
theorem legal {s : Skin i.menu} (hc : i.Credible)
    (hb : s.b = i.roll) (hf : s.f = i.y.f)
    (hi : s.Issued) (ha : s.shutter ⊆ i.area)
    (pad : ∀ h, s.enjoys h → ∀ x ∈ s.footprint h, Stave.Bright ((s.b.chart h).pad x)) :
    (Glocal s).Legal i s.cost where
  weight := hi.entropy
  lifts := by
    have copy : s.b.Copy i.concert.punch := by rw [hb]; exact hc.receipt.copy
    exact (lifts_period copy).comp LiftsOn.id.fst (fun _ hx => hx)
  dc := funext fun _ => period_zero s.b
  focus {k x} hk := by
    have hp := hc.ready.f_pos
    change 0 < i.y.f at hp
    have hp' : 0 < s.f := hf.symm ▸ hp
    have well : s.b.Well s.f i.ann := by
      rw [hf, hb]; exact hc.receipt.well
    have hl : s.Legal k := hk.seen
    have tone := well.bite.tone _ hl.range
    have hol red : HolAt (s.b.tone (score k) red) x :=
      ⟨_, (tone red).live_width x (live pad hk red)⟩
    have see := well.seen _ hl.range hl.play
    have low := eye_low hp' see
    have per : (Glocal s).per k x = (s.b.eye (score k))⁻¹ :=
      clip_eq low (by eprice [hp'])
    refine ⟨close_area (ha hk.lit.1), ?_, ?_, ?_, (hol true).mul (hol false), ?_⟩
    · change 2.15 * depth i ≤ widthG s
      rw [widthG, hf]; eprice [hp]
    · rw [per, depth, ← hf]
      simpa only [neg_neg] using! low.inv
    · intro y hy
      have u red := (tone red).live_unit y (live pad (nearby hp' hi hk hy) red)
      dsimp only [Glocal]
      rw [mul_comm, star_mul, mul_assoc, ← mul_assoc (s.b.tone _ false _), u, one_mul, u]
    · intro u hu eu
      have fr : s.b.Frame s.f x (axes i u) := by
        have e : axes i u = s.b.meridian i.ann u := by
          have t : s.b.pitch = i.d.pi := hb.symm ▸ hc.receipt.pitch
          rw [Roll.meridian, t]; rfl
        rw [e, ← eu]
        exact well.frame u hu
      rw [per]
      obtain ⟨p₀, p₁⟩ := see.face x _ (live pad hk _) (live pad hk _) fr
      refine ⟨_, ?_, p₀, p₁.mono ?_⟩
      · intro v
        have d red := (tone red).live_diff x (live pad hk red) (axes i u *ᵥ v)
        dsimp only [Glocal]
        rw [((hol true).hasDifZ _ |>.mul ((hol false).hasDifZ _)).difZ, d, d,
          Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Roll.total,
          add_dotProduct, KC.ofK_add]
        ring
      · rw [hf]; eprice [hp]

end Glocal

/-! ## Accommodating shifts of many widths -/

variable [ArcTheory] {s : Skin i.menu}

section
omit [E.Size]

private theorem shift_small (hl : Light i) (hf : s.f = i.y.f)
    {x} {y : MF} (h : s.Shift x y) :
    HolAt y x ∧ Price (1000 * pitch i) (y x) ∧
    ∀ j, Price (-0.001 * depth i) (difZ y x (Pi.single j 1)) := by
  have hc : depth i ≤ s.cost := by
    rw [Skin.cost, hf]; eprice [i.y.pos]
  have hp : pitch i ≤ s.cost :=
    hl.pitch_le.trans (hl.scale_le.trans (hl.radial_le.trans (hl.width_le.trans hc)))
  have pv (j : Fin 4) : Price 0 (Pi.single j 1 : K4) := by
    intro t
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  induction h with
  | @localZero y h =>
    obtain ⟨r, hr⟩ := h
    change ∀ ⦃z⦄, z ∈ disc r x → y z = 0 at hr
    have hh : Hol y (disc r x) := (Hol.const 0).congr fun _ hz => (hr hz).symm
    rw [hr mem_disc_self]
    exact ⟨⟨_, hh⟩, Price.zero, fun j =>
      (hh.price_difZ_disc (p := r) (fun _ hz => (hr hz).symm ▸ Price.zero)
        mem_disc_self (pv j)).mono (by linarith only [hl.depth_pos])⟩
  | shock w hw hh hg =>
    have p : 1000 * pitch i ≤ 10 * w := by linarith only [hw, hp, hl.pitch_pos]
    exact ⟨⟨_, hh⟩, (hg _ mem_disc_self).mono p, fun j =>
      (hh.price_difZ_disc hg mem_disc_self (pv j)).mono
        (by linarith only [hc, hw, hl.depth_pos])⟩
  | @add y z _ _ a b =>
    refine ⟨a.1.add b.1, a.2.1.add b.2.1, fun j => ?_⟩
    change Price _ (difZ (fun x => y x + z x) x _)
    rw [((a.1.hasDifZ _).add (b.1.hasDifZ _)).difZ]
    exact (a.2.2 j).add (b.2.2 j)

theorem Light.aligned {x} {g : MF}
    (hl : Light i) (hf : s.f = i.y.f) (hx : close i 10 x)
    (h : s.Shift x (g - Lyre.nominal i.ann)) :
    HolAt g x ∧ Price (1000 * pitch i) (g x - Lyre.nominal i.ann x) ∧
    ∀ j, Price (-0.001 * depth i) (difZ g x (Pi.single j 1)) := by
  obtain ⟨a, b, c⟩ := shift_small hl hf h
  obtain ⟨n, d⟩ := hl.nominal (hl.close_mono hx (by norm_num))
  refine ⟨?_, b, fun j => ?_⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using a.add n
  · have e := ((a.hasDifZ (Pi.single j 1)).add (n.hasDifZ _)).difZ
    simp only [Pi.sub_apply, sub_add_cancel] at e
    rw [e]
    exact (c j).add (d j)

theorem Local.Legal.alignment {ι : Type} [Finite ι] {l : Local ι} {w g}
    (h : l.Legal i w) (hl : Light i) (hf : s.f = i.y.f)
    (hs : ∀ k x, l.Hit k x → s.Shift x (g - nominal i.ann)) :
    l.Alignment i g where
  hol hk := (hl.aligned hf (h.focus hk).close (hs _ _ hk)).1
  close hk := (hl.aligned hf (h.focus hk).close (hs _ _ hk)).2.1
  deriv hk := (hl.aligned hf (h.focus hk).close (hs _ _ hk)).2.2

end

theorem Glocal.alignment {w g}
    (h : (Glocal s).Legal i w) (hl : Light i) (hf : s.f = i.y.f)
    (hg : s.Weather i.ann g) :
    (Glocal s).Alignment i g :=
  h.alignment hl hf fun _ _ hk => hg.shift (site hk)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic
