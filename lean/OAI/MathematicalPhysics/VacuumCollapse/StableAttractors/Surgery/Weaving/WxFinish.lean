module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.WxPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.TrainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Output of the WKB iteration

Finite-order conclusion: `weaves`.
Two uses of interpolation:
* `Start.score`: target song is negligible, by unsampling with interpolation
  in an all-space cutoff.
* `Trial.F_inner`: physical residual has full symbol accuracy at fast cost,
  from accuracy in values and a coarse symbol bound.
Thus we avoid needing an extrinsic estimate of high eikonal-residual derivatives
from the seed data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Dominance Price

open Set Filter
open scoped Topology

open Cyl ER Robust.Train

open Loom

/-! ### Unsampling

On a thick collar we have to deduce accuracy at **all** phases from exact
solution at the sampled phase. The following observation is useful. Nearby
in a closed tile, one can reach a prescribed angle by moving in label space
a bounded multiple of the wavelength (even one-sided).
-/

lemma aim {k : ℝ} {f : X 4 → ℝ} {lo hi y : X 4} (hk : 0 < k) (hy : y ∈ Icc lo hi)
    (i : Fin 4) (hw : 20*k⁻¹ ≤ hi i - lo i)
    (hf : ∀ y ∈ Icc lo hi, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ 0.5) (z : ℝ) :
    ∃ u ∈ Icc lo hi, ‖u - y‖ ≤ 20*k⁻¹ ∧ ∃ m : ℤ, k*(f u + u i) = z + m • τ := by
  let r := 20*k⁻¹
  have hr : 0 < r := by unfold r; positivity
  change r ≤ _ at hw
  let s := Icc lo hi ∩ Metric.closedBall y r
  let p := min (y i) (hi i - r)
  have hp : lo i ≤ p ∧ p ≤ y i ∧ y i ≤ p+r ∧ p+r ≤ hi i := by
    unfold p; price only [show lo i ≤ y i from hy.1 i, show y i ≤ hi i from hy.2 i, hw, hr]
  let Y (t : ℝ) := Function.update y i t
  have norm (a b : ℝ) : ‖Y a - Y b‖ ≤ |a-b| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    by_cases h : j = i <;> simp [Y, h]
  have mem {t} (ht : t ∈ Icc p (p+r)) : Y t ∈ s := by
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
    · by_cases h : j = i <;> simp [Y, h, hy.1 j, hp.1.trans ht.1]
    · by_cases h : j = i <;> simp [Y, h, hy.2 j, ht.2.trans hp.2.2.2]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h : |t-y i| ≤ r := by price only [hp, ht]
      simpa [Y] using (norm t (y i)).trans h
  have ha : Y p ∈ s := mem (left_mem_Icc.mpr (le_add_of_nonneg_right hr.le))
  have hb : Y (p+r) ∈ s := mem (right_mem_Icc.mpr (le_add_of_nonneg_right hr.le))
  have cv : Convex ℝ (Icc lo hi) := convex_Icc _ _
  have conn := (cv.inter (convex_closedBall y r)).isPreconnected
  let g (y : X 4) := k * (f y + y i)
  have hc : ContinuousOn g s := fun x hx =>
    (continuousAt_const.mul ((hf x hx.1).1.continuousAt.add
        (continuous_apply i).continuousAt)).continuousWithinAt
  have period_pos : 0 < τ := by unfold τ; positivity
  obtain ⟨m, ⟨ma, mb⟩, _⟩ := existsUnique_add_zsmul_mem_Ico period_pos z (g (Y p))
  have ge : g (Y p) + τ ≤ g (Y (p+r)) := by
    have h := cv.norm_image_sub_le_of_norm_fderiv_le (fun x hx => (hf x hx).1)
      (fun x hx => (hf x hx).2) hb.1 ha.1
    have hn := norm p (p+r)
    have he : 0.5*r ≤ (f (Y (p+r)) + Y (p+r) i) - (f (Y p) + Y p i) := by
      rw [show Y (p+r) i = p+r by simp [Y], show Y p i = p by simp [Y]]
      price +defeq only [h, hn, hr]
    have eq : k*r=20 := by unfold r; field_simp
    unfold g τ
    price only [eq, mul_le_mul_of_nonneg_left he hk.le, Real.pi_le_four]
  obtain ⟨u, hu, e⟩ := conn.intermediate_value ha hb hc ⟨ma, mb.le.trans ge⟩
  exact ⟨u, hu.1, by rw [← dist_eq_norm]; exact hu.2, m, e⟩

namespace Loom

/-- Further localization of target song to seed collar (unchanged up to the rim
and even slightly beyond, to radii `Mid`). -/
def sample (l : Loom) (k : ℝ) (c : Cloth) (z : X 4 × ℝ) :=
  l.trim 0.15 z.1 • l.band z.1 • l.song k c z

variable {l : Loom} {x : X 4}

lemma Board.trim_dark (h : l.Board) {a} (ha : -1 ≤ a)
    (hx : l.spot (a+0.05) < rad x) : l.trim a =ᶠ[𝓝 x] 0 :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy =>
    h.trim_off ha hy.le

lemma Board.band_ring (h : l.Board) (hx : rad x ≤ l.spot 0.25) (hb : l.band x ≠ 0) :
    x ∈ l.ring := by
  have : ¬ rad x ≤ l.spot (-0.25) := fun e => hb (h.rise_zero e)
  unfold spot at *
  change |rad x - l.R| ≤ 0.30*l.d
  price only [hx, this, h.dpos]

lemma Board.sample_off (h : l.Board) (hx : x ∉ l.ring) (k c z) : l.sample k c (x, z) = 0 := by
  by_cases hb : l.band x = 0
  · simp [sample, hb]
  have hy : ¬ rad x ≤ l.spot 0.25 := fun hy => hx (h.band_ring hy hb)
  have : l.spot (0.15+0.05) ≤ rad x := by unfold spot at *; price only [hy, h.dpos]
  simp [sample, h.trim_off (by norm_num) this]

lemma sample_echo {k c} (a : l.Standard) (h : l.Neat c) (x z m) :
    l.sample k c (l.echo m x, z) = l.sample k c (x, z) := by
  have e : l.song k c (l.echo m x, z) = _ := congrFun (periodic_echo (h.song_per a k) m x) z
  simp only [Function.curry] at e
  simp only [sample, trim, band, rise, rad_echo, e]

end Loom

variable {K : Scale} {l : ℋ Loom} {c s : ℋ Cloth}
  {t : ℋ Tube} {x : ℋ (X 4)} {z : ℋ ℝ}

lemma half {E : Type} [NormedAddCommGroup E] {u : ℋ E} (h : K.g.Dom u (small K)) :
    Ev (‖u‖ ≤ 0.5) := by
  unfold small at h
  have : Ev (‖u‖ ≤ ‖(0.5:ℝ)‖) := by dominance only [h]
  simpa only [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5)] using this

namespace Bundle

variable (h : Bundle l K c)
include h

lemma wave_eq (hx : Here l t x) : Ev (l.emit K.val c =ᶠ[𝓝 x] (c.packet t).wave K.val 0) := by
  evt [h.neat, h.std, hx.tile, hx.image] with h a ht hx
  exact h.emit_tile a.toBoard ht hx _

lemma safe_emit (hx : Here l t x) : Ev (Temporal (tensor (l.emit K.val c) x)) := by
  evt [h.wave_eq hx, (h.safe_wave hx 0).temporal] with e h
  simpa [tensor, e.self_of_nhds] using h

lemma shifted (hx : Here l t x) :
    Ev (∀ δ, (l.frozen (l.emit K.val c)).F ((c.packet t).wave K.val δ) x =
      l.song K.val c (x, K.val*c.φ t x+δ) +
        (K.val * Loom.stem c t x) • l.fringe K.val c t (x, K.val*c.φ t x+δ)) := by
  refine Ev.forall_iff.mpr fun δ => ?_
  evt [h.std, h.neat, hx.tile, hx.image, (h.b _ (h.on hx)).cat 2, (h.phi hx).cat 2,
    (h.fast (x, K.val*c.φ t x+δ) hx).cat 2, (h.admiss (h.on hx)).temporal,
    (h.safe_wave hx δ).temporal] with a h ht hx hb hp hv ha hc
  exact h.shifted a ht hx K.pos δ hb hp hv ha hc

lemma sampled (hx : Here l t x) :
    Ev (l.law.F (l.emit K.val c) x = l.song K.val c (x, K.val*c.φ t x) +
      (K.val * Loom.stem c t x) • l.fringe K.val c t (x, K.val*c.φ t x)) := by
  evt [h.wave_eq hx, h.shifted hx] with e hs
  refine (Frozen.F_congr_at e rfl).trans ?_
  rw [hs 0, add_zero]

lemma reach {y : ℋ (X 4)} (hy : There l t y) (z : ℋ ℝ) :
    Ev (∃ u ∈ t.box, ‖u-y‖ ≤ 20*K.val⁻¹ ∧
        ∃ m : ℤ, K.val*c.φ t (t.param u) = z + m • τ) := by
  let f : ℋ ScalF := (c.φ t - t.lab 0) ∘ t.param
  have hf : Ev (∀ v ∈ t.box, DifferentiableAt ℝ f v ∧ ‖fderiv ℝ f v‖ ≤ 0.5) := by
    refine Ev.forall_imp.mpr fun v hv => ?_
    have hv' : There l t v := ⟨hy.tile, hv⟩
    have e : OK K f v (small K) := (OK.compose (h.param' hv').drift (h.phase hv'.here) :)
    refine e.diff.and ?_
    exact half e.deriv.val
  have hp : Ev (0 < l.H) := h.std.mono (·.Hpos)
  have hw : Ev (20*K.val⁻¹ ≤ l.H⁻¹) := by dominance only [h.Hdom, hp]
  evt [hy.box, h.tile hy.tile, hw, hf] with hy h hw hf
  obtain ⟨u, hu, d, m, e⟩ := aim K.pos hy ((0 : Fin 3).succ) (hw.trans (h.wide _)) hf z
  refine ⟨u, hu, d, m, ?_⟩
  simpa [f, Tube.lab, h.left hu] using e

end Bundle

namespace Start

variable (h : Start l K s)
include h

lemma eik_ring (hx : Here l t x) (hr : Ev (x ∈ l.ring)) (p : ℝ) :
    K.g.Dom (stem s t x) (K.val ^ p) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-p)
  refine Gauge.Dom.of_le ?_
  evt [h.seed n, hx.tile, hx.image, hr] with h ht hx hr
  refine (h.eik _ ht _ ⟨hr, hx⟩).trans (le_trans ?_ (le_abs_self _))
  rw [← Real.rpow_natCast, ← Real.rpow_neg K.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only [hn])

lemma song_small (hx : Here l t x) (hr : Ev (x ∈ l.ring)) (p : ℝ) :
    K.g.Dom (l.song K.val s (x, K.val*s.φ t x)) (K.val ^ p) := by
  let y : ℋ (X 4 × ℝ) := (x, K.val*s.φ t x)
  have hd : K.g.Dom (-((K.val * stem s t x) • l.fringe K.val s t y)) (K.val ^ p) := by
    dominance only [h.eik_ring hx hr (p-1), (h.fringe y hx).val]
  apply hd.congr
  unfold y
  evt [h.sampled hx, h.seed 0, hr] with e h hr
  rw [h.exact x hr] at e
  exact (eq_neg_of_add_eq_zero_left e.symm).symm

lemma sampled_small (hx : Here l t x) (p : ℝ) :
    K.g.Dom (l.sample K.val s (x, K.val*s.φ t x)) (K.val ^ p) := by
  by_cases hr : Ev (x ∈ l.ring)
  · unfold Loom.sample; dsimp
    dominance only [h.song_small hx hr p, (h.trim (h.on hx) 0.15).val, (h.band (h.on hx)).val]
  · apply Gauge.Dom.zero.congr
    evt [Ev.not_iff.mpr hr, h.std] with hr a
    exact (a.sample_off hr _ _ _).symm

lemma sample_dark (hx : Ev (x ∉ l.lit)) (z : ℋ ℝ) :
    Ev (l.sample K.val s (x, z) = 0) := by
  evt [hx, h.std, h.seed 0] with hx a h
  by_cases hr : x ∈ l.ring
  · unfold Loom.sample
    rw [song_default hx, ← a.F_emit_dark (k := K.val) hx, h.exact x hr, smul_zero, smul_zero]
  · exact a.sample_off hr _ _ _

abbrev Score (l : ℋ Loom) (K : Scale) (s : ℋ Cloth) (p : ℝ) :=
  ∀ z : ℋ (X 4 × ℝ), OK K (l.sample K.val s) z (K.val ^ p)

lemma initial : Score l K s 0 := by
  intro y
  simp only [Real.rpow_zero]
  by_cases hx : Inside l y.1
  · exact ((h.trim hx.on 0.15).pullL.smulL
      ((h.band hx.on).pullL.smulL (h.song y hx))).mono (small_dom K)
  · apply OK.zero.congr
    evt [Ev.not_iff.mpr hx, h.std] with hx a
    have hy : l.spot (0.15+0.05) < rad y.1 := by unfold spot; price only [hx, a.dpos]
    filter_upwards [continuous_fst.continuousAt.eventually
      (a.trim_dark (by norm_num) hy)] with z hz
    simp [sample, hz]

lemma gain_box {p : ℝ} (hs : Score l K s p) {y : ℋ (X 4)} (hy : There l t y) (z : ℋ ℝ) :
    K.g.Dom (l.sample K.val s (t.param y, z)) (K.val ^ (p-1)) := by
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (h.reach hy z)
  have huu : There l t u := ⟨hy.tile, hu.mono fun h => h.1⟩
  let f : ℋ TenF := fun v => l.sample K.val s (t.param v, z)
  have a : K.g.Dom (f u) (K.val ^ (p-1)) := by
    refine (h.sampled_small huu.here (p-1)).congr ?_
    unfold f
    evt [hu, h.neat] with hu h
    obtain ⟨m, e⟩ := hu.2.2
    rw [e]
    have p' : Function.Periodic (fun w => l.sample K.val s (t.param u, w)) τ := by
      intro w; simp only [sample, h.song_loops _ _]
    exact p'.zsmul m z
  have d : K.g.Dom (f u - f y) (K.val ^ p * ‖u-y‖) := by
    refine Gauge.dom_segment fun v hv => ?_
    have hv' : There l t v := by
      refine ⟨hy.tile, ?_⟩
      evt [hy.box, huu.box, hv] with hy hu hv
      exact (convex_Icc t.lo t.hi).segment_subset hy hu hv
    have e : OK K f v (K.val ^ p) := OK.compose ((h.param' hv').drift.prodMk (.const z)) (hs _)
    exact ⟨e.diff, fun i => (e.pd i).val⟩
  have r := hu.mono fun h => h.2.1
  change K.g.Dom (f y) _
  dominance only [a, d, r]

lemma gain {p : ℝ} (hs : Score l K s p) (z : ℋ ℝ) :
    K.g.Dom (l.sample K.val s (x, z)) (K.val ^ (p-1)) := by
  rcases lit_case l x with hx | ⟨t, m, hx⟩
  · exact Gauge.Dom.zero.congr ((h.sample_dark hx z).mono (·.symm))
  · apply (h.gain_box hs (h.there hx) z).congr
    evt [h.tile hx.tile, hx.image, h.std, h.neat] with ht hx a h
    have e : _ = l.echo m x := (ht.right _ hx).self_of_nhds
    simp only [Function.comp_apply] at e
    rw [e, sample_echo a h]

lemma step {p : ℝ} (hs : Score l K s p) : Score l K s (p-1) := by
  intro y
  exact Gauge.renew_box (fun _ => by evt []; exact one_ne_zero)
    ⟨1, fun z _ => (hs z).mono (by dominance)⟩
    fun z _ => h.gain hs z.2

/-- The collar target is negligible (all its derivatives, at all angles). -/
lemma score (p : ℝ) : Score l K s p := by
  have hs (n : ℕ) : Score l K s (-↑n) := by
    induction n with
    | zero => simpa using h.initial
    | succ n ih =>
      rw [show -(n.succ:ℝ) = -(n:ℝ)-1 by push_cast; ring]
      exact h.step ih
  obtain ⟨n, hn⟩ := exists_nat_gt (-p)
  exact fun y => (hs n y).mono (by dominance)

end Start

/-! ### Fast bounds -/

abbrev Swift (K : Scale) (f : ℋ TenF) (x : ℋ (X 4)) (w : ℋ ℝ) :=
  K.g.Sym ⊤ f x (fun _ => K.val) w

variable {f : ℋ TenF} {w : ℋ ℝ}

lemma OK.swift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℋ (X 4 → E)}
    (h : OK K p x w) : K.g.Sym ⊤ p x (fun _ => K.val) w :=
  h.cost fun _ => by dominance

lemma Swift.echo (hp : Ev (Periodic f l.L)) (m : ℋ ℤ) (h : Swift K f (l.echo m x) w) :
    Swift K f x w := by
  refine (h.comp (f := l.echo m) (Gauge.Fits.id.add (.const _))).congr ?_
  evt [hp]; exact .of_forall fun _ => (periodic_echo hp m _).symm

lemma OK.osc {p : ℋ ScalF} (hp : OK K p x 1) {v : ℋ Field.Air}
    (hv : OK K v (x, K.val*p x) w) :
    Swift K (fun y => v (y, K.val*p y)) x w := by
  have h : K.g.Drift ⊤ (fun y => K.val*p y) x (fun _ => K.val) 1 := by
    have h := (OK.const (v := K.val) (.refl)).mulR hp
    refine ⟨h.uc, fun w hw _ _ => ?_⟩
    refine (h.bounds w).trans ?_
    simp only [List.map_const', List.prod_replicate, one_mul]
    have : 1 ≤ (w.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hw
    dominance
  exact Gauge.Sym.comp (f := fun y => (y, K.val*p y)) hv
    (((Gauge.Drift.id.cost fun _ => by dominance).prodMk h).fits_one)

namespace Bundle

variable (h : Bundle l K c)
include h

lemma emit_dark (hx : Ev (x ∉ l.lit)) : Ev (l.emit K.val c =ᶠ[𝓝 x] c.b) := by
  evt [h.std, hx] with h hx
  exact l.emit_dark h.toBoard hx _ _

lemma emit_hem (hx : Here l t x) (hh : Ev (l.hem t x)) : Ev (l.emit K.val c =ᶠ[𝓝 x] c.b) := by
  evt [h.wave_eq hx, h.neat, hx.tile, hx.image, hh] with e h ht hx hh
  refine e.trans ?_
  filter_upwards [h.dark _ ht _ hx hh] with y hy
  simp [Packet.wave, Cloth.packet, hy]

lemma periodic : Ev (Periodic (l.emit K.val c) l.L) := by
  evt [h.neat, h.std] with h a
  exact h.emit_per a.toBoard _

lemma F_per : Ev (Periodic (l.law.F (l.emit K.val c)) l.L) := by
  evt [h.periodic, h.std] with h a; exact a.F_per h

lemma osc (x : ℋ (X 4)) :
    Swift K (l.emit K.val c - c.b) x (K.val⁻¹ * small K) := by
  rcases lit_case l x with hx | ⟨t, m, hx⟩
  · refine Gauge.Sym.zero.congr ?_
    evt [h.emit_dark hx] with h
    exact h.mono fun y hy => sub_eq_zero.mpr hy
  have hp : Ev (Periodic (l.emit K.val c - c.b) l.L) := by
    evt [h.periodic, h.neat] with hp h
    intro x; simp [hp x, h.periodic x]
  refine Swift.echo hp m (((Gauge.Sym.const (.refl)).smul ((h.phi hx).osc (h.fast _ hx))).congr ?_)
  evt [h.wave_eq hx] with h
  filter_upwards [h] with y hy
  simp [hy, Packet.wave, Cloth.packet]

lemma high (hx : On l x) : Swift K (l.emit K.val c) x 1 := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    Gauge.Sym.add ((h.osc x).mono (t := 1) (by unfold small; dominance)) (h.b x hx).swift

lemma coarse_dark (hx : Inside l x) (he : Ev (l.emit K.val c =ᶠ[𝓝 x] c.b)) :
    Swift K (l.law.F (l.emit K.val c)) x K.val := by
  refine (((h.force hx).mono (by unfold small; dominance)).swift).congr ?_
  evt [he, h.std] with he h
  exact he.eventually_nhds.mono fun _ e => h.F_emit e

lemma coarse_tile (hx : Here l t x) :
    Swift K (l.law.F (l.emit K.val c)) x K.val := by
  by_cases hh : Ev (l.hem t x)
  · exact h.coarse_dark (h.inside hx) (h.emit_hem hx hh)
  have hs := (h.phi hx).osc (h.song_tile _ hx)
  have hw := ((OK.const (v := K.val) .refl).mul (h.stem hx)).swift.smul
    ((h.phi hx).osc (h.fringe _ hx))
  refine ((hs.mono (t := K.val) (by unfold small; dominance)).add
    (hw.mono (by unfold small; dominance))).congr ?_
  have he : Ev (∀ y ∈ t.image, l.law.F (l.emit K.val c) y =
      l.song K.val c (y, K.val*c.φ t y) + (K.val*Loom.stem c t y) •
      l.fringe K.val c t (y, K.val*c.φ t y)) :=
    Ev.forall_imp.mpr fun _ hy => h.sampled ⟨hx.tile, hy⟩
  evt [he, h.std, hx.tile, hx.image, Ev.not_iff.mpr hh] with he a ht hx hh
  exact (a.inside ht hx hh).mono he

lemma coarse (hx : Inside l x) :
    Swift K (l.law.F (l.emit K.val c)) x K.val := by
  rcases lit_case l x with hd | ⟨_, m, hx⟩
  · exact h.coarse_dark hx (h.emit_dark hd)
  · exact Swift.echo h.F_per m (h.coarse_tile hx)

end Bundle

/-! ### Fine estimate for the physical residual -/

abbrev Mid (l : ℋ Loom) (x : ℋ (X 4)) := Ev (rad x ≤ l.spot 0.1)
abbrev Inner (l : ℋ Loom) (x : ℋ (X 4)) := Ev (x ∈ tube l.R)

lemma Loom.Board.trim_one {l : Loom} (h : l.Board) {x a} (hx : rad x < l.spot a) :
    l.trim a =ᶠ[𝓝 x] fun _ => 1 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => h.trim_on hy.le

namespace Trial

variable {p : ℝ} (h : Trial l K s c (K.val ^ p))
include h

lemma inside_mid (hx : Mid l x) : Inside l x := by
  evt [h.std, hx] with a hx; unfold spot at hx; price only [hx, a.dpos]

lemma mid (hx : Inner l x) : Mid l x := by
  evt [h.std, hx] with a hx
  change rad x ≤ l.R at hx
  unfold spot; price only [hx, a.dpos]

lemma song_mid (z : ℋ (X 4 × ℝ)) (hx : Mid l z.1) :
    OK K (l.song K.val c) z (K.val ^ p) := by
  refine ((h.error z).add (h.initial.score p z)).congr ?_
  evt [hx, h.std] with hx a
  have hy : rad z.1 < l.spot 0.15 := by unfold spot at *; price only [hx, a.dpos]
  filter_upwards [continuous_fst.continuousAt.eventually (a.trim_one hy)] with y hy
  simp [Loom.error, Loom.sample, hy]

lemma stem_mid (hx : Here l t x) (hr : Mid l x) : K.g.Dom (stem c t x) (K.val ^ p) := by
  have he : K.g.Dom (l.band x * stem s t x) (K.val ^ p) := by
    by_cases hb : Ev (l.band x = 0)
    · apply Gauge.Dom.zero.congr; evt [hb]; simp [hb]
    have hy : Ev (x ∈ l.ring) := by
      evt [hr, h.std, Ev.not_iff.mpr hb] with hr a hb
      exact a.band_ring (by unfold spot at *; price only [hr, a.dpos]) hb
    dominance only [(h.band (h.on hx)).val, h.initial.eik_ring hx hy p]
  simpa only [Loom.split, sub_add_cancel] using (h.split hx).val.add he

lemma F_tile (hx : Here l t x) (hr : Mid l x) :
    K.g.Dom (l.law.F (l.emit K.val c) x) (K.val ^ (p+1)) := by
  refine Gauge.Dom.congr ?_ ((h.sampled hx).mono (·.symm))
  dominance only [(h.song_mid (x, K.val*c.φ t x) hr).val,
    h.stem_mid hx hr, (h.fringe (x, K.val*c.φ t x) hx).val]

lemma F_mid (hr : Mid l x) :
    K.g.Dom (l.law.F (l.emit K.val c) x) (K.val ^ (p+1)) := by
  rcases lit_case l x with hd | ⟨_, m, hx⟩
  · refine ((h.song_mid (x, 0) hr).val.trans (by dominance)).congr ?_
    evt [hd, h.std] with hd a
    rw [song_default hd, a.F_emit_dark hd]
  · have hy : Mid l (l.echo m x) := by evt [hr]; rwa [Loom.rad_echo]
    exact (h.F_tile hx hy).congr (h.F_per.mono fun h => periodic_echo h _ _)

lemma F_inner (hx : Inner l x) :
    Swift K (l.law.F (l.emit K.val c)) x (K.val ^ (p+1)) := by
  have hk : Ev (K.val ≠ 0) := Ev.all K.pos.ne'
  have close (y : ℋ (X 4)) (hy : K.g.Box (fun _ => K.val) (y-x) 1) : Mid l y := by
    have r : K.g.Dom (rad (y-x)) (K.val⁻¹*1) :=
      (((Gauge.Box.iso hk).mp hy).clm (X.tailL 3)).len
    have dp : Ev (0 < l.d) := h.std.mono (·.dpos)
    have : Ev (‖rad (y-x)‖ ≤ ‖0.1*l.d‖) := by dominance only [dp, r, h.dinv]
    evt [dp, this, hx]
    rw [Real.norm_of_nonneg (rad_nonneg _), Real.norm_of_nonneg (by positivity)] at this
    have e : rad y ≤ rad x + rad (y-x) := by
      simpa [rad] using len_add_le x.tail (y.tail - x.tail)
    exact e.trans (add_le_add hx this)
  exact Gauge.renew_box (fun _ => hk)
    ⟨-p, fun y hy => (h.coarse (h.inside_mid (close y hy))).mono (by dominance)⟩
    (fun y hy => h.F_mid (close y hy))

end Trial

/-! ### The packet residue -/

lemma angle_diff {f g : Field.Air} {x : X 4} {z : ℝ} (a : ℝ)
    (hf : DifferentiableAt ℝ f (x, z)) (hg : DifferentiableAt ℝ g (x, z)) :
    deriv (fun δ => f (x, z+δ) + a • g (x, z+δ)) 0 =
      pd θword f (x, z) + a • pd θword g (x, z) := by
  have h := (θderiv hf).add ((θderiv hg).const_smul a)
  exact (HasDerivAt.comp_const_add z 0 (by simpa using h)).deriv

namespace Bundle

variable (h : Bundle l K c)
include h

lemma match_jet (hx : Here l t x) :
    Ev (∀ w, w.length ≤ 2 →
      pds w (l.emit K.val c) x = pds w ((c.packet t).wave K.val 0) x) :=
  (h.wave_eq hx).mono fun e _ _ => pds_congr _ e

lemma residue_eq (hx : Here l t x) :
    Ev ((l.frozen (l.emit K.val c)).linF (l.emit K.val c) ((c.packet t).B K.val) x =
      K.val • (pd θword (l.song K.val c) (x, K.val*c.φ t x) +
        (K.val * Loom.stem c t x) • pd θword (l.fringe K.val c t) (x, K.val*c.φ t x))) := by
  evt [(h.b _ (h.on hx)).cat 3, (h.phi hx).cat 3, (h.fast (x, K.val*c.φ t x) hx).cat 3,
      h.safe_emit hx, h.match_jet hx, h.shifted hx, (h.song_tile (x, K.val*c.φ t x) hx).diff,
      (h.fringe (x, K.val*c.φ t x) hx).diff] with hb hp hv ht he e hf hg
  rw [residue (c.packet t) K.pos _ hb hp hv ht he]
  rw [funext e, angle_diff _ hf hg]

end Bundle

lemma Trial.residue {p : ℝ} (h : Trial l K s c (K.val ^ p)) (hx : Here l t x) (hr : Inner l x) :
    K.Bd (p+2)
      ((l.frozen (l.emit K.val c)).linF (l.emit K.val c) ((c.packet t).B K.val) x) := by
  dominance only [h.residue_eq hx, ((h.song_mid (x, K.val*c.φ t x) (h.mid hr)).pd θword).val,
    h.stem_mid hx (h.mid hr), ((h.fringe (x, K.val*c.φ t x) hx).pd θword).val]

/-! ### Reading back to jets -/

lemma jets_of_bd {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E}
    (n : ℕ) (hu : UCAt ⊤ f x) {a b : ℝ} (hab : a < b)
    (h : ∀ v, v.length ≤ n → K.Bd a (pds v f x)) : Ev (Jets n f x (K.val ^ b)) := by
  have : Ev (∀ v, v.length ≤ n → ‖pds v f x‖ ≤ K.val ^ b) :=
    Ev.forall_words fun v hv => h v hv b hab
  evt [this, hu n le_top] with hb hu; exact ⟨hu, hb⟩

lemma OK.small_jets {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E}
    (h : OK K f x (small K)) (n : ℕ) {b : ℝ} (hb : -0.25 < b) :
    Ev (Jets n f x (K.val ^ b)) := by
  refine jets_of_bd n h.uc hb fun v _ => ?_
  unfold small at h
  dominance only [h.bounds v]

lemma Swift.bd {a : ℝ} (h : Swift K f x (K.val ^ a))
    (v : List (Fin 4)) {n : ℕ} (hn : v.length ≤ n) :
    K.Bd (a + n) (pds v f x) := by
  have := h.bound_iso v le_top
  have : (v.length:ℝ) ≤ n := by exact_mod_cast hn
  dominance

namespace Bundle

variable (h : Bundle l K c)
include h

lemma low (hx : On l x) :
    Ev (Jets 1 (l.emit K.val c - l.g) x (K.val ^ (-0.15:ℝ))) := by
  have a : Swift K (l.emit K.val c - c.b) x (K.val ^ (-1.25:ℝ)) :=
    (h.osc x).mono (by unfold small; dominance)
  have b := h.slow x hx
  suffices Ev (Jets 1 ((l.emit K.val c - c.b) + (c.b - l.g)) x (K.val ^ (-0.15:ℝ))) by
    simpa using this
  refine jets_of_bd _ (a.uc.add b.uc) (show (-0.25:ℝ) < _ by norm_num) fun v hv => ?_
  have ha := a.bd v hv
  unfold small at b
  have e : Ev (pds v ((l.emit K.val c - c.b) + (c.b - l.g)) x =
      pds v (l.emit K.val c - c.b) x + pds v (c.b-l.g) x) := by
    evt [a.uc v.length le_top, b.cat v.length] with a b; exact pds_add _ a b
  change K.Bd _ (pds v ((l.emit K.val c - c.b) + (c.b-l.g)) x)
  norm_num at ha
  dominance only [e, ha, b.bounds v]

lemma jets (m : ℕ) (hx : On l x) : Ev (Jets m (l.emit K.val c) x (K.val^(m+1))) := by
  have a : Swift K (l.emit K.val c) x (K.val ^ (0:ℝ)) := by simpa using h.high hx
  simpa only [Real.rpow_natCast] using
    jets_of_bd m a.uc (show (0:ℝ)+m < (m+1:ℕ) by simp) (fun v hv => a.bd v hv)

lemma fast_jets (q : ℕ) (hx : Here l t x) (z : ℋ ℝ) :
    Ev (Jets q (c.V t) (x, z) (K.val ^ (-0.20:ℝ) * wt t x)) := by
  have a := h.weighted (z := (x, z)) hx
  evt [a.jets q (by norm_num : (0:ℝ)<0.05)] with hj
  refine jets_mono hj le_rfl ?_
  unfold small
  dsimp
  rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos K.pos _) (wt_pos ..)), ← mul_assoc,
      ← Real.rpow_add K.pos]
  norm_num

lemma tame (q : ℕ) : Ev (l.Tame c q (K.val ^ (-0.20:ℝ))) := by
  refine Ev.all Loom.Tame.mk ⊲ h.neat ⊲ ?_ ⊲ ?_ ⊲ ?_
  · exact Ev.forall_imp.mpr fun _ hx => (h.slow _ hx).small_jets q (by norm_num)
  · exact Ev.forall_imp.mpr fun _ ht => Ev.forall_imp.mpr fun _ hx =>
      (h.phase ⟨ht, hx⟩).small_jets q (by norm_num)
  · exact Ev.forall_imp.mpr fun _ ht =>
      Ev.forall_imp.mpr fun _ hx => Ev.forall_iff.mpr (h.fast_jets q ⟨ht, hx⟩)

end Bundle

namespace Trial

variable {p : ℝ} (h : Trial l K s c (K.val ^ p))
include h

lemma packet (hp : p < -4) (t : ℋ Tube) (ht : Ev (t ∈ l.tiles)) :
    Ev ((c.packet t).Models K.val l.H l.g (l.emit K.val c)
      (l.frozen (l.emit K.val c)) (tube l.R)) := by
  refine Ev.all Packet.Models.mk ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_
  · exact (h.tile ht).mono (·.toOptical)
  · exact Ev.forall_imp.mpr fun _ hx => (h.slow _ (h.on ⟨ht, hx⟩)).small_jets 5 (by norm_num)
  · exact Ev.forall_imp.mpr fun _ hx => (h.phase ⟨ht, hx⟩).small_jets 5 (by norm_num)
  · exact Ev.forall_imp.mpr fun x hx => Ev.forall_iff.mpr fun z =>
      (h.fast (x, z) ⟨ht, hx.mono (·.2)⟩).small_jets 3 (by norm_num)
  · evt [h.neat, ht] with h ht
    exact fun x hx e _ => (h.dark _ ht _ hx.2 (.inr (.inr e))).self_of_nhds _
  · refine Ev.forall_imp.mpr fun x hx => ?_
    have : K.Bd p (stem c t x) := by
      dominance only [h.stem_mid ⟨ht, hx.mono (·.2)⟩ (h.mid (hx.mono (·.1)))]
    simpa [Real.rpow_neg_one, stem] using this (-1) (by price only [hp])
  · exact Ev.forall_imp.mpr fun _ hx => h.match_jet ⟨ht, hx.mono (·.2)⟩
  · exact Ev.forall_imp.mpr fun _ hx =>
      h.residue ⟨ht, hx.mono (·.2)⟩ (hx.mono (·.1)) _ (by price only [hp])

lemma final (q : ℕ) (hp : p + 1 + q < -6000) :
    Ev (l.Final K.val q s c) := by
  refine Ev.all Final.mk ⊲ h.tame q ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_ ⊲ ?_
  · evt [h.fixed] with h
    exact fun _ hx => h.emits hx _
  · exact Ev.forall_imp.mpr fun _ hx => h.low hx
  · exact (Ev.forall_mem_finite (Set.finite_Iic _)).mpr fun m _ =>
      Ev.forall_imp.mpr fun _ hx => h.jets m hx
  · exact Ev.forall_imp.mpr fun x hx =>
      jets_of_bd q (h.F_inner hx).uc hp (fun v hv => (h.F_inner hx).bd v hv)
  · exact Ev.forall_imp.mpr (h.packet (by price only [hp]))

end Trial

/-- Uniform, finite-order WKB theorem. -/
public theorem weaves (q : ℕ) : ∃ n, q + 10 ≤ n ∧ Loom.Weaves n q := by
  refine uniform q fun _ _ _ hl hs => ?_
  obtain ⟨c, h⟩ := (start hl hs).iterate (-6010-q)
  exact ⟨c, h.final q (by price only [])⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
