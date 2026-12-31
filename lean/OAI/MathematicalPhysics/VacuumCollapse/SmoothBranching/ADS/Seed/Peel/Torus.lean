module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Tapering through a slit

After gauge preparation, `Cuff` makes the split history available through
an early slab, and along a protected exterior side. Here we prepare its two
ray profiles, just before the rays peel.

* `keep`: taper to available histories. `fire` extracts a narrower tube for
  which we can use the ray chart prices. Remainder has cold estimates.
* On support of `fire`, polar lifts are available. We can bill the polar
  lift and phase slip on the ray chart: their transverse (respectively,
  quadratic) scale prices persist by interpolation, when charging a small
  extra power per tangential derivative. Phase slip inside the hard profiles
  is cheap at core width; elsewhere use rapid decay.
* `spectrum`: on the tapered region use polar tape coefficients, rephased
  by slip. These are Eulerian profiles independent of parameter, with
  bounds on both ray charts, and a mean mode. `decomposition` matches
  the history (up to ash) for arbitrary tuned choice of carriers.

In the second part of this file we periodize and set up the tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll PolyFamily Ultra.Auction

section

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Cutoffs -/

def lid (a b t : ℝ) := Real.smoothTransition ((b - t) / (b - a))

def window (a b t : ℝ) := lid a b t * lid a b (-t)

theorem lid_cd (a b : ℝ) : ContDiff ℝ ∞ (lid a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)

theorem window_cd (a b : ℝ) : ContDiff ℝ ∞ (window a b) :=
  (lid_cd _ _).mul ((lid_cd _ _).comp contDiff_id.neg)

section

variable {a b : ℝ} {E : Type} [TopologicalSpace E] {x : E} {f : E → ℝ}

theorem lid_one (h : a < b) (c : ContinuousAt f x) (l : f x < a) :
    ∀ᶠ y in 𝓝 x, lid a b (f y) = 1 :=
  (c.eventually (gt_mem_nhds l)).mono fun _ z =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))

theorem lid_zero (h : a < b) (c : ContinuousAt f x) (u : b < f x) :
    ∀ᶠ y in 𝓝 x, lid a b (f y) = 0 :=
  (c.eventually (lt_mem_nhds u)).mono fun _ z =>
    Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith))

theorem window_one (h : a < b) (c : ContinuousAt f x) (l : |f x| < a) :
    ∀ᶠ y in 𝓝 x, window a b (f y) = 1 := by
  filter_upwards [lid_one h c (lt_of_abs_lt l),
    lid_one h (f := fun y => -f y) c.neg (lt_of_abs_lt (by rwa [abs_neg]))] with y s t
  rw [window, s, t, mul_one]

theorem window_zero (h : a < b) (c : ContinuousAt f x) (u : b < |f x|) :
    ∀ᶠ y in 𝓝 x, window a b (f y) = 0 := by
  rcases lt_max_iff.mp u with v|v
  · exact (lid_zero h c v).mono fun _ e => by rw [window, e, zero_mul]
  · exact (lid_zero h (f := fun y => -f y) c.neg v).mono fun _ e => by rw [window, e, mul_zero]

end

theorem cd_R_sq : ContDiff ℝ ∞ (fun x => R x ^ 2) := by
  simp only [R, rad_sq]
  exact contDiff_sp.dotProduct contDiff_sp

theorem side_cd [SlabAPI] {D : Deck} (d : D.Good) {x} (s : x ∈ slab) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ D.side y := by
  let B : V 4 → ℝ := fun y => 1000 * (D.gate 0.01 y + 0.02)
  by_cases r : 0 < R x
  · filter_upwards [Deck.Slab.cR.continuousAt.eventually (lt_mem_nhds r)] with y v
    have c : ContDiffAt ℝ ∞ B y :=
      contDiffAt_const.mul ((d.geometry.cd_gate _ v).add contDiffAt_const)
    exact (c.add ((Real.smoothTransition.contDiff.contDiffAt.comp _ (c.sub contDiffAt_const)).mul
      (contDiffAt_const.sub c))).add
      ((Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_const.sub c)).mul
      (contDiffAt_const.sub c))
  have p := d.geometry.inner s (by linarith) 0.01 (by constructor <;> norm_num)
  have g : D.side =ᶠ[𝓝 x] fun _ => 8 :=
    ((d.geometry.continuous_gate _).continuousAt.eventually (lt_mem_nhds p)).mono
      fun y v => by
        have : 9 < B y := by unfold B; linarith
        change B y + Real.smoothTransition (B y - 7) * (8 - B y) +
          Real.smoothTransition (-1 - B y) * (-2 - B y) = 8
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        ring
  exact g.eventuallyEq_nhds.mono fun _ e => contDiffAt_const.congr_of_eventuallyEq e

variable [Request] [Design] [Scene]
variable {x : Hy (V 4)}

theorem chill_large (i : Fin 4) : 1 ≲[loss] chill i := by unfold chill; aprice [small]

abbrev Mist (u : Fx ℝ) (x : Hy (V 4)) := TiltAt loss 1 chill u x

theorem Mist.prod {u v : Fx ℝ} (a : Mist u x) (b : Mist v x) :
    Mist (fun y => u y * v y) x := by
  simpa only [mul_one] using a.mul b

theorem Mist.one : Mist (fun _ => 1) x := .of_all (.const (by aprice [])) chill_large

theorem mist {a b : ℝ} (ab : a < b) {f : Fx ℝ} {t : Hy ℝ}
    (h : AllJetAt loss 1 f x) (c : t ≲[loss] (nick ^ 2)⁻¹) :
    Mist (fun y => window a b (t * f y)) x := by
  apply TiltAt.post_centered (f := fun y => t * f y)
  · refine decenter ((TiltAt.unit_iff.mpr h).const_smul c) chill_large (fun _ => ?_)
    unfold chill
    simp
    exact .refl _
  · rcases ev_or.mp (show Ev (|t * f x| ≤ b ∨ b < |t * f x|) from
      .of_forall (le_or_gt _ _)) with e|e
    · exact .of_compact isCompact_Icc (fun _ _ => (window_cd _ _).contDiffAt)
        (e.mono fun w => abs_le.mp w)
    · exact AllJetAt.zero.congr (e.mono fun w => window_zero ab continuousAt_id w)

/-! ## Tapers

`keep` tapers our actual drift to be used in known histories.
`fire` extracts the part we want to treat with the concentrated
wave profiles. Both are active through early times. After the slit,
`keep` is active only on the side; we can turn off all waves.
-/

def surround (x : V 4) : ℝ := lid (0.272 ^ 2) (0.274 ^ 2) (R x ^ 2)

namespace Package
variable [Package]

def band (x : V 4) := lid 5.1 5.9 (D.side x)

def splitGap (x : V 4) := R x ^ 2 - (3 * D.omg x) ^ 2

variable [SlabAPI]

theorem band_cd {x} (s : x ∈ slab) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ band y :=
  (side_cd load.good s).mono fun _ c => (lid_cd _ _).contDiffAt.comp _ c

theorem splitGap_cd : ContDiff ℝ ∞ splitGap :=
  cd_R_sq.sub ((contDiff_const.mul load.good.geometry.cd_omg).pow 2)

section
variable [UIdx]

def tick (x : V 4) := nick⁻¹ * ((x 0 - D.star) + 1.5 * nick)

def lead (x : V 4) := window 0.55 0.85 (tick x)

def core (x : V 4) :=
  window 1 2 ((nick ^ 2)⁻¹ * splitGap x) * window 1 2 ((nick ^ 2)⁻¹ * x 3)

def keep (x : V 4) :=
  surround x * (lead x + (1 - lead x) * band x)

def fire (x : V 4) :=
  surround x * lead x * core x

def rest (p : P) (x : V 4) := (keep x - fire x) • drift p x

/-- To be periodized in space. -/
def trimmed (p : P) (x : V 4) := keep x • drift p x

omit [SlabAPI] in
theorem tick_cd : ContDiff ℝ ∞ tick :=
  contDiff_const.mul (((contDiff_apply _ _ _).sub contDiff_const).add contDiff_const)

omit [SlabAPI] in
theorem lead_cd : ContDiff ℝ ∞ lead :=
  (window_cd _ _).comp tick_cd

theorem core_cd : ContDiff ℝ ∞ core :=
  ((window_cd _ _).comp (contDiff_const.mul splitGap_cd)).mul
    ((window_cd _ _).comp (contDiff_const.mul (contDiff_apply _ _ _)))

end

end Package

omit [Request] [Design] [Scene] in
theorem surround_cd : ContDiff ℝ ∞ surround :=
  (lid_cd _ _).comp cd_R_sq

omit [Request] [Design] [Scene] in
theorem surround_zero {x : V 4} (r : 0.274 < R x) :
    ∀ᶠ y in 𝓝 x, surround y = 0 :=
  lid_zero (by norm_num) cd_R_sq.continuous.continuousAt (by nlinarith)

omit [Request] [Design] [Scene] in
theorem surround_one {x : V 4} (r : R x < 0.272) :
    ∀ᶠ y in 𝓝 x, surround y = 1 :=
  lid_one (by norm_num) cd_R_sq.continuous.continuousAt (by nlinarith [Deck.Slab.nn x])

namespace Package
variable [Package] [SlabAPI]

theorem fire_cd [UIdx] : ContDiff ℝ ∞ fire :=
  (surround_cd.mul lead_cd).mul core_cd

theorem keep_cd [UIdx] {x} (s : x ∈ slab) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ keep y :=
  (band_cd s).mono fun _ c =>
    surround_cd.contDiffAt.mul
      (lead_cd.contDiffAt.add ((contDiffAt_const.sub lead_cd.contDiffAt).mul c))

theorem tapers_mist (s : Ev (x ∈ slab)) :
    Mist keep x ∧ Mist fire x := by
  have g {f : V 4 → ℝ} (h : ContDiff ℝ ∞ f) : AllJetAt loss 1 f x :=
    .of_compact SlabAPI.compact_slab (fun _ _ => h.contDiffAt) s
  have v : Mist surround x := .of_all (g surround_cd) chill_large
  have b : Mist band x := .of_all
    (.of_compact SlabAPI.compact_slab (fun _ y => (band_cd y).self_of_nhds) s) chill_large
  have j (i : Fin 4) := g (contDiff_apply ℝ ℝ i)
  have l : Mist lead x := mist (by norm_num)
    (((j _).sub (.const (by aprice []))).add (.const (by aprice [small]))) (by aprice [small])
  have c : Mist core x :=
    Mist.prod (mist (by norm_num) (g splitGap_cd) (.refl _))
      (mist (by norm_num) (j _) (.refl _))
  exact ⟨v.prod (l.add (Mist.prod (Mist.one.sub l) b)), (v.prod l).prod c⟩

section
variable [UIdx]

omit [SlabAPI] in
theorem tick_limits {x : V 4} (h : |tick x| ≤ 0.85) :
    x 0 ∈ Icc (D.star - 2.35 * nick) (D.star - 0.65 * nick) := by
  unfold tick at h
  rw [← div_eq_inv_mul, abs_div, abs_of_pos tick_pos, div_le_iff₀ tick_pos, abs_le] at h
  constructor <;> linarith [h.1, h.2]

omit [SlabAPI] in
theorem tick_slit {x : V 4} (h : |tick x| ≤ 0.85) : x 0 ∈ D.slit := by
  obtain ⟨l, u⟩ := tick_limits h
  constructor <;> linarith [show 0 < nick from tick_pos]

omit [SlabAPI] in
theorem lead_zero {x : V 4} (u : ¬|tick x| ≤ 0.85) :
    ∀ᶠ y in 𝓝 x, lead y = 0 :=
  window_zero (by norm_num) tick_cd.continuous.continuousAt (lt_of_not_ge u)

omit [UIdx] in theorem band_zero {x : V 4} (s : x ∈ slab) (b : 6 ≤ D.side x) :
    ∀ᶠ y in 𝓝 x, band y = 0 :=
  lid_zero (by norm_num) (load.good.geometry.cd_side s).continuousAt (by linarith)

def Hot (x : V 4) : Prop := ¬fire =ᶠ[𝓝 x] 0

omit [SlabAPI] in theorem Hot.radius {x} (h : Hot x) : R x ≤ 0.274 :=
  le_of_not_gt fun r => h ((surround_zero r).mono fun _ e => by simp [fire, e])

omit [SlabAPI] in theorem Hot.time {x} (h : Hot x) : |tick x| ≤ 0.85 :=
  of_not_not fun t => h ((lead_zero t).mono fun _ e => by simp [fire, e])

theorem Hot.core {x} (h : Hot x) :
    |splitGap x| ≤ 2 * nick ^ 2 ∧ |x 3| ≤ 2 * nick ^ 2 := by
  have v (g : V 4 → ℝ) (c : Continuous g) (u : 2 * nick ^ 2 < |g x|) :
      ∀ᶠ y in 𝓝 x, window 1 2 ((nick ^ 2)⁻¹ * g y) = 0 :=
    window_zero (by norm_num) (continuousAt_const.mul c.continuousAt)
      (by rwa [← div_eq_inv_mul, abs_div, abs_of_pos (pow_pos tick_pos 2),
          lt_div_iff₀ (pow_pos tick_pos 2)])
  constructor
  · exact le_of_not_gt fun r => h ((v _ splitGap_cd.continuous r).mono
      fun _ e => by simp [fire, Package.core, e])
  · exact le_of_not_gt fun r => h ((v _ (continuous_apply _) r).mono
      fun _ e => by simp [fire, Package.core, e])

/- Interval of early times was buffered to lie strictly inside the lead. -/

omit [SlabAPI] in theorem lead_one {x : V 4} (t : x 0 ∈ Icc D.first (D.star - nick)) :
    ∀ᶠ y in 𝓝 x, lead y = 1 := by
  apply window_one (by norm_num) tick_cd.continuous.continuousAt
  unfold tick
  obtain ⟨l, u⟩ := t
  unfold Deck.first at l
  rw [← div_eq_inv_mul, abs_div, abs_of_pos tick_pos, div_lt_iff₀ tick_pos, abs_lt]
  constructor <;> linarith [show 0 < nick from tick_pos]

theorem keep_one {x} (s : x ∈ slab) (r : R x < 0.272)
    (shelter : x 0 ∈ Icc D.first (D.star - nick) ∨ D.side x ≤ 5) :
    ∀ᶠ y in 𝓝 x, keep y = 1 := by
  rcases shelter with t|b
  · filter_upwards [lead_one t, surround_one r] with y l v
    simp [keep, l, v]
  have a : ∀ᶠ y in 𝓝 x, band y = 1 :=
    lid_one (by norm_num) (load.good.geometry.cd_side s).continuousAt (by linarith)
  filter_upwards [a, surround_one r] with y b v
  simp [keep, b, v]

end

theorem slit_time :
    Ev (D.slit ⊆ Icc 0 (D.star - nick / 2) ∧ D.first ∈ D.slit ∧ D.star - nick / 2 < 0.05) := by
  have t : Ev (0 < nick ∧ nick < 0.001) := by aprice [small]
  obtain ⟨l, u⟩ := load.good.geometry.peel.star
  exact t.mono fun ⟨p, v⟩ => by
    unfold Deck.slit Deck.first
    exact ⟨Icc_subset_Icc (by linarith) (by linarith),
      ⟨by linarith, by linarith⟩, by linarith⟩

theorem splitGap_size (s : Ev (x ∈ D.short)) :
    splitGap x ≐ D.mark x := by
  obtain ⟨p, _, n⟩ := SlabAPI.compact_slab.exists_near s.left
  have c : Continuous (fun x => R x + 3 * D.omg x) :=
    Deck.Slab.cR.add (continuous_const.mul load.good.geometry.cd_omg.continuous)
  have t := near_nhds_iff.mp (n.map_nhds c.continuousAt)
  simp only [Real.dist_eq] at t
  have v : Ev (0.01 ≤ R x + 3 * D.omg x ∧
      splitGap x = D.mark x * (R x + 3 * D.omg x)) :=
    s.mono fun h =>
      let z := load.good.geometry.peel.positive h.1 (short_time load.good h)
      ⟨by linarith [z.2, Deck.Slab.nn x], by unfold Deck.mark splitGap; ring⟩
  aprice [t, v]

theorem core_one (s : Ev (x ∈ D.short)) (u : flaw D x ≺ nick ^ 2) :
    Ev (∀ᶠ y in 𝓝 x, core y = 1) := by
  unfold flaw at u
  have t : Ev (|(nick ^ 2)⁻¹ * splitGap x| < 1 ∧ |(nick ^ 2)⁻¹ * x 3| < 1) := by
    aprice [splitGap_size s, u, small]
  exact filter_all _ => by
    have z := ¡t
    have a := window_one (show (1 : ℝ) < 2 by norm_num)
      (continuousAt_const.mul splitGap_cd.continuous.continuousAt) z.1
    have b := window_one (x := x) (show (1 : ℝ) < 2 by norm_num)
      (continuousAt_const.mul (continuous_apply _).continuousAt) z.2
    filter_upwards [a, b] with y e f
    simp only [Pi.mul_apply] at e f
    rw [core, e, f, mul_one]

theorem hot_short (h : Ev (Hot x)) : Ev (x ∈ D.short) :=
  filter_all _ => by
    have s := ¡slit_time
    obtain ⟨l, u⟩ := s.1 (tick_slit (¡h).time)
    exact ⟨⟨⟨l, u.trans ((s.2.2.trans (by norm_num)).le)⟩,
      (¡h).radius.trans (by norm_num)⟩, u⟩

theorem hot_gap (h : Ev (Hot x)) :
    Chamber.gap (D.native x) ≲ nick ^ 2 := by
  have s := hot_short h
  have n : flaw D x ≲ nick ^ 2 := by
    unfold flaw
    aprice [splitGap_size s, h.mono Hot.core]
  exact (gap_fair load.good (s.mono fun v => ⟨v.1, short_time load.good v⟩)).1.trans n

theorem hot_bead (h : Ev (Hot x)) : Ev (x ∈ D.bead) := by
  have g : Ev (Chamber.gap (D.native x) ≤ nick ^ (1.5 : ℝ)) := by aprice [hot_gap h, small]
  exact filter_all _ => ⟨(¡(hot_short h)).1, tick_slit (¡h).time, ¡g⟩

theorem off_lead [UIdx] {x} (s : x ∈ slab) (b : 6 ≤ D.side x)
    (t : x 0 ∉ D.slit) :
    ∀ᶠ y in 𝓝 x, ∀ p, trimmed p y = 0 ∧ rest p y = 0 := by
  filter_upwards [band_zero s b, lead_zero (mt tick_slit t)] with y b l p
  simp [trimmed, rest, keep, fire, b, l]

theorem slit_short (s : Ev (x ∈ slab)) (t : Ev (x 0 ∈ D.slit)) :
    Ev (x ∈ D.short) :=
  filter_all _ => ⟨¡s, ((¡slit_time).1 ¡t).2⟩

theorem around_trim (s : Ev (x ∈ slab)) :
    Ev (Around x trimmed ∧ Around x rest) := by
  by_cases c : Ev (x ∈ cuff)
  · exact filter_all _ =>
      ⟨(Around.const (keep_cd ¡s)).smul ¡(around_drift c),
        ((Around.const (keep_cd ¡s)).sub (.const (.of_forall fun _ => fire_cd.contDiffAt))).smul
          ¡(around_drift c)⟩
  · exact filter_all _ => by
      have s := ¡s
      have h := ¡(ev_not.mpr c)
      have j := off_lead s
        (le_of_not_ge fun g => h (.inr ⟨s, g⟩))
        (fun t => h (.inl ⟨s, ((¡slit_time).1 t).2⟩))
      exact ⟨Around.zero.congr (j.mono fun _ v p => (v p).1),
        Around.zero.congr (j.mono fun _ v p => (v p).2)⟩

theorem hush (s : Ev (x ∈ D.short)) (b : Ev (6 ≤ D.side x))
    (u : flaw D x ≺ nick ^ 2) (p : Hy P) :
    Ev (rest p =ᶠ[𝓝 x] 0) :=
  filter_all _ => by
    filter_upwards [band_zero (¡s).1 ¡b, ¡(core_one s u)] with y b v
    simp [rest, keep, fire, b, v]

theorem rest_cold (s : Ev (x ∈ slab)) (t : Ev (D.first ≤ x 0)) (p : Hy P) :
    Cold (rest p) x := by
  suffices Cold (drift p) x ∨ Ev (rest p =ᶠ[𝓝 x] 0) by
    obtain g|z := this
    · have m := tapers_mist s
      exact ((m.1.sub m.2).smul g).mono (by simp; exact .refl _)
    · exact (TiltAt.zero (tapers_mist s).1.nz).congr z
  rcases ev_or.mp (show Ev (D.side x ≤ 6 ∨ 6 ≤ D.side x) from .of_forall (le_total _ _))
    with a|b
  · exact .inl (cold_late (filter_all _ => by
      have t := ¡t
      unfold Deck.first at t
      exact ⟨¡s, ¡a, by linarith [show 0 < nick from tick_pos]⟩) p)
  by_cases l : Ev (x 0 ∈ D.slit)
  · by_cases u : flaw D x ≺ nick ^ 2
    · exact .inr (hush (slit_short s l) b u p)
    · exact .inl (cold_short (slit_short s l) (by aprice [u]) p)
  · exact .inr (filter_all _ => (off_lead ¡s ¡b ¡(ev_not.mpr l)).mono fun _ v => (v p).2)

omit [SlabAPI] in
theorem opt_chart (p : Hy P) (s : Bool) :
    Ev (RayChart D (cap (f p)).g radius (F p s)) :=
  optics.pair.mono fun v => (v p).chart s

def correction : Hy (Bool → V 4 → ℝ) := fun s => (optics.slip s).choose

omit [SlabAPI] in
theorem slip (p : Hy P) (s : Bool) :
    Slip D radius (r.spin s) (F p s) (correction s) :=
  (optics.slip s).choose_spec p

theorem center_quiet (p : Hy P) (s : Bool) (z : Hy (V 4))
    (h : Ev (z ∈ D.mast radius ∧ Tube.transverse z = 0)) :
    Ev (rest p =ᶠ[𝓝 (F p s z)] 0) := by
  have c := opt_chart p s
  have m : Ev (F p s z ∈ slab) := filter_all _ => ((¡c).small (¡h).1).1
  have b : Ev (6 ≤ D.side (F p s z)) := filter_all _ => (¡c).side (¡h).1
  by_cases l : Ev (F p s z 0 ∈ D.slit)
  · have g := (slip p s).axis z (filter_all _ => ⟨(¡c).time z ▸ ¡l, (¡h).2⟩)
    have y := slit_short m l
    have fair := gap_fair load.good (y.mono fun v => ⟨v.1, short_time load.good v⟩)
    exact hush y b (by aprice [g, fair, small]) p
  · exact filter_all _ => (off_lead ¡m ¡b ¡(ev_not.mpr l)).mono fun _ v => (v p).2

end Package

/-! ## Interpolation in a tilted chart -/

theorem interp_sharp {f : Fx ℝ} {a : Hy ℝ} {R : Hy (V 4)}
    (a0 : h ^ 2 ≲[loss] a) (nz : Ev (∀ i, R i ≠ 0))
    (g : ∀ y : Hy (V 4), ‖y‖ ≺[loss] 1 →
      TiltAt loss 1 R f (x + R⁻¹ * y) ∧ (f (x + R⁻¹ * y) ≲[loss] a)) :
    TiltAt loss a R f x := by
  let w : Fx ℝ := fun y => f (x + R⁻¹ * y)
  apply TiltAt.of_zoom nz
  have t (y : Hy (V 4)) (p : ‖y - 0‖ ≺[loss] 1) :
      AllJetAt loss (a * (h⁻¹) ^ 2) w y ∧ (‖w y‖ ≲[loss] a) := by
    obtain ⟨b, v⟩ := g y (by simpa using p)
    have j := b.affine (d := R⁻¹) (nz.mono fun z i => inv_ne_zero (z i))
    exact ⟨(j.to_all (fun i => by simp only [Pi.mul_apply, Pi.inv_apply]; aprice [])).mono
      (by aprice [a0, hThin]), by simp only [w, Real.norm_eq_abs]; aprice [v]⟩

  intro n
  refine ⟨((t 0 (by simp; aprice [])).1 n).cd, hHuge.bound_subpow_iff.mpr ?_⟩
  intro e he p
  obtain ⟨z, hz⟩ := std_zero_iff.mp he
  have zp : 0 < z := by
    obtain ⟨_, j, r⟩ := (hz.and p).exists
    rwa [j] at r
  obtain ⟨θ, hθ, l, r⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < z - 2 * θ :=
    ⟨min 1 (z / 4), lt_min one_pos (by positivity), min_le_left _ _, by
      linarith [min_le_right (1 : ℝ) (z / 4)]⟩
  have b := (AllJetAt.interp (fun y p => (t y p).2) (fun y p => (t y p).1) hθ l n).bound
  have k := hHuge.bound_subpow_iff.mp b (z - 2 * θ) (.const _) (.of_forall r)
  have m : Ev (0 < |a|) := by aprice [a0, hThin]
  exact filter_all _ => by
    rw [¡hz]
    refine (¡k).trans_eq ?_
    have p : 0 < h⁻¹ := inv_pos.mpr h_pos
    rw [abs_mul a, abs_of_pos (pow_pos p _), Real.mul_rpow (abs_nonneg _) (sq_nonneg _),
      ← mul_assoc (|a| ^ _), ← Real.rpow_add ¡m, sub_add_cancel, Real.rpow_one,
      ← Real.rpow_natCast_mul p.le, Nat.cast_ofNat,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg p.le _)),
      mul_comm |a|, ← mul_assoc, ← Real.rpow_add p, sub_add_cancel]

/-! ## Geometry on a ray chart in the slit -/

def axle (z : V 4) := vec4 (z 0) (z 1) 0 0

omit [Request] [Design] [Scene] in
theorem axle_spec (z : V 4) :
    axle z 0 = z 0 ∧ Tube.transverse (axle z) = 0 ∧ ‖z - axle z‖ ≤ ‖Tube.transverse z‖ := by
  refine ⟨rfl, ?_, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  · ext i; fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [axle]
    · exact norm_le_pi_norm (Tube.transverse z) 0
    · exact norm_le_pi_norm (Tube.transverse z) 1

namespace Package

variable [Package]

def yard [UIdx] : Set (V 4) :=
  {z ∈ Tube.disc radius | z 0 ∈ D.slit}

theorem yard_convex [UIdx] : Convex ℝ yard := by
  have cd : Convex ℝ (Tube.disc radius) := by
    let L : V 4 →ₗ[ℝ] V 2 :=
      { toFun := Tube.transverse
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have e : Tube.disc radius = L ⁻¹' Metric.ball 0 radius := by
      ext z
      simp [L, Tube.disc, Metric.mem_ball]
      rfl
    rw [e]
    exact (convex_ball _ _).linear_preimage _
  exact cd.inter ((convex_Icc _ _).linear_preimage (LinearMap.proj 0))

variable [SlabAPI] (p : Hy P) (s : Bool) {z u : Hy (V 4)}

theorem yard_mast (y : Ev (z ∈ yard)) : Ev (z ∈ D.mast radius) :=
  filter_all _ =>
    ⟨(¡y).1, (¡y).2.1, ((¡slit_time).1 (¡y).2).2.trans
      ((¡slit_time).2.2.le.trans (by norm_num))⟩

theorem yard_short (y : Ev (z ∈ yard)) : Ev (F p s z ∈ D.short) :=
  filter_all _ => by
    have o := ¡(opt_chart p s)
    exact ⟨(o.small ¡(yard_mast y)).1, by rw [o.time]; exact ((¡slit_time).1 (¡y).2).2⟩

theorem yard_jet (y : Ev (z ∈ yard)) : JetAt loss 1 1 (F p s) z :=
  (((optics.costs p).steady s z (yard_mast y)).low.of_le (.of_forall (by intro; decide))).mono_budget
    (Budget.base_le _)

theorem yard_lip (y : Ev (z ∈ yard)) (v : Ev (u ∈ yard)) :
    ‖F p s z - F p s u‖ ≲[loss] ‖z - u‖ :=
  (PairAt.of_segment (k := 0)
    (fun _ m => yard_jet p s (filter_all _ => yard_convex.segment_subset ¡y ¡v ¡m))
    (.refl _)).val

theorem yard_split (y : Ev (z ∈ yard)) (v : Ev (u ∈ yard)) :
    ‖splitGap (F p s z) - splitGap (F p s u)‖ ≲[loss] ‖z - u‖ :=
  (PairAt.of_segment (k := 0) (f := splitGap ∘ F p s)
    (fun a m =>
      let g : Ev (a ∈ yard) := filter_all _ => yard_convex.segment_subset ¡y ¡v ¡m
      (yard_jet p s g).comp_left
        (AllJetAt.of_compact SlabAPI.compact_slab (fun _ _ => splitGap_cd.contDiffAt)
          (yard_short p s g).left 1) (by exact .const _))
    (.refl _)).val

def gauge [UIdx] (z : V 4) : ℝ := h + ‖Tube.transverse z‖

theorem yard_gap (y : Ev (z ∈ yard)) :
    Chamber.gap (D.native (F p s z)) ≲[loss] gauge z := by
  have v : Ev (axle z ∈ yard) := y.mono fun e =>
    ⟨show ‖Tube.transverse _‖ < radius by rw [(axle_spec _).2.1, norm_zero]; exact optics.radius.1,
      e.2⟩
  have axis := (slip p s).axis (axle z)
    (v.mono fun e => ⟨e.2, (axle_spec _).2.1⟩)
  have wu (w : Hy (V 4)) (m : Ev (w ∈ yard)) :
      Chamber.gap (D.native (F p s w)) ≐ |splitGap (F p s w)| + |F p s w 3| := by
    have h := yard_short p s m
    refine (gap_fair load.good (h.mono fun e => ⟨e.1, short_time load.good e⟩)).trans ?_
    unfold flaw
    aprice [splitGap_size h]
  have e : Ev (|F p s z 3 - F p s (axle z) 3| ≤ ‖F p s z - F p s (axle z)‖) :=
    .of_forall (norm_le_pi_norm (F p s z - F p s (axle z)) 3)
  have d : Ev (‖z - axle z‖ ≤ ‖Tube.transverse z‖) := .of_forall (axle_spec _).2.2
  have r := yard_split p s y v
  simp only [Real.norm_eq_abs] at r
  unfold gauge
  aprice [r, wu _ y, wu _ v, e, axis, d, yard_lip p s y v, hThin]

section
variable [UIdx]
def gust (z : V 4) := max (h ^ (-Tube.q)) (gauge z)⁻¹
def wind (z : V 4) : V 4 := fun i => if i < 2 then h ^ (-Tube.q) else gust z
end

omit [Package] [SlabAPI] in
theorem gauge_ge : Ev (h ≤ gauge z) :=
  .of_forall (le_add_of_nonneg_right (norm_nonneg _))

omit [Package] [SlabAPI] in
theorem wind_ge (i : Fin 4) : Ev (0 < h ^ (-Tube.q) ∧ h ^ (-Tube.q) ≤ wind z i) :=
  .of_forall ⟨Real.rpow_pos_of_pos h_pos _, by unfold wind; split; exact le_rfl; exact le_max_left _ _⟩

omit [Package] [SlabAPI] in
theorem wind_ne : Ev (∀ i, wind z i ≠ 0) := by
  apply Ev.of_forall
  intro _ i
  unfold wind gust
  have : 0 < h ^ (-Tube.q) := Real.rpow_pos_of_pos h_pos _
  split
  · exact this.ne'
  · exact (this.trans_le (le_max_left _ _)).ne'

omit [Package] [SlabAPI] in
theorem wind_inc {v : Hy (V 4)} (t : ‖v‖ ≺[loss] 1) :
    (‖(wind z)⁻¹ * v‖ ≲[loss] h ^ Tube.q) ∧
    (‖Tube.transverse ((wind z)⁻¹ * v)‖ ≲[loss] gauge z) := by
  have tv : Ev (‖v‖ ≤ 1) := by aprice [t]
  have m : Ev (‖(wind z)⁻¹ * v‖ ≤ h ^ Tube.q ∧
      ‖Tube.transverse ((wind z)⁻¹ * v)‖ ≤ gauge z) := filter_all _ => by
    have w (i : Fin 4) : ‖(wind z i)⁻¹ * v i‖ ≤ (wind z i)⁻¹ := by
      have n : 0 < h ^ (-Tube.q) := Real.rpow_pos_of_pos h_pos _
      have q : 0 < wind z i := by unfold wind; split; exact n; exact n.trans_le (le_max_left _ _)
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr q)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr q.le) ((norm_le_pi_norm v i).trans ¡tv)
    constructor
    · refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_pos.le _)).mpr
        (fun i => (w i).trans ?_)
      rw [← neg_neg Tube.q, Real.rpow_neg h_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h_pos _)
        (by unfold wind; split; exact le_rfl; exact le_max_left _ _)
    · have g : 0 < gauge z := h_pos.trans_le ¡gauge_ge
      refine (pi_norm_le_iff_of_nonneg g.le).mpr (fun i => (w i.succ.succ).trans ?_)
      rw [← inv_inv (gauge z)]
      exact inv_anti₀ (inv_pos.mpr g) (by
        unfold wind; rw [ite_eq_right (by fin_cases i <;> decide)]
        exact le_max_right _ _)
  aprice [m]

omit [SlabAPI] in
theorem hot_yard (d : Ev (z ∈ Tube.disc radius)) (h : Ev (Hot (F p s z))) :
    Ev (z ∈ yard) :=
  filter_all _ => ⟨¡d, by rw [← (¡(opt_chart p s)).time z]; exact tick_slit (¡h).time⟩

theorem hot_size (d : Ev (z ∈ Tube.disc radius)) (e : Ev (Hot (F p s z))) :
    gauge z ≲[loss] nick ^ 2 :=
  have j := (slip p s).covers z (d.and (hot_bead e))
  by unfold gauge; aprice [small, hot_gap e, j]

theorem neighbor (d : Ev (z ∈ Tube.disc radius)) (e : Ev (Hot (F p s z)))
    {v : Hy (V 4)} (t : ‖v‖ ≺[loss] 1) (shift : Ev (u = z + (wind z)⁻¹ * v)) :
    Ev (u ∈ yard) ∧ Ev (F p s u ∈ D.bead) ∧ (gauge u ≲[loss] gauge z)
    ∧ (‖F p s u - F p s z‖ ≺ 1) := by
  have w := wind_inc (z := z) t
  have m : Ev (‖Tube.transverse u‖ ≤
      ‖Tube.transverse z‖ + ‖Tube.transverse ((wind z)⁻¹ * v)‖ ∧
      |u 0 - z 0| ≤ ‖u - z‖ ∧ ‖u - z‖ = ‖(wind z)⁻¹ * v‖) := shift.mono fun eq =>
        ⟨by rw [eq]; exact norm_add_le _ _, norm_le_pi_norm (u - z) 0, by rw [eq, add_sub_cancel_left]⟩
  have hot := hot_size p s d e
  have g : gauge u ≲[loss] gauge z := by unfold gauge at *; aprice [w, m, hThin]
  have r : Ev (‖Tube.transverse u‖ < radius) := by
    unfold gauge at *
    aprice [g, hot, optics.radius.1, small, hThin]
  have tiny : h ^ Tube.q ≺[loss] nick := by unfold Tube.q nick peelPower; aprice [hThin]
  have v0 : Ev (|u 0 - z 0| ≤ 0.1 * nick) := by aprice [w, tiny, m, small]
  have y : Ev (u ∈ yard) := filter_all _ => by
    have j := tick_limits (¡e).time
    rw [(¡(opt_chart p s)).time z] at j
    have k := abs_le.mp ¡v0
    exact ⟨¡r, by constructor <;> linarith [j.1, j.2, k.1, k.2]⟩
  have n : Ev (Chamber.gap (D.native (F p s u)) ≤ nick ^ (1.5 : ℝ)) := by
    aprice [yard_gap p s y, g, hot, small]
  refine ⟨y, ?_, g, by aprice [yard_lip p s y (hot_yard p s d e), m, w, tiny, small]⟩
  exact filter_all _ =>
    ⟨(¡(yard_short p s y)).1, by rw [(¡(opt_chart p s)).time]; exact (¡y).2, ¡n⟩

/-! ## Transfer estimates -/

omit [Package] [SlabAPI] in section

theorem breeze : 1 ≲ h ^ (-Tube.q₀) := by unfold Tube.q₀; aprice [hThin]

theorem windy (i : Fin 4) : h ^ (-Tube.q₀) ≲[loss] wind z i := by
  have j := wind_ge (z := z) i
  unfold Tube.q at j
  unfold Tube.q₀
  aprice [j, hThin]

theorem wind_crash (i : Fin 4) : wind z i ≲[loss] crash i := by
  unfold wind crash gust Tube.q
  by_cases b : i < 2 <;> simp only [b, ite_true, ite_false] <;> aprice [hThin, gauge_ge (z := z)]

theorem wind_one (i : Fin 4) : 1 ≲[loss] wind z i := by aprice [windy (z := z) i, breeze]
end

theorem stable (y : Ev (z ∈ yard)) :
    SteadyAt 20 (h ^ (-Tube.q₀)) (F p s) z := (optics.costs p).steady s z (yard_mast y)

theorem rough (y : Ev (z ∈ yard)) :
    TiltAt loss 1 (wind u) (F p s) z :=
  (((stable p s y).tilt breeze).mono_budget (Budget.base_le _)).mono_rate windy

theorem rough_fire (y : Ev (z ∈ yard)) :
    TiltAt loss 1 (wind z) (fire ∘ F p s) z := by
  apply (tapers_mist (yard_short p s y).left).2.comp_coord wind_ne
  intro i
  refine decenter ((((stable p s y).tilt breeze).apply i).mono_budget (Budget.base_le _)) windy (fun j => ?_)
  have v := wind_ge (z := z) j
  unfold Tube.q at v
  unfold chill nick peelPower Tube.q₀
  aprice [v, hThin]

theorem slip_tilt (d : Ev (z ∈ Tube.disc radius)) (e : Ev (Hot (F p s z))) (j : Bool) :
    TiltAt loss (gauge z ^ 2) (wind z) (correction j ∘ F p s) z := by
  refine interp_sharp (by aprice [gauge_ge (z := z), hThin]) wind_ne (fun v t => ?_)
  obtain ⟨y, m, g, _⟩ := neighbor p s d e t (.of_forall rfl)
  refine ⟨(rough p s y).post (((slip p j).cheap _ m).mono_budget (Budget.base_le _)), ?_⟩
  simp only [Function.comp_apply]
  aprice [(slip p j).small _ m, yard_gap p s y, g, hThin, gauge_ge (z := z)]

abbrev reel := patch D b r

variable {c : ℝ}

theorem fit (m : Ev (x ∈ D.bead)) (v : Centered D b c x) :
    reel.At (liftQ D c x) ∧ (Chamber.normalGap (liftQ D c x) ≐ Chamber.gap (D.native x)) :=
  load.lifted (load.bead_run m) (bead_tiny m) v

theorem wide (y : Ev (z ∈ yard)) (m : Ev (F p s z ∈ D.bead))
    (v : Centered D b c (F p s z)) :
    width (liftQ D c (F p s z)) ≐[loss] gauge z := by
  have a := (fit m v).2
  have b := (slip p s).covers z (y.left.and m)
  have l := yard_gap p s y
  unfold width
  unfold gauge at *
  unfold Chamber.normalGap at *
  aprice [a, b, l, hThin]

theorem lift_tilt (d : Ev (z ∈ Tube.disc radius)) (e : Ev (Hot (F p s z)))
    (v : Centered D b c (F p s z)) (i : Fin 4) :
    TiltAt loss (slope (liftQ D c (F p s z)) i)⁻¹ (wind z)
      (fun u => liftQ D c (F p s u) i - liftQ D c (F p s z) i) z := by
  have t := hot_yard p s d e
  have r := ((rough (u := z) p s t).post (v.cheap load.good loss)).apply i
  unfold slope Chamber.rate
  by_cases b : i < 2
  · simp only [b, ite_true, inv_one]; exact r.centered
  simp only [b, ite_false, inv_inv]
  have w := wide p s t (hot_bead e) v
  refine interp_sharp (by aprice [w, hThin, gauge_ge (z := z)]) wind_ne (fun a l => ?_ )
  obtain ⟨y, m, g, h⟩ := neighbor p s d e l (.of_forall rfl)
  have u := v.shift h
  refine ⟨(((rough p s y).post (u.cheap load.good loss)).apply i).sub (.const wind_ne r.val), ?_⟩
  have j := wide p s y m u
  unfold width Chamber.normalGap at w j ⊢
  have o : i = 2∨i = 3 := by omega
  obtain rfl | rfl := o
  · conv => lhs; ext; rw [← sub_sub_sub_cancel_right _ _ (3 : ℝ)]
    aprice [w, j, g, hThin]
  · aprice [w, j, g, hThin]

def twist [UIdx] (k : Tube.Charge) (x : V 4) : ℝ :=
  ∑ j : Bool, reel.w.turns j (k j) * correction j x

omit [SlabAPI] in
theorem twist_zero [UIdx] (x) : twist 0 x = 0 := by simp [twist]

variable {k : Hy Tube.Charge}

theorem twist_tilt (d : Ev (z ∈ Tube.disc radius)) (e : Ev (Hot (F p s z)))
    (hk : reel.Small k) (hw : gauge z ≲[loss] h) :
    TiltAt loss 1 (wind z) (twist k ∘ F p s) z := by
  simp only [Function.comp_def, twist]; apply TiltAt.sum wind_ne
  intro j _
  exact ((slip_tilt p s d e j).const_smul (turn_bound hk.mem j)).mono (by aprice [hw, hThin])

theorem twist_crash (y : Ev (z ∈ yard)) (m : Ev (F p s z ∈ D.bead)) (hk : reel.Small k) :
    TiltAt loss 1 crash (fun u => twist k (F p s u) - twist k (F p s z)) z := by
  simp only [twist, ← Finset.sum_sub_distrib, ← mul_sub]
  apply TiltAt.sum crash_ne
  intro j _
  have st := (stable p s y).post ((slip p j).cheap _ m) breeze
  have c : TiltAt loss (h ^ 2) crash (fun u => correction j (F p s u) - correction j (F p s z)) z :=
    .centered_of_pd crash_ne ((st.tilt breeze).cd) fun i =>
      (((((st.pd i).tilt breeze).mono_budget (Budget.base_le _)).mono_rate fun _ =>
        by unfold crash Tube.q₀; aprice [hThin])).mono (by unfold crash; aprice [hThin])
  exact (c.const_smul (turn_bound hk.mem j)).mono (by aprice [hThin])

/-! ## Producing ray spectra -/

open Classical in
def point (x : V 4) : V 4 :=
  if h:∃ q ∈ Ax.polarDom, Ax.polar q = D.native x then h.choose else 0

omit [SlabAPI] in
theorem wrap_point {E : Type} {f : V 4 → E} (w : Wrap f) {x q : V 4}
    (d : q ∈ Ax.polarDom) (e : Ax.polar q = D.native x) :
    f (point x) = f q := by
  have h :∃ q ∈ Ax.polarDom, Ax.polar q = D.native x := ⟨q, d, e⟩
  obtain ⟨n, u⟩ := (Ax.polar_eq_polar_iff d h.choose_spec.1).mp (e.trans h.choose_spec.2.symm)
  rw [point, dite_eq_left h, u]
  have a : Function.Periodic (fun s => f (Ax.shiftZ s q)) (2 * Real.pi) := fun z => by
    dsimp; rw [add_comm, Ax.shiftZ_add]; exact w _
  simpa using a.int_mul n 0

abbrev Pitch := V 4 → Tube.Charge → ℝ

def Tuned [UIdx] (θ : Pitch) : Prop :=
  ∀ x, fire x ≠ 0 → ∀ q ∈ Ax.polarDom, Ax.polar q = D.native x → ∀ k, ∃ n : ℤ,
    wave reel q k = (θ x k + twist k x) + n * (2 * Real.pi)

open Classical Level in
def toll [UIdx] (l : Level) (k : Tube.Charge) (z : V 4) : ℝ :=
  if k = 0 then match l with
    | low => h ^ 2
    | high => h ^ 2 * gust z
  else if Tube.Mixed k then h * l.max else l.max

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Level}

def hear (θ : Pitch) (t : Tape E) (x : V 4) :=
  Tube.sing (θ x) (fun k => t k x)

structure Echo (t : Hy (Tape E)) (u : Fx E) : Prop where
  range : Range reel t
  real : Ev (∀ k q, Tube.conjC (t k q) = t (-k) q)
  cd : Ev (∀ k, ContDiff ℝ ∞ (t k))
  off : Ev (∀ k x, fire x = 0 → t k x = 0)
  plays (θ : Hy Pitch) (x : Hy (V 4)) : Ev (Tuned θ) →
    Ash ((fun y => fire y • u y) - hear θ t) x

structure Priced (l : Level) (k : Hy Tube.Charge) (z : Hy (V 4)) (g : Fx E) : Prop where
  tilt : TiltAt loss (toll l k z) (wind z) g z
  hard : Ev (k ≠ 0) → ¬gauge z ≲[loss] h → Ash g z

def Charged (l : Level) (t : Hy (Tape E)) : Prop :=
  ∀ (p : Hy P) (s : Bool) (z : Hy (V 4)) (k : Hy Tube.Charge),
    Ev (z ∈ Tube.disc radius) → Priced l k z (t k ∘ F p s)

def report [UIdx] (t : Tape E) : Tape E := fun k x =>
  fire x • Tube.spinC (twist k x) (t k (point x))

omit [SlabAPI] in
theorem report_off [UIdx] (t : Tape E) {x} (z : fire x = 0) (k) : report t k x = 0 := by
  rw [report, z, zero_smul]

omit [SlabAPI] in
theorem report_plays [UIdx] {θ : Pitch} {t : Tape E} (tu : Tuned θ) (w : ∀ k, Wrap (t k)) {x q : V 4}
    (d : q ∈ Ax.polarDom) (e : Ax.polar q = D.native x) :
    hear θ (report t) x = fire x • play reel t q := by
  unfold hear play Tube.sing
  rw [smul_finsum]
  refine finsum_congr (fun k => ?_ )
  dsimp only
  rw [← Tube.spinC_fst, ← Tube.spinC_fst, report, (Tube.spinC_lin _).map_smul, ← Tube.spinC_add,
    Prod.smul_fst, wrap_point (w k) d e]
  by_cases z : fire x = 0
  · simp [z]
  obtain ⟨n, v⟩ := tu x z q d e k
  rw [v, Tube.spinC_period]

theorem axis_frame (e : Ev (Hot x)) : ∃ c : ℝ, Centered D b c x :=
  center load.good (load.bead_run (hot_bead e)) (bead_tiny (hot_bead e))

variable {t : Hy (Tape E)}

omit [SlabAPI] in
theorem report_range (g : Cut reel l t) : Range reel (report t) :=
  Range.of_vanish fun _ n => (g.range.vanish n).mono fun e => funext fun x => by
    rw [report, e, Pi.zero_apply, (Tube.spinC_lin _).map_zero, smul_zero]; rfl

theorem point_near (g : Cut reel l t) (m : Ev (x ∈ D.bead)) (v : Centered D b c x) :
    Ev (∀ k, t k ∘ point =ᶠ[𝓝 x] t k ∘ liftQ D c) :=
  filter_all _ => fun k =>
    (liftQ_ok load.good ¡(load.bead_run m) ¡(v.target load.good)).2.mono
      fun _ a => wrap_point ((¡g.wrap) k) a.1 a.2.1

omit [SlabAPI] in
theorem twist_cd (k : Hy Tube.Charge) (m : Ev (x ∈ D.bead)) :
    Ev (ContDiffAt ℝ ∞ (twist k) x) := by
  let p : Hy P := Classical.ofNonempty
  exact filter_all _ => by
    have a := ¡(slip p false).smooth
    have b := ¡(slip p true).smooth
    apply ContDiffAt.sum
    intro i _
    refine contDiffAt_const.mul ?_
    cases i
    · exact a _ ¡m
    · exact b _ ¡m

omit [SlabAPI] in
theorem fire_zero (n : ¬ Ev (Hot x)) : Ev (fire =ᶠ[𝓝 x] 0) :=
  (ev_not.mpr n).mono fun h => of_not_not h

theorem report_cd [FiniteDimensional ℝ E] (g : Cut reel l t) :
    Ev (∀ k, ContDiff ℝ ∞ (report t k)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  intro k x
  by_cases e : Ev (Hot x)
  · obtain ⟨c, v⟩ := axis_frame e
    have m := hot_bead e
    exact filter_all _ => by
      have u : ContDiffAt ℝ ∞ (t k ∘ point) x :=
        ((¡(g.digit k (fit m v).1).cd).comp x
          (liftQ_ok load.good ¡(load.bead_run m) ¡(v.target load.good)).1).congr_of_eventuallyEq
            ((¡(point_near g m v)) k)
      exact fire_cd.contDiffAt.smul (((Tube.scaleC_bi (E := E)).toContinuousBilinearMap.contDiff.contDiffAt.comp x
        (Tube.cd_unitC.contDiffAt.comp x ¡(twist_cd k m))).clm_apply u)
  exact (fire_zero e).mono fun z => contDiffAt_const.congr_of_eventuallyEq
    (z.mono fun _ b => report_off t b k)

theorem echo_report [FiniteDimensional ℝ E] (g : Cut reel l t) {u : Fx E}
    (a : ∀ n : ℕ, Cost reel (h ^ n) (u ∘ chart D - play reel t)) :
    Echo (report t) u where
  range := report_range g
  real := g.real.mono fun r k q => by
    have e : twist (-k) q= -twist k q := by simp [twist]
    rw [report, report, Tube.conjC_lin.map_smul, Tube.conjC_spin, r, e]
  cd := report_cd g
  off := .of_forall (fun k _ z => report_off t z k)
  plays θ x tu := by
    by_cases e : Ev (Hot x)
    · obtain ⟨c, v⟩ := axis_frame e
      have m := hot_bead e
      have b : Ash ((u ∘ chart D - play reel t) ∘ liftQ D c) x :=
        fun n => tilt_pass (v.cheap load.good loss) (crash_one 0) (a n (fit m v).1)
      refine (b.smul ((tapers_mist m.left).2.mono_rate (fun _ => by
        unfold chill crash nick peelPower; aprice [hThin]))).congr ?_
      exact filter_all _ =>
        (liftQ_ok load.good ¡(load.bead_run m) ¡(v.target load.good)).2.mono fun y f => by
          dsimp only
          rw [Pi.sub_apply, report_plays ¡tu ¡g.wrap f.1 f.2.1, Function.comp_apply, Pi.sub_apply,
            Function.comp_apply, f.2.2, smul_sub]
    · exact Ash.zero.congr ((fire_zero e).mono fun z => z.mono fun y b => by
        rw [Pi.sub_apply, b, Pi.zero_apply, zero_smul, hear,
          show (fun k => report t k y) = 0 from funext (report_off t b), Tube.sing_zero,
          sub_self]; rfl)

omit [Package] [SlabAPI] in section

theorem Priced.congr {a b : Fx E} (g : Priced l k z a) (e : Ev (b =ᶠ[𝓝 z] a)) :
    Priced l k z b :=
  ⟨g.tilt.congr e, fun n w => (g.hard n w).congr e⟩

theorem Priced.zero : Priced l k z (0 : Fx E) :=
  ⟨.zero wind_ne, fun _ _ => .zero⟩

theorem fee_to_toll (l : Level) (k : Hy Tube.Charge) {q : Hy (V 4)}
    (w : width q ≐[loss] gauge z) : fee l q k ≲[loss] toll l k z := by
  classical
  by_cases h0 : Ev (k = 0)
  · cases l
    · have e : Ev (fee .low q k = toll .low k z) := h0.mono fun v => by rw [fee, toll, ite_eq_left v, ite_eq_left v]; rfl
      aprice [e]
    · have e : Ev (fee .high q k = h ^ 2 / width q ∧ toll .high k z = h ^ 2 * gust z) :=
        h0.mono fun v => by rw [fee, toll, ite_eq_left v, ite_eq_left v]; exact ⟨rfl, rfl⟩
      unfold gust at e
      aprice [w, gauge_ge (z := z), hThin, e]
  have e : Ev (fee l q k = toll l k z) :=
    (ev_not.mpr h0).mono fun v => by rw [fee, toll.eq_def, ite_eq_right v, ite_eq_right v]; rfl
  aprice [e]

end

theorem charged_report [FiniteDimensional ℝ E] (g : Cut reel l t) :
    Charged l (report t) := by
  intro p s z k d
  by_cases small : reel.Small k
  case neg =>
    exact Priced.zero.congr ((report_range g).vanish small |>.mono fun v => by dsimp only; rw [v]; exact .rfl)
  have C : Ev (ContinuousAt (F p s) z) :=
    optics.runs.mono fun b => ((Around.of_runs (b s) z trivial).cd p).self_of_nhds.continuousAt
  by_cases e : Ev (Hot (F p s z))
  case neg =>
    exact Priced.zero.congr (filter_all _ => ((¡C).eventually ¡(fire_zero e)).mono
      fun _ v => report_off t v _)
  obtain ⟨c, v⟩ := axis_frame e
  let a : Fx (Tube.CX E) := t k ∘ liftQ D c ∘ F p s
  let out : Fx (Tube.CX E) := fun u => fire (F p s u) • Tube.spinC (twist k (F p s u)) (a u)
  have y := hot_yard p s d e
  have m := hot_bead e
  suffices Priced l k z out by
    exact this.congr (filter_all _ =>
      ((((¡(point_near g m v)) k).comp_tendsto ¡C)).mono fun _ h => by
        dsimp only [Function.comp_apply, report, out, a] at *
        rw [h])
  let q : Hy (V 4) := liftQ D c (F p s z)
  have tr {b : Hy ℝ} (w : TiltAt loss b (slope q) (t k) q) : TiltAt loss b (wind z) a z :=
    w.comp_coord (f := liftQ D c ∘ F p s) wind_ne (lift_tilt p s d e v)
  have atq : reel.At q := (fit m v).1
  have w : width q ≐[loss] gauge z := wide p s y m v
  have digit := g.digit k atq
  have f := rough_fire p s y
  have hard (n : Ev (k ≠ 0)) (o : ¬gauge z ≲[loss] h) : Ash out z :=
    Ash.smul (fun j => tilt_spin (θ := twist k ∘ F p s) (twist_crash p s y m small)
        ((tr (digit.rapid n (by aprice [o, w]) j)).mono_rate wind_crash))
      (f.mono_rate wind_crash)
  refine ⟨?_, hard⟩
  refine TiltAt.mono ?_ (fee_to_toll l k w)
  by_cases bad : Ev (k ≠ 0) ∧ ¬gauge z ≲[loss] h
  · exact (TiltAt.of_all ((hard bad.1 bad.2).jet 4) wind_one).mono (atq.floor l k)
  have sharp : TiltAt loss 1 (wind z) (twist k ∘ F p s) z := by
    by_cases j : Ev (k = 0)
    · exact (TiltAt.zero wind_ne).congr (j.mono fun v => .of_forall fun u => by rw [v]; exact twist_zero _)
    · exact twist_tilt p s d e small (of_not_not (fun b => bad ⟨ev_not.mpr j, b⟩))
  exact (f.smul (tilt_spin (θ := twist k ∘ F p s) sharp.centered (tr digit.tilt))).mono
    (by simp; exact .refl _)

/-! ## The spectrum -/

abbrev Spin := Frm LorAlg

def soft [UIdx] : Tape Hold := report (Tapes.soft paid).choose

def sharp [UIdx] : Tape Spin := report (Tapes.sharp paid).choose

def spectrum [UIdx] : Tape Split := fun k x =>
  (stuff (soft k x).1 (sharp k x).1, stuff (soft k x).2 (sharp k x).2)

theorem soft_cost : Charged .low soft := charged_report (Tapes.soft paid).choose_spec.1
theorem sharp_cost : Charged .high sharp := charged_report (Tapes.sharp paid).choose_spec.1

theorem soft_echo : Echo soft (hold ∘ offset A K) :=
  echo_report (Tapes.soft paid).choose_spec.1 (Tapes.soft paid).choose_spec.2
theorem sharp_echo : Echo sharp (Split.a ∘ offset A K) :=
  echo_report (Tapes.sharp paid).choose_spec.1 (Tapes.sharp paid).choose_spec.2

omit [Request] [Design] [Scene] [Package] [SlabAPI] in section
theorem lin_hold : IsLinearMap ℝ hold := by poly_fam
theorem lin_a : IsLinearMap ℝ Split.a := by poly_fam
end

theorem spectrum_range : Range reel spectrum :=
  Range.of_vanish fun k n =>
    filter_all _ => funext fun x => by
      rw [spectrum, ¡(soft_echo.range.vanish n), ¡(sharp_echo.range.vanish n)]
      rfl

theorem spectrum_hear : Ev (∀ θ x,
    hear θ spectrum x = stuff (hear θ soft x) (hear θ sharp x)) :=
  spectrum_range.subset.mono fun v θ x =>
    let f := (Finset.finite_toSet _).subset (cell_subset v x)
    Eq.symm (congrArg₂ stuff (Tube.sing_map (θ x) lin_hold f) (Tube.sing_map (θ x) lin_a f))

theorem spectrum_echo : Echo spectrum (offset A K) where
  range := spectrum_range
  cd := filter_all _ => fun k =>
    let h := (¡soft_echo.cd) k
    let g := (¡sharp_echo.cd) k
    let c := (stuff_lin.mk' _).toContinuousLinearMap.contDiff (n := ∞)
    (c.comp (h.fst.prodMk g.fst)).prodMk (c.comp (h.snd.prodMk g.snd))
  real := filter_all _ => fun k x => by
    rw [spectrum, spectrum, ← (¡soft_echo.real), ← (¡sharp_echo.real)]
    rfl
  off := filter_all _ => fun k x e => by
    rw [spectrum, (¡soft_echo.off) k x e, (¡sharp_echo.off) k x e]; rfl
  plays θ x tu n :=
    (((soft_echo.plays θ x tu n).prodMk (sharp_echo.plays θ x tu n)).map
      (stuff_lin.mk' _).toContinuousLinearMap).congr
        (spectrum_hear.mono fun e => .of_forall fun y => by rw [Pi.sub_apply, e]; rfl)

theorem decomposition {θ : Hy Pitch} (tu : Ev (Tuned θ)) (x : Hy (V 4)) :
    Ash (trimmed p - rest p - hear θ spectrum) x := by
  have g : Ev (∀ y, fire y • drift p y = fire y • offset A K y) := by
    apply ev_forall.mpr
    intro y
    by_cases e : Ev (Hot y)
    · have m := hot_bead e
      have b : Low y := filter_all _ => ⟨(¡m).1, by
        linarith [¡(bead_phase load.good m), show 0 < nib from nib_pos]⟩
      exact (b.offset p).mono fun v => by rw [v.eq_of_nhds]
    exact (fire_zero e).mono fun v => by rw [v.eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]
  exact (spectrum_echo.plays θ x tu).congr (g.mono fun e => .of_forall fun y => by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, trimmed, rest, sub_smul, sub_sub_cancel, e])

omit [Package] [SlabAPI] in
theorem Priced.map {a : Fx E} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Priced l k z a) (L : E →L[ℝ] G) : Priced l k z (L ∘ a) :=
  ⟨g.tilt.map _, fun n w => (g.hard n w).map _⟩

end Package

end

/-!
# Bringing in Tube

* Periodize in space while preserving the local solution on a ball.
  Outside there is a reference by spatial clamping, retaining the
  thread margin. Inputs are extended smoothly; no width is needed
  through the top.
* The continuation allows a target residual. We set it to the actual
  residual on a known side, with a taper. At active points we're in
  the interior where we know through early times and on the side an
  exact or almost exact solution.
* Geometry of the sector boundary, including timelike sign, from the
  slab checks.
* Phase carriers tuned to the polar oscillations up to slip.

`Package.ready` certifies that we can apply the Tube theorem.
-/

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Clip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} [TopologicalSpace P] (g : P → V 4 → E)

def Cutoff (c : V 4 → ℝ) : Prop :=
  Runs (fun p x => c x • g p x) univ ∧
  ∀ᶠ x in 𝓝ˢ slab, c x = 1

open Classical in
def cutoff : V 4 → ℝ := if h : ∃ c, Cutoff g c then h.choose else 0

def clip (p : P) (x : V 4) := cutoff g x • g p x

theorem clip_ok [SlabAPI] (h : Runs g slab) : Cutoff g (cutoff g) := by
  suffices ∃ c, Cutoff g c by rw [cutoff, dite_eq_left this]; exact this.choose_spec
  obtain ⟨s, hs, osc, on⟩ := mem_nhdsSet_iff_exists.mp h
  obtain ⟨f, e, cd, r⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  have p : ∀ x ∈ slab, 0 < f x := fun x y => lt_of_le_of_ne (r (mem_range_self x)).1
    (Ne.symm (show x ∈ Function.support f by rw [e]; exact osc y))
  obtain ⟨a, A, b⟩ := SlabAPI.compact_slab.exists_forall_le' cd.continuous.continuousOn p
  let c := lid (-a / 2) (-a / 4) ∘ (-f)
  have ab : -a / 2 < -a / 4 := by linarith
  refine ⟨c, .of_forall fun x p => ?_, eventually_nhdsSet_iff_forall.mpr fun x y =>
    lid_one ab cd.neg.continuous.continuousAt (by simp; linarith [b x y])⟩
  by_cases m : x ∈ s
  · exact ((lid_cd _ _).comp cd.neg).contDiffAt.tendsCAt.smul (on m p)
  have fx : f x = 0 := by rw [← e] at m; simpa using m
  have z : ∀ᶠ y in 𝓝 x, c y = 0 :=
    lid_zero ab cd.neg.continuous.continuousAt (by simp [fx]; linarith)
  exact (contDiffAt_const (c := (0 : E))).tendsCAt.congr
    ((tendsto_snd.eventually z).mono fun _ e => by simp [e])
    (z.mono fun _ e => by simp [e])

end Clip
/-! ## The torus representatives -/

abbrev Lattice := Fin 3 → ℤ

def index (x : V 4) : Lattice := fun i => round (sp x i)

def roll (x : V 4) : V 4 := x - Tube.lat (index x)

theorem roll_small (x) : ‖sp (roll x)‖≤0.5 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    change |sp x i - round (sp x i)|≤(0.5 : ℝ)
    exact (abs_sub_round _).trans (by norm_num)

theorem roll_time (x) : roll x 0 = x 0 := sub_zero _

theorem roll_per : Tube.SpacePer roll := by
  intro x k
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [roll_time, roll_time]; exact add_zero _
  · intro j
    let y := sp x j
    change y + (k j : ℝ) - round (y + (k j : ℝ)) = y - round y
    rw [round_add_intCast, Int.cast_add]; ring

theorem lat_unique {x y : V 4} (k : Lattice) (e : x = y + Tube.lat k)
    (lt : ‖sp x‖+‖sp y‖<1) : x = y := by
  have p (i : Fin 3) : k i = 0 := by
    have z : |(k i : ℝ)| ≤ ‖sp x - sp y‖ :=by
      apply le_trans _ (norm_le_pi_norm _ i)
      rw [e]
      change _ ≤ |sp y i + (k i : ℝ) - sp y i|
      rw [add_sub_cancel_left]
    have a : |k i| < 1 := by exact_mod_cast lt_of_le_of_lt (z.trans (norm_sub_le ..)) lt
    rw [abs_lt] at a; omega
  ext i
  rw [e]
  refine Fin.cases (add_zero _) (fun j => ?_) i
  exact add_eq_left.mpr (show (k j : ℝ) = 0 by simp [p])

def Flat {E : Type} (g : V 4 → E) : Prop :=
  ∀ x y : V 4, 0.29 < R x → 0.29 < R y → x 0 = y 0 → g x = g y

theorem Flat.rolled {E : Type} {g : V 4 → E} (c : Flat g) {x} (u : ‖sp x‖ <0.6) : g (roll x) = g x := by
  by_cases b : ‖sp x‖ + ‖sp (roll x)‖ <1
  · exact congrArg g (lat_unique (y := roll x) (index x) (sub_add_cancel ..).symm b).symm
  have := roll_small x
  exact c _ _ ((show _ < ‖sp (roll x)‖ by linarith).trans_le (norm_le_rad _))
    (lt_of_lt_of_le (by linarith) (norm_le_rad _)) (roll_time x)

theorem Flat.through {E : Type} {g : V 4 → E} (c : Flat g) {x} (u : ‖sp x‖≤0.5) :
    g ∘ roll =ᶠ[𝓝 x] g :=
  (continuous_sp.norm.continuousAt.eventually
    (gt_mem_nhds (u.trans_lt (show _ < 0.6 by norm_num)))).mono fun _ v => c.rolled v

theorem rolled {E : Type} (g : V 4 → E) : Tube.SpacePer (g ∘ roll) :=
  fun x k => congrArg g (roll_per x k)

theorem per_roll {E : Type} {g : V 4 → E} (pg : Tube.SpacePer g) (x) :
    g (roll x) = g x :=
  (pg (roll x) (index x)).symm.trans (congrArg g (sub_add_cancel ..))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pds_translate (f : V 4 → E) (k : Lattice) (l : Tube.Word) :
    pds l (fun x => f (x + Tube.lat k)) = fun x => pds l f (x + Tube.lat k) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x; rw [pds_cons, pds_cons, ih, pd, fderiv_comp_add_right]; rfl

theorem per_pds {f : V 4 → E} (p : Tube.SpacePer f) (l : Tube.Word) :
    Tube.SpacePer (pds l f) := by
  intro x k
  exact (congrFun (pds_translate f k l) x).symm.trans
    (congrArg (fun u => pds l u x) (funext (fun y => p y k)))

theorem roll_family [Tube.Setup] {g : Tube.Par → V 4 → E} (h : Runs g univ) (flat : ∀ p, Flat (g p)) :
    Tube.Family (fun p => g p ∘ roll) := by
  refine ⟨fun p x => ?_, fun p => rolled _⟩
  let z : V 4 → V 4 := fun y => y - Tube.lat (index x)
  have c : ContDiffAt ℝ ∞ z x := contDiffAt_id.sub contDiffAt_const
  have v : ∀ᶠ y in 𝓝 x, ‖sp (z y)‖ < 0.6 :=
    (continuous_sp.norm.continuousAt.comp c.continuousAt).eventually
      (gt_mem_nhds ((roll_small x).trans_lt (by norm_num)))
  have e : ∀ᶠ y in 𝓝 x, ∀ p, g p (z y) = g p (roll y) :=
    v.mono fun y w p => by
      rw [← (flat p).rolled w, ← roll_per (z y) (index x)]
      rw [show z y + Tube.lat (index x) = y from sub_add_cancel ..]
  exact (c.tendsCAt.andThen (h.here trivial p)).congr
    ((tendsto_snd.eventually e).mono fun _ w => w _)
    (e.mono fun _ w => w p)
end
def clamp (x : V 4) := tx (x 0) (surround x • sp x)

theorem clamp_flat : Flat clamp :=
  fun x y a b t => by
    rw [clamp, clamp, (surround_zero (by linarith)).self_of_nhds,
      (surround_zero (by linarith)).self_of_nhds, t, zero_smul, zero_smul]

theorem clamp_eq {x} (e : R x < 0.272) : clamp =ᶠ[𝓝 x] id :=
  (surround_one e).mono fun y u => by rw [clamp, u, one_smul, tx_sp]; rfl

theorem clamp_radius (x) : R (clamp x) ≤ 0.29 := by
  rw [R, clamp, sp_tx, rad_smul]
  rcases le_or_gt (R x) 0.29 with r|r
  · exact (mul_le_of_le_one_left (Deck.Slab.nn x)
      (by rw [abs_of_nonneg (show 0 ≤ surround x from Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _)).trans r
  · rw [(surround_zero (by linarith)).self_of_nhds]; norm_num

theorem clamp_cd : ContDiff ℝ ∞ clamp :=
  (contDiff_apply _ _ _).tx (surround_cd.smul contDiff_sp)

/-! ## Setting up Tube -/

namespace Package

variable [Request] [Design] [Scene] [Package]

def coastLocal (x : V 4) : ℝ :=
  -2 + surround x * (clip (fun _ : Unit => D.side) () x + 2)

def coast := coastLocal ∘ roll

section
variable [UIdx]
def light (p : P) : V 4 → Split := clip refS p ∘ clamp ∘ roll
def pool (p : P) : V 4 → Split := clip rest p ∘ roll
def wake (p : P) : V 4 → Split := light p + clip trimmed p ∘ roll

def radar := lid 1.1 1.9 ∘ coast

def tollgate (p : P) (x : V 4) : Res := radar x • Tube.T (wake p) x

def bandpass (k : Tube.Charge) := spectrum k ∘ roll

def haze (s : Bool) : V 4 → Split :=
  if s then (fun x => (bandpass 0 x).1) else 0

open Classical in
def tones (k : Tube.Charge) := if k = 0 then 0 else bandpass k

@[instance_reducible] def kit (p : P) : Tube.Load where
  chart := F p
  refSol := light p
  side := coast
  target := tollgate p
  history := wake p
  calm := pool p
  haze := haze
  tones := tones

end

@[instance_reducible]
def setup : Tube.Setup where
  w := h
  pos := h_pos
  lt := h_lt_d.trans d_lt_one
  tiny := by aprice [hThin]
  b := peelPower
  b_pos := by unfold peelPower; norm_num
  b_le := by unfold peelPower; norm_num
  r := radius
  r_pos := optics.radius.1
  r_le := optics.radius.2
  crossing := D.star
  depth := reel.w.depth
  winding := reel.w.turns
  Par := P
  data := kit

attribute [local instance] setup

theorem clip_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : P → V 4 → E}
    (a : Cutoff g (cutoff g)) (p : P) {x} (s : x ∈ slab) :
    clip g p =ᶠ[𝓝 x] g p :=
  ((eventually_nhdsSet_iff_forall.mp a.2) x s).mono fun _ e => by rw [clip, e, one_smul]

def home : Set (V 4) := {x|x 0 ∈ Icc 0 0.25 ∧ ‖sp x‖ ≤0.5}

omit [Request] [Design] [Scene] [Package] in section
theorem slab_home : slab ⊆ home :=
  fun _ e => ⟨e.1, (norm_le_rad _).trans (e.2.trans (by norm_num))⟩

theorem compact_home : IsCompact home := by
  refine (isCompact_closedBall (0 : V 4) 1).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_le continuous_sp.norm continuous_const)
  · intro x e
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
    intro i; refine Fin.cases ?_ ?_ i
    · rw [Real.norm_eq_abs, abs_of_nonneg e.1.1]
      exact e.1.2.trans (by norm_num)
    · exact fun j => (norm_le_pi_norm (sp x) j).trans (e.2.trans (by norm_num))

theorem clamp_slab {x} (e : x ∈ home) : clamp x ∈ slab := ⟨e.1, clamp_radius _⟩
end
variable [SlabAPI]

theorem coast_clip : Cutoff (fun _ : Unit => D.side) (cutoff (fun _ : Unit => D.side)) :=
  clip_ok _ (runs_const (eventually_nhdsSet_iff_forall.mpr fun _ e => side_cd load.good e))

omit [SlabAPI] in
theorem coast_far {x} (r : 0.274 < R x) : coastLocal x= -2 := by
  rw [coastLocal, (surround_zero r).self_of_nhds, zero_mul, add_zero]

omit [SlabAPI] in
theorem coast_flat : Flat coastLocal :=
  fun _ _ a b _ => by rw [coast_far (by linarith), coast_far (by linarith)]

theorem coast_family : Tube.Family (fun _ => coast) := by
  apply roll_family _ (fun _ => coast_flat)
  apply runs_const
  refine .of_forall fun x => contDiffAt_const.add (surround_cd.contDiffAt.mul (ContDiffAt.add ?_ contDiffAt_const))
  exact (coast_clip.1.here trivial ()).contDiffAt

theorem coast_eq {x} (s : x ∈ slab) (r : R x < 0.272) : coast =ᶠ[𝓝 x] D.side := by
  refine (coast_flat.through (slab_home s).2).trans ?_
  filter_upwards [surround_one r, (eventually_nhdsSet_iff_forall.mp coast_clip.2) x s] with y v e
  rw [coastLocal, v, one_mul, clip, e, one_smul]; ring

theorem interior {x} (e : x ∈ home) (a : 0 ≤ coast x) : x ∈ slab ∧ R x < 0.27 := by
  rw [coast, (coast_flat.through e.2).eq_of_nhds] at a
  by_cases r : 0.29 < R x
  · rw [coast_far (by linarith)] at a; linarith
  have s : x ∈ slab := ⟨e.1, le_of_not_gt r⟩
  refine ⟨s, lt_of_not_ge (fun v => ?_)⟩
  rw [coastLocal, clip, (coast_clip.2.self_of_nhdsSet x s), one_smul, load.good.geometry.side_far s v] at a
  linarith

theorem light_agrees : Ev (Tube.Family light ∧ ∀ p x, x ∈ home → light p =ᶠ[𝓝 x] refS p ∘ clamp) := by
  have b : Ev (Runs refS slab) := by
    simp only [Runs, eventually_nhdsSet_iff_forall, ev_forall, ev_imp]
    exact fun _ m => around_ref m
  exact b.mono fun m => by
    have c := clip_ok _ m
    have v (p) : Flat (clip refS p ∘ clamp) := fun _ _ a b e => congrArg (clip refS p) (clamp_flat _ _ a b e)
    refine ⟨roll_family ?_ v, fun p _ e => ((v p).through e.2).trans
      ((clip_eq c p (clamp_slab e)).comp_tendsto clamp_cd.continuous.continuousAt)⟩
    exact .of_forall (fun _ _ => clamp_cd.contDiffAt.tendsCAt.andThen (c.1.here trivial _))

theorem roll_patch {g : P → V 4 → Split} (h : Runs g slab)
    (c : ∀ p x, 0.29 < R x → g p x = 0) :
    Tube.Family (fun p => clip g p ∘ roll) ∧ ∀ p x, x ∈ home → clip g p ∘ roll =ᶠ[𝓝 x] g p := by
  have t := clip_ok _ h
  have far (p x) (r : 0.29 < R x) : clip g p x = 0 := by rw [clip, c _ _ r, smul_zero]
  have v (p) : Flat (clip g p) := fun _ _ a b _ => (far _ _ a).trans (far _ _ b).symm
  refine ⟨roll_family t.1 v, fun p x e => ((v p).through e.2).trans ?_⟩
  rcases le_or_gt (R x) 0.29 with r|r
  · exact clip_eq t p ⟨e.1, r⟩
  exact (Deck.Slab.cR.continuousAt.eventually (lt_mem_nhds r)).mono fun _ z =>
    (far _ _ z).trans (c _ _ z).symm

omit [SlabAPI] in theorem rest_off [UIdx] (p : P) {x} (r : 0.29 < R x) : rest p =ᶠ[𝓝 x] 0 :=
  (surround_zero (show 0.274 < R x by linarith)).mono fun _ v => by simp [rest, keep, fire, v]

theorem pool_agrees : Ev (Tube.Family pool ∧ ∀ p x, x ∈ home → pool p =ᶠ[𝓝 x] rest p) := by
  have b : Ev (Runs rest slab) := by
    simp only [Runs, eventually_nhdsSet_iff_forall, ev_forall, ev_imp]
    exact fun _ m => (around_trim m).right
  exact b.mono fun t => roll_patch t (fun _ _ r => (rest_off _ r).eq_of_nhds)
theorem wake_agrees : Ev (Tube.Family wake ∧ ∀ p x, x ∈ home → wake p =ᶠ[𝓝 x] light p + trimmed p) := by
  have b : Ev (Runs trimmed slab) := by
    simp only [Runs, eventually_nhdsSet_iff_forall, ev_forall, ev_imp]
    exact fun _ m => (around_trim m).left
  exact filter_all _ => by
    have v := roll_patch ¡b (fun _ _ r => by rw [trimmed, keep,
      (surround_zero (by linarith)).self_of_nhds, zero_mul, zero_smul])
    exact ⟨(¡light_agrees).1.add v.1, fun _ _ e => .add .rfl (v.2 _ _ e)⟩

theorem bandpass_agrees :
    Ev (∀ k, Tube.Family (fun _ => bandpass k) ∧
      Flat (spectrum k)) :=
  filter_all _ => fun k => by
    have t (x) (r : 0.29 < R x) := (¡spectrum_echo.off) k x (by rw [fire,
      (surround_zero (by linarith)).self_of_nhds, zero_mul, zero_mul])
    have v : Flat (spectrum k) := fun _ _ a b _ => (t _ a).trans (t _ b).symm
    exact ⟨roll_family (runs_const (.of_forall fun _ => ((¡spectrum_echo.cd) k).contDiffAt))
      (fun _ => v), v⟩

omit [SlabAPI] in
theorem T_family {g : P → V 4 → Split} (w : Tube.Family g) :
    Tube.Family (fun p => Tube.T (g p)) :=
  (w.pair w.parts).post fun _ _ =>
    (show ContDiff ℝ ∞ (fun u : Split × Frm Split => u.1.resDiv (ofPartials u.2) 0) by poly_fam).contDiffAt

theorem radar_family : Tube.Family (fun _ => radar) :=
  coast_family.post (fun _ _ => (lid_cd _ _).contDiffAt)

theorem tollgate_family : Ev (Tube.Family tollgate) :=
  wake_agrees.mono fun v =>
    (radar_family.pair (T_family v.1)).post fun _ _ => contDiffAt_fst.smul contDiffAt_snd

theorem inputs : Ev Tube.Inputs :=
  filter_all _ => by
    have h (s : Bool) : Tube.Family (fun _ => haze s) := by
      cases s
      · exact .zero
      · exact ((¡bandpass_agrees) 0).1.post (fun _ _ => contDiffAt_fst)
    have t (k) : Tube.Family (fun _ => tones k) := by
      unfold tones
      split
      · exact .zero
      · exact ((¡bandpass_agrees) k).1
    exact ⟨fun s _ _ => ((¡optics.runs) s).here trivial _, (¡light_agrees).1,
      coast_family, ¡tollgate_family, (¡wake_agrees).1, (¡pool_agrees).1, h, t⟩

/-! ## Limits through the strips -/

variable {x : Hy (V 4)}

omit [SlabAPI] in section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Fx E}

theorem tiny (a : Ash u x) (l : Tube.Word) : Tube.Tiny (pds l u x) := by
  intro t
  obtain ⟨n, h⟩ := exists_nat_gt t
  refine Tube.Size.mono ?_ h.le
  have b := (TiltAt.unit_iff.mpr (a.jet n)).bound l
  simp only [Tube.Size, Real.rpow_natCast, TiltAt.prod_map_const, Pi.one_def, one_pow, mul_one] at b ⊢
  exact b

theorem tiny_roll (a : Ash (fun y => u (y + Tube.lat (index x))) (roll x)) (l : Tube.Word) :
    Tube.Tiny (pds l u x) := by
  have b := tiny a l
  simp only [pds_translate, roll, sub_add_cancel] at b
  exact b

theorem tiny_per (a : Ash u (roll x)) (p : Ev (Tube.SpacePer u)) (l : Tube.Word) :
    Tube.Tiny (pds l u x) :=
  tiny_roll (a.congr (p.mono fun z => .of_forall fun y => z y _)) l

end

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
theorem T_congr {f g : V 4 → Split} {x} (e : f =ᶠ[𝓝 x] g) : Tube.T f =ᶠ[𝓝 x] Tube.T g :=
  e.eventuallyEq_nhds.mono fun y j => by
    have s : parts f y = parts g y := by
      funext i; unfold parts pd; rw [j.fderiv_eq]
    rw [Tube.T, Tube.T, resDivAt, resDivAt, j.eq_of_nhds, splitD, splitD, s]

theorem slab_times : Ev (0 ≤ D.first ∧ D.first ≤ D.star - nick ∧ D.star < 0.05) :=
  slit_time.mono fun v => ⟨(v.1 v.2.1).1,
    by unfold Deck.first; linarith [show 0 < nick from tick_pos], load.good.geometry.peel.star.2⟩

def Cell (x : Hy (V 4)) := Ev (x ∈ Tube.slab ∧ x ∈ home)

theorem cell (s : Ev (x ∈ Tube.slab)) (r : Ev (‖sp x‖≤0.5)) : Cell x :=
  filter_all _ => ⟨¡s, ⟨(¡slab_times).1.trans (¡s).1, (¡s).2⟩, ¡r⟩

theorem rolled_cell (s : Ev (x ∈ Tube.slab)) : Cell (roll x) :=
  cell (s.mono fun v => by
    change roll x 0 ∈ Icc D.first 0.25; rw [roll_time]; exact v)
    (.of_forall (roll_small _))

def Local (x : Hy (V 4)) := Ev (x ∈ slab ∧ R x < 0.272)

def Early (x : Hy (V 4)) := Ev (x 0 ∈ Icc D.first (D.star - nick))

def Bank (x : Hy (V 4)) := Ev (coast x ≤ 5)

namespace Local

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
theorem home (g : Local x) : Ev (x ∈ home) := g.mono fun v => slab_home v.1

theorem of_nonneg (g : Cell x) (n : Ev (0 ≤ coast x)) : Local x :=
  filter_all _ =>
    let v := interior (¡g).2 ¡n
    ⟨v.1, v.2.trans (by norm_num)⟩

theorem coast_eq (g : Local x) : Ev (coast =ᶠ[𝓝 x] D.side) :=
  g.mono fun v => Package.coast_eq v.1 v.2

theorem bank (g : Local x) : Bank x ↔ Ev (D.side x ≤ 5) :=
  ⟨fun h => filter_all _ => (¡g.coast_eq).eq_of_nhds ▸ ¡h,
   fun h => filter_all _ => (¡g.coast_eq).symm.eq_of_nhds ▸ ¡h⟩

omit [SlabAPI] in
theorem short (g : Local x) (t : Early x) : Ev (x ∈ D.short) :=
  filter_all _ => ⟨(¡g).1, (¡t).2.trans (by linarith [show 0 < nick from tick_pos])⟩

theorem cuff (g : Local x) (b : Bank x ∨ Early x) : Ev (x ∈ cuff) := by
  obtain b|t := b
  · exact filter_all _ => .inr ⟨(¡g).1, (¡(g.bank.mp b)).trans (by norm_num)⟩
  exact (g.short t).mono fun b => .inl b

theorem light_eq (g : Local x) (p : Hy P) : Ev (light p =ᶠ[𝓝 x] refS p) :=
  filter_all _ => ((¡light_agrees).2 p x ¡g.home).trans
    ((clamp_eq (¡g).2).mono fun _ e => congrArg (refS p) e)

theorem wake_eq (g : Local x) (b : Bank x∨Early x) (p : Hy P) :
    Ev (wake p =ᶠ[𝓝 x] J p) := by
  have k : Ev (x 0 ∈ Icc D.first (D.star - nick) ∨ D.side x ≤ 5) :=
    ev_or.mpr (b.symm.imp_right g.bank.mp)
  exact filter_all _ => by
    have v := keep_one (¡g).1 (¡g).2 ¡k
    rw [J_ref]
    exact ((¡wake_agrees).2 p x ¡g.home).trans
      ((¡(g.light_eq p)).add (v.mono fun _ u => by rw [trimmed, u, one_smul]))

theorem wakeT (g : Local x) (b : Bank x∨Early x) (p : Hy P) :
    Ev (Tube.T (wake p)=ᶠ[𝓝 x] Tube.T (J p)) :=
  (g.wake_eq b p).mono fun v => T_congr v
end Local

theorem coast_Fine : Tube.Fine coast :=
  coast_family.fine (Classical.ofNonempty : P)

theorem radar_off (u : Ev (2 ≤ coast x)) (p : Hy P) :
    Ev (tollgate p =ᶠ[𝓝 x] 0) :=
  u.mono fun j =>
    (lid_zero (show (1.1 : ℝ) < 1.9 by norm_num) coast_Fine.cd.continuous.continuousAt
      ((show (1.9 : ℝ) < 2 by norm_num).trans_le j)).mono fun _ e => by simp [tollgate, radar, e]

theorem radar_on (u : Ev (coast x ≤ 1)) (p : Hy P) :
    Ev (Tube.T (wake p)=ᶠ[𝓝 x] tollgate p) :=
  u.mono fun j =>
    (lid_one (show (1.1 : ℝ) < 1.9 by norm_num) coast_Fine.cd.continuous.continuousAt
      (j.trans_lt (by norm_num))).mono fun _ e => by simp [tollgate, radar, e]

section
variable [DivAPI]

theorem wake_ash (g : Local x) (b : Bank x∨ Early x) (p : Hy P) :
    Ash (Tube.T (wake p)) x :=
  (T_ash (g.cuff b) p).congr (g.wakeT b p)

theorem target_ash (g : Local x) (p : Hy P) : Ash (tollgate p) x := by
  by_cases b : Bank x
  · exact (wake_ash g (.inl b) p).smul (.of_all (.of_compact compact_home
      (fun _ _ => (radar_family.fine (Classical.ofNonempty : P)).cd.contDiffAt) g.home) crash_one)
  exact Ash.zero.congr (radar_off ((ev_not.mpr b).mono fun z => by linarith) p)

theorem full_ash (g : Cell x) (b : Bank x∨ Early x) (p : Hy P) :
    Ash (Tube.T (wake p) - tollgate p) x := by
  by_cases u : Ev (coast x ≤ 1)
  · exact Ash.zero.congr ((radar_on u p).mono fun z => z.mono fun _ t => sub_eq_zero.mpr t)
  have l := Local.of_nonneg g ((ev_not.mpr u).mono fun z => by linarith)
  exact (wake_ash l b p).sub (target_ash l p)
theorem exactly (g : Cell x) (b : Ev (coast x ≤ 1)∨Early x) (p : Hy P) :
    Ev (Tube.T (wake p) x = tollgate p x) := by
  by_cases u : Ev (coast x ≤ 1)
  · exact (radar_on u p).mono fun e => e.eq_of_nhds
  have l := Local.of_nonneg g ((ev_not.mpr u).mono fun z => by linarith)
  have t := b.resolve_left u
  have v := T_short (l.short t) p
  exact filter_all _ => by
    rw [tollgate, (¡(l.wakeT (.inr t) p)).eq_of_nhds, (¡v).eq_of_nhds, Pi.zero_apply, smul_zero]

end

local notation "here" => Tube.param

section
variable [Tube.Pick] [DivAPI]

theorem full : Tube.Negl Tube.buffered (Tube.T (wake here) - tollgate here) := by
  intro l x m
  have b : Bank (roll x)∨Early (roll x) := by
    apply ev_or.mp
    exact m.mono fun v => by
      simp only [per_roll coast_Fine.periodic, roll_time]
      rcases v.2 with a|a
      · exact .inl a
      · exact .inr ⟨v.1.1, (show x 0 ≤ D.star - 1 * nick from a).trans (by simp)⟩
  exact tiny_per (full_ash (rolled_cell m.left) b here)
    (filter_all _ => ((T_family (¡wake_agrees).1).sub ¡tollgate_family).periodic here) l

omit [DivAPI] in
theorem active (m : Ev (x ∈ Tube.active)) : Local (roll x) :=
  .of_nonneg (rolled_cell m.left) (m.mono fun v => by rw [per_roll coast_Fine.periodic]; exact v.2)

theorem targetTiny : Tube.Negl Tube.active (tollgate here) :=
  fun l _ m => tiny_per (target_ash (active m) here) (tollgate_family.mono fun v => v.periodic here) l

theorem knownT : Ev (Tube.known.EqOn (Tube.T (wake here)) (tollgate here)) := by
  apply ev_forall.mpr
  intro x
  apply ev_imp.mpr
  intro m
  have b : Ev (coast (roll x) ≤ 1)∨ Early (roll x) := by
    apply ev_or.mp
    exact m.mono fun v => by
      simp only [per_roll coast_Fine.periodic, roll_time]
      rcases v.2 with a|a
      · exact .inl a
      · exact .inr ⟨v.1.1, (show x 0 ≤ D.star - 1.75 * nick from a).trans (by
          linarith [show 0 < nick from tick_pos])⟩
  exact filter_all _ => by
    rw [← per_roll ((T_family (¡wake_agrees).1).periodic here),
      ← per_roll ((¡tollgate_family).periodic here)]
    exact ¡(exactly (rolled_cell m.left) b here)

theorem reference : Ev (∀ x ∈ Tube.active, Tube.T (light here) x = 0) := by
  apply ev_forall.mpr
  intro x; apply ev_imp.mpr; intro m
  have l := active m
  exact filter_all _ => by
    rw [← per_roll ((T_family (¡light_agrees).1).periodic here),
      (T_congr ¡(l.light_eq here)).eq_of_nhds]
    exact (¡(ref_T l.left here)).self_of_nhds
end
theorem low (p : Hy P) : Ev (∀ x ∈ Tube.slab, (light p x).a = 0) := by
  apply ev_forall.mpr
  intro x; apply ev_imp.mpr; intro m
  exact filter_all _ => by
    have v := ¡light_agrees
    rw [← per_roll (v.1.periodic p),
      (v.2 p _ (¡(rolled_cell m)).2).eq_of_nhds]
    rfl

theorem taper : Ev (∀ x : V 4, D.star ≤ x 0 → ∀ k, bandpass k x = 0) :=
  spectrum_echo.off.mono fun w x t k => w _ _ (by
    by_contra n
    have z : Hot (roll x) := fun e => n e.eq_of_nhds
    have a := (tick_limits z.time).2
    rw [roll_time] at a
    linarith [show 0 < nick from tick_pos])

omit [SlabAPI] in
theorem mast [UIdx] {z} (s : z ∈ Tube.slab) (d : z ∈ Tube.disc radius) : z ∈ D.mast radius :=
  ⟨d, by
    have t : z 0 ∈ Icc (D.star - 2 * nick) 0.25 := s
    exact ⟨le_trans (by linarith [show 0 < nick from tick_pos]) t.1, t.2⟩⟩

omit [SlabAPI] in
theorem ray_local (p : Hy P) (s : Bool) {z : Hy (V 4)} (m : Ev (z ∈ D.mast radius)) : Local (F p s z) :=
  filter_all _ =>
    let e := (¡(opt_chart p s)).small ¡m
    ⟨e.1, e.2.trans (by norm_num)⟩

theorem center_aux (p : Hy P) (s : Bool) :
    Ev (∀ z ∈ Tube.slab, Tube.transverse z = 0 → pool p (F p s z) = 0) := by
  simp only [ev_forall, ev_imp]
  intro z h u
  have m : Ev (z ∈ D.mast radius) := filter_all _ => mast ¡h (by
    show ‖Tube.transverse z‖<_
    rw [¡u, norm_zero]; exact optics.radius.1)
  exact filter_all _ => ((¡pool_agrees).2 p _ ¡(ray_local p s m).home).eq_of_nhds.trans
    (¡(center_quiet p s z (m.and u))).eq_of_nhds

theorem exactHist [Tube.Pick] [DivAPI] : Ev Tube.ExactHistory := by
  have c : Ev (∀ s, ∀ z ∈ Tube.slab, Tube.transverse z = 0 → pool here (F here s z) = 0) :=
    eventually_all.mpr (center_aux here)
  exact filter_all _ => by
    refine ⟨¡reference, ¡(low here), fun s x t => ?_, fun k x t => ?_, fun s z v u => ?_, ¡knownT⟩
    · change haze s x = 0
      have := (¡taper) x t 0
      cases s <;> simp [haze, this]
    · change tones k x = 0
      have := (¡taper) x t k
      unfold tones; split; rfl; exact this
    · change (pool here (F here s z)).e = 0
      rw [(¡c) s z v u]
      rfl

/-! ## Geometry and margins -/

section
variable [Tube.Pick]

theorem ray_pair :
    Ev (∀ s z, z ∈ D.mast radius→
      let x := Tube.chart s z
      Tube.side x = D.side x ∧ Tube.pairing x = bil ((cap (f here)).g x)) := by
  apply eventually_all.mpr
  intro s; apply ev_forall.mpr; intro z; apply ev_imp.mpr; intro m
  have l := ray_local here s m
  exact filter_all _ => by
    refine ⟨(¡l.coast_eq).eq_of_nhds, funext fun v => funext fun w => ?_⟩
    change mdot ((light here (F here s z)).cof *ᵥ v) ((light here (F here s z)).cof *ᵥ w) = _
    rw [mdot_eq_bil, (¡(l.light_eq here)).eq_of_nhds, ← bil_pull]
    rfl

theorem geometry : Ev Tube.Geometry :=
  filter_all _ => by
    have e := (¡optics.pair) here
    have v := ¡ray_pair
    refine ⟨fun s => ?_, fun s z m d => ?_, fun s z m d i n => ?_,
      fun _ _ _ m t d _ f j n => e.separate n (mast m d) f t j⟩
    · have c := e.chart s
      exact ⟨c.time, c.turn, fun _ u => c.bound u, fun _ u => c.det u,
        fun _ a _ b f => c.inj a b f.symm⟩
    · rw [(v s z (mast m d)).1]
      exact (e.chart s).side (mast m d)
    · rw [(v s z (mast m d)).2]
      exact (e.chart s).optical (mast m d) _ n
end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [SlabAPI] in
theorem tame_bound {u : Fx E} (s : SteadyAt 20 (h ^ (-Tube.q₀)) u x) (l : Tube.Word) :
    ‖pds l u x‖ ≲ Tube.w ^ (-Tube.q₀ * ↑(l.length - 20 : ℕ)) := by
  have a := (JetAt.pds (k := 0) l ((s (l.length - 20)).of_le (.of_forall (by omega)))).val
  have e [UIdx] : Tube.w ^ (-Tube.q₀ * ↑(l.length - 20 : ℕ)) = (Tube.w ^ (-Tube.q₀)) ^ (l.length - 20) :=
    Real.rpow_mul_natCast Tube.wpos.le _ _
  simp only [e]
  exact Budget.bound_base.mp a

theorem tame_roll {u : Fx E} (pu : Ev (Tube.SpacePer u))
    (s : ∀ x : Hy (V 4), Ev (x ∈ home) → SteadyAt 20 (h ^ (-Tube.q₀)) u x) :
    Tube.Tame Tube.slab u := by
  intro l x m
  have a := tame_bound (s _ (rolled_cell m).right) l
  have e : Ev (‖pds l u (roll x)‖=‖pds l u x‖) :=
    pu.mono fun z => congrArg _ (per_roll (per_pds z l) x)
  aprice [a, e]

end

theorem coast_tame : Tube.Tame Tube.slab coast :=
  tame_roll (.of_forall coast_Fine.periodic) fun _ v =>
    .of_all (.of_compact compact_home (fun _ _ => coast_Fine.cd.contDiffAt) v) breeze

theorem light_tame (p : Hy P) : Tube.Tame Tube.slab (light p) := by
  refine tame_roll (light_agrees.mono fun v => v.1.periodic p) (fun x m => ?_)
  have g : SteadyAt 20 nick⁻¹ (refS p) (clamp x) :=
    ((sortie.raft.steady p _ (m.mono clamp_slab)).of_le (by decide)).map
      (promote_lin.mk' _).toContinuousLinearMap
  have e := g.pre (AllJetAt.of_compact compact_home (fun _ _ => clamp_cd.contDiffAt) m)
  have v : nick⁻¹ ≲ h ^ (-Tube.q₀) := by unfold Tube.q₀ nick peelPower; aprice [hThin]
  exact SteadyAt.congr (fun j => (e j).mono (Budget.bound_base.mpr (v.pow j)))
    (filter_all _ => (¡light_agrees).2 p _ ¡m)

omit [Request] [Design] [Scene] [Package] [SlabAPI] in section

theorem within {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {p : X → Prop} (o : IsOpen {x|p x}) {x : X} (a : p x) {y : Hy X} (n : Near (𝓝 x) y) :
    Tube.Within p y := by
  obtain ⟨s, c, i, e⟩ := exists_compact_subset o a
  exact ⟨s, c, fun _ v => e v, n.tendsto (mem_interior_iff_mem_nhds.mp i)⟩

theorem thread_open : IsOpen {m : Matrix4|Thread m 0} :=
  isOpen_iff_mem_nhds.mpr fun m (t : Thread m 0) =>
    (t.toTimeFrame.eventually.and ((continuousAt_id.matrix_mulVec continuousAt_const).eventually
      (isOpen_timelike.mem_nhds t.time))).mono fun _ e => ⟨e.1, e.2⟩

theorem cof_c : Continuous Raw.cof := by poly_fam
end

variable {y : V 4}

omit [SlabAPI] in
theorem W_true (s : y ∈ slab) : TrueAt 0 b.W y :=
  load.basic.solves.self_of_nhdsSet y s

theorem f_near (p : Hy P) (m : Ev (x ∈ slab)) (n : Near (𝓝 y) x) :
    Near (𝓝 (b.W y)) (f p x) := by
  have s := n.closed SlabAPI.compact_slab.isClosed m
  have e : Ev (‖f p x - b.W x‖ ≤ jnorm 100 (f p - b.W) x) := .of_forall (norm_le_jnorm 100 (f p - b.W) x)
  exact (n.map_nhds (W_true s).cd.continuousAt).trans_dist
    (near_zero_iff.mpr (by simp only [dist_eq_norm']; aprice [e, sortie.raft.close p x m]))

theorem frame_margin [Tube.Pick] (s : Ev (x ∈ Tube.slab)) :
    Tube.Within (fun f => Thread f 0) (Tube.frame x) := by
  have m := (rolled_cell s).right
  have l := m.mono clamp_slab
  obtain ⟨y, g, n⟩ := SlabAPI.compact_slab.exists_near l
  refine within thread_open (W_true g).thread
    (((f_near here l n).map_nhds cof_c.continuousAt).congr ?_)
  exact filter_all _ => by
    have v := ¡light_agrees
    change _ = (light here x).cof
    rw [← per_roll (v.1.periodic here), (v.2 here _ ¡m).eq_of_nhds]
    rfl

theorem W_side (s : y ∈ slab) (e : D.side y ≤ 6) :
    y ∈ D.early ∧ b.W y = D.sch y∧ (b.W y).metric = D.vaidya 1 y := by
  have t : Low y := low_side (.of_forall ⟨s, e⟩)
  have m := t.fore.exists.choose_spec
  let p : Hy P := Classical.ofNonempty
  have a : Near (𝓝 (b.W y)) (K y) :=
    (f_near p (.of_forall s) tendsto_const_nhds).congr
      (t.f_eq.mono fun v => v.self_of_nhds p)
  have c := (load.close y t.fore).val
  have g : b.W y = D.sch y :=
    (a.trans_dist (near_zero_iff.mpr (by
      simp only [dist_eq_norm]
      simp only [Pi.sub_apply] at c
      aprice [c, hThin]))).unique tendsto_const_nhds
  exact ⟨load.early m, g, g.symm ▸ (load.schwarzschild.self_of_nhdsSet y m).2⟩

theorem standard_normal (m : y ∈ home) (e : coast y ∈ Icc 0 5) :
    timelike (parts coast y ᵥ* (b.W y).cof⁻¹) := by
  obtain ⟨s, r⟩ := interior m e.1
  have ce := coast_eq s (r.trans (by norm_num))
  rw [ce.eq_of_nhds] at e
  have d := load.good.geometry
  have ew : D.side y ∈ Icc 0 6 := ⟨e.1, e.2.trans (by norm_num)⟩
  have dp : parts coast y = (1000 : ℝ) • D.dgate 0.01 y := by
    funext i
    unfold parts
    rw [(ce.trans (d.side_eq ew)).pd_eq, pd_const_mul, pd, fderiv_add_const]; rfl
  rw [dp, smul_vecMul]
  refine timelike.smul ?_ (by norm_num)
  have t := (W_true s).thread
  have f := t.toTimeFrame
  apply (f.temporal_iff _).mp
  rw [mulVec_transpose, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det), vecMul_one]
  apply (f.sliced.good.temporal_iff_bil ((f.time_iff _).mpr t.time)).mpr
  obtain ⟨a, _, g⟩ := W_side s ew.2
  constructor
  · change bil (b.W y).metric⁻¹ _ _ < 0
    rw [g]
    exact neg_of_mul_neg_right ((d.model.gate (k := 0.01) a ⟨by norm_num, le_rfl⟩
      ⟨by norm_num, le_rfl⟩).2.trans_lt (by norm_num)) (sq_nonneg _)
  · rw [d.dgate _ (lt_trans (by norm_num) (d.early a).radius), join_eq_tx]
    simpa [dotProduct, Fin.sum_univ_succ] using (lt_trans (by norm_num) (d.lapse (R y)).1)

theorem side_margin [Tube.Pick] (m : Ev (x ∈ Tube.slab ∧ Tube.side x ∈ Icc 0 5)) :
    Tube.Within timelike (Tube.sideNormal x) := by
  have c := rolled_cell m.left
  have e : Ev (coast (roll x) ∈ Icc 0 5) := m.mono fun v => by rw [per_roll coast_Fine.periodic]; exact v.2
  have l := Local.of_nonneg c e.left
  obtain ⟨y, s, n⟩ := SlabAPI.compact_slab.exists_near l.left
  have w := standard_normal (slab_home s)
    ((n.map_nhds coast_Fine.cd.continuous.continuousAt).closed isClosed_Icc e)
  have a := n.map_nhds coast_Fine.parts.cd.continuous.continuousAt
  have b₀ := (f_near here l.left n).map_nhds
    (cof_c.continuousAt.matrix_inv (W_true s).thread.det)
  refine within isOpen_timelike w (((a.prodMk b₀).map_nhds
    (continuousAt_fst.matrix_vecMul continuousAt_snd)).congr ?_)
  exact filter_all _ => by
    change parts coast (roll x) ᵥ* _ = parts coast x ᵥ* (light here x).cof⁻¹
    rw [per_roll coast_Fine.parts.periodic, ← per_roll ((¡light_agrees).1.periodic here),
      (¡(l.light_eq here)).eq_of_nhds]
    rfl

theorem margins [Tube.Pick] : Tube.Margins where
  chartTame s l _ m := tame_bound
    ((optics.costs here).steady s _ (m.mono fun v => mast v.1 v.2)) l
  refTame := light_tame here
  sideTame := coast_tame
  frameMargin _ := frame_margin
  sideMargin _ := side_margin
  discMargin s _ m := (optics.costs here).det s _ (m.mono fun v => mast v.1 v.2)
  transverseMargin s s' z z' h m := by
    have v := m.mono fun e => mast e.1.1 e.1.2
    have w : Ev (Tube.pairing (Tube.chart s z) = bil ((cap (f here)).g (Tube.chart s z))) :=
      filter_all _ => ((¡ray_pair) s z ¡v).2
    exact ((optics.costs here).margin z z' h (v.and m.right)).trans
      (.of_abs_le (w.mono fun e => by rw [e]; exact le_rfl))
  transition _ _ _ _ _ h m l := (optics.costs here).transition _ _ _ h
    ((m.mono fun e => mast e.1.1 e.1.2).and m.right) l
theorem rest_all (g : Cell x) (p : Hy P) : Cold (rest p) x := by
  by_cases r : Ev (R x ≤ 0.29)
  · exact rest_cold (filter_all _ => ⟨(¡g).2.1, ¡r⟩) (g.mono fun v => v.1.1) p
  · exact (TiltAt.zero (by
      unfold chill; exact .of_forall (fun _ => inv_ne_zero (pow_pos tick_pos _).ne'))).congr
      ((ev_not.mpr r).mono fun v => rest_off p (lt_of_not_ge v))

theorem calmEst (p : Hy P) : Tube.Smooth Tube.q 1.99 (pool p) := by
  have a : Tube.Spot (Tube.slab ∩ home) Tube.q 1.99 (pool p) := by
    refine Tube.Spot.ofTilt (pool_agrees.mono fun v => v.1.fine p) (fun y g => ?_ )
    change TiltAt loss (h ^ (1.99 : ℝ)) (fun _ => h ^ (-Tube.q)) (pool p) y
    exact (((rest_all g p).mono (by aprice [hThin])).mono_rate fun _ => by
      unfold chill nick peelPower Tube.q; aprice [hThin]).congr
        (filter_all _ => (¡pool_agrees).2 p y (¡g).2)
  exact ⟨a.fine, fun l x m => (a.est l (roll x) (rolled_cell m)).congr
    (a.fine.mono fun v => per_roll (per_pds v.periodic _) x)⟩

/-! ## The ray expansion as a Tube opening -/

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
theorem roll_self {x} (u : ‖sp x‖<0.5) : roll x = x :=
  (lat_unique (y := roll x) (index x) (sub_add_cancel ..).symm (by linarith [roll_small x])).symm

theorem heat : Ev (∀ x, fire x ≠ 0 → x ∈ D.bead) := by
  apply ev_forall.mpr; intro x; apply ev_imp.mpr; intro h
  exact hot_bead (h.mono fun v e => v e.eq_of_nhds)

section
variable [Tube.Pick]

omit [SlabAPI] in
theorem cover (s : Bool) : Ev (∀ x ∈ D.bead, ∀ i, x + Tube.lat i ∈ Tube.tube s (Tube.r / 2)
    ∧ Tube.back s (x + Tube.lat i) ∈ Tube.disc radius
    ∧ F here s (Tube.back s (x + Tube.lat i)) = x) :=
  (opt_chart here s).mono fun c x m i => by
    obtain ⟨z, d, v⟩ := c.covers m
    have k : ‖Tube.transverse z‖<radius / 4 := d
    have e : x + Tube.lat i = Tube.chart s z + Tube.lat i := congrArg (·+_) v.symm
    have t : 0 < radius := optics.radius.1
    have h : ∃ z ∈ Tube.disc Tube.r, ∃ k, x + Tube.lat i = Tube.chart s z + Tube.lat k :=
      ⟨z, k.trans (by change _ < radius; linarith), i, e⟩
    refine ⟨⟨z, k.trans (by change _ < radius / 2; linarith), i, e⟩, ?_⟩
    rw [Tube.back, dite_eq_left h]
    obtain ⟨d, j, r⟩ := h.choose_spec
    have g := congrArg roll r
    rw [roll_per, roll_per,
      roll_self (((norm_le_rad _).trans m.1.2).trans_lt (by norm_num))] at g
    exact ⟨d, (g.trans (roll_self ((c.bound d).trans_lt (by norm_num)))).symm⟩
def carrier [UIdx] (i : Lattice) : Pitch :=
  fun x k => Tube.angle 0 k (x + Tube.lat i)

omit [SlabAPI] in
theorem aligns (s : Bool) : Ev (∀ x ∈ D.bead, ∀ q ∈ Ax.polarDom, Ax.polar q = D.native x → ∀ i,
    ∃ n : ℤ, Chamber.psi (reel.spin s) q=
      Tube.back s (x + Tube.lat i) 1 + correction s x + 2 * Real.pi * n) :=
  filter_all _ => fun x m q d e i => by
    obtain ⟨_, z, t⟩ := (¡(cover s)) x m i
    have u := (¡(slip here s).eqn) _ z
    rw [t] at u
    exact u m q d e

theorem carrier_tuned (i : Hy Lattice) : Ev (Tuned (carrier i)) := by
  have a := eventually_all.mpr aligns
  exact filter_all _ => fun x n q d e k => by
    have f := (¡heat) x n
    choose l hl using fun s => (¡a) s x f q d e i
    refine ⟨∑ s : Bool, reel.w.turns s (k s) * l s, ?_⟩
    unfold carrier Tube.angle twist
    change Chamber.angle _ _ _ _ = _
    unfold Chamber.angle
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      Pi.zero_apply, add_zero]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hl, show Tube.winding s = reel.w.turns s from rfl]
    ring
theorem unroll : Ev (∀ i y, (∀ k, bandpass k y = spectrum k y)→
    (∑ s : Bool, haze s (y + Tube.lat i)) + Tube.perform 0 tones (y + Tube.lat i) = hear (carrier i) spectrum y) := by
  classical
  exact filter_all _ => fun i y e => by
    let z := y + Tube.lat i
    have b (k) : bandpass k z = spectrum k y := (rolled (spectrum k) y i).trans (e k)
    let g (k) := Tube.realMod (Tube.angle 0 k z) (spectrum k y)
    have t : Function.support g ⊆ (reel.list : Set Tube.Charge) :=
      fun k n => cell_subset ¡spectrum_range.subset y (fun v => n (by simp [g, v, Tube.realMod]))
    change _ = ∑ᶠ k, g k
    rw [finsum_eq_sum_of_support_subset _ t, ← Finset.add_sum_erase _ _ ¡(Reel.Small.zero (r := reel)).mem]
    apply congrArg₂ (·+·)
    · change (∑ s : Bool, haze s z) = g 0
      simp [haze, b, g, Tube.angle, Tube.realMod]
    · let f (k) := Tube.realMod (Tube.angle 0 k z) (tones k z)
      have a (k) (n : k ≠ 0) : f k = g k := by simp [f, tones, n, g, b]
      have u : Function.support f⊆(reel.list.erase 0 : Set Tube.Charge) :=
        fun k h => by
          have n : k ≠ 0 := by rintro rfl; exact h (by simp [f, tones, Tube.realMod])
          exact Finset.mem_erase.mpr ⟨n, t (fun v => h ((a k n).trans v))⟩
      exact (finsum_eq_sum_of_support_subset _ u).trans
        (Finset.sum_congr rfl (fun k j => a k (Finset.mem_erase.mp j).1))

theorem agrees : Tube.Negl Tube.buffered
    (wake here - (light here + (pool here + ∑ s, haze s) + Tube.perform 0 tones)) := by
  intro l x m
  apply tiny_roll _ l
  have a := (rolled_cell m.left).right
  apply (decomposition here (carrier_tuned (index x)) (roll x)).congr
  exact filter_all _ => by
    have w := ¡wake_agrees
    have c := ¡pool_agrees
    filter_upwards [w.2 here _ ¡a, c.2 here _ ¡a, continuous_sp.norm.continuousAt.eventually
      (gt_mem_nhds ((¡a).2.trans_lt (show _ < 0.6 by norm_num)))] with y e d u
    rw [Pi.add_apply] at e
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [w.1.periodic here y (index x), c.1.periodic here y (index x),
      (¡light_agrees).1.periodic here y (index x), e, d,
      Finset.sum_apply, ← (¡unroll) (index x) y (fun k => ((¡bandpass_agrees) k).2.rolled u)]
    abel

theorem support (s : Bool) :
    Ev (Tube.InTube s (haze s) ∧ ∀ k, Tube.InTube s (tones k)) :=
  filter_all _ => by
    have z (k) : Tube.InTube s (bandpass k) := by
      intro x n
      refine (¡spectrum_echo.off) k (roll x) (by_contra (fun e => n (subset_closure ?_)))
      have v := ((¡(cover s)) _ ((¡heat) _ e) (index x)).1
      rwa [roll, sub_add_cancel] at v
    constructor
    · intro x n
      unfold haze; split
      · dsimp only; rw [z 0 x n]; rfl
      · rfl
    · intro k
      unfold tones; split
      · exact fun _ _ => rfl
      · exact z k

end

theorem basic : Ev (Tube.HardBasic tones) :=
  spectrum_echo.real.mono fun e => by
    classical
    refine ⟨by rw [tones, ite_eq_left rfl], fun k x => ?_⟩
    by_cases z : k = 0
    · simp [z, tones, Tube.conjC]; rfl
    · rw [tones, tones, ite_eq_right z, ite_eq_right (neg_ne_zero.mpr z)]
      exact (e k (roll x)).symm

theorem little : Tube.LittleRange tones :=
  fun k n => spectrum_range k (n.mono fun v w => v (by
    dsimp only at w ⊢
    unfold tones; split
    · rfl
    · unfold bandpass; rw [w]; rfl))

/-! ## Profile charges -/

structure Slot (l : Level) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Split → E) : Prop where
  lin : IsLinearMap ℝ L
  cost : Charged l (fun k => Tube.mapC L ∘ spectrum k)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slot_low {L : Hold → E} (lin : IsLinearMap ℝ L) : Slot .low (L ∘ hold) :=
  ⟨((lin.mk' _).comp (lin_hold.mk' _)).isLinear, fun p s z k d => (soft_cost p s z k d).map
    ((Tube.mapC_lin lin).mk' _).toContinuousLinearMap⟩

theorem slot_I : Slot .low Split.I := slot_low (L := fun u => u.1) (by poly_fam)
theorem slot_U : Slot .low Split.U := slot_low (L := fun u => u.2.1) (by poly_fam)
theorem slot_b : Slot .low Split.b := slot_low (L := fun u => u.2.2) (by poly_fam)
theorem slot_e : Slot .low Split.e := slot_low (L := fun u => legs u.2.1) (by poly_fam)
theorem slot_a : Slot .high Split.a := ⟨lin_a, sharp_cost⟩
variable [Tube.Pick]
variable {l : Level} {L : Split → E} {z : Hy (V 4)} {k : Hy Tube.Charge}

theorem band_cost (a : Slot l L) (s : Bool) (k : Hy Tube.Charge) (d : Ev (z ∈ Tube.disc radius)) :
    Priced l k z (Tube.mapC L ∘ bandpass k ∘ F here s) :=
  (a.cost here s z k d).congr (filter_all _ =>
    let c := ¡(opt_chart here s)
    let t := ((¡bandpass_agrees) k).2.through ((c.bound ¡d).trans (by norm_num))
    (t.comp_tendsto (((¡optics.runs) s).here trivial here).contDiffAt.continuousAt).mono
      fun _ v => congrArg (Tube.mapC L) v)

theorem haze_cost (a : Slot l L) (s : Bool) (d : Ev (z ∈ Tube.disc radius)) :
    Priced l 0 z (L ∘ haze s ∘ F here s) := by
  cases s
  · exact Priced.zero.congr (.of_forall (.of_forall (fun _ => a.lin.map_zero)))
  · exact (band_cost a true 0 d).map (ContinuousLinearMap.fst ℝ E E)

theorem tones_cost (a : Slot l L) (s : Bool) (n : Ev (k ≠ 0)) (d : Ev (z ∈ Tube.disc radius)) :
    Priced l k z (Tube.mapC L ∘ tones k ∘ F here s) :=
  (band_cost a s k d).congr (n.mono fun v => by rw [tones, ite_eq_right v])

theorem haze_rod (a : Slot l L) (s : Bool) (j : ℕ) (jl : j = 1∨(j = 0∧l=.low)) :
    Tube.Rod Tube.q s j 2 (L ∘ haze s) where
  fine := inputs.mono fun v => ((v.hazeFamily s).fine here).map (L := L) a.lin
  supp := (support s).mono fun v x n => (congrArg L (v.1 x n)).trans a.lin.map_zero
  est i z m := by
    have g : 1 ≲[loss] gust z := by unfold gust Tube.q; aprice [hThin]
    have e : toll l 0 z ≲[loss] h ^ (2 : ℝ) * gust z ^ j := by
      rcases jl with rfl|⟨rfl, rfl⟩
      · cases l <;> simp [toll] <;> aprice [g]
      · simp [toll]; exact .refl _
    exact ((haze_cost a s m.right).tilt.mono e).bound i

private theorem hard_speck (a : Slot l L) (s : Bool) (n : Ev (k ≠ 0)) (v : ℝ)
    (b : ∀ z : Hy (V 4), toll l k z ≲[loss] h ^ v) :
    Tube.Speck Tube.q s v (Tube.mapC L ∘ tones k) where
  fine := inputs.mono fun t => ((t.tonesFamily k).fine here).map (L := Tube.mapC L) (Tube.mapC_lin a.lin)
  supp := (support s).mono fun t x j =>
    (congrArg (Tube.mapC L) (t.2 k x j)).trans (Tube.mapC_lin a.lin).map_zero
  est i z m := by
    simp only [pow_zero, mul_one]
    exact ((tones_cost a s n m.right).tilt.mono (b z)).bound i
  rapid z m away := by
    change ¬ ‖Tube.transverse z‖ ≲[loss] h ^ (1 : ℝ) at away
    exact tiny ((tones_cost a s n m.right).hard n (by unfold gauge; aprice [away, hThin])) []

theorem single (a : Slot l L) (s : Bool) (k : Hy Tube.Charge) (n : Ev (k s ≠ 0)) :
    Tube.Speck Tube.q s (match l with | .low => 2 | .high => 0) (Tube.mapC L ∘ tones k) := by
  have t : Ev (k ≠ 0) := n.mono fun v g => v (by rw [g]; rfl)
  refine hard_speck a s t _ (fun z => ?_ )
  have e : Ev (toll l k z = h * l.max ∨ toll l k z = l.max) :=
    t.mono fun u => by rw [toll.eq_def, ite_eq_right u]; split; exact .inl rfl; exact .inr rfl
  unfold Level.max at e
  cases l <;> simp only at e ⊢ <;> aprice [e, hThin]

theorem both (a : Slot l L) (s : Bool) (k : Hy Tube.Charge) (n : Ev (Tube.Mixed k)) :
    Tube.Speck Tube.q s (match l with | .low => 3 | .high => 1) (Tube.mapC L ∘ tones k) := by
  have t : Ev (k ≠ 0) := n.mono fun v g => v s (by rw [g]; rfl)
  refine hard_speck a s t _ (fun z => ?_ )
  have e : Ev (toll l k z = h * l.max) :=
    filter_all _ => by rw [toll.eq_def, ite_eq_right ¡t, ite_eq_left ¡n]
  unfold Level.max at e
  cases l <;> simp only at e ⊢ <;> aprice [e, hThin]
end

theorem inputsAt [DivAPI] [Tube.Pick] : Tube.InputsAt where
  toMargins := margins
  exactHist := exactHist
  geom := geometry
  agrees := agrees
  full := full
  targetTiny := targetTiny
  calmEst := calmEst here
  hazeI s := haze_rod slot_I s _ (.inr ⟨rfl, rfl⟩)
  hazeU s := haze_rod slot_U s _ (.inr ⟨rfl, rfl⟩)
  hazeB s := haze_rod slot_b s _ (.inl rfl)
  hazeA s := haze_rod slot_a s _ (.inl rfl)
  basic := basic
  little := little
  toneI := single slot_I
  toneU := single slot_U
  toneB := single slot_b
  toneA := single slot_a
  mixedE := both slot_e
  mixedA := both slot_a

omit [SlabAPI] in
theorem winding : Tube.Winding where
  many := reel.tune.many
  subpower := by
    simp [Tube.Size]; exact reel.tune.subpower
  turns s k n := by
    have e [UIdx] : Tube.w ^ (-2 : ℝ) = (Tube.w ^ 2)⁻¹ := by rw [Real.rpow_neg Tube.wpos.le, Real.rpow_ofNat]
    simp only [e]
    exact reel.tune.gap s k n

theorem ready [DivAPI] : Tube.Ready where
  location := by
    obtain ⟨l, u⟩ := load.good.geometry.peel.star
    exact .of_forall (show D.star ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  winds := winding
  inputs := inputs
  atPick := inputsAt

end Package

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel
