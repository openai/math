module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceTicker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # The polar disk and its dynamics -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Polar disk coordinates

Maps between the closed disk and the angular cap at heights
`≥ high d`.
-/

open Stat Core.Toll

@[expose] def scan (d : ℝ) : V 3 →L[ℝ] V 2 := d⁻¹ • row

lemma scan_apply (d : ℝ) (x : V 3) : scan d x = read d x := rfl

lemma compact_disk : IsCompact disk := isCompact_rad_le _

namespace Disk

variable {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/2)) {x : V 3} {y : V 2}
include hd

private lemma lt_one : d < 1 := hd.2.trans (by norm_num)

lemma high_pos : 0 < high d := Real.sqrt_pos.mpr <| sub_pos.mpr <|
  pow_lt_one₀ hd.1.le (lt_one hd) (by decide)

lemma scaled (hy : y ∈ disk) : rad (d • y) ≤ d := by
  rw [rad_smul, abs_of_pos hd.1]
  exact mul_le_of_le_one_right hd.1.le hy

lemma rad_north (hy : y ∈ disk) : rad (north d y) = 1 :=
  rad_cap ((scaled hd hy).trans (lt_one hd).le)

lemma cd (hy : y ∈ disk) : ContDiffAt ℝ ∞ (north d) y :=
  (cd_cap ((scaled hd hy).trans_lt (lt_one hd))).comp y
    (contDiffAt_id.const_smul d)

lemma north_high (hy : y ∈ disk) : high d ≤ north d y 2 := by
  rw [north, cap_last, ← rad_sq]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (rad_nonneg _) (scaled hd hy) _) _)

lemma read_north (y : V 2) : read d (north d y) = y := by
  rw [read, north, row_cap, inv_smul_smul₀ hd.1.ne']

lemma north_read (hx : rad x = 1) (hp : 0 ≤ x 2) : north d (read d x) = x := by
  rw [north, read, smul_inv_smul₀ hd.1.ne', cap_row hx hp]

lemma read_mem (hx : rad x = 1) (hh : high d ≤ x 2) : read d x ∈ disk := by
  change rad _ ≤ 1
  rw [read, rad_smul, abs_of_pos (inv_pos.mpr hd.1), inv_mul_le_iff₀ hd.1, mul_one]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hd.1.le
  have e := rad_eq_one.mp hx
  rw [square x, ← rad_sq] at e
  have f : 1-d^2 ≤ (x 2)^2 := Real.sqrt_le_iff.mp hh |>.2
  linarith only [e,f]

end Disk

/-!
## Comparing polar turns

We use both a strict margin to the target and exponentially
summable errors against a limiting sequence. Comparisons are on
the closed disk in the polar coordinates.
-/

namespace Compare

variable {a b c : Turn (V 2)} {δ ε σ : ℝ}

/-- Leave an offset unchanged. -/
lemma triangle (hab : a.Near b δ 0) (hbc : b.Near c ε σ) :
    a.Near c (δ+ε) σ where
  map x hx := (dist_triangle _ _ _).trans (add_le_add (hab.map x hx) (hbc.map x hx))
  deriv x hx := by
    simpa only [sub_add_sub_cancel] using norm_add_le_of_le (hab.deriv x hx) (hbc.deriv x hx)
  cost x hx := by
    have h := hab.cost x hx
    rw [sub_zero] at h
    rw [show a.cost x - c.cost x - σ = a.cost x - b.cost x + (b.cost x - c.cost x - σ) by abel]
    exact (abs_add_le ..).trans (add_le_add h (hbc.cost x hx))

lemma weaken (hab : a.Near b δ σ) (he : δ ≤ ε) : a.Near b ε σ :=
  ⟨fun x hx => (hab.map x hx).trans he, fun x hx => (hab.deriv x hx).trans he,
    fun x hx => (hab.cost x hx).trans he⟩

private def sample (a : Turn (V 2)) (y : V 2) :=
  (a.go y, fderiv ℝ a.go y, a.cost y)

private lemma near_iff : a.Near b δ 0 ↔ ∀ x ∈ disk, dist (sample a x) (sample b x) ≤ δ := by
  simp only [sample, Prod.dist_eq, max_le_iff, Real.dist_eq]
  constructor
  · intro h x hx
    exact ⟨h.map x hx, by rw [dist_eq_norm]; exact h.deriv x hx,
      by simpa using h.cost x hx⟩
  · intro h
    refine ⟨fun x hx => (h x hx).1, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← dist_eq_norm]
      exact (h x hx).2.1
    · rw [sub_zero]
      exact (h x hx).2.2

lemma flip (h : a.Near b δ 0) : b.Near a δ 0 :=
  near_iff.mpr fun x hx => (dist_comm ..).trans_le (near_iff.mp h x hx)

private lemma continuous (ha : a.Regular 1 0) : ContinuousOn (sample a) disk := by
  intro x hx
  have hf := ha.smooth x hx
  exact (hf.continuousAt.prodMk (((hf.fderiv_right (m := 0) (by decide)).continuousAt).prodMk
    (ha.cost x hx).continuousAt)).continuousWithinAt

lemma bounded (ha : a.Regular 1 0) (hb : b.Regular 1 0) : ∃ δ, a.Near b δ 0 := by
  obtain ⟨C,hC⟩ := compact_disk.exists_bound_of_continuousOn
    ((continuous ha).sub (continuous hb))
  exact ⟨C, near_iff.mpr fun x hx => by rw [dist_eq_norm]; exact hC x hx⟩

variable {ι : Type} {l : Filter ι} {f : ι → Turn (V 2)}

lemma eventually_near (hg : TendsCOn 1 l (fun i => (f i).go) a.go disk)
    (hc : TendsCOn 0 l (fun i => (f i).cost) a.cost disk)
    (hε : 0 < ε) : ∀ᶠ i in l, (f i).Near a ε 0 := by
  have h : TendsCOn 0 l (fun i => sample (f i)) (sample a) disk :=
    fun x hx => ((hg x hx).of_le (by decide)).prodMk
      (((hg x hx).fderiv_right (by decide)).prodMk (hc x hx))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn compact_disk) ε hε]
    with i hi
  exact flip (near_iff.mpr fun x hx => (hi x hx).le)

private def diff (w : ℝ) (a b : Turn (V 2)) : Turn (V 2) :=
  ⟨w • (a.go - b.go), w • (a.cost - b.cost)⟩

private lemma sample_diff (w : ℝ) (ha : a.Regular 1 0) (hb : b.Regular 1 0)
    {x : V 2} (hx : x ∈ disk) :
    sample (diff w a b) x = w • (sample a x - sample b x) := by
  have hf := (ha.smooth x hx).differentiableAt (by decide)
  have hg := (hb.smooth x hx).differentiableAt (by decide)
  simp only [sample, diff, fderiv_const_smul (hf.sub hg), fderiv_sub hf hg]
  rfl

lemma weighted {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (ha : a.Regular 1 0) (hf : ∀ i, (f i).Regular 1 0)
    (hg : TendsCOn 1 l (fun i x => w i • ((f i).go x - a.go x)) (fun _ => 0) disk)
    (hc : TendsCOn 0 l (fun i x => w i • ((f i).cost x - a.cost x)) (fun _ => 0) disk)
    (hε : 0 < ε) : ∀ᶠ i in l, (f i).Near a (ε / w i) 0 := by
  let z : Turn (V 2) := ⟨(fun _ => 0),(fun _ => 0)⟩
  have e (x : V 2) : sample z x = 0 := by simp [sample,z]
  filter_upwards [eventually_near (f := fun i => diff (w i) (f i) a) (a := z) hg hc hε] with i hi
  apply near_iff.mpr
  intro x hx
  have hx' := near_iff.mp hi x hx
  rw [sample_diff _ (hf i) ha hx, e, dist_zero_right, norm_smul, Real.norm_of_nonneg (hw i).le]
    at hx'
  rw [dist_eq_norm, le_div_iff₀' (hw i)]
  exact hx'

end Compare

/-!
## From tickets to polar turns

Using the same chart on the disk throughout.
-/

lemma Ticker.Window.polar {a b : Ticker} {w : ℝ} (h : a.Window w b) (β d t u : ℝ) :
    polarTurn β d b t u = polarTurn β d a (w+t) (w+u) := by
  simp only [polarTurn, h.go, h.fee]

namespace Polar
open SmoothBranching.Extensions

variable {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/2)) {a : Ticker} {t u : ℝ}
include hd

private lemma ne {x} (hx : x ∈ disk) : north d x ≠ 0 :=
  rad_pos_iff.mp <| (Disk.rad_north hd hx).symm ▸ zero_lt_one

lemma regular {β : ℝ} {k j : ℕ∞ω} (hk : k ≤ ∞) (hj : j ≤ k)
    (h : ∀ y : V 3, y ≠ 0 → ContDiffAt ℝ k (fun z => a.ticket (t,u,z)) y) :
    (polarTurn β d a t u).Regular k j := by
  have hh x (hx : x ∈ disk) := (h _ (ne hd hx)).comp x ((Disk.cd hd hx).of_le hk)
  exact ⟨fun x hx => (scan d).contDiff.contDiffAt.comp x (hh x hx).fst,
    fun x hx => ((hh x hx).snd.div_const β).of_le hj⟩

private lemma input (t u : ℝ) {x} (hx : x ∈ disk) :
    ContDiffAt ℝ ∞ (fun y => (t,u,north d y)) x :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk (Disk.cd hd hx))

lemma near [SpeedAPI] (β : ℝ) {ι : Type} {l : Filter ι} {b : ι → Ticker}
    (h : a.RegularLimit l b) (t u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (polarTurn β d (b i) t u).Near (polarTurn β d a t u) ε 0 := by
  have hh x (hx : x ∈ disk) := ((input hd t u hx).of_le
    (by decide : (3:ℕ∞ω) ≤ ∞)).tendsCAt.andThen (h.ticket t u (ne hd hx))
  exact Compare.eventually_near
    (fun x hx => (((hh x hx).fst.andThen
      (scan d).contDiff.contDiffAt.tendsCAt).of_le (by decide)))
    (fun x hx => ((hh x hx).snd.andThen
      (contDiff_id.div_const β).contDiffAt.tendsCAt).of_le (by decide)) hε

lemma fast {β : ℝ} {b : ℕ → Ticker} {r : ℝ}
    (h : ∀ y : V 3, y ≠ 0 →
      Fading 2 r (fun n => (b n).ticket) a.ticket (t,u,y))
    (ha : (polarTurn β d a t u).Regular 1 0)
    (hb : ∀ n, (polarTurn β d (b n) t u).Regular 1 0) :
    ∀ᶠ n in atTop, (polarTurn β d (b n) t u).Near (polarTurn β d a t u) (1 / boost r n) 0 := by
  have hh x (hx : x ∈ disk) := ((input hd t u hx).of_le
    (by decide : (2:ℕ∞ω) ≤ ∞)).tendsCAt.andThen (h _ (ne hd hx))
  refine Compare.weighted (boost_pos _) ha hb ?_ ?_ zero_lt_one
  · intro x hx
    have hg := (hh x hx).fst.andThen (scan d).contDiff.contDiffAt.tendsCAt
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, Prod.smul_fst, Prod.fst_sub,
      Prod.fst_zero, map_zero, map_smul, map_sub] at hg
    exact hg.of_le (by decide)
  · intro x hx
    have hc := (hh x hx).snd.andThen (contDiff_id.div_const β).contDiffAt.tendsCAt
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, Prod.smul_snd, Prod.snd_sub,
      Prod.snd_zero, id_eq, zero_div, smul_eq_mul, mul_div_assoc, sub_div] at hc
    exact hc.of_le (by decide)

end Polar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
