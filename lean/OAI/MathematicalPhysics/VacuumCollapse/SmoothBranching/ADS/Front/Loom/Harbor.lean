module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Strung
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Recovery

/-!
# Dispersion of frame synthesis

To estimate the TT* kernel at a short lag we can vary the rake:
use invariance of the cross-gram, and switch to a rake adapted
to the lag (at very short lag just use Bernstein).

Packets contributing at specified points at both times have centers
spatially localized at both times. Thus they fall in an angular
cap, by nonfocusing. At one time, group these labels by radius
interval. In one resulting group we may apply the cluster estimate,
by phase-space localization. This controls the sum of squares.

* `cap_left`: phase-space proximity from a radial bin.
* `Pier.flash`: kernel estimate.
* `provideShore`: the bound after varying the rake (for longer lags).

Then elementary TT* for the endpoint estimate (`Toll.tt`). Use
compactness and vary an optimizer in the direction of a single
evaluation; this bypasses issues of time regularity in the choice
of a spatial maximum point. Transfer from constant paths to our
one-dimensional T paths (`Toll.path`). Specialize to frame synthesis
and integrate the lag bound (`voyage`).

Finally derive our Strichartz estimate for X. On one time cell
at one high frequency, analyze to T and use `voyage` on
synthesis to estimate the spectrally truncated wave. Then sum
in time (`surge_high`), extend by density and use spectral
resolution to conclude (`float_surge`, `endpoint`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section
open scoped Ultra.Grow Ultra.VPrice

open Ultra RM Micro WGeo WGeo.Ray
open scoped ComplexConjugate Matrix Real

/-! ## Angular caps -/

theorem left_tr (v : Point) : leftMomentum v = (S3.rotate v.1)ᵀ *ᵥ v.2 := by
  rw [← S3.rotate_inv]
  rfl

open scoped Matrix.Norms.Elementwise in
theorem left_diff (v u : Hy Point) :
    ‖leftMomentum v - leftMomentum u‖ ≲[.base] ‖v.2 - u.2‖ + dist v.1 u.1 * ‖u.2‖ := by
  simp only [left_tr]
  have a := compact_base (S3.cm_rotate (k := 1)).continuous v.1
  have b := cm_base_lip S3.cm_rotate v.1 u.1
  have h : Ev (0 ≤ dist v.1 u.1) := .of_forall dist_nonneg
  mvgrow! [a, b, h]

def slip (w : ℝ) (v : Point) := ⌊w * rad v.2⌋₊

theorem radial_gap {w : ℝ} (hw : 0 < w) {v u : Point} (e : slip w v = slip w u) :
    w * |rad v.2 - rad u.2| ≤ 1 := by
  have band (x : Point) :
      w * rad x.2 ∈ Set.Icc (slip w x : ℝ) (slip w x + 1) :=
    ⟨Nat.floor_le (mul_nonneg hw.le (rad_nonneg _)), (Nat.lt_floor_add_one _).le⟩
  have h := band v
  rw [e] at h
  rw [← abs_of_pos hw, ← abs_mul, abs_le]
  constructor <;> linarith only [h.1, h.2, (band u).1, (band u).2]

theorem freq_gap (v u : Point) (hu : u.2 ≠ 0) :
    ‖v.2 - u.2‖ ≤
      rad v.2 * dist (aim v).2 (aim u).2 + |rad v.2 - rad u.2| := by
  have e : rad v.2 • (dir v.2 - dir u.2) + (rad v.2 - rad u.2) • dir u.2 = v.2 - u.2 := by
    rw [smul_sub, sub_smul, rad_smul_dir, rad_smul_dir]
    abel
  rw [← e]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (rad_nonneg _), norm_smul, Real.norm_eq_abs, dist_eq_norm]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _)
    ((norm_le_rad _).trans (rad_dir hu).le))

theorem Weather.aim_cap [FlowTheory] {g : Metric} (hg : Weather g)
    {s t : ℝ} (ht : |t-s| ≤ 1) (d) {v u : Point} (hv : v.2 ≠ 0) (hu : u.2 ≠ 0) :
    |t-s| * dist (aim v).2 (aim u).2 ≤
      10 * (dist v.1 u.1 + dist (flow g d s t v).1 (flow g d s t u).1) := by
  rw [hg.aim_eq d s t hv, hg.aim_eq d s t hu]
  exact (hg.occupancy d ht (v := aim v) (v' := aim u) (rad_dir hv) (rad_dir hu)).lower

section

variable [Request] [Design] [Scene] [FlowTheory]
variable {p R s t : Hy ℝ} {g : Hy Metric} (hg : Ev (Weather g))
include hg

theorem cap_left (hs : RakeScale p R) (ht : Ev (|t-s| ≤ 1)) (lag : R ≲[faint] |t-s|)
    {d : Hy Sense} {v u : Hy Point} (hv : Ev (rad v.2 ∈ belt p 45)) (hu : Ev (rad u.2 ∈ belt p 45))
    (h : dist v.1 u.1 ≲[faint] rakeWidth p R)
    (k : dist (flow g d s t v).1 (flow g d s t u).1 ≲[faint] rakeWidth p R)
    (he : Ev (slip (rakeWidth p R) v = slip (rakeWidth p R) u)) :
    rakeWidth p R * ‖leftMomentum v - leftMomentum u‖ ≲[faint] 1 := by
  have nv := (hs.p_pos.and hv).mono (fun a => momentum_ne a.1 a.2)
  have nu := (hs.p_pos.and hu).mono (fun a => momentum_ne a.1 a.2)
  have ang : R * dist (aim v).2 (aim u).2 ≲[faint] rakeWidth p R := by
    have h1 := (((hg.and ht).and nv).and nu).mono
      (fun a => a.1.1.1.aim_cap a.1.1.2 d a.1.2 a.2)
    have h2 : Ev (0 ≤ dist (aim v).2 (aim u).2) := .of_forall dist_nonneg
    aprice [h1, h2, lag, h, k]
  have hw : Ev (0 < rakeWidth p R) := by aprice [taut hs]
  have gap : rakeWidth p R * ‖v.2 - u.2‖ ≲[faint] 1 := by
    have hr := (hw.and he).mono (fun a => radial_gap a.1 a.2)
    aprice [nu.mono (fun a => freq_gap v u a), ang, hr, taut hs, belt_bound hs.p_pos 45 hv]
  aprice [gap, h, left_diff v u, belt_bound hs.p_pos 46 (hu.mono norm_in), taut hs]

end

/-! ## Summing -/

abbrev buoy (r : Rake) (d : Sense) (s : ℝ) (j : Fin r.n) : Point :=
  (r.pos s d j, r.freq s d j)

abbrev glint (r : Rake) (d : Sense) (s : ℝ) (x : S3) (j : Fin r.n) :=
  face x ((pane r s d).col j)

def sparkle (r : Rake) (d : Sense) (s t : ℝ) (x y : S3) :=
  ∑ j, glint r d s x j * conj (glint r d t y j)

section
variable [Request] [Design] [Scene] [Yard]

structure Pier (p R : Hy ℝ) (r : Hy Rake) (d : Hy Sense) (s : Hy ℝ) : Prop where
  calm : Ev (Weather Yard.dome)
  rack : Rack p R (buoy r d s) (pane r s d)
  vel (j : [UIdx] → Fin r.n) : Ev (rad (buoy r d s j).2 ∈ belt p 45)
  aground (t : Hy ℝ) (j : [UIdx] → Fin r.n) :
    Ev (flow Yard.dome d s t (buoy r d s j) = buoy r d t j)

namespace Pier

variable {p R s t : Hy ℝ} {r : Hy Rake} {d : Hy Sense}

theorem tuned (h : Pier p R r d s) (j : [UIdx] → Fin r.n) :
    Tuned p ((pane r s d).col j) :=
  belt_tuned (taut h.rack.scale).1 22 (h.rack.band j)

variable [BaseAPI] [TranslateAPI]
variable {i j : [UIdx] → Fin r.n} {x y : Hy S3}

theorem glows (h : Pier p R r d s) (x : Hy S3) (j : [UIdx] → Fin r.n) :
    ‖glint r d s x j‖ ≲[coarse] 1 := by
  have h1 : ‖glint r d s x j‖ ≲[faint] (massWidth p R)⁻¹ :=
    peak (h.rack.packet j) (h.tuned j) h.rack.scale x
  exact (h1.mono (show faint ≤ coarse from Budget.subpow_le_poly ..)).trans
    (by aprice [taut h.rack.scale, h.rack.scale.p_poly])

theorem points (h : Pier p R r d s) (hj : 1 ≲[coarse] ‖glint r d s x j‖) :
    dist x (buoy r d s j).1 ≲[faint] rakeWidth p R := by
  by_contra hz
  have h1 : ‖glint r d s x j‖ ≺[coarse] 1 :=
    tail (h.rack.packet j) (h.tuned j) h.rack.scale hz
  exact h1 hj

theorem close (h : Pier p R r d s) (hi : 1 ≲[coarse] ‖glint r d s x i‖)
    (hj : 1 ≲[coarse] ‖glint r d s x j‖) :
    dist (buoy r d s i).1 (buoy r d s j).1 ≲[faint] rakeWidth p R := by
  exact .trans (.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle_left _ _ x)))
    ((h.points hi).add (h.points hj))

variable [FlowTheory]

theorem together (h : Pier p R r d s) (k : Pier p R r d t)
    (ht : Ev (|t-s| ≤ 1)) (lag : R ≲[faint] |t-s|)
    (hi : 1 ≲[coarse] ‖glint r d s x i‖) (hj : 1 ≲[coarse] ‖glint r d s x j‖)
    (ki : 1 ≲[coarse] ‖glint r d t y i‖) (kj : 1 ≲[coarse] ‖glint r d t y j‖)
    (he : Ev (slip (rakeWidth p R) (buoy r d s i) = slip (rakeWidth p R) (buoy r d s j))) :
    Packet p R (buoy r d s i) ((pane r s d).col j) := by
  have near := h.close hi hj
  refine Wrapped.shift (h.rack.packet j) near
    (cap_left h.calm h.rack.scale ht lag (d := d) (h.vel i) (h.vel j) near ?_ he)
  have same : Ev (dist (flow Yard.dome d s t (buoy r d s i)).1
      (flow Yard.dome d s t (buoy r d s j)).1 = dist (buoy r d t i).1 (buoy r d t j).1) :=
    ((h.aground t i).and (h.aground t j)).mono (fun a => by rw [a.1, a.2])
  ugrow [same, k.close ki kj]

abbrev Glow (r : Hy Rake) (d : Hy Sense) (s : Hy ℝ) (x : Hy S3)
    (S : [UIdx] → Finset (Fin r.n)) : Prop :=
  ∀ j : ([UIdx] → Fin r.n), Ev (j ∈ S) → 1 ≲[coarse] ‖glint r d s x j‖

variable [∀ [UIdx], Nonempty (Fin r.n)] {S : [UIdx] → Finset (Fin r.n)}
variable (h : Pier p R r d s) (k : Pier p R r d t)
variable (ht : Ev (|t-s| ≤ 1)) (lag : R ≲[faint] |t-s|)
include h k ht lag

theorem group (gx : Glow r d s x S) (gy : Glow r d t y S) (m : Hy ℕ)
    (he : Ev (∀ i ∈ S, slip (rakeWidth p R) (buoy r d s i) = m)) :
    (∑ j ∈ S, ‖glint r d s x j‖ ^ 2) ≲[faint] (massWidth p R)⁻¹ ^ 2 := by
  have e : Ev (∃ i, ∀ j ∈ S, i ∈ S) := .of_forall (by
    intro
    by_cases hv : S.Nonempty
    · obtain ⟨i,hi⟩ := hv
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨Classical.ofNonempty, fun j hj => (hv ⟨j,hj⟩).elim⟩)
  obtain ⟨i,hi⟩ := ev_exists'.mp e
  refine cluster h.rack.scale (a := 2 ^ 22 * p) ?_ (by ugrow []) ?_ ?_
    (y := (buoy r d s i).1) (ξ := leftMomentum (buoy r d s i)) ?_ h.rack.bessel x
  · exact (taut h.rack.scale).1.mono (fun h => by linarith)
  · exact ev_forall'.mpr (fun j => (h.rack.band j).mono fun e _ _ hn => (e hn).2)
  · exact .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (Finset.card_le_univ _)))) h.rack.count
  · intro j hj
    have hm := ((hi.all j).and hj).mono (fun a => a.1 a.2)
    exact h.together k ht lag (gx i hm) (gx j hj) (gy i hm) (gy j hj)
      (((he.and hm).and hj).mono (fun a => by rw [a.1.1 _ a.1.2, a.1.1 _ a.2]))

theorem bright (gx : Glow r d s x S) (gy : Glow r d t y S) :
    (∑ j ∈ S, ‖glint r d s x j‖ ^ 2) ≲[faint] p^2 / R := by
  let A : Hy ℝ := rakeWidth p R * (2 ^ 45 * p)
  let L : Hy (Finset ℕ) := Finset.range (⌊A⌋₊ + 1)
  let id : [UIdx] → Fin r.n → ℕ := fun i => slip (rakeWidth p R) (buoy r d s i)
  let f : [UIdx] → Fin r.n → ℝ := fun j => ‖glint r d s x j‖ ^ 2
  have hp := taut h.rack.scale
  have hw : Ev (0 < rakeWidth p R) := by aprice [hp]
  have hall : Ev (∀ i, id i ∈ L) :=
    ev_forall'.mpr (fun i => ((h.vel i).and hw).mono (fun a =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_mul_of_nonneg_left a.1.2 a.2.le)))))
  have count : Ev (↑L.card ≤ A + 1) := by
    filter_upwards [show Ev (0 ≤ A) by unfold A; aprice [hp]] with _ h
    simp [L, Nat.floor_le h]
  have split := hall.mono (fun h => Finset.sum_fiberwise_of_maps_to (s := S)
    (fun i _ => h i) f)
  have z : (∑ m ∈ L, ∑ j ∈ S with id j = m, f j) ≲[faint] ↑L.card * (massWidth p R)⁻¹ ^ 2 :=
    GRel.hsum_const (fun m _ => h.group k ht lag
      (fun j hj => gx j (hj.mono fun a => (Finset.mem_filter.mp a).1))
      (fun j hj => gy j (hj.mono fun a => (Finset.mem_filter.mp a).1))
      m (.of_forall (fun _ hj => (Finset.mem_filter.mp hj).2)))
  unfold A at count
  change (∑ j ∈ S, f j) ≲[faint] p^2 / R
  aprice [hp, count, split, z]

omit h k ht lag [BaseAPI] [TranslateAPI] [FlowTheory] [Yard] [Request] [Design] [Scene] in
theorem soft {J : Type} [Fintype J] (a b : J → ℂ) :
    let z : ℝ := (Fintype.card J + 1 : ℝ)⁻¹
    let s := Finset.univ.filter (fun j => z ≤ ‖a j‖ * ‖b j‖)
    ‖∑ j, a j * conj (b j)‖ ≤ (∑ j ∈ s, ‖a j‖ ^ 2) + (∑ j ∈ s, ‖b j‖ ^ 2) + 1 := by
  intro z s
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  calc
    _ ≤ ∑ j : J, ((if z ≤ ‖a j‖ * ‖b j‖ then ‖a j‖ ^ 2 + ‖b j‖ ^ 2 else 0) + z) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact le_add_of_le_of_nonneg
          (by nlinarith only [sq_nonneg (‖a j‖ - ‖b j‖), sq_nonneg ‖a j‖, sq_nonneg ‖b j‖])
          (by unfold z; positivity)
      · rw [zero_add]
        exact le_of_not_ge ‹_›
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)

theorem flash (x y : Hy S3) :
    ‖sparkle r d s t x y‖ ≲[faint] p^2 / R := by
  let S : [UIdx] → Finset (Fin r.n) := Finset.univ.filter (fun j =>
    (Fintype.card (Fin r.n) + 1 : ℝ)⁻¹ ≤ ‖glint r d s x j‖ * ‖glint r d t y j‖)
  have i : Glow r d s x S := by
    intro j hj
    aprice [h.rack.count, k.glows y j, hj.mono (fun a => (Finset.mem_filter.mp a).2)]
  have j : Glow r d t y S := by
    intro j hj
    aprice [h.rack.count, h.glows x j, hj.mono (fun a => (Finset.mem_filter.mp a).2)]
  have a := h.bright k ht lag i j
  have e : Ev (|t-s| = |s-t|) := .of_forall (abs_sub_comm ..)
  have b := k.bright h ((e.and ht).mono fun a => a.1 ▸ a.2) (by ugrow [lag, e]) j i
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (soft (glint r d s x) (glint r d t y))))
    ((a.add b).add (by aprice [taut h.rack.scale]))

end Pier
end

/-! ## Invariance in the rake scale -/

theorem sum_col {I K : Type} [Fintype I] (M : MatOp I K) (u : Arr I) :
    ∑ i, u i • M.col i = M u := by
  have h : projOp Set.univ u = u := funext fun i => by simp [projOp, diagOp]
  rw [compress_eq, Finset.coe_univ, h]

def ribbon (r : Rake) (d : Sense) (s t : ℝ) : Op :=
  pane r s d ⊚ (pane r t d)†

theorem sparkle_eq (r d s t x y) :
    sparkle r d s t x y =
      face x (fun k => conj (face y ((ribbon r d t s).col k))) := by
  have e : (fun k => conj (face y ((ribbon r d t s).col k))) =
      ∑ j, conj (glint r d t y j) • (pane r s d).col j := by
    funext k
    rw [ribbon, MatOp.mul_col, ← sum_col, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, MatOp.col_apply, MatOp.dag_get, map_mul,
        starRingEnd_self_apply, mul_comm]
    rfl
  rw [e, map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, smul_eq_mul, mul_comm])

theorem sparkle_swap [Action.KitPt] [BaseAPI] (g : Metric) {p}
    (h : Engine (chassis p) (motor p)) (hp : 0 < p)
    {c c' : Coil} (hc : c.Spans p) (hc' : c'.Spans p) (z z' d s t x y) :
    sparkle (c.frame g p z) d s t x y = sparkle (c'.frame g p z') d s t x y := by
  have e : ribbon (c.frame g p z) d t s = ribbon (c'.frame g p z') d t s := by
    simp only [ribbon, Coil.pane_frame]
    change c.side p z t d ⊚ (c.side p z s d)† = c'.side p z' t d ⊚ (c'.side p z' s d)†
    cases d <;>
      simp only [Coil.side, wash_cross, c.cross _ _ h hc hp, c'.cross _ _ h hc' hp]
  rw [sparkle_eq, sparkle_eq, e]

theorem sparkle_total (r : Rake) (d s t x y) :
    ‖sparkle r d s t x y‖ ≤ (∑ j, ‖glint r d s x j‖ ^ 2) + (∑ j, ‖glint r d t y j‖ ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith only [sq_nonneg (‖glint r d s x j‖ - ‖glint r d t y j‖)]

variable [Request] [Design] [Scene]

/-- Lag estimate needed instead of the packet construction. -/
class Shore [RakeData] : Prop where
  safe {p R : Hy ℝ} (hs : RakeScale p R) (z : Hy ℝ) (d : Hy Sense)
    {s t : Hy ℝ} (lag : Ev (|t-s| ≤ 0.001)) (x y : Hy S3) :
    ‖sparkle (rake p R z) d s t x y‖ ≲[faint] p^3 / (1 + p * |t-s|)

section
variable [Yard] [CoilAPI] [Action.Kit] [Tailwind] [BaseAPI] [TranslateAPI] [FlowTheory]
variable {p R : Hy ℝ}

attribute [local instance] provideRakeData providePositive provideBasic provideDynamics

theorem glint_crude (hs : RakeScale p R) (z s : Hy ℝ) (d : Hy Sense) (x : Hy S3) :
    (∑ j, ‖glint (rake p R z) d s x j‖ ^ 2) ≲[faint] (p * √p) ^ 2 := by
  let r : Hy Rake := rake p R z
  refine cost_sq_dual (fun c hc => ?_)
  have t := belt_tuned (taut hs).1 22 ((RakeBasic.structured hs z).mono (fun h =>
    Tone.sum (t := Finset.univ) (fun i _ => (pane_tone h.toTight s d i).smul (c i))))
  have e : OMB faint 1 1 (pane r s d) 1 := ⟨1, pane_cost hs z s d, by ugrow []⟩
  have g := compress_cost Finset.univ e hc
  have k := t.point (hs.p_pos.mono le_of_lt) x
  simp only [map_sum, map_smul, smul_eq_mul] at k
  unfold r at g
  unfold glint
  ugrow [k,g.norm]

variable [SnapAPI] [KernelAPI] [SpatAPI]

theorem pier (hs : RakeScale p R) {z s : Hy ℝ} (ht : Ev (|s-z| ≤ 0.003 * R)) (d : Hy Sense) :
    Pier p R (rake p R z) d s where
  calm := Tailwind.calm
  rack := panels hs ht d
  vel j := ((RakeBasic.structured hs z).and ht).mono (fun a =>
    radial_in (a.1.freq_band s a.2 d j))
  aground t j := (RakeDynamics.rays hs z).mono (fun h => h s t d j)

theorem provideShore : Shore where
  safe {p R} hs z d {s t} lag x y := by
    by_cases lo : p * |t-s| ≲[faint] 1
    · exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (sparkle_total ..)))
        (((glint_crude hs z s d x).add (glint_crude hs z t d y)).trans (by aprice [lo]))
    let L : Hy ℝ := 1000 * |t-s|
    have hL : RakeScale p L :=
      ⟨hs.p_pos, by unfold L; aprice [lo], lag.mono (fun h => by unfold L; linarith),
        by unfold L; aprice [lo], hs.p_poly⟩
    have : ∀ [UIdx], Nonempty (Fin (rake p L s).n) := by
      intro; exact ⟨⟨0, RakePositive.pos ..⟩⟩
    have e : Ev (‖sparkle (rake p R z) d s t x y‖ = ‖sparkle (rake p L s) d s t x y‖) := by
      filter_upwards [engine hs.p_pos, hs.p_pos, (charge hs).spans, (charge hL).spans]
        with _ he hp hc hc'
      rw [canonical, canonical, sparkle_swap _ he hp hc hc' z s]
    have ps := pier hL (s := s) (z := s)
      (hL.R_pos.mono fun h => by rw [sub_self, abs_zero]; positivity) d
    have pt := pier hL (s := t) (z := s)
      (.of_forall (by intro; unfold L; linarith only [abs_nonneg (t-s)])) d
    have g := ps.flash pt (lag.mono fun h => by linarith) (by unfold L; ugrow []) x y
    exact .trans (by ugrow [e,g]) (show p^2 / L ≲[faint] _ by unfold L; aprice [lo])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Loom.provideShore

end

section
open MeasureTheory Filter
open scoped Real ComplexConjugate Topology

/-! ## Elementary TT* -/

section
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

omit [Nonempty K] in
theorem roof_cont {X : Type} [TopologicalSpace X] {f : X → K → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ⨆ k, f x k) := by
  simpa only [Set.image_univ, iSup] using
    (isCompact_univ.continuous_sSup (f := f) hf)

omit [Nonempty K] in
theorem roof_ge {f : K → ℝ} (hf : Continuous f) (k) :
    f k ≤ ⨆ j, f j :=
  le_ciSup (isCompact_range hf).bddAbove k

theorem roof_attains {f : K → ℝ} (hf : Continuous f) :
    ∃ k, f k = ⨆ j, f j := by
  obtain ⟨k,_,e⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨k,(roof_ge hf k).antisymm (ciSup_le (fun j => e (Set.mem_univ j)))⟩

end

variable {K E : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Evaluation envelope. -/
def high (b : ℝ → K → E) (t : ℝ) (u : E) :=
  ⨆ k, ‖inner ℂ (b t k) u‖

def loud (b : ℝ → K → E) (I : Set ℝ) (u : E) :=
  ∫ t in I, high b t u ^ 2

structure Toll (b : ℝ → K → E) : Prop where
  cont : Continuous (Function.uncurry b)

namespace Toll
variable {b : ℝ → K → E} (h : Toll b)
include h

omit [CompactSpace K] [Nonempty K] in
theorem slice (t u) : Continuous (fun k => ‖inner ℂ (b t k) u‖) :=
  ((h.cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const).norm

omit [Nonempty K] in
theorem high_bound (t k u) : ‖inner ℂ (b t k) u‖ ≤ high b t u :=
  roof_ge (h.slice ..) _

theorem high_nonneg (t u) : 0 ≤ high b t u :=
  (norm_nonneg _).trans (h.high_bound t (Classical.ofNonempty) u)

theorem high_eq (t u) : ∃ k, ‖inner ℂ (b t k) u‖ = high b t u :=
  roof_attains (h.slice ..)

omit [Nonempty K] in
theorem high_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {u : X → E}
    (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => high b (t x) (u x)) :=
  roof_cont (((h.cont.comp ((ht.comp continuous_fst).prodMk continuous_snd)).inner
    (hu.comp continuous_fst)).norm)

theorem high_add (t u v) : high b t (u+v) ≤ high b t u + high b t v := by
  refine ciSup_le (fun k => ?_)
  rw [inner_add_right]
  exact (norm_add_le ..).trans (add_le_add (h.high_bound ..) (h.high_bound ..))

theorem high_smul (t) (z : ℂ) (u) : high b t (z • u) = ‖z‖ * high b t u := by
  apply le_antisymm
  · refine ciSup_le (fun k => ?_)
    rw [inner_smul_right, norm_mul]
    exact mul_le_mul_of_nonneg_left (h.high_bound ..) (norm_nonneg _)
  · obtain ⟨k,e⟩ := h.high_eq t u
    rw [← e, ← norm_mul, ← inner_smul_right]
    exact h.high_bound ..

theorem high_zero (t) : high b t 0 = 0 := by simpa using h.high_smul t 0 0

omit [Nonempty K] in
theorem span (u) : Continuous (fun t => high b t u) :=
  h.high_cont continuous_id continuous_const

omit [Nonempty K] in
theorem loud_cont [ProperSpace E] {I} (hI : IsCompact I) :
    Continuous (loud b I) :=
  continuous_parametric_integral_of_continuous
    ((h.high_cont continuous_snd continuous_fst).pow 2) hI

theorem loud_smul (I) (z : ℂ) (u) :
    loud b I (z • u) = ‖z‖ ^ 2 * loud b I u := by
  simp only [loud, h.high_smul, mul_pow, integral_const_mul]

theorem max_loud [ProperSpace E] {I} (hI : IsCompact I) :
    ∃ u, ‖u‖ ≤ 1 ∧ ∀ v, loud b I v ≤ loud b I u * ‖v‖ ^ 2 := by
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (by exact ⟨0, by simp⟩) (h.loud_cont hI).continuousOn
  refine ⟨u, by simpa using hu, fun v => ?_⟩
  let w := (‖v‖ : ℂ)⁻¹ • v
  have hw : w ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [w, norm_smul]
    exact inv_mul_le_one
  have e : (‖v‖ : ℂ) • w = v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact smul_inv_smul₀ (by simp [hv]) _

  nth_rw 1 [← e]
  rw [h.loud_smul, Complex.norm_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hm hw) (sq_nonneg _)

variable {I : Set ℝ} (hI : IsCompact I)
include hI

theorem compare {u H} (hu : ∀ t ∈ I, high b t u ≤ H) (v : E) :
    loud b I u ≤ loud b I (u-v) + 2 * H * ∫ t in I, high b t v := by
  have hi w : IntegrableOn (fun t => high b t w ^ 2) I :=
    ((h.span w).pow 2).continuousOn.integrableOn_compact (μ := volume) hI
  have hj := (h.span v).continuousOn.integrableOn_compact (μ := volume) hI
  rw [loud, loud, ← integral_const_mul, ← integral_add (hi _) (hj.const_mul _)]
  refine setIntegral_mono_on (hi _) ((hi _).add (hj.const_mul _)) hI.measurableSet (fun t ht => ?_)
  have k := h.high_add t (u-v) v
  rw [sub_add_cancel] at k
  nlinarith only [k, h.high_nonneg t u, sq_nonneg (high b t u - high b t (u-v)),
    hu t ht, h.high_nonneg t v]

theorem vary {u H} (hu : ∀ t ∈ I, high b t u ≤ H) (hn : ‖u‖ ≤ 1)
    (hm : ∀ v, loud b I v ≤ loud b I u * ‖v‖ ^ 2) (w : E) :
    loud b I u * (inner ℂ u w).re ≤ H * ∫ t in I, high b t w := by
  let M := loud b I u
  have m0 : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  suffices ∀ ε : ℝ, 0 < ε →
      M * (inner ℂ u w).re - ε * (M * ‖w‖ ^ 2 / 2) ≤ H * ∫ t in I, high b t w by
    have ht : Continuous (fun ε : ℝ => M * (inner ℂ u w).re - ε * (M * ‖w‖ ^ 2 / 2)) := by
      fun_prop
    simpa using le_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      (eventually_mem_nhdsWithin.mono this)
  intro ε hp
  apply le_of_mul_le_mul_left _ hp
  have a := (h.compare hI hu ((ε : ℂ) • w)).trans (add_le_add_left (hm _) _)
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_of_nonneg hp.le] at a
  simp only [show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl,
    Complex.re_ofReal_mul, h.high_smul, Complex.norm_of_nonneg hp.le,
    integral_const_mul] at a
  have small : M * ‖u‖ ^ 2 ≤ M := mul_le_of_le_one_right m0 (pow_le_one₀ (norm_nonneg _) hn)
  unfold M at *
  linarith only [a, small]

theorem tt [ProperSpace E] (ne : I.Nonempty) (D : ℝ)
    (hd : ∀ s ∈ I, ∀ k, (∫ t in I, high b t (b s k)) ≤ D) (v : E) :
    loud b I v ≤ D * ‖v‖ ^ 2 := by
  obtain ⟨u,hu,hm⟩ := h.max_loud hI
  refine (hm v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  obtain ⟨s,hs,hmax⟩ := hI.exists_isMaxOn ne (h.span u).continuousOn
  obtain ⟨k,hk⟩ := h.high_eq s u
  refine le_trans ?_ (hd s hs k)
  rcases (h.high_nonneg s u).eq_or_lt with e|e
  · refine le_trans ?_ (integral_nonneg (fun t => h.high_nonneg t _))
    refine setIntegral_nonpos hI.measurableSet (fun t ht => ?_)
    rw [show high b t u = 0 from le_antisymm ((hmax ht).trans_eq e.symm) (h.high_nonneg ..)]
    norm_num
  · have g := h.vary hI (fun _ ht => hmax ht) hu hm (inner ℂ (b s k) u • b s k)
    have re : (inner ℂ u (inner ℂ (b s k) u • b s k)).re = high b s u ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm u, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hk]
    rw [re] at g
    simp only [h.high_smul, hk, integral_const_mul] at g
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos e)
    exact g.trans_eq (by ring)

omit hI
open Tcook

variable {a : ℝ → E}

theorem moment (ha : Tpath a) (t) :
    high b t (a t) ^ 2 ≤ ∫ s, high b t (a s) * high b t (deriv a s) := by
  obtain ⟨k,hk⟩ := h.high_eq t (a t)
  let L : E →L[ℝ] ℂ := (innerSL ℂ (b t k)).restrictScalars ℝ
  let f : ℝ → ℂ := fun s => L (a s)
  have hl (u) : ‖L u‖ ≤ high b t u := h.high_bound ..
  have hf : Tpath f := ha.map L
  have hd : deriv f = fun s => L (deriv a s) := ha.deriv_map L
  have hs : Tpath (f * f) := ⟨hf.diff.mul hf.diff, hf.supp.mul_left⟩
  rw [← hk]
  change ‖f t‖ ^ 2 ≤ _
  rw [sq, ← norm_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← integral_const_mul]
  have i := (h.high_cont (continuous_const (y := t)) ha.continuous).mul
    (h.high_cont (continuous_const (y := t)) ha.continuous_deriv)
  have j : Integrable (fun s => high b t (a s) * high b t (deriv a s)) :=
    i.integrable_of_hasCompactSupport ((ha.supp.comp_left (h.high_zero t)).mul_right)
  refine (hs.norm_le_deriv t).trans
    (integral_mono hs.integrable_deriv.norm (j.const_mul 2) (fun s => ?_))
  rw [deriv_mul (hf.differentiable _) (hf.differentiable _), mul_comm (deriv f s),
    ← two_mul, hd, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hl _) (hl _) (norm_nonneg _) (h.high_nonneg ..))
    (by norm_num)

include hI

theorem both (ha : Tpath a) :
    Integrable (Function.uncurry fun t s => high b t (a s) * high b t (deriv a s))
      ((volume.restrict I).prod volume) := by
  let f t s := high b t (a s) * high b t (deriv a s)
  have c : Continuous (Function.uncurry f) :=
    (h.high_cont continuous_fst (ha.continuous.comp continuous_snd)).mul
      (h.high_cont continuous_fst (ha.continuous_deriv.comp continuous_snd))
  refine (integrable_prod_iff' c.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun s => ?_), ?_⟩
  · exact (c.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hI
  · have ci : Continuous (fun s => ∫ t in I, ‖f t s‖) :=
      continuous_parametric_integral_of_continuous (f := fun s t => ‖f t s‖)
        (c.norm.comp continuous_swap) hI
    refine ci.integrable_of_hasCompactSupport (ha.supp.mono (fun s g e => g ?_))
    simp [f, e, h.high_zero]

omit h in
theorem lp_compact {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict I) := by
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hI.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hI.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hI.measurableSet).mono hC)

variable {D : ℝ} (hd : ∀ v, loud b I v ≤ D * ‖v‖ ^ 2)
include hd

theorem prod (u v) (hD : 0 ≤ D) :
    (∫ t in I, high b t u * high b t v) ≤ D * (‖u‖ * ‖v‖) := by
  have bound w : lpNorm (fun t => high b t w) 2 (volume.restrict I) ≤ √D * ‖w‖ := by
    rw [lp_two (h.span w).aestronglyMeasurable]
    simp only [Real.norm_eq_abs, sq_abs]
    apply (Real.sqrt_le_sqrt (hd w)).trans
    rw [Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg _)]
  have e := lp_cs (lp_compact hI (h.span u)) (lp_compact hI (h.span v))
  simp only [Real.norm_of_nonneg (h.high_nonneg ..)] at e
  refine e.trans ((mul_le_mul (bound u) (bound v) lpNorm_nonneg (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hD]

theorem atom (hD : 0 ≤ D) (ha : Tpath a) (R) :
    lpNorm (fun t => high b t (a t)) 2 (volume.restrict I) ≤ √D * Tatom R a := by
  have c := h.high_cont continuous_id' ha.continuous
  have j := h.both hI ha
  rw [lp_two c.aestronglyMeasurable, Tatom, ← Real.sqrt_mul hD]
  simp only [Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt
  refine (integral_mono ((c.pow 2).continuousOn.integrableOn_compact hI)
    j.integral_prod_left (h.moment ha)).trans ?_
  change (∫ t in I, ∫ s, high b t (a s) * high b t (deriv a s)) ≤ _
  rw [integral_integral_swap j]
  refine (integral_mono j.integral_prod_right
    ((ha.memLp.norm.integrable_mul ha.memLp_deriv.norm).const_mul D)
    (fun s => h.prod hI hd (a s) (deriv a s) hD)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((lp_cs ha.memLp ha.memLp_deriv).trans
    (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) lpNorm_nonneg)) hD

theorem path (hD : 0 ≤ D) (ha : Tpath a) (R) :
    lpNorm (fun t => high b t (a t)) 2 (volume.restrict I) ≤ √D * T R a := by
  refine T_elim R (fun f => lpNorm (fun t => high b t (f t)) 2 (volume.restrict I))
    ?_ (Real.sqrt_nonneg _) (fun _ hf => h.atom hI hd hD hf R) ha
  intro u v hu hv
  have i := lp_compact hI (h.high_cont continuous_id' hu.continuous)
  have j := lp_compact hI (h.high_cont continuous_id' hv.continuous)
  refine (lpNorm_mono_real (i.add j) (fun t => ?_)).trans (lpNorm_add_le i one_le_two)
  rw [Real.norm_of_nonneg (h.high_nonneg ..)]
  exact h.high_add ..

end Toll

end

section
open Micro Ultra RM MeasureTheory
open scoped Real ComplexConjugate

/-! ## Local peak estimate for synthesis -/

def bell (r : Rake) (t : ℝ) (z : S3 × WaveIx) : r.Fiber :=
  WithLp.toLp 2 (fun j =>
    if z.2 = j.2 then conj (glint r j.2.1 t z.1 j.1) else 0)

theorem bell_apply (r t z j) :
    bell r t z j = if z.2 = j.2 then conj (glint r j.2.1 t z.1 j.1) else 0 := rfl

theorem bell_cross (r s t x y i k) :
    inner ℂ (bell r s (x, i)) (bell r t (y, k)) =
      if k = i then sparkle r i.1 s t x y else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [bell_apply, RCLike.inner_apply]

  simp only [apply_ite (starRingEnd ℂ), starRingEnd_self_apply, map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split <;> simp [sparkle, mul_comm]

section
variable [BaseAPI] {p : ℝ} {r : Rake}

theorem bell_inner (h : r.Tight p) (t z) (a : r.Fiber) :
    inner ℂ (bell r t z) a = stoFn (r.synth t a) z.1 z.2 := by
  rw [PiLp.inner_apply, Rake.synth_apply, ← sum_col, map_sum,
      Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun ⟨j,i⟩ _ => ?_)
  rw [bell_apply, RCLike.inner_apply, map_smul, Rake.matrix, pane_solo, Pi.smul_apply,
    face_solo i (pane_fin h t _ j), Pi.smul_apply, Pi.smul_apply]
  simp [Micro.unit_apply, glint, apply_ite (starRingEnd ℂ)]

theorem sto_cont {I : Type} [Fintype I] {S : Set (S3.Freq × I)} (hS : S.Finite)
    {X : Type} [TopologicalSpace X] {u : X → SField I}
    (hu : ∀ x, Supported S (u x)) (hc : ∀ k, Continuous (fun x => u x k))
    {y : X → S3} (hy : Continuous y) :
    Continuous (fun x => stoFn (u x) (y x)) := by
  let := hS.fintype
  have e (x) :
      stoFn (u x) (y x) = ∑ i : S, u x i • stoFn (Micro.unit i.val) (y x) := by
    nth_rw 1 [← (hu x).sum_unit]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ => (hc i).smul
    ((continuous_stoFn ((FinSupp.unit _).fits _)).comp hy)

theorem glint_cont (h : r.Tight p) (d j) :
    Continuous (fun z : ℝ × S3 => glint r d z.1 z.2 j) := by
  simp only [glint, face_def]
  refine (continuous_apply ()).comp
    (sto_cont (u := fun z : ℝ × S3 => (pane r z.1 d).col j)
      (S := notes (belt p 22)) (finite_notes bddAbove_Icc) ?_ ?_ continuous_snd)
  · exact fun _ _ hq => by_contra fun hn => hq (pane_tone h _ _ _ hn)
  · intro q
    simp only [MatOp.col_apply, pane_get]
    exact ((h.contDiff ..).continuous.comp continuous_fst).star

end

local instance : TopologicalSpace WaveIx := ⊥
local instance : Nonempty WaveIx := ⟨pilot⟩
local instance : DiscreteTopology WaveIx := ⟨rfl⟩

section
variable [BaseAPI] {r : Rake} {p : ℝ}

private theorem bell_toll (h : r.Tight p) : Toll (bell r) where
  cont := by
    have c : Continuous (fun z : (ℝ × S3) × WaveIx => bell r z.1.1 (z.1.2,z.2)) := by
      refine continuous_prod_of_discrete_right.mpr (fun i => ?_)
      unfold bell
      apply Continuous.comp' (PiLp.continuous_toLp ..)
      apply continuous_pi
      intro j
      by_cases e : i = j.2
      · simp only [ite_eq_left e]; exact (glint_cont h ..).star
      · simp only [ite_eq_right e]; exact continuous_const
    exact c.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

theorem bell_high_cont (h : r.Tight p) {a} (ha : Continuous a) :
    Continuous (fun t => high (bell r) t (a t)) :=
  (bell_toll h).high_cont continuous_id ha

theorem high_synth (h : r.Tight p) (t a y) :
    ‖stoFn (r.synth t a) y‖ ≤ high (bell r) t a := by
  refine (pi_norm_le_iff_of_nonneg ((bell_toll h).high_nonneg t a)).mpr (fun i => ?_)
  rw [← show _ = stoFn _ y i from bell_inner h t (y,i) a]
  exact (bell_toll h).high_bound ..

end

abbrev moor (z : ℝ) := Set.Icc z (z + 0.001)
abbrev tug (p t : ℝ) := p^3 / (1 + p * |t|)

section
variable {z s p : ℝ}

theorem tug_cont (hp : 0 < p) : Continuous (tug p) :=
  continuous_const.div
    (continuous_const.add (continuous_const.mul continuous_id.abs)) (fun _ => by dsimp; positivity)

theorem tug_budget (hp : 0 < p) {a} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ t in 0..a, tug p t) ≤ p^2 * Real.log (1 + p) := by
  let f := fun t => p^2 * Real.log (1 + p*t)
  have hd t (ht : t ∈ Set.uIcc 0 a) : HasDerivAt f (tug p t) t := by
    rw [Set.uIcc_of_le ha] at ht
    have ht0 : 0 ≤ t := ht.1
    convert! ((((hasDerivAt_id' t).const_mul p).const_add 1).log (by dsimp; positivity)).const_mul
      (p^2) using 1
    rw [tug, abs_of_nonneg ht0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((tug_cont hp).intervalIntegrable ..),
      show f 0 = 0 by simp [f], sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_right hp.le ha'))) (sq_nonneg _)

theorem tug_bill (hp : 0 < p) (hs : s ∈ moor z) :
    (∫ t in moor z, tug p (t-s)) ≤ 2 * (p^2 * Real.log (1 + p)) := by
  obtain ⟨h1,h2⟩ := hs
  have c : Continuous (fun t => tug p (t-s)) := (tug_cont hp).comp (continuous_id.sub continuous_const)
  have e : (∫ t in z..s, tug p (t-s)) = (∫ t in z..s, tug p (s-t)) :=
    intervalIntegral.integral_congr (fun t _ => by unfold tug; rw [abs_sub_comm])
  rw [moor, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable z s) (c.intervalIntegrable s _), e,
    intervalIntegral.integral_comp_sub_right (tug p),
    intervalIntegral.integral_comp_sub_left (tug p), sub_self, two_mul]
  exact add_le_add (tug_budget hp (by linarith) (by linarith))
    (tug_budget hp (by linarith) (by linarith))

abbrev tide (p C : ℝ) := C * (2 * (p^2 * Real.log (1 + p)))

/-- Internal kernel bound. -/
def Sound (r : Rake) (p C : ℝ) : Prop :=
  ∀ s t, |t-s| ≤ 0.001 → ∀ d x y,
    ‖sparkle r d t s x y‖ ≤ C * tug p (t-s)

theorem voyage [BaseAPI] {r : Rake} (hr : r.Tight p) (hp : 0 < p)
    {C} (hc : 0 ≤ C) (hs : Sound r p C) {a : ℝ → r.Fiber} (ha : Tpath a) :
    lpNorm (fun t => high (bell r) t (a t)) 2 (volume.restrict (moor z)) ≤
      √(tide p C) * T 1 a := by
  have D : 0 ≤ tide p C := by
    have : 0 ≤ Real.log (1 + p) := Real.log_nonneg (by linarith)
    unfold tide; positivity
  have h := bell_toll hr
  refine h.path isCompact_Icc (h.tt isCompact_Icc
    (Set.nonempty_Icc.mpr (by linarith)) _ ?_) D ha 1
  rintro u hu ⟨y,j⟩
  have k : Continuous (fun t => C * tug p (t-u)) :=
    continuous_const.mul ((tug_cont hp).comp (continuous_id.sub continuous_const))
  refine (setIntegral_mono_on
    ((h.span _).continuousOn.integrableOn_compact isCompact_Icc)
    (k.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_).trans ?_
  · intro t ht
    have lag : |t-u| ≤ 0.001 := by
      rw [abs_le]
      constructor <;> linarith only [hu.1,hu.2,ht.1,ht.2]
    refine ciSup_le ?_
    rintro ⟨x,i⟩
    rw [bell_cross]
    split
    · exact hs _ _ lag ..
    · rw [norm_zero]
      unfold tug; positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (tug_bill hp hu) hc

end

end

section

open RM Micro Ultra Front.Path MeasureTheory Action WGeo Tcook
open scoped Real

/-! ## Peak on spatially bounded waves -/

section
variable [Period]

def surge (x : Wave) : ℝ := lpNorm (slicePeak x) 2 timeVol

theorem surge_nonneg (x) : 0 ≤ surge x := lpNorm_nonneg

def Clear (x : Wave) : Prop :=
  Continuous (fun z : ESU => stoFn (atTime x z.1) z.2)

namespace Clear
variable {x y : Wave}

theorem add (hx : Clear x) (hy : Clear y) : Clear (x+y) := by
  simp only [Clear, map_add, Pi.add_apply]
  exact Continuous.add hx hy

theorem smul (hx : Clear x) (c : ℂ) : Clear (c • x) := by
  simp only [Clear, map_smul, Pi.smul_apply]
  exact Continuous.const_smul hx c

theorem peak_cont (hx : Clear x) : Continuous (slicePeak x) :=
  roof_cont (Continuous.norm hx)

theorem peak_ge (hx : Clear x) (t y) : ‖stoFn (atTime x t) y‖ ≤ slicePeak x t :=
  roof_ge ((Continuous.norm hx).comp (continuous_const.prodMk continuous_id)) y

theorem peak_nonneg (hx : Clear x) (t) : 0 ≤ slicePeak x t :=
  (norm_nonneg _).trans (hx.peak_ge t 1)

variable [TimeAPI]

theorem lp (hx : Clear x) : MemLp (slicePeak x) 2 timeVol := memLp_timeVol hx.peak_cont

theorem add_le (hx : Clear x) (hy : Clear y) :
    surge (x+y) ≤ surge x + surge y := by
  refine (lpNorm_mono_real (hx.lp.add hy.lp) (fun t => ?_)).trans
    (lpNorm_add_le hx.lp one_le_two)
  rw [Real.norm_of_nonneg ((hx.add hy).peak_nonneg _)]
  refine ciSup_le (fun z => ?_)
  rw [map_add, Pi.add_apply, map_add, Pi.add_apply]
  exact (norm_add_le ..).trans (add_le_add (hx.peak_ge ..) (hy.peak_ge ..))

theorem smul_le (hx : Clear x) (c : ℂ) : surge (c • x) ≤ ‖c‖ * surge x := by
  refine lp_mono_mul (norm_nonneg _) hx.lp (fun t => ?_)
  rw [Real.norm_of_nonneg ((hx.smul c).peak_nonneg _), Real.norm_of_nonneg (hx.peak_nonneg _)]
  refine ciSup_le (fun y => ?_)
  rw [map_smul, Pi.smul_apply, map_smul, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hx.peak_ge ..) (norm_nonneg _)

omit [TimeAPI] in
theorem zero : Clear 0 := by
  simp only [Clear, map_zero, Pi.zero_apply]
  exact continuous_const

theorem zero_le : surge (0 : Wave) ≤ 0 := by simpa using zero.smul_le 0

theorem sum_le {J : Type} {f : J → Wave} (h : ∀ j, Clear (f j)) (s : Finset J) :
    Clear (∑ j ∈ s, f j) ∧ surge (∑ j ∈ s, f j) ≤ ∑ j ∈ s, surge (f j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero,zero_le⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨(h j).add ih.1, ((h j).add_le ih.1).trans (add_le_add le_rfl ih.2)⟩

end Clear

abbrev bay (B : ℝ) : Set (S3.Freq × WaveIx) := {k | slam k.1 ≤ B}

omit [Period] in
theorem bay_fin [BaseAPI] (B) : (bay B).Finite :=
  ((finite_slam_le B).prod (Set.toFinite Set.univ)).subset (fun _ h => ⟨h,trivial⟩)

variable {x : Wave} {B : ℝ}

theorem shallows (hb : Below B x) (t) : Supported (bay B) (atTime x t) := by
  intro k hk
  rw [atTime_apply, show (fun j => fiber j x k) = 0 from
    funext (fun j => by rw [fiber_apply]; exact by_contra fun e => hk (hb _ e)),
    map_zero, Pi.zero_apply]

variable [BaseAPI] [TimeAPI]

theorem clear_low (hx : Fits (full 1) x) (hb : Below B x) : Clear x := by
  have c := continuous_atTime_one (hx.wmono (temp_le_full zero_le_one))
  exact sto_cont (bay_fin B) (fun _ => shallows hb _)
    (fun _ => (continuous_apply _).comp (c.comp continuous_fst)) continuous_snd

theorem surge_low (hx : Fits (full 1) x) (hb : Below B x) (hB : 1 ≤ B) :
    surge x ≤ 16 * (B * √B) * wnorm 1 x := by
  rw [← edge_lp (floor1 hx)]
  have h0 : 0 < B := by linarith
  refine lp_mono_mul (by positivity) (edge_mem (floor1 hx)) (fun t => ?_)
  have supp := shallows hb t
  have fin : FinSupp (atTime x t) :=
    (bay_fin B).subset (fun k hk => by_contra fun e => hk (supp k e))
  rw [Real.norm_of_nonneg ((clear_low hx hb).peak_nonneg _), edge,
    Real.norm_of_nonneg (wnorm_nonneg ..)]
  refine ciSup_le (fun y => norm_stoFn_scaled hB (fin.fits _).self
    ((fin.fits _).self.mono (wnorm_dom (fin.fits _) (sq_nonneg B) (fun k hk => ?_))) y)
  rw [Wt.one_apply, mul_one, spat_apply, Real.rpow_two]
  exact pow_le_pow_left₀ (slam_pos _).le (by_contra fun e => hk (supp k e)) _

variable {p : ℝ}

omit [Period] [BaseAPI] [TimeAPI] in
theorem reel_below (hp : 0 < p) (x) : Below (1 + 2 ^ 22 * p) (reel p x) := by
  intro k hk
  have e : rakeCut (slam k.1.2 / p) ≠ 0 :=
    fun e => hk (by simp [reel_ap, rakeDiag, e])
  linarith only [(rake_band hp e).2]

theorem reel_clear (hp : 0 < p) (hx : Fits (full 1) x) : Clear (reel p x) :=
  clear_low (reel_fits hx p) (reel_below hp x)

variable [KitPt]

theorem reel_crude (hp : 0 < p) (hx : Fits (full 1) x) :
    surge (reel p x) ≤ let b := 1 + 2 ^ 22 * p; 16 * (b * √b) * X opPath x := by
  dsimp only
  refine (surge_low (reel_fits hx p) (reel_below hp _) (by linarith)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (((reel_mbd p 1).ap (floor1 hx).self).wnorm_le).trans ?_
  rw [one_mul]
  exact wnorm_le_Xr opPath 1 hx

open Filter Topology in
theorem extend_surge (hd : MMaps (full 1) 1 opPath) (hp : 0 < p)
    (A : ℝ) (ha : ∀ u, Fits (full 2) u → surge (reel p u) ≤ A * X opPath u)
    (hx : Fits (full 1) x) :
    surge (reel p x) ≤ A * X opPath x := by
  let y (s : Finset (RM.CIdx × WaveIx)) := projOp s x
  let b := 1 + 2 ^ 22 * p
  let C := 16 * (b * √b)
  have e : Tendsto (fun s => X opPath (x - y s)) atTop (𝓝 0) := by
    simpa only [sub_self, Xr_zero] using
      tendsto_Xr opPath 1 hd ((WTendsto.const (x := x)).sub hx.tendsto_proj)
  rw [← add_zero (A * _), ← mul_zero C]
  refine ge_of_tendsto' (((tendsto_Xr opPath 1 hd hx.tendsto_proj).const_mul A).add
    (e.const_mul C)) (fun s => ?_)
  have f : FinSupp (y s) := FinSupp.proj_finset ..
  have hd := hx.sub (f.fits _)
  have h := (reel_clear hp (f.fits _)).add_le (reel_clear hp hd)
  rw [← map_add, add_sub_cancel] at h
  exact h.trans (add_le_add (ha _ (f.fits _)) (reel_crude hp hd))

theorem float_surge (hd : MMaps (full 1) 1 opPath) (hB : 1 ≤ B) (A : ℝ)
    (ha : ∀ p ∈ Set.Ioc 0 (2 ^ 21 * B), ∀ u,
      Fits (full 2) u → surge (reel p u) ≤ A * X opPath u)
    (hx : Fits (full 1) x) (hb : Below B x) :
    surge x ≤ Path.cost B * (A * X opPath x) := by
  obtain ⟨W⟩ := wheel hB
  nth_rw 1 [← W.gather_eq hb]
  rw [Wheel.gather, ← W.sum, Finset.sum_mul]
  have c i := reel_clear (W.range i).1 hx
  refine (Clear.sum_le (fun i => (c i).smul (W.w i)) _).2.trans
    (Finset.sum_le_sum fun i _ => ((c i).smul_le (W.w i)).trans ?_)
  rw [Complex.norm_of_nonneg (W.nonneg i)]
  exact mul_le_mul_of_nonneg_left (extend_surge hd (W.range i).1 A (ha _ (W.range i)) hx)
    (W.nonneg i)

end

/-! ## One time window -/

theorem canvas_path (z) : Tpath (Path.cloth z 1) :=
  (curtain_path zero_lt_one z).map Complex.ofRealCLM

theorem canvas_supp (z) : PathSupp z 1 (Path.cloth z 1) :=
  fun t ht =>
    (curtain_supp zero_lt_one z t (fun e => ht (by simp [Path.cloth, e]))).trans (by norm_num)

theorem canvas_one {z t} (ht : t ∈ moor z) : Path.cloth z 1 t = 1 := by
  rw [Path.cloth, curtain, lip_one _ (by norm_num), Complex.ofReal_one]
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem canvas_fee (z) : T 1 (Path.cloth z 1) ≤ 2 * 5000 :=
  (T_map_one 1 (curtain_path zero_lt_one z) Complex.ofRealCLM
    (fun _ => (Complex.norm_real _).le)).trans
    ((T_le_atom _ (curtain_path zero_lt_one z)).trans (curtain_atom zero_lt_one le_rfl z))

def loadSq [Period] (z : ℝ) (x : Wave) :=
  ∫ t in moor z, slicePeak x t ^ 2

theorem loadSq_nonneg [Period] (z x) : 0 ≤ loadSq z x :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem window [Period] [KitPt] [BaseAPI] [TimeAPI] {p} (hp : 0 < p)
    {r : Rake} (hr : r.Tight p) (rules : r.Rules)
    {x} (hx : Fits (full 2) x)
    {C} (hc : 0 ≤ C) (hs : Sound r p C)
    (z : ℝ) :
    √(loadSq z (reel p x)) ≤ √(tide p C) * T 1 (Path.cloth z 1 • r.coeff x) := by
  have hx1 : Fits (full 1) x := hx.wmono (full.mono one_le_two)
  have ha : Tpath (Path.cloth z 1 • r.coeff x) :=
    ⟨(canvas_path z).diff.smul (rules.coeff_diff hx), (canvas_path z).supp.smul_right⟩
  refine le_trans ?_ (voyage (z := z) hr hp hc hs ha)
  have H := bell_high_cont hr ha.continuous
  have g := reel_clear hp hx1
  rw [lp_two H.aestronglyMeasurable]
  refine Real.sqrt_le_sqrt (setIntegral_mono_on
    ((g.peak_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((H.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t ht => ?_))
  refine pow_le_pow_left₀ (g.peak_nonneg t)
    (le_trans (ciSup_le (fun y => ?_)) (le_abs_self _)) _
  change _ ≤ high _ _ (Path.cloth z 1 t • r.coeff x t)
  rw [canvas_one ht, one_smul,
    show atTime (reel p x) t = r.synth t (r.coeff x t) from funext
      (fun k => by rw [reel_slice p (floor1 hx1), hr.synth_coeff])]
  exact high_synth hr ..

def hop (n : ℕ) : ℝ := n * 0.001
def hops [Period] : ℕ := ⌈1000 * Period.len⌉₊

open intervalIntegral in
theorem combine [Period] {x} (hx : Clear x) :
    surge x ^ 2 ≤ ∑ i ∈ Finset.range hops, loadSq (hop i) x := by
  let f := fun t => slicePeak x t ^ 2
  have hf : Continuous f := hx.peak_cont.pow 2
  rw [surge, Tcook.lp_two_sq hx.peak_cont.aestronglyMeasurable, timeVol]
  simp only [Real.norm_eq_abs, sq_abs]
  have e : Period.len ≤ hop hops := by
    unfold hop hops
    linarith [Nat.le_ceil (1000 * Period.len)]
  calc
    _ = ∫ t in 0..Period.len, f t := (integral_of_le Period.len_pos.le).symm
    _ ≤ ∫ t in hop 0..hop hops, f t :=
      integral_mono_interval (by simp [hop]) Period.len_pos.le e
        (ae_of_all _ (fun _ => sq_nonneg _)) (hf.intervalIntegrable ..)
    _ = _ := by
      rw [← sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable ..)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show hop (i+1) = hop i + 0.001 by simp [hop, add_mul],
        integral_of_le (by linarith), loadSq, moor, integral_Icc_eq_integral_Ioc]

variable [Request] [Design] [Scene] {p : Hy ℝ}

theorem log_faint (hp : Ev (0 < p)) (hg : p ≲[coarse] 1) :
    Real.log (1 + p) ≲[faint] 1 := by
  have h1 : Ev (1 ≤ 1 + p) := hp.mono (fun h => by linarith)
  have h2 := h1.mono Real.log_nonneg
  have h := cost_faint h1 (by aprice [hg])
  unfold Path.cost at h
  have hm : Ev (0 < Path.mass) := .of_forall mass_pos
  have hf : Ev (0 < flange) := .of_forall flange_pos
  aprice [h,hm,hf,h2]

variable [RakeData] [Shore]

theorem sound (hp : RakeScale p 1) (z : Hy ℝ) :
    ∃ C : Hy ℝ, C ≲[faint] 1 ∧ Ev (0 < C) ∧ Ev (Sound (rake p 1 z) p C) := by
  have : Nonempty Sense := ⟨.pos⟩
  have hs (s t : Hy ℝ) (d : Hy Sense) (x y : Hy S3) (lag : Ev (|t-s| ≤ 0.001)) :
      ‖sparkle (rake p 1 z) d t s x y‖ ≲[faint] tug p (t-s) := by
    have e : Ev (|s-t| = |t-s|) := .of_forall (abs_sub_comm ..)
    have h := Shore.safe hp z d ((e.and lag).mono fun a => a.1.le.trans a.2) x y
    unfold tug
    aprice [hp.p_pos, e, h]
  obtain ⟨C,hc,hpos,h⟩ := uniform_le faint (α := ℝ × ℝ × Sense × S3 × S3)
    (fun ⟨s,t,_⟩ => |t-s| ≤ 0.001)
    (fun ⟨s,t,d,x,y⟩ => ‖sparkle (rake p 1 z) d t s x y‖) (fun ⟨s,t,_⟩ => tug p (t-s))
    (hp.p_pos.mono (by intro _ hp; rintro ⟨s,t,_⟩ _; unfold tug; positivity))
    (fun q => hs q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  exact ⟨C,hc,hpos,h.mono fun h s t lag d x y => h (s,t,d,x,y) lag⟩

variable [Kit] [RakeBasic] [RakeTransfer] [BaseAPI] [TimeAPI] {x : Hy Wave}

theorem load_high (hp : RakeScale p 1) (hx : Ev (Fits (full 2) x)) (z : Hy ℝ) :
    loadSq z (reel p x) ≲[faint] (p * X opPath x) ^ 2 := by
  obtain ⟨C,hc,hpos,hs⟩ := sound hp z
  have ha := RakeTransfer.analysis hp (.of_forall (canvas_path z))
    (.of_forall (canvas_supp z)) hx
  have hχ : Ev (0 ≤ T 1 (Path.cloth z 1) ∧ T 1 (Path.cloth z 1) ≤ 2 * 5000) :=
    .of_forall ⟨T_nonneg .., canvas_fee z⟩
  have log := log_faint hp.p_pos hp.p_poly
  have e : Ev (√(loadSq z (reel p x)) ≤
      √(tide p C) * T 1 (Path.cloth z 1 • (rake p 1 z).coeff x)) := by
    filter_upwards [hp.p_pos, RakeBasic.structured hp z, RakeTransfer.rules hp z, hx, hpos, hs]
      with _ hp hr hu hx hc hs using window hp hr.toTight hu hx hc.le hs z
  have h0 : Ev (0 ≤ loadSq z (reel p x)) := .of_forall (loadSq_nonneg ..)
  unfold tide at e
  aprice [hc, ha, hχ, log, e, h0]

variable [Sparse]

theorem surge_high (hp : RakeScale p 1) (hx : Ev (Fits (full 2) x)) :
    surge (reel p x) ≲[faint] p * X opPath x := by
  have h0 : Ev (0 ≤ Period.len ∧ ↑hops ≤ 1000 * Period.len + 1) :=
    .of_forall ⟨Period.len_pos.le, (Nat.ceil_lt_add_one (by have := Period.len_pos; positivity)).le⟩
  have hc : surge (reel p x) ^ 2 ≲[faint] ↑(Finset.range hops).card * (p * X opPath x) ^ 2 := by
    exact .trans (.of_le (.of_forall (sq_nonneg _))
      ((hp.p_pos.and hx).mono (fun a => combine
        (reel_clear a.1 (a.2.wmono (full.mono one_le_two))))))
      (GRel.hsum_const (fun j _ => load_high hp hx (hop j)))
  simp only [Finset.card_range] at hc
  aprice [hc,h0,len_faint]

variable {B : Hy ℝ} (hB : Ev (1 ≤ B)) (hpoly : B ≲[coarse] 1)
include hB hpoly

theorem reel_est (hp : Ev (p ∈ Set.Ioc (0:ℝ) (2 ^ 21 * B))) (hx : Ev (Fits (full 2) x)) :
    surge (reel p x) ≲[faint] B * X opPath x := by
  have ppos := hp.mono (fun a => a.1)
  have ple := hp.mono (fun a => a.2)
  by_cases lo : p ≲[faint] 1
  · exact .trans (.of_le (.of_forall (surge_nonneg _))
      ((ppos.and hx).mono (fun a => reel_crude a.1 (a.2.wmono (full.mono one_le_two)))))
      (by dsimp only; aprice [lo,hB])
  · have hs : RakeScale p 1 := ⟨ppos, .of_forall zero_lt_one, .of_forall le_rfl,
      by aprice [lo], by aprice [ppos,ple,hpoly]⟩
    aprice [surge_high hs hx,ppos,ple]

variable [GraphAPI]

theorem endpoint (hx : Ev (Fits (full 1) x)) (hb : Ev (Below B x)) :
    surge x ≲[faint] B * X opPath x := by
  obtain ⟨C,hc,-,he⟩ := uniform_le faint (α := ℝ × Wave)
    (fun i => i.1 ∈ Set.Ioc 0 (2 ^ 21 * B) ∧ Fits (full 2) i.2)
    (fun i => surge (reel i.1 i.2)) (fun i => B * X opPath i.2)
    (hB.mono (fun h _ _ => mul_nonneg (zero_le_one.trans h) (Xr_nonneg ..)))
    (fun i h => reel_est hB hpoly (h.mono (fun a => a.1)) (h.mono (fun a => a.2)))
  have e : Ev (surge x ≤ Path.cost B * ((C * B) * X opPath x)) := by
    filter_upwards [path_omb.maps, hB, he, hx, hb] with _ hd hB he hx hb
    exact float_surge hd hB _ (fun p hp u hu => by rw [mul_assoc]; exact he (p,u) ⟨hp,hu⟩) hx hb
  exact .trans (.of_le (.of_forall (surge_nonneg _)) e) (by aprice [hc,cost_faint hB hpoly])

omit hB hpoly

theorem provideEndpoint : FrameEndpoint where
  physical := .of_forall (fun _ _ hx hb =>
    ⟨clear_low hx hb, (clear_low hx hb).peak_cont, (clear_low hx hb).peak_ge⟩)
  bound {_} hB hp {_} hx hb := endpoint hB hp hx hb

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Loom.provideEndpoint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
