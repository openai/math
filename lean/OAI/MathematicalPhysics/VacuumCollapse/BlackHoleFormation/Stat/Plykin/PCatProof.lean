module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice

/-!
# Modification of the cat map

We keep the unstable component unchanged. Near each half-grid point, we
add a monotone correction in the vertical direction, giving exact isotropic
expansion at the center. This correction saturates very rapidly vertically.
We also cut it off smoothly (on a fixed larger scale), keeping vertical
derivative strictly positive. So the maps between vertical fibers are
diffeomorphisms.

We define closed rectangular holes covering where the vertical derivative
of the correction might be big. Inverse iterates on holes amount simply
to scalar contraction in the centered coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Plane

section Saturation
open intervalIntegral

def jump := beta - r

lemma jump_pos : 0 < jump := sub_pos.mpr
  (r_lt.trans ((by norm_num : (1:ℝ)/1000 < 1000).trans beta_gt))

def rise (h x : ℝ) := jump * bump (x/h)

def sat (h x : ℝ) := ∫ t in (0:ℝ)..x, rise h t

lemma rise_sm (h : ℝ) : ContDiff ℝ ∞ (rise h) :=
  contDiff_const.mul (bump_sm.comp (contDiff_id.div_const h))

lemma sat_der (h x : ℝ) : HasDerivAt (sat h) (rise h x) x :=
  let hc := (rise_sm h).continuous
  integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

lemma sat_sm (h : ℝ) : ContDiff ℝ ∞ (sat h) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (sat_der h x).differentiableAt,
    (show deriv (sat h) = rise h from funext fun x ↦ (sat_der h x).deriv).symm ▸ rise_sm h⟩

lemma sat_neg (h x : ℝ) : sat h (-x) = -sat h x := by
  have he : (fun t ↦ rise h (-t)) = rise h := by
    funext t; rw [rise, neg_div, bump_neg, rise]
  have eqn := integral_comp_neg (a := 0) (b := x) (rise h)
  rw [neg_zero, he] at eqn
  rw [sat, sat, eqn, integral_symm]

lemma rise_nonneg (h x : ℝ) : 0 ≤ rise h x := mul_nonneg jump_pos.le (bump_nonneg _)

lemma rise_zero {h x : ℝ} (hh : 0 < h) (hx : h ≤ |x|) : rise h x = 0 := by
  have hb : 1 ≤ |x/h| := by rw [abs_div, abs_of_pos hh, le_div_iff₀ hh, one_mul]; exact hx
  rw [rise, bump_zero hb, mul_zero]

lemma sat_linear {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ h/2) :
    sat h x = jump * x := by
  have he : EqOn (rise h) (fun _ ↦ jump) (uIcc 0 x) := by
    intro t ht
    have ha : |t| ≤ h/2 := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (half_pos hh).le) (abs_le.mp hx).1).trans ht.1,
        ht.2.trans (max_le (half_pos hh).le (abs_le.mp hx).2)⟩
    have hb : |t/h| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, one_div_mul_eq_div]; exact ha
    rw [rise, bump_one hb, mul_one]
  rw [sat, integral_congr he, integral_const, sub_zero, smul_eq_mul, mul_comm]

lemma sat_le {h : ℝ} (hh : 0 < h) (x : ℝ) : |sat h x| ≤ jump * h := by
  suffices H : ∀ y : ℝ, 0 ≤ y → |sat h y| ≤ jump * h by
    rcases le_total 0 x with hx|hx
    · exact H x hx
    · rw [← abs_neg, ← sat_neg]; exact H (-x) (neg_nonneg.mpr hx)
  have basic (y : ℝ) (hy : |y| ≤ h) : |sat h y| ≤ jump * h :=
    (norm_integral_le_of_norm_le_const (f := rise h) (C := jump)
      (fun t _ ↦ by
        rw [Real.norm_of_nonneg (rise_nonneg h t)]
        exact mul_le_of_le_one_right jump_pos.le (bump_le _))).trans
      (mul_le_mul_of_nonneg_left (by rwa [sub_zero]) jump_pos.le)
  intro y hy
  rcases le_total y h with hyh|hyh
  · exact basic y ((abs_of_nonneg hy).trans_le hyh)
  have he : EqOn (rise h) (fun _ ↦ 0) (uIcc h y) := by
    rw [uIcc_of_le hyh]
    exact fun t ht ↦ rise_zero hh (ht.1.trans (le_abs_self _))
  have hc := (rise_sm h).continuous
  rw [sat, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 h)
    (hc.intervalIntegrable h y), integral_congr he, integral_zero, add_zero]
  exact basic h (abs_of_pos hh).le

end Saturation

def box (h : ℝ) : Set Pt := {u | ‖u‖ ≤ 1/32 ∧ |u.2| ≤ h}

def coreBox (h : ℝ) : Set Pt := {u | ‖u‖ < 1/64 ∧ |u.2| < h/2}

section Patch

def cut (u : Pt) := mask ((32:ℝ) • u)

def dent (h : ℝ) (u : Pt) := cut u * sat h u.2

lemma cut_sm : ContDiff ℝ ∞ cut :=
  mask_sm.comp ((contDiff_const (c := (32:ℝ))).smul contDiff_id)

lemma cut_zero {u : Pt} (hu : 1/32 ≤ ‖u‖) : cut u = 0 := by
  apply mask_zero
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
  exact (show 1 = (32:ℝ)*(1/32) by norm_num).trans_le
    (mul_le_mul_of_nonneg_left hu (by norm_num))

lemma cut_nonneg (u : Pt) : 0 ≤ cut u := mask_nonneg _

lemma dent_sm (h : ℝ) : ContDiff ℝ ∞ (dent h) :=
  cut_sm.mul ((sat_sm h).comp contDiff_snd)

lemma dent_neg (h : ℝ) (u : Pt) : dent h (-u) = - dent h u := by
  rw [dent, cut, smul_neg, mask_neg, Prod.snd_neg, sat_neg, mul_neg]
  rfl

lemma dent_supp (h : ℝ) (u : Pt) (hu : 1/16 ≤ ‖u‖) : dent h u = 0 := by
  rw [dent, cut_zero (le_trans (by norm_num) hu), zero_mul]

lemma dent_linear {h : ℝ} (hh : 0 < h) {u : Pt} (hu : u ∈ coreBox h) :
    dent h u = jump * u.2 := by
  have hm : ‖(32:ℝ) • u‖ ≤ 1/2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
    exact (mul_le_mul_of_nonneg_left hu.1.le (by norm_num)).trans_eq (by norm_num)
  rw [dent, cut, mask_one hm, one_mul, sat_linear hh hu.2.le]

lemma dent_der (h : ℝ) (u : Pt) :
    fderiv ℝ (dent h) u = (cut u * rise h u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      sat h u.2 • fderiv ℝ cut u := by
  rw [mul_smul]
  exact ((cut_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.mul
    ((sat_der h u.2).comp_hasFDerivAt u (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).fderiv

lemma dent_flat {h : ℝ} (hh : 0 < h) {u : Pt} (hu : u ∉ box h) :
    cut u * rise h u.2 = 0 := by
  rcases le_total (1/32) ‖u‖ with h|h
  · rw [cut_zero h, zero_mul]
  · rw [rise_zero hh (le_of_not_gt fun hl ↦ hu ⟨h, hl.le⟩), mul_zero]

def Fine (h : ℝ) : Prop :=
  0 < h ∧ jump * h ≤ 1/20 ∧
    ∀ u : Pt, ‖u‖ ≤ 1/8 → jump * h * ‖fderiv ℝ cut u‖ < r

lemma exists_fine : ∃ h, Fine h := by
  have hc : Continuous (fderiv ℝ cut) := cut_sm.continuous_fderiv (by simp)
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ u ∈ Metric.closedBall (0:Pt) (1/8),
      jump * h * ‖fderiv ℝ cut u‖ < r := by
    refine tube (isCompact_closedBall ..) fun u _ ↦ ?_
    have ct : ContinuousAt (fun p : ℝ × Pt ↦ jump * p.1 * ‖fderiv ℝ cut p.2‖) (0, u) :=
      (continuousAt_const.mul continuousAt_id.fst).mul (hc.comp continuous_snd).continuousAt.norm
    exact ct.eventually_lt_const (by simpa only [mul_zero, zero_mul] using r_pos)
  have h₁ : ∀ᶠ h in 𝓝 (0:ℝ), jump * h < 1/20 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt_const
      (show jump * 0 < 1/20 by norm_num)
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, pos, b, u⟩ := (hp.and ((h₁.and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨h, pos, b.le, fun p hp ↦ u p (by rwa [Metric.mem_closedBall, dist_zero_right])⟩

lemma dent_est {h : ℝ} (hh : Fine h) (u : Pt) (hu : ‖u‖ ≤ 1/8) :
    |dent h u| ≤ 1/20 ∧ -r < fderiv ℝ (dent h) u (0, 1) ∧
      (u ∉ box h → ‖fderiv ℝ (dent h) u‖ ≤ 1/20) := by
  constructor
  · rw [dent, abs_mul, abs_of_nonneg (cut_nonneg u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mask_le _)).trans
      ((sat_le hh.1 _).trans hh.2.1)
  rw [dent_der]
  let M := sat h u.2 • fderiv ℝ cut u
  have bm : ‖M‖ < r := by
    rw [show M = _ from rfl, norm_smul]
    exact (mul_le_mul_of_nonneg_right (sat_le hh.1 _) (norm_nonneg _)).trans_lt (hh.2.2 u hu)
  constructor
  · have b : |M (0, 1)| < r :=
      (M.le_opNorm _).trans_lt (by
        rw [show ‖((0, 1) : Pt)‖ = 1 by simp [Prod.norm_def], mul_one]
        exact bm)
    change -r < cut u * rise h u.2 * 1 + M (0, 1)
    rw [mul_one]
    exact (abs_lt.mp b).1.trans_le
      (le_add_of_nonneg_left (mul_nonneg (cut_nonneg _) (rise_nonneg ..)))
  · intro hn
    rw [dent_flat hh.1 hn, zero_smul, zero_add]
    exact (bm.trans r_lt).le.trans (by norm_num)

end Patch

structure Stage (h : ℝ) (D : Pt → ℝ) : Prop extends Replica half (dent h) D where
  fine : Fine h

lemma stage : ∃ h D, Stage h D :=
  let ⟨h, hh⟩ := exists_fine
  let ⟨D, hD⟩ := replicate (G := half) le_rfl (dent_sm h) (dent_neg h) (dent_supp h)
  ⟨h, D, hD, hh⟩

open scoped Pointwise in
/-- Exterior of the closed holes. -/
def region (h : ℝ) : Set Pt := ((half : Set Pt) + box h)ᶜ

def modify (D : Pt → ℝ) (p : Pt) : Pt := A p + (0, D p)

section Region

variable {h : ℝ}

open scoped Pointwise

lemma box_compact (h : ℝ) : IsCompact (box h) := by
  have hc : IsClosed (box h) :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)
  exact (isCompact_closedBall (0:Pt) (1/32)).of_isClosed_subset hc
    (fun _ hp ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.1)

lemma hole {p : Pt} : p ∉ region h ↔ ∃ c ∈ half, ∃ u ∈ box h, c+u = p := by
  rw [region, notMem_compl_iff]
  exact Set.mem_add

lemma region_open (h : ℝ) : IsOpen (region h) :=
  (closed_half.add_right_of_isCompact (box_compact h)).isOpen_compl

lemma region_repeats (h : ℝ) : Repeats (region h) := by
  intro l hl p hp
  by_contra h
  obtain ⟨c, hc, u, hu, hcu⟩ := hole.mp h
  exact hole.mpr ⟨c-l, half.sub_mem hc (le_half hl), u, hu,
    by rw [← add_sub_right_comm, hcu, add_sub_cancel_right]⟩ hp

lemma region_marker (h : ℝ) {d : ℝ} (lo : 50 ≤ d) (hi : d ≤ 150) : marker d ⊆ region h := by
  intro p hp
  by_contra hn
  obtain ⟨c, hc, u, hu, rfl⟩ := hole.mp hn
  have hfar := marker_avoids lo hi hp hc
  rw [dist_eq_norm, add_sub_cancel_left] at hfar
  exact hfar.not_ge (hu.1.trans (by norm_num))

lemma hole_out {p : Pt} (hp : p ∈ region h) (c : Pt) (hc : c ∈ half) : p-c ∉ box h :=
  fun hu ↦ hole.mpr ⟨c, hc, p-c, hu, add_sub_cancel ..⟩ hp

lemma core_subset (hh : 0 < h) : coreBox h ⊆ box h :=
  fun _ hu ↦ ⟨hu.1.le.trans (by norm_num), hu.2.le.trans (half_lt_self hh).le⟩

lemma core_zero (hh : 0 < h) : 0 ∈ coreBox h :=
  ⟨by rw [norm_zero]; norm_num, by simpa using half_pos hh⟩

lemma core_open (h : ℝ) : IsOpen (coreBox h) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

lemma core_avoids (hh : 0 < h) {c u : Pt} (hc : c ∈ half) (hu : u ∈ coreBox h) :
    c + u ∉ closure (region h) := by
  intro hcu
  have ho := (core_open h).preimage (continuous_id.sub (continuous_const (y := c)))
  obtain ⟨p, hpc, hp⟩ := mem_closure_iff.mp hcu _ ho
    (show (c+u)-c ∈ coreBox h by rwa [add_sub_cancel_left])
  exact hole_out hp c hc (core_subset hh hpc)

lemma core_contract (hh : 0 < h) {u : Pt} (hu : u ∈ box h) : r • u ∈ coreBox h := by
  have hr : r < 1/2 := r_lt.trans (by norm_num)
  have hs {a b : ℝ} (hab : a ≤ b) (hb : 0 < b) : r * a < b/2 :=
    (mul_le_mul_of_nonneg_left hab r_pos.le).trans_lt
      ((mul_lt_mul_of_pos_right hr hb).trans_eq (one_div_mul_eq_div ..))
  constructor
  · rw [norm_smul, Real.norm_of_nonneg r_pos.le]
    exact (hs hu.1 (by norm_num)).trans_eq (by norm_num)
  · change |r * u.2| < _
    rw [abs_mul, abs_of_pos r_pos]
    exact hs hu.2 hh

end Region

/-! ### Lanes through the trap

At most one hole can obstruct lanes of a narrow arc. Its horizontal
footprint cuts an interval out of the arc, throughout which the arc
must stay on the same side of the hole.
-/

section Lanes
open scoped StableAttractors.Price StableAttractors.VPrice
local notation "J" => Icc (0:ℝ) 1

variable {h δ i : ℝ} {g : ℝ → Pt}

lemma obstruction {l r : ℝ} (block : ¬ Lane (region h) δ g l r) :
    ∃ t ∈ J, ∃ c ∈ half,
      |(g t).1 - c.1| ≤ δ + 1/32 ∧
      c.2 - (g t).2 ∈ Icc (l - min h (1/32)) (r + min h (1/32)) := by
  unfold Lane at block
  push Not at block
  obtain ⟨t,ht,p,x,y,hp⟩ := block
  obtain ⟨c,hc,u,hu,rfl⟩ := hole.mp hp
  refine ⟨t,ht,c,hc,?_⟩
  vprice only [x, y, hu.1, hu.2]

lemma outside_footprint {c p : Pt} (hδ : 0 ≤ δ)
    (inside : Metric.closedBall p δ ⊆ region h)
    (hc : c ∈ half) (foot : |p.1 - c.1| ≤ δ + 1/32) :
    min h (1/32) < |p.2 - c.2| := by
  by_contra! y
  let x := min (c.1 + 1/32) (max (c.1 - 1/32) p.1)
  have d : dist (x,p.2) p ≤ δ := by
    vprice +zeta +splitProd only [foot, hδ]
  apply hole_out (inside d) c hc
  constructor <;> vprice +zeta +splitProd only [y]

lemma away_from_edges (hi : i ∈ Icc (0:ℝ) 1001)
    {c : Pt} (hc : c ∈ half) (near : |dif c - (i+50)| ≤ 24) :
    i ∈ Icc 10 990 := by
  constructor
  · by_contra! e
    exact not_half (by price only [hi, near]) (by price only [e, near]) hc
  · by_contra! e
    have sub := half.sub_mem hc (le_half (show shift 0 2 ∈ grid from ⟨_,_,rfl⟩))
    have eq : dif (shift 0 2) = beta - r := by
      change (shift 0 2).1 - (shift 0 2).2 = _
      rw [shift_apply]; dsimp only
      price only
    apply not_half _ _ sub <;> rw [map_sub, eq] <;>
      price only [hi, near, e, beta_bounds, r_pos, r_lt]

lemma same_center {c d : Pt} (hc : c ∈ half) (hd : d ∈ half)
    (x : |c.1 - d.1| ≤ 1/10) (y : |c.2 - d.2| ≤ 100) : c = d := by
  have eq : (c.1 - d.1) - (c.2 - d.2) = 0 := small_dif (half.sub_mem hc hd) (by
    change |(c.1 - d.1) - (c.2 - d.2)| < _
    price only [x, y])
  exact half_sep hc hd (by vprice +splitProd only [eq, x])

lemma region_lanes (pos : 0 < h) : HasLanes (region h) := by
  intro δ hδ i hi g cont mono narrow maps inside
  by_cases free : Lane (region h) δ g (-17) 17
  · exact Or.inl free
  right
  constructor
  · obtain ⟨t,ht,c,hc,x,y⟩ := obstruction free
    apply away_from_edges hi hc
    change |(c.1 - c.2) - _| ≤ _
    price only [x, y, (maps ht).1, (maps ht).2, hδ]

  by_contra! block
  obtain ⟨t,ht,c,hc,x,y⟩ := obstruction block.1
  obtain ⟨u,hu,d,hd,x',y'⟩ := obstruction block.2
  have : c = d := same_center hc hd
    (by price only [x, x', hδ, narrow _ ht _ hu])
    (by price only [y, y', (maps ht).2, (maps hu).2])
  subst d

  have lo := outside_footprint hδ.1 (inside t ht) hc x
  have hi := outside_footprint hδ.1 (inside u hu) hc x'
  have between : c.2 ∈ Icc (g t).2 (g u).2 := by price only [y, y', lo, hi, pos]
  have sub := uIcc_subset_Icc ht hu
  obtain ⟨v,hv,eq⟩ := intermediate_value_uIcc (cont.snd.mono sub)
    (Icc_subset_uIcc between)
  have m : (g v).1 ∈ uIcc (g t).1 (g u).1 := (mono.mono sub).mapsTo_uIcc hv
  change (g v).1 ∈ Icc (min (g t).1 (g u).1) (max (g t).1 (g u).1) at m
  have bound := outside_footprint hδ.1 (inside v (sub hv)) hc
    (by price only [x, x', m])
  price only [eq, bound, pos]

end Lanes

namespace Stage

variable {h : ℝ} {D : Pt → ℝ}
variable (s : Stage h D)

include s

lemma estimates (p : Pt) : |D p| ≤ 1/20 ∧ -r < fderiv ℝ D p (0, 1) ∧
    (p ∈ region h → ‖fderiv ℝ D p‖ ≤ 1/20) := by
  rcases s.jet p with ⟨hv, hd⟩|⟨c, hc, hpc, hv, hd⟩
  · rw [hv, hd, abs_zero, norm_zero, zero_apply]
    exact ⟨by norm_num, neg_lt_zero.mpr r_pos, fun _ ↦ by norm_num⟩
  · rw [hv, hd]
    rw [dist_eq_norm] at hpc
    obtain ⟨a, b, d⟩ := dent_est s.fine (p-c) hpc.le
    exact ⟨a, b, fun hp ↦ d (hole_out hp c hc)⟩

lemma mod_sm : ContDiff ℝ ∞ (modify D) :=
  A.contDiff.add (contDiff_const.prodMk s.smooth)

omit s in lemma horizontal (p : Pt) : (modify D p).1 = beta * p.1 := add_zero _

lemma mod_der (p : Pt) : HasFDerivAt (modify D)
    (A + (0 : Pt →L[ℝ] ℝ).prod (fderiv ℝ D p)) p :=
  A.hasFDerivAt.add ((hasFDerivAt_const ..).prodMk
    (s.smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt)

lemma vpos (p : Pt) : 0 < (fderiv ℝ (modify D) p (0, 1)).2 := by
  rw [(s.mod_der p).fderiv]
  change 0 < r * 1 + fderiv ℝ D p (0, 1)
  rw [mul_one, add_comm]
  exact neg_lt_iff_pos_add.mp (s.estimates p).2.1

lemma regular (p : Pt) : Regular ∞ (modify D) p := by
  let L := fderiv ℝ (modify D) p
  have ker : L.toLinearMap.ker = ⊥ := by
    apply bot_unique
    intro v hv
    have hv₀ : L v = 0 := hv
    have hv₁ : v.1 = 0 := by
      rw [show L = _ from (s.mod_der p).fderiv] at hv₀
      have he : beta * v.1 + 0 = 0 := congrArg Prod.fst hv₀
      rw [add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left beta_pos.ne'
    rw [show v = v.2 • ((0, 1) : Pt) by ext <;> simp [hv₁], map_smul] at hv₀
    have he : v.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd hv₀
    exact Prod.ext hv₁ ((mul_eq_zero.mp he).resolve_right (s.vpos p).ne')
  have range : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker))
  exact ⟨by simp, s.mod_sm.contDiffAt, .ofBijective L ker range, rfl⟩

lemma fiber (x : ℝ) : Function.Bijective (fun y ↦ (modify D (x, y)).2) := by
  let g (y : ℝ) := (modify D (x, y)).2
  have hd (y : ℝ) : HasDerivAt g (fderiv ℝ (modify D) (x, y) (0, 1)).2 y :=
    have hd₁ : HasDerivAt (fun t ↦ (x, t)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hd₂ := (s.regular (x, y)).diff.hasFDerivAt.comp_hasDerivAt y hd₁
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hd₂
  have hm : StrictMono g :=
    strictMono_of_deriv_pos fun y ↦ by rw [(hd y).deriv]; exact s.vpos _
  refine ⟨hm.injective, fun t ↦ ?_⟩
  let a := (t - 1/20) / r
  let b := (t + 1/20) / r
  have hlo : g a ≤ t := by
    change r * a + D (x, a) ≤ t
    exact (add_le_add (mul_div_cancel₀ _ r_pos.ne').le
      (abs_le.mp (s.estimates _).1).2).trans_eq (sub_add_cancel ..)
  have hhi : t ≤ g b := by
    change t ≤ r * b + D (x, b)
    exact (add_neg_cancel_right t (1/20)).symm.trans_le
      (add_le_add (mul_div_cancel₀ _ r_pos.ne').ge (abs_le.mp (s.estimates _).1).1)
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (hm.le_iff_le.mp (hlo.trans hhi))
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (show t ∈ Icc (g a) (g b) from ⟨hlo, hhi⟩)
  exact ⟨u, hu⟩

lemma good : Good (modify D) := by
  refine ⟨s.regular, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨z, w⟩ he
    have hx := congrArg Prod.fst he
    rw [horizontal, horizontal] at hx
    have he' : x = z := mul_left_cancel₀ beta_pos.ne' hx
    subst z
    exact Prod.ext rfl ((s.fiber x).1 (congrArg Prod.snd he))
  · intro q
    obtain ⟨y, hy⟩ := (s.fiber (q.1 / beta)).2 q.2
    exact ⟨(q.1 / beta, y),
      Prod.ext ((horizontal _).trans (mul_div_cancel₀ _ beta_pos.ne')) hy⟩

lemma translate (p : Pt) (c : Pt) (hc : c ∈ half) :
    modify D (p+c) = modify D p + A c := by
  rw [modify, map_add, s.periodic p c hc, add_right_comm]
  rfl

lemma expand {u : Pt} (hu : u ∈ coreBox h) :
    modify D u = beta • u := by
  have hd : D u = jump * u.2 := by
    have hdist : dist u 0 < 1/8 := (dist_zero_right u).trans_lt (hu.1.trans (by norm_num))
    rw [s.near half.zero_mem hdist, sub_zero, dent_linear s.fine.1 hu]
  refine Prod.ext (horizontal _) ?_
  change r * u.2 + D u = beta * u.2
  rw [hd, jump, sub_mul, add_sub_cancel]

omit s in lemma A_half_surj {c : Pt} (hc : c ∈ half) : ∃ d ∈ half, A d = c := by
  obtain ⟨l, hl, he⟩ := A_grid_surj (A_sub_mem hc)
  exact ⟨c-l, half.sub_mem hc (le_half hl), by rw [map_sub, he, sub_sub_cancel]⟩

/-- Pull back through the hole centered at c. -/
lemma pull {p c u : Pt} (hc : c ∈ half) (hu : u ∈ box h) (he : c+u = modify D p) :
    ∃ d ∈ half, d + r • u = p := by
  obtain ⟨d, hd, hdc⟩ := A_half_surj hc
  refine ⟨d, hd, s.good.inj ?_⟩
  rw [add_comm d, s.translate _ d hd, hdc, s.expand (core_contract s.fine.1 hu),
    smul_smul, beta_mul_r, one_smul, add_comm, he]

lemma trapped : MapsTo (modify D) (closure (region h)) (region h) := by
  intro p hp
  by_contra hn
  obtain ⟨c, hc, u, hu, he⟩ := hole.mp hn
  obtain ⟨d, hd, rfl⟩ := s.pull hc hu he
  exact core_avoids s.fine.1 hd (core_contract s.fine.1 hu) hp

lemma near_center (n : ℕ) (p : Pt) (hn : (modify D)^[n] p ∉ region h) :
    ∃ c ∈ half, ∃ u ∈ box h, c+u = p ∧ ‖u‖ ≤ r^n := by
  induction n generalizing p with
  | zero =>
    obtain ⟨c, hc, u, hu, he⟩ := hole.mp hn
    exact ⟨c, hc, u, hu, he, hu.1.trans (by norm_num)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨c, hc, u, hu, he, b⟩ := ih _ hn
    obtain ⟨d, hd, hp⟩ := s.pull hc hu he
    refine ⟨d, hd, _, core_subset s.fine.1 (core_contract s.fine.1 hu), hp, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg r_pos.le, pow_succ']
    exact mul_le_mul_of_nonneg_left b r_pos.le

lemma cat : Cat (region h) (modify D) where
  opened := region_open h
  repeats := region_repeats h
  lanes := region_lanes s.fine.1
  marker₁ := region_marker h le_rfl (by norm_num)
  marker₂ := region_marker h (by norm_num) le_rfl
  good := s.good
  translate p l hl := s.translate p l (le_half hl)
  trapped := s.trapped
  horiz := horizontal
  vert p := by
    change |r * p.2 + D p - r * p.2| ≤ _
    rw [add_sub_cancel_left]
    exact (s.estimates p).1
  slopes p hp := by
    rw [(s.mod_der p).fderiv, add_sub_cancel_left, ContinuousLinearMap.opNorm_prod,
      Prod.norm_def, norm_zero]
    exact max_le (by norm_num) ((s.estimates p).2.2 hp)
  odd p := by
    rw [modify, modify, map_neg, s.odd, neg_add]
    rw [show -((0:ℝ), D p) = (0, -D p) from Prod.ext (neg_zero) rfl]
  source c hc := eventually_of_mem ((core_open h).mem_nhds (core_zero s.fine.1))
    fun u hu ↦ by rw [add_comm c, s.translate _ c hc, s.expand hu, add_comm]
  avoids p hp hc := core_avoids s.fine.1 hc (core_zero s.fine.1) (by rwa [add_zero])
  outside p hp := by
    refine closed_half.closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (r_lt.trans (by norm_num))
    obtain ⟨c, hc, u, _, rfl, b⟩ := s.near_center n p (hp n)
    exact ⟨c, hc, by rw [dist_eq_norm, add_sub_cancel_left]; exact b.trans_lt hn⟩

end Stage

public lemma cat : ∃ S F, Cat S F :=
  let ⟨_, _, s⟩ := stage
  ⟨_, _, s.cat⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin
