module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.Manifest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Disks in propagation charts

The spatial coordinate change on a disk; per-launch choice of
horizontal slice or near graph (R.i.4). Also allocates summable
accuracy allowances for the window, covered even for very old
launches thanks to damping.

Sketch. Write `x` for disk coordinates (in the slab torus). Take a
launch that reaches the seated disk (some x has image in the true
zone). Its dyadic scale L is sharply bounded, since there the local
chart length R is comparable to radius and hence to one in sharp
accounting. Give it ticket of order min(L,1/L), with a floor
inversely proportional to the window size. (Thus total absolutely
bounded.) L² can pay for all age-budget losses within this ticket.
Indeed L/R is exactly damping.

If L is bounded even at level one, then wherever we hit the zone,
R² = L² + time² is also bounded at level one. So the physical
spatial radius there is bounded at level one, hence below P.B.
We are on a horizontal seam; we can choose that same horizontal
slice globally in the propagation chart. Thus the spatial coordinate
change is a dilation, which can be extended as is. We allow losses
of the age budget of this slice (old launches possible).

Otherwise we have a tilt. At scale P.B, the disk has height profile
uniformly smooth; since d = 1/L is small, we hit chart times O(d)
with jets (in this scale) costing d, and the spatial coordinate change
up to dilations is close to the identity. Thus height in chart space
is achieved by simple transport, trimming outside. As a function
on the chart, this graph has sharp jets; further its slope is small
at level one, since d times the scale ratio c.B * L / P.B is.
Thus the tilted-slice readings apply with sharp budget.

Thus in either case we have an exact fit (near any x hitting the
zone, chart coordinates are graph coordinates evaluated at φ(x)),
and warp estimates in our budget. The amplitude to put on this move
is a matrix mark: pick off value and a derivative from wave slots,
with transformation of tensors, apply disk cutoff and chart lamp,
and divide by L. It has sharp jets independently of the graph,
just by chart change estimates; and spot property by fit.

We also combine the disk waves. Take each launch contribution
(`phrase`), still a complex noise map, built exactly like this mark
except with no lamp factor and no division by L, and applied to the
actual physical pushed slot. By hue and window properties the waves
have disjoint circular labels and encode exactly the trace we want
after weighting. This lets us invoke Manifest. In particular
the slice readings give the correct wave approximation, since off
the true zone the slot is identically zero, as is the chart lamp.

Conclusion: `matching`. Remains entirely to name prices and do
symbol-level calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Stat Stat.D Render _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Topology _root_.ContDiff
sb_fix_matrix

local notation "X" => V 3
local notation "low" => Budget.level 1

@[expose] public section

def scale (j : ℤ) := (2:ℝ)^j

def ticket (c : Chart) (j : ℤ) :=
  min (scale j) (scale j)⁻¹ + ((c.window 0).card : ℝ)⁻¹

def field (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ) (x : X) : V 4 :=
  c.coords j (site P ℓ i x)

def flare (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ) (x : X) : ℝ :=
  (scale j)⁻¹ * lamp c (field P ℓ i c j x)

def Active (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ) : Prop :=
  ∃ x, rad x ≤ 0.02 ∧ field P ℓ i c j x ∈ c.zone (1/10)

def Fits (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ) (φ : X → X) (h : X → ℝ) : Prop :=
  Differentiable ℝ h ∧
  ∀ x, field P ℓ i c j x ∈ c.zone (1/10) →
    field P ℓ i c j =ᶠ[𝓝 x] (fun z => Temporal.point c h (φ z))

/-- Geometry for a launch which has a part of the seated disk inside
its true zone. We need a local exact graph in this zone; outside,
our choice of slice remains controlled (even as we leave the disk).
-/
structure Track (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (c : Hy Chart) (j : Hy ℤ)
    [Freq] (b : Budget) (φ : Hy (X → X)) (h : Hy (X → ℝ)) : Prop where
  min : sharp ≤ b
  buffer : Buffer b c.buffer
  pays : Pays b (scale j) (ticket c j)
  warp : Warp b φ
  fits : Ev (Fits P ℓ i c j φ h)
  reads {d : Hy Core} {bs : Family (Backstage NoiseSlot)} {u : Hy Seed} :
    Temporal.ReadsAll c d bs u → Temporal.Reads b c d bs u j h

structure Hall (P : Hy Plan) (ℓ : Hy ℝ) [Freq] (c : Hy Chart) : Prop extends Room P ℓ where
  valid : Chart.Valid c
  wide : Std 1 c.B

theorem scale_pos (j) : 0 < scale j := zpow_pos (by norm_num) _

end

section

variable {P : Hy Plan} {ℓ : Hy ℝ} {c : Hy Chart} {j : Hy ℤ} {i : Side}

/-! ## Tickets and capacity -/

def haste (j : ℤ) := min (scale j) (scale j)⁻¹

theorem haste_nonneg (j) : 0 ≤ haste j :=
  le_min (scale_pos _).le (inv_nonneg.mpr (scale_pos _).le)

theorem haste_sum : Summable haste := by
  have h : Summable (fun n : ℕ => ((2:ℝ)⁻¹)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine h.of_nonneg_of_le (fun _ => haste_nonneg _) (fun n => ?_)
  · exact (min_le_right ..).trans (by rw [scale, zpow_natCast, inv_pow])
  · exact (min_le_left ..).trans (by rw [scale, zpow_neg, zpow_natCast, inv_pow])

public theorem ticket_sum (c : Hy Chart) :
    (∑ j ∈ c.window 0, |ticket c j|) ≲ 1 := by
  refine (Bound.of_le (.of_forall (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    ?_).trans (.const ((∑' j, haste j) + 1))
  refine .of_forall ?_
  intro
  change ∑ j ∈ _, |haste j + _| ≤ _
  rw [Finset.sum_congr rfl (fun j _ => abs_of_nonneg (add_nonneg (haste_nonneg _) (by positivity))),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add (haste_sum.sum_le_tsum _ (fun _ _ => haste_nonneg _)) ?_
  exact mul_inv_le_one

namespace Hall

variable [Freq] (hc : Hall P ℓ c)
include hc

theorem credit [Later] : 1 ≲ₛ ticket c j := by
  have hn := hc.valid.window_sub 0
  have hp : Ev (0 < ((c.window 0).card : ℝ)) :=
    hc.valid.works.mono fun hc => Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, c.mem_window.mpr (by
      rw [sub_self, abs_zero]; exact hc.span_pos.le)⟩)
  exact (show 1 ≲ₛ ((c.window 0).card : ℝ)⁻¹ from by ugrow [hn, hp]).trans
    (.of_le (hp.mono fun h => (inv_pos.mpr h).le) (.of_forall (le_add_of_nonneg_left (haste_nonneg _))))

theorem buffer [Later] {b : Budget} (hb : b ≤ Chart.mid c) : Buffer b c.buffer :=
  ⟨hb.trans hc.valid.mid_subpow,
    hc.valid.buffer_huge.one_lt.mono fun h => h.le,
    hc.valid.buffer_sub.1, fun h => hc.valid.buffer_strict (h.mono hb)⟩

variable {x : Hy X} (hx : Ev (field P ℓ i c j x ∈ c.zone (1/10)))
include hx

local notation "Y" => field P ℓ i c j
local notation "T" => Y x 0

theorem outer : Ev (Y x ∈ c.zone 1) := by
  filter_upwards [hc.valid.works, hx] with _ h hx
  exact h.zone_mono (by norm_num : (1:ℝ)/10 ≤ 1) hx

theorem radius (hb : ‖x‖ ≲[sharp] 1) : c.R j T ≐[sharp] 1 := by
  have he : Ev (c.phys j (Y x) = site P ℓ i x) :=
    hc.valid.works.mono fun h => h.phys_coords ..
  refine (hc.valid.rad_bound (hc.outer hx) j).symm.trans ?_
  exact (Budget.SameOrder.of_ev_eq (he.mono fun h => congrArg rad h)).trans (hc.site_rad i hb)

theorem scale_damp (hb : ‖x‖ ≲[sharp] 1) :
    scale j ≐[sharp] c.damp T := by
  simpa only [Chart.damp_R, mul_one, scale] using
    (Budget.SameOrder.refl (c.damp T)).mul (hc.radius hx hb)

theorem scale_bound (hb : ‖x‖ ≲[sharp] 1) :
    scale j ≲[sharp] 1 :=
  (hc.scale_damp hx hb).1.trans
    (.of_le (.of_forall (c.damp_pos _).le) (.of_forall (c.damp_le_one _)))

theorem pays [Later] (hb : ‖x‖ ≲[sharp] 1) {b : Budget} (hl : b ≤ Chart.age c T) :
    Pays b (scale j) (ticket c j) := by
  have hs := hc.scale_bound hx hb
  have ht : scale j ≲[sharp] ticket c j := by
    unfold ticket
    have hp : Ev (0 < scale j) := .of_forall (scale_pos _)
    have h : scale j ≲[sharp] haste j := by
      unfold haste
      have ht : Ev (min (scale j) (scale j)⁻¹ = scale j ∨
          min (scale j) (scale j)⁻¹ = (scale j)⁻¹) := .of_forall (min_choice ..)
      rcases ev_or.mp ht with h|h <;>
        refine Budget.Bound.trans ?_ (.of_ev_eq (h.mono fun h => h.symm))
      · exact .rfl
      · ugrow [hs, hp]
    exact h.trans (.of_le (.of_forall (haste_nonneg _))
      (.of_forall (le_add_of_nonneg_right (by positivity))))
  refine ⟨hs.mono sharp_le, hc.credit, fun {r} hr => ?_⟩
  simp only [sq, mul_assoc]
  suffices scale j * r ≲[sharp] 1 by simpa only [mul_one] using ht.mul this
  have he := hc.valid.pay (hr.mono hl) zero_lt_one
  simp only [Real.rpow_one] at he
  ugrow [he, hc.scale_damp hx hb]

omit hx in
/-- After extracting the dyadic factor, the lamp has sharp jets on the
disk. No graph choice needed for this. -/
public theorem flare_jet (hb : ‖x‖ ≲[sharp] 1) :
    AllJetAt sharp 1 (flare P ℓ i c j) x := by
  have hj := hc.site_jet i hb
  by_cases hx : Ev (Y x ∈ c.zone (1/10))
  · let z : Hy (X → V 4) := fun w => stretch c.D (Y w)
    have hz : AllJetAt sharp 1 (fun w => z w - z x) x := by
      have hr : 1 / rad (site P ℓ i x) ≐[sharp] 1 := by
        ugrow [hc.site_rad i hb]
      exact hj.comp_left (NiceAt.one_iff.mp
        ((hc.valid.inverse_jet (hc.outer hx)).mono_freq
          (hr.2.nz (.of_forall one_ne_zero)) hr.1))
    have hd := hc.valid.damp_jet (z x)
    have hk := hc.valid.cut_jet lamp_width (z x)
    have he : Ev (∀ w, stretch c.D⁻¹ (z w) = Y w) :=
      hc.valid.dPos.mono fun h _ => inv_stretch_stretch h.ne' _
    have fd : c.damp (stretch c.D⁻¹ (z x) 0) ≲[sharp] scale j :=
      (Budget.Bound.of_ev_eq (he.mono fun h => congrArg (fun y => c.damp (y 0)) (h x))).trans
        (hc.scale_damp hx hb).2
    have hm := hk.mul (hd.mono fd)
    simp only [one_mul] at hm
    have hms := hm.const_smul (.refl (scale j)⁻¹)
    simp only [inv_mul_cancel₀ (scale_pos _).ne'] at hms
    exact (hms.comp_centered hz).congr
      (he.mono fun h => .of_forall fun w => by beta_reduce; rw [Function.comp_apply, h]; rfl)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr hx, (hj 1).cd, hc.valid.works] with _ hx hj hc
  have hy : ContinuousAt Y x :=
    (hc.contDiff_coords (n := 1) j).continuous.continuousAt.comp hj.continuousAt
  filter_upwards [hy.eventually (hc.cut_zero_near lamp_width hx)] with w hw
  change _ = 0 at hw
  rw [flare, lamp, hw, zero_mul, mul_zero]

/-! ## Horizontal branch -/

omit hx in
theorem far : 1 ≺[low] P.B := by
  apply Budget.strict_level_iff.mpr
  intro ε he hp
  filter_upwards [hc.large _ (he.map (1 / ·)), hc.bpos, hp] with _ h hb hp
  rw [abs_one, abs_of_pos hb]
  exact (div_lt_iff₀' hp).mp h

/-- Bounded launch scale: anywhere in the chart the disk has
bounded spatial radius (level 1), and is therefore horizontal. -/
theorem flat (hs : scale j ≲[low] 1) : Ev (P.ρ x < P.B) := by
  have he : Ev (c.phys j (Y x) = site P ℓ i x) :=
    hc.valid.works.mono fun h => h.phys_coords ..
  have ht : c.phys j (Y x) 0 ≲[low] 1 := by
    refine (Budget.Bound.of_ev_eq
      (he.mono fun h => show c.phys j (Y x) 0 = ℓ + rise P i x by rw [h, site_eq, tx_zero])).trans ?_
    exact Budget.Bound.add (by ugrow [hc.offset]) (by
      have h : Ev (|rise P i x| ≤ 1) := .of_forall (rise_le_one ..)
      ugrow [h])
  have hr : c.R j T ≲[low] 1 := by
    have h : Ev (c.R j T ^ 2 = (scale j)^2 + c.phys j (Y x) 0 ^ 2) :=
      .of_forall (c.R_sq ..)
    ugrow [h, hs, ht]
  have hb : c.rho (Y x) ≲[low] 1 :=
    (Budget.Bound.of_le (.of_forall (c.rho_nonneg _)) (hx.mono fun h => h.2.2)).trans (by
      ugrow [hc.wide.level_bound])
  have hz : rad (c.phys j (Y x)) ≲[low] 1 := by
    simp only [Chart.rad_phys]
    simpa only [mul_one] using hr.mul hb
  have h : Ev (rad (c.phys j (Y x)) < P.B) := by ugrow [hz, hc.far, hc.bpos]
  filter_upwards [he, h] with _ he h
  have hl := Chart.rad_sp_le (c.phys j (Y x))
  rw [he, site_eq, sp_tx] at hl
  rw [he, site_eq] at h
  exact hl.trans_lt h

omit hx hc [Freq] in
theorem dilate {a : Hy ℝ} {b : Budget} (ha : a ≐[b] 1) (hp : Ev (0 < a)) :
    Warp b (fun x => a • x) := by
  refine ⟨fun x hx => ?_, a, ha.2, hp.mono fun ha => ⟨ha, by fun_prop, ?_⟩⟩
  · simpa only [mul_one] using (AllJetAt.id hx.bound).const_smul ha.1
  intro y
  have hd : HasFDerivAt (fun x => a • x) (a • ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).const_smul a
  rw [hd.fderiv, sub_self, norm_zero]
  exact (half_pos ha).le

theorem horizontal [Later] (hb : ‖x‖ ≲[sharp] 1) (hs : scale j ≲[low] 1) :
    ∃ b φ h, Track P ℓ i c j b φ h := by
  let a : Hy ℝ := (c.B * c.R j T)⁻¹ * P.W
  have ha : a ≐[sharp] 1 := by
    simpa only [mul_one, inv_one] using
      (hc.valid.bSize.mul (hc.radius hx hb)).inv.mul hc.wSharp
  have hp : Ev (0 < a) :=
    (hc.valid.bPos.and hc.wpos).mono fun h =>
      mul_pos (inv_pos.mpr (mul_pos h.1 (c.R_pos ..))) h.2
  have ht : Ev (|T| ≤ 1/9) :=
    hx.mono fun h => h.1.trans (by norm_num)
  have hcap : Ev (T ∈ propCap) := ht.mono fun h => by
    rw [propCap, neg_div, mem_Icc]; exact abs_le.mp h
  have hle := Chart.sharp_le_age c T
  refine ⟨Chart.age c T, fun x => a • x, fun _ => c.D * T,
    hle, hc.buffer (hc.valid.age_le_mid (by ugrow [ht])), hc.pays hx hb le_rfl,
    dilate (ha.mono hle) hp, ?_, fun h => h.level j hcap⟩
  have hb' : Ev (∀ z, Y z ∈ c.zone (1/10) → P.ρ z < P.B) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => hc.flat hz hs
  filter_upwards [hc.bpos, hc.valid.dPos, hb', hx] with _ hb hd h hx
  refine ⟨differentiable_const _, fun z hz => ?_⟩
  have et : T = Real.arsinh ((ℓ + i.sign) / 2 ^ j) / c.D := by
    rw [field, Chart.coords_time, site_eq, tx_zero, rise_inner P i hb (h x hx).le]
  filter_upwards [P.continuous_ρ.continuousAt.eventually (gt_mem_nhds (h z hz))] with w hw
  conv_lhs => rw [field, site_eq, rise_inner P i hb (le_of_lt hw), Chart.coords]
  simp only [tx_zero, ← et, sp_tx, smul_smul, Temporal.point, a,
    mul_div_cancel_left₀ _ hd.ne']

end Hall

/-! ## Scaled deformation for large launches

Let `d = (scale j)⁻¹` be small at level one; `y=(P.W/P.B) • x`
the scaled variable on the seam. Define

* `a` = natural chart time as a function of `y`;
* `β` = (rescaled) spatial chart coordinate;
* `m` = `a` transported to that coordinate (`m ∘ β = a`).

We show global level-one jet bounds: `a`, `m` cost `d`,
the differential of `β` is uniformly close to identity.
-/

namespace Drift

open Attach.Door

def a (i : Side) (ℓ d : ℝ) (y : X) : ℝ :=
  Real.arsinh (d * (ℓ + i.sign * bump 1 y))

def β (i : Side) (ℓ d : ℝ) (y : X) : X :=
  (Real.cosh (a i ℓ d y))⁻¹ • y

theorem hol {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hf : f 0 = 0)
    {d : Hy ℝ} (hd : d ≺[low] 1)
    {g : Hy (X → ℝ)} {y : Hy X} (hg : AllJetAt low d g y) :
    AllJetAt low d (fun y => f (g y)) y := by
  have hn : g y ≺[low] 1 := by ugrow [hg.val, hd]
  have hs : AnalyticAt ℝ (dslope f 0) 0 := by
    obtain ⟨_, hp⟩ := ha
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hj := (hg.mono hd.bound).comp_left
    (AllJetAt.of_near hs.contDiffAt (near_zero_iff.mpr hn.strict))
  have h := hg.mul hj
  simp only [mul_one] at h
  exact h.congr (.of_forall (.of_forall fun y => by
    simpa only [hf, sub_zero, smul_eq_mul] using (sub_smul_dslope f 0 (g y)).symm))

variable {d : Hy ℝ} (hl : ℓ ≲[low] 1) (hd : d ≺[low] 1)
include hl hd

local notation "B" => β i ℓ d
local notation "A" => a i ℓ d

omit hl hd in
theorem dry {y : Hy X} (hy : Ev (2 < rad y)) :
    Ev (bump 1 =ᶠ[𝓝 y] 0) := by
  filter_upwards [hy] with _ hy
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hy)] with z hz
  exact bump_zero zero_lt_one (by rw [mul_one]; exact le_of_lt hz)

omit hl hd in
theorem hill (y : Hy X) : AllJetAt low 1 (bump 1) y := by
  by_cases hy : Ev (rad y ≤ 2)
  · exact AllJetAt.of_compact (isCompact_rad_le 2)
      (fun _ _ => (cd_bump zero_lt_one).contDiffAt) hy
  exact AllJetAt.zero.congr (dry ((ev_not.mpr hy).mono fun h => lt_of_not_ge h))

theorem altitude (y : Hy X) : AllJetAt low d A y := by
  have hp := (hill y).const_smul (.const i.sign)
  simp only [mul_one] at hp
  have hl' : AllJetAt low 1 (fun _ => ℓ) y := .const (by ugrow [hl])
  have ha := (hl'.add hp).const_smul (.refl d)
  simp only [mul_one] at ha
  exact hol Real.analyticAt_arsinh Real.arsinh_zero hd ha

def delta (i : Side) (ℓ d : ℝ) (y : X) : ℝ :=
  (Real.cosh (a i ℓ d y))⁻¹ - 1

omit hl hd in
theorem decompose (i : Side) (r s : ℝ) (y) :
    delta i r s y • y = β i r s y - y := by
  rw [delta, sub_smul, one_smul]
  rfl

local notation "D" => delta i ℓ d

theorem tiny (y : Hy X) : AllJetAt low d D y :=
  hol ((Real.analyticAt_cosh.inv (Real.cosh_pos _).ne').sub analyticAt_const)
    (by simp) hd (altitude hl hd y)

theorem small (y : Hy X) :
    AllJetAt low d (fun z => (B z - z) - (B y - y)) y := by
  simp only [← decompose]
  have hj := tiny (i := i) hl hd y
  by_cases hy : Ev (rad y ≤ 2)
  · have hy' : ‖y‖ ≲[low] 1 :=
      (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (hy.mono fun h => (norm_le_rad y).trans h)).trans (.const _)
    have hm := hj.smul (AllJetAt.id hy')
    simp only [mul_one] at hm
    exact hm.sub (.const hm.val)
  have hu := hj.smul (jet_sub_self y)
  simp only [mul_one] at hu
  refine hu.congr ?_
  filter_upwards [dry ((ev_not.mpr hy).mono fun h => lt_of_not_ge h)] with _ he
  filter_upwards [he] with z hz
  have hd : D z = D y := by simp only [delta, a, hz, he.self_of_nhds, Pi.zero_apply]
  rw [hd, smul_sub]

theorem centered (y : Hy X) : AllJetAt low 1 (fun z => B z - B y) y :=
  (((small (i := i) hl hd y).mono hd.bound).add (jet_sub_self y)).congr
    (.of_forall (.of_forall fun _ => by beta_reduce; abel))

omit hl hd in
theorem diff : Ev (Differentiable ℝ B) := by
  refine .of_forall ?_
  intro
  have ha : Differentiable ℝ A := Real.differentiable_arsinh.comp
    ((differentiable_const _).mul ((differentiable_const _).add
      ((differentiable_const _).mul ((cd_bump zero_lt_one).differentiable (by simp)))))
  exact ((Real.differentiable_cosh.comp ha).inv (fun _ => (Real.cosh_pos _).ne')).smul
    differentiable_id

local notation "I" => ContinuousLinearMap.id ℝ X

theorem near (y : Hy X) : Near (𝓝 I) (fderiv ℝ B y) := by
  apply near_nhds_iff.mpr
  simp only [dist_eq_norm_sub]
  have he : Ev (fderiv ℝ (fun z => (B z-z) - (B y-y)) y = fderiv ℝ B y - I) :=
    (diff (i := i) (ℓ := ℓ) (d := d)).mono fun h =>
      (((h y).hasFDerivAt.sub (hasFDerivAt_id y)).sub_const _).fderiv
  have hf := (small (i := i) hl hd y).fderiv
  have h : ‖fderiv ℝ B y - I‖ ≲[low] d :=
    (Budget.Bound.of_ev_eq (he.mono fun h => congrArg norm h.symm)).trans hf.val
  exact (show ‖fderiv ℝ B y - I‖ ≺[low] 1 from fun g => hd (g.trans h)).strict

theorem half :
    Ev (Differentiable ℝ B ∧ ∀ y, ‖fderiv ℝ B y - I‖ ≤ 1/2) := by
  refine diff.and (ev_forall.mpr fun y => ?_)
  simp only [← dist_eq_norm_sub]
  exact Tendsto.eventually (near hl hd y) (Metric.closedBall_mem_nhds _ (by norm_num))

theorem homeo : Ev (∃ q : X → X,
    Continuous q ∧ (∀ z, B (q z) = z) ∧ ∀ z, q (B z) = z) := by
  filter_upwards [half (i := i) hl hd] with _ h
  let r : NNReal := ⟨1/2, by norm_num⟩
  have ha : ApproximatesLinearOn B I univ r := by
    intro x hx y hy
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => h.1 x) (fun x _ => h.2 x) hy hx
  let e := ApproximatesLinearOn.toHomeomorph B (f' := .refl ℝ X) ha (Or.inr (by
    simpa using (show r < 1 from show (1:ℝ)/2 < 1 by norm_num)))
  exact ⟨_, e.symm.continuous, e.apply_symm_apply, e.symm_apply_apply⟩

variable {q : Hy (X → X)}

theorem lift (hq : Ev (Continuous q ∧ ∀ z, B (q z) = z)) (y : Hy X) :
    AllJetAt low 1 (fun z => q z - q y) y := by
  let r : Hy (X × X → X) := fun z => B z.2 - z.1
  have hj : AllJetAt low 1 r (y, q y) := by
    have hp := jet_sub_self (b := low) (y, q y)
    have hm : AllJetAt low 1 (fun z => B z.2 - B (q y)) (y, q y) :=
      AllJetAt.comp_centered (x := (y, q y)) (f := Prod.snd) (g := fun z => B z - B (q y))
        (centered hl hd _) hp.snd
    refine (hm.sub hp.fst).congr (hq.mono fun h => .of_forall fun z => ?_)
    simp only [r, Prod.fst_sub, h.2, sub_sub_sub_cancel_right]
  have hu : UnitOn low (fderiv ℝ B (q y)) :=
    .of_near ⟨.refl ℝ X, rfl⟩ (near hl hd _)
  intro k
  refine ((hj (k+1)).implicit (g := q) (by omega) (hu.congr ?_)
      (hq.mono fun h => h.1.continuousAt)
      (hq.mono fun h => .of_forall fun z => sub_eq_zero.mpr (h.2 z))).of_le
      (.of_forall (Nat.le_succ _))
  filter_upwards [diff (i := i) (ℓ := ℓ) (d := d)] with _ hb
  have hr : HasFDerivAt r
      ((fderiv ℝ B (q y)).comp (.snd ℝ X X) - .fst ℝ X X) (y, q y) :=
    ((hb (q y)).hasFDerivAt.comp (f := Prod.snd) (y, q y) hasFDerivAt_snd).sub hasFDerivAt_fst
  rw [hr.fderiv]
  exact ContinuousLinearMap.ext (fun z => (sub_zero _).symm)

theorem graph : ∃ m : Hy (X → ℝ), Ev (∀ z, m (B z) = A z) ∧
    ∀ y : Hy X, AllJetAt low d m y := by
  obtain ⟨q, hq⟩ := ev_exists.mp (homeo (i := i) hl hd)
  refine ⟨fun y => A (q y), hq.mono fun h z => congrArg A (h.2.2 z), fun y => ?_⟩
  exact (altitude hl hd _).comp_centered
    (lift hl hd (hq.mono fun h => ⟨h.1, h.2.1⟩) y)

theorem jet {y : Hy X} (hy : ‖y‖ ≲[sharp] 1) : AllJetAt sharp 1 B y := by
  have hl' : low ≤ sharp := Budget.level_mono (by decide)
  have ht := ((tiny (i := i) hl hd y).mono hd.bound).mono_budget hl'
  have hj := ht.smul (AllJetAt.id hy)
  simp only [mul_one] at hj
  exact (hj.add (.id hy)).congr (.of_forall (.of_forall fun z => by
    beta_reduce
    rw [decompose, sub_add_cancel]))

theorem warp {s t : Hy ℝ} (hs : s ≐[sharp] 1) (ht : t ≐[sharp] 1) (hp : Ev (0 < t*s)) :
    Warp sharp (fun x => t • B (s • x)) := by
  refine ⟨fun x hx => ?_, t*s, ?_, ?_⟩
  · have hf := (AllJetAt.id hx.bound).const_smul hs.1
    simp only [mul_one] at hf
    simpa only [mul_one] using (hf.comp_left (jet hl hd hf.val)).const_smul ht.1
  · simpa only [mul_one] using (ht.mul hs).2
  filter_upwards [hp, half (i := i) hl hd] with _ hp h
  have hf : Differentiable ℝ (fun x => B (s • x)) := h.1.comp (by fun_prop)
  refine ⟨hp, hf.const_smul t, fun x => ?_⟩
  change ‖fderiv ℝ (t • fun x => B (s • x)) x - (t*s) • I‖ ≤ t*s/2
  rw [fderiv_const_smul (hf x), fderiv_comp_smul, smul_smul]
  erw [← smul_sub (t*s) (fderiv ℝ B (s • x)) I,
    norm_smul, Real.norm_of_nonneg hp.le, ← mul_one_div (t*s)]
  exact mul_le_mul_of_nonneg_left (h.2 _) hp.le

end Drift

namespace Trim

/-- Fixed smooth periodic retraction on visible chart space. -/
def trim : X → X := Cyl.wrapFun fun x => lpLowSym 0.1 x • x

theorem per : TPer trim := Cyl.tPer_wrapFun _

theorem trim_id {x} (h : rad x ≤ 0.1) : trim x = x := by
  have hx := lt_of_le_of_lt ((norm_le_rad x).trans h) (by norm_num : (0.1:ℝ) < 1/2)
  rw [trim, Cyl.wrapFun_eq _ hx,
    lpLowSym_eq_one (by norm_num) ((eucl_rad x).le.trans h), one_smul]

theorem smooth : ContDiff ℝ ∞ trim := by
  apply Cyl.Short.contDiff_wrap _ ((contDiff_lpLowSym _).smul contDiff_id)
  intro x h
  by_contra! hn
  have hs : 2 * 0.1 ≤ eucl x :=
    (by norm_num : (2:ℝ)*0.1 ≤ 1/4).trans
      (hn.le.trans ((norm_le_rad x).trans (eucl_rad x).ge))
  exact h (by change lpLowSym 0.1 x • x = 0; rw [lpLowSym_eq_zero (by norm_num) hs, zero_smul])

def height (k : ℝ) (m : X → ℝ) (x : X) := m (k • trim x)

theorem slope_bound (k : ℝ) (m : X → ℝ) (x : X)
    (hm : DifferentiableAt ℝ m (k • trim x)) :
    ‖Temporal.slope (height k m) x‖ ≤
      ‖fderiv ℝ m (k • trim x)‖ * (‖k‖ * ‖fderiv ℝ trim x‖) := by
  have hd : HasFDerivAt (height k m)
      ((fderiv ℝ m (k • trim x)).comp (k • fderiv ℝ trim x)) x :=
    hm.hasFDerivAt.comp (f := k • trim) x
      (((smooth.differentiable (by simp)) x).hasFDerivAt.const_smul k)
  refine le_trans (b := ‖fderiv ℝ (height k m) x‖) ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      ((fderiv ℝ (height k m) x).le_opNorm (Pi.single i 1)).trans (by rw [Pi.norm_single, norm_one, mul_one])
  · rw [hd.fderiv, ← norm_smul]
    exact ContinuousLinearMap.opNorm_comp_le ..

theorem near {d k : Hy ℝ} {m : Hy (X → ℝ)} (hk : k ≲[sharp] 1)
    (hd : d ≺[low] 1) (hdk : d*k ≺[low] 1)
    (hm : ∀ y : Hy X, AllJetAt low d m y) :
    Temporal.Near (height k m) where
  per := .of_forall (fun [_] _ _ => by rw [height, height, per])
  size := ev_forall.mpr fun x => by
    unfold height
    ugrow [(hm (k • trim x)).val, hd]
  jet x := by
    have hf := (per_jet per smooth x).const_smul hk
    simp only [mul_one] at hf
    exact hf.comp_left (((hm _).mono hd.bound).mono_budget (Budget.level_mono (by decide)))
  flat x := by
    have hs := hm (k • trim x)
    have he : Ev (‖Temporal.slope (height k m) x‖ ≤
        ‖fderiv ℝ m (k • trim x)‖ * (‖k‖ * ‖fderiv ℝ trim x‖)) :=
      (hs 1).cd.mono fun h => slope_bound _ _ _ (h.differentiableAt (by decide))
    ugrow [he, hdk, hs.fderiv.val, (per_jet per smooth (b := low) x).fderiv.val]

end Trim

namespace Tilt

open Attach.Door Drift

variable (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ)

def S := P.B⁻¹ * P.W
def C := P.B / (c.B * scale j)
def bend (x : X) :=
  C P c j • β i ℓ (scale j)⁻¹ (S P • x)

theorem coords (hp : 0 < P.B) (hc : c.Works) (x : X) :
    field P ℓ i c j x = tx (a i ℓ (scale j)⁻¹ (S P • x) / c.D) (bend P ℓ i c j x) := by
  have he := bump_scale (inv_pos.mpr hp) P.B (P.W • x)
  rw [inv_mul_cancel₀ hp.ne', smul_smul] at he
  have hz : Real.arsinh ((ℓ + rise P i x) / 2 ^ j) = a i ℓ (scale j)⁻¹ (S P • x) := by
    rw [rise_eq, a, S, he, scale, div_eq_inv_mul]
  rw [field, Chart.coords, site_eq, tx_zero, sp_tx, hz]
  congr 1
  rw [bend, β, Chart.R, mul_div_cancel₀ _ hc.dPos.ne']
  simp only [smul_smul]
  congr 1
  rw [C, scale, S]
  field_simp

theorem fits (hp : 0 < P.B) (hc : c.Works) (hφ : Continuous (bend P ℓ i c j))
    (m : X → ℝ) (hm : ∀ y, m (β i ℓ (scale j)⁻¹ y) = a i ℓ (scale j)⁻¹ y)
    (h : Differentiable ℝ (Trim.height (C P c j)⁻¹ m)) :
    Fits P ℓ i c j (bend P ℓ i c j) (Trim.height (C P c j)⁻¹ m) := by
  refine ⟨h, fun x hx => ?_⟩
  have hl : rad (bend P ℓ i c j x) < 0.1 := by
    have hs : sp (field P ℓ i c j x) = bend P ℓ i c j x := by rw [coords P ℓ i c j hp hc, sp_tx]
    rw [← hs]
    apply lt_of_mul_lt_mul_left _ hc.bPos.le
    exact ((hc.b_rad_sp_le_rho _).trans hx.2.2).trans_lt (by linarith only [hc.bPos])
  filter_upwards [(continuous_rad.comp hφ).continuousAt.eventually (gt_mem_nhds hl)] with w hw
  have hC := div_pos hp (mul_pos hc.bPos (scale_pos j))
  rw [Temporal.point, Trim.height, Trim.trim_id (show rad (bend P ℓ i c j w) < _ from hw).le,
    coords P ℓ i c j hp hc, bend, inv_smul_smul₀ (show C P c j ≠ 0 from hC.ne'), hm]

end Tilt

public theorem seat_bound {x : Hy X} (hx : Ev (rad x ≤ 0.02)) : ‖x‖ ≲[sharp] 1 :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hx.mono fun h => (norm_le_rad _).trans h)).trans
    (.const _)

/-- Each visible launch admits a controlled graph; the cost
ticket also works for the horizontal (possibly old) graphs. -/
public theorem Hall.track [Freq] [Later] (hc : Hall P ℓ c)
    (ha : Ev (Active P ℓ i c j)) :
    ∃ b φ h, Track P ℓ i c j b φ h := by
  obtain ⟨x, hx⟩ := ev_exists.mp ha
  obtain ⟨hb, hx⟩ := ev_and.mp hx
  replace hb := seat_bound hb
  by_cases hs : scale j ≲[low] 1
  · exact hc.horizontal hx hb hs
  change 1 ≺[low] scale j at hs
  have hl : ℓ ≲[low] 1 := by ugrow [hc.offset]
  have hd : (scale j)⁻¹ ≺[low] 1 := by ugrow [hs]
  have hs' : scale j ≐[sharp] 1 :=
    ⟨hc.scale_bound hx hb, hs.bound.mono (Budget.level_mono (by decide))⟩
  obtain ⟨m, he, hm⟩ := Drift.graph (i := i) hl hd
  have hf : Tilt.S P ≐[sharp] 1 := by unfold Tilt.S; ugrow [hc.bSharp, hc.wSharp]
  have hg : Tilt.C P c j ≐[sharp] 1 := by
    unfold Tilt.C; ugrow [hc.bSharp, hc.valid.bSize, hs']
  have hp : Ev (0 < Tilt.C P c j * Tilt.S P) := by
    filter_upwards [hc.bpos, hc.wpos, hc.valid.bPos] with _ hb hw hc
    exact mul_pos (div_pos hb (mul_pos hc (scale_pos _))) (mul_pos (inv_pos.mpr hb) hw)
  have hw : Warp sharp (Tilt.bend P ℓ i c j) := Drift.warp hl hd hf hg hp
  let h : Hy (X → ℝ) := Trim.height (Tilt.C P c j)⁻¹ m
  have hn : Temporal.Near h := Trim.near (by ugrow [hg]) hd (by
    unfold Tilt.C; ugrow [hs, hc.far, hc.wide.level_bound]) hm
  refine ⟨sharp, _, h, le_rfl, hc.buffer (Chart.sharp_le_mid _),
    hc.pays hx hb (Chart.sharp_le_age ..), hw, ?_, fun hr => hr.tilt j hn⟩
  have df : Ev (Differentiable ℝ h) := ev_forall.mpr fun z =>
    (hn.jet z 1).cd.mono fun h => h.differentiableAt (by decide)
  filter_upwards [hc.bpos, hc.valid.works, hw.clean, he, df] with _ hb hc w he df
  exact Tilt.fits _ _ _ _ _ hb hc w.1.continuous _ he df

end

/-! ## Reading a chart wave -/

open scoped ComplexConjugate
local notation "N" => Freq.N

@[expose] public section
abbrev Lens := Block RawIx JetIx

/-- The two tensor slots as disk data. The factor `s`
converts the time derivative. -/
def collect (A : Mat 4 4) (s : ℝ) : Jets ℝ →ₗ[ℝ] RawIx → ℂ where
  toFun u := rawSlots
    (frame A (EAlg.mat (u.part .val)), s • frame A (EAlg.mat (u.part (.grad 0))))
  map_add' u v := by
    simp only [Jets.part_add, map_add, smul_add]
    rw [← map_add rawSlots]
    rfl
  map_smul' r u := by
    simp only [Jets.part_smul, map_smul]
    rw [RingHom.id_apply, smul_comm s r, ← map_smul rawSlots]
    rfl

def grab (A : Mat 4 4) (s : ℝ) : Lens :=
  Matrix.of fun k d => collect A s (Pi.single d 1) k

def ratio (P : Plan) (ℓ : ℝ) (i : Side) (x : X) : ℝ :=
  i.sign * (rad (site P ℓ i x))⁻¹

def pick (P : Plan) (ℓ : ℝ) (i : Side) (x : X) : Lens :=
  grab (pane P ℓ i x) (ratio P ℓ i x)

def mark (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (j : ℤ) (x : X) : Lens :=
  flare P ℓ i c j x • seat x • pick P ℓ i x

theorem collect_apply (A : Mat 4 4) (s : ℝ) (u : Jets ℝ) :
    collect A s u = rawSlots
      (frame A (EAlg.mat (u.part .val)), s • frame A (EAlg.mat (u.part (.grad 0)))) := rfl

theorem grab_real (A : Mat 4 4) (s : ℝ) (u : Jets ℝ) :
    grab A s *ᵥ injectVec ℂ u = collect A s u := by
  have e : ∑ j, u j • (Pi.single j 1 : Jets ℝ) = u := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single _
  conv_rhs => rw [← e, map_sum]
  funext k
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, Complex.real_smul, mul_comm]
  rfl

end

theorem fixed_slots (p) : star (rawSlots p) = rawSlots p := by
  funext j
  rcases j with (⟨b,u,v⟩|j)
  · rw [Pi.star_apply, rawSlots_left, Complex.star_def, Complex.conj_ofReal]
  · rw [Pi.star_apply, rawSlots_right, star_zero]

theorem star_grab (A : Mat 4 4) (s : ℝ) (z : Jets ℂ) :
    grab A s *ᵥ star z = star (grab A s *ᵥ z) := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose]
  congr 1
  exact Matrix.ext fun k _ => congrFun (fixed_slots _).symm k

theorem frame_smooth (g : Mat 4 4) :
    ContDiff ℝ ∞ (fun z : Mat 4 4 × ℝ => frame z.1 g) := by
  simp only [frame_apply, pull]
  exact (contDiff_fst.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_fst

theorem collect_smooth (u : Jets ℝ) : ContDiff ℝ ∞ (fun z : Mat 4 4 × ℝ => collect z.1 z.2 u) := by
  simp only [collect_apply]
  exact (LinearMap.toContinuousLinearMap rawSlots).contDiff.comp
    ((frame_smooth (EAlg.mat (u.part .val))).prodMk
      (contDiff_snd.smul (frame_smooth (EAlg.mat (u.part (.grad 0))))))

theorem grab_smooth : ContDiff ℝ ∞ (Function.uncurry grab) := by
  change ContDiff ℝ ∞ (fun (z : Mat 4 4 × ℝ) k d => collect z.1 z.2 (Pi.single d 1) k)
  exact contDiff_pi.mpr fun k => contDiff_pi.mpr fun d => contDiff_pi.mp (collect_smooth (Pi.single d 1)) k

section

variable {P : Hy Plan} {ℓ : Hy ℝ} (i : Side) (hr : Room P ℓ)
include hr

public theorem site_ne : Ev (∀ x, site P ℓ i x ≠ 0) :=
  (hr.big.and hr.offset).mono fun h x => norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (site_floor h.1 h.2.le i x))

public theorem site_halo {x : Hy X} (hx : ‖x‖ ≲[sharp] 1) :
    Halo 2 {a | a ≠ 0} (site P ℓ i x) :=
  (Halo.univ_of_norm (hr.site_jet i hx).val).punctured
    ((hr.site_rad i hx).2.trans (Stat.Pay.rad_same _).1)

theorem pick_jet {x : Hy X} (hx : ‖x‖ ≲[sharp] 1) : AllJetAt sharp 1 (pick P ℓ i) x := by
  have hs : AllJetAt sharp 1 (ratio P ℓ i) x :=
    (hr.site_jet i hx).comp_left ((site_halo i hr hx).allJetAt
      (fun _ ha => contDiffAt_const.mul
        ((contDiffAt_rad ha).inv (rad_pos_iff.mpr ha).ne')))
  have hj := (hr.pane_jet i hx).prodMk hs
  exact hj.comp_left (vary_jet (.const _) (.of_forall grab_smooth) hj.val)

public theorem site_smooth : Ev (ContDiff ℝ ∞ (site P ℓ i)) :=
  hr.big.mono fun h => (Plan.cd_cut_joint h i).comp
    (contDiff_const.prodMk (contDiff_const.tx contDiff_id))

end

public theorem seat_rad {x} (h : seat x ≠ 0) : rad x ≤ 0.02 :=
  le_of_not_gt fun hn => h (seat_zero hn.le)

public theorem seat_small {x} (h : seat x ≠ 0) : ‖x‖ ≤ 1/8 :=
  (norm_le_rad x).trans ((seat_rad h).trans (by norm_num))

section

variable (P : Plan) (ℓ : ℝ) (i : Side)

def desk (x : X) : Lens := seat x • pick P ℓ i x

theorem desk_zero {x} (hx : seat x = 0) : desk P ℓ i x = 0 := by
  rw [desk, hx, zero_smul]

variable (c : Chart) (j : ℤ)

public theorem lamp_off (hc : c.Works) {y} (hy : y ∉ c.zone (1/10)) :
    lamp c y = 0 := by
  rw [lamp, hc.cut_zero lamp_width hy, zero_mul]

theorem mark_eq (x) : mark P ℓ i c j x = flare P ℓ i c j x • desk P ℓ i x := rfl

public theorem mark_loc (hc : c.Works) {x} (hx : mark P ℓ i c j x ≠ 0) :
    seat x ≠ 0 ∧ field P ℓ i c j x ∈ c.zone (1/10) := by
  refine ⟨fun h => hx (by rw [mark, h, zero_smul, smul_zero]), ?_⟩
  by_contra hn
  exact hx (by rw [mark, flare, lamp_off _ hc hn, mul_zero, zero_smul])

end

section

variable {P : Hy Plan} {ℓ : Hy ℝ} {i : Side}

theorem off {x : Hy X} (hx : ¬ Ev (rad x ≤ 0.02)) :
    Ev (seat =ᶠ[𝓝 x] 0) := by
  filter_upwards [ev_not.mpr hx] with _ hx
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
  exact seat_zero (le_of_lt hy)

theorem desk_jet (hr : Room P ℓ) (i : Side) (x : Hy X) :
    AllJetAt sharp 1 (desk P ℓ i) x := by
  by_cases hx : Ev (rad x ≤ 0.02)
  · have hb := seat_bound hx
    have hh := (vary_jet (.const _) (.of_forall cd_seat) hb).smul (pick_jet i hr hb)
    simp only [mul_one] at hh
    exact hh
  exact AllJetAt.zero.congr ((off hx).mono fun h =>
    h.mono fun _ hy => desk_zero _ _ _ hy)

variable [Freq] {c : Hy Chart} {j : Hy ℤ}

theorem Track.marked (hc : Hall P ℓ c) {b : Budget} {φ : Hy (X → X)} {h : Hy (X → ℝ)}
    (ht : Track P ℓ i c j b φ h) :
    Mark b φ (mark P ℓ i c j) where
  jet x := by
    by_cases hx : Ev (rad x ≤ 0.02)
    · have hm := (hc.flare_jet (i := i) (j := j) (seat_bound hx)).smul (desk_jet hc.toRoom i x)
      simp only [mul_one] at hm
      exact hm.mono_budget ht.min
    apply AllJetAt.zero.congr
    filter_upwards [off hx] with _ he
    filter_upwards [he] with y hy
    rw [mark_eq, desk_zero _ _ _ hy, smul_zero]
  spot := by
    filter_upwards [hc.valid.works, ht.fits] with _ hc hf x hx
    obtain ⟨hs, hy⟩ := mark_loc _ _ _ _ _ hc hx
    have hl := hc.norm_sp (hc.zone_mono (by norm_num) hy)
    rw [(hf.2 x hy).eq_of_nhds] at hl
    simp only [Temporal.point, sp_tx] at hl
    exact ⟨seat_small hs, hl.trans (by norm_num)⟩

public theorem Hall.rows [Later] (hc : Hall P ℓ c) (i : Side) :
    Ev (∀ x : X, seat x ≠ 0 → c.rowsAt (site P ℓ i x) ⊆ c.window 0) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => by
    have hh := site_halo i hc.toRoom (seat_bound (hx.mono fun h => seat_rad h))
    have he : ‖Cyl.ell (site P ℓ i x)‖ ≲[sharp] 1 :=
      (hh.map (fun _ ha => continuous_rad.continuousAt.log (rad_pos_iff.mpr ha).ne')
        (mapsTo_univ ..)).bound
    have hf : Ev (|Cyl.ell (site P ℓ i x)| ≤ c.D/4) := by
      ugrow [he, sharp_huge hc.valid.dHuge, hc.valid.dPos]
    filter_upwards [hc.valid.works, hc.valid.log_margin, hf] with _ h hl hf
    exact h.rows_subset hl (by rwa [Cyl.shift_zero, sub_zero])

end

/-! ## Scalars at the seam -/

@[expose] public def value : RawIx → Bool
  | .inl (b,_) => b
  | .inr _ => false

section

variable (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (n : ℝ)
  {Ω : Type} (bs : Backstage Ω) (u : Seed)

def recital (j : ℤ) (s : Ω) (x : X) : RawIx → ℂ :=
  desk P ℓ i x *ᵥ bs.slot n c u j (site P ℓ i x) s

def phrase (j : ℤ) : Parts RawIx Ω :=
  fun s => Cyl.wrapFun (recital P ℓ i c n bs u j s)

theorem recital_short (j : ℤ) (s : Ω) : Cyl.Short (recital P ℓ i c n bs u j s) := by
  intro x hx
  by_cases h : seat x = 0
  · exact (hx (by rw [recital, desk_zero _ _ _ h, Matrix.zero_mulVec])).elim
  exact (seat_small h).trans (by norm_num)

theorem hue {p q : ℕ} (h : bs.Exact p q) (j : ℤ) :
    Hue (bs.dye j) (phrase P ℓ i c n bs u j) :=
  Hue.pi fun x =>
    (h.hue_slot n c u j _).map (Matrix.mulVecLin (desk P ℓ i (Cyl.wrap x)))

theorem played (j : ℤ) (s : Ω) (hd : Continuous (desk P ℓ i))
    (hs : Continuous (site P ℓ i)) (hx : ∀ x, site P ℓ i x ≠ 0)
    (hc : ContinuousOn (fun x => bs.slot n c u j x s) {0}ᶜ) :
    Played (phrase P ℓ i c n bs u j s) := by
  have hr : Continuous (recital P ℓ i c n bs u j s) :=
    hd.matrix_mulVec (hc.comp_continuous hs hx)
  exact ⟨((recital_short ..).contDiff_wrap (contDiff_zero.mpr hr)).continuous, Cyl.tPer_wrapFun _⟩

theorem vals (f : Tensor) (z : V 4) (hz : z ≠ 0) :
    (scaledJ n f z).part .val = n • f z := by
  rw [scaledJ, Jets.part_smul, Jets.part_scale, jPhys_pos f hz, jham_val]
  change _ • (_ ^ 0 • _) = _
  rw [pow_zero, one_smul]

theorem times (f : Tensor) (hn : n ≠ 0) (z : V 4) (hz : z ≠ 0)
    (hf : ContDiffAt ℝ 2 f z) :
    (scaledJ n f z).part (.grad 0) = rad z • qdiff f z := by
  rw [scaledJ, Jets.part_smul, Jets.part_scale, jPhys_eq hz hf, qdiff_eq,
    hpds_eq _ _ (hf.of_le (by simp))]
  change n • (n⁻¹ ^ 1 • (rad z ^ 1 • pds [0] f z)) = _
  rw [pow_one, smul_inv_smul₀ hn, pow_one, one_pow, one_smul]

theorem slots_lacquer (g g' : Mat 4 4) (k : RawIx) :
    rawSlots (n • g, g') k = lacquer value n k • rawSlots (g, g') k := by
  rcases k with (⟨b, i, j⟩|_)
  · rw [rawSlots_left, rawSlots_left, lacquer, value]
    dsimp only
    split
    · rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    · rw [one_smul]
  · rw [rawSlots_right, rawSlots_right, smul_zero]

theorem record (f : Tensor) (hn : n ≠ 0) (x : X)
    (hx : site P ℓ i (Cyl.wrap x) ≠ 0)
    (hf : ContDiffAt ℝ 2 f (site P ℓ i (Cyl.wrap x))) :
    desk P ℓ i (Cyl.wrap x) *ᵥ injectVec ℂ (scaledJ n f (site P ℓ i (Cyl.wrap x))) =
      fun k => lacquer value n k • traceSlots P ℓ i f x k := by
  funext k
  rw [desk, pick, Matrix.smul_mulVec, grab_real, collect_apply, vals _ _ _ hx,
    times _ _ hn _ hx hf]
  simp only [map_smul]
  rw [ratio, mul_smul, inv_smul_smul₀ (rad_pos_iff.mpr hx).ne',
    traceSlots_apply, ← slots_lacquer]
  rw [← map_smul rawSlots]
  have he (g : Tensor) :
      traceBase P ℓ i g x = seat (Cyl.wrap x) • frame (pane P ℓ i (Cyl.wrap x))
        (EAlg.mat (g (site P ℓ i (Cyl.wrap x)))) :=
    congrFun (traceBase_eq ..) x
  rw [traceDt_eq, Pi.smul_apply, he, he, smul_comm n, smul_comm i.sign]
  rfl

theorem spin (x : X) (z : Jets ℂ) :
    desk P ℓ i x *ᵥ star z = star (desk P ℓ i x *ᵥ z) := by
  rw [desk, pick, Matrix.smul_mulVec, Matrix.smul_mulVec, star_smul,
    star_trivial (seat x), star_grab]

theorem hear (s : Ω) (hn : n ≠ 0) (hc : c.Works) (L : Finset ℤ)
    (rows : ∀ x, seat x ≠ 0 → c.rowsAt (site P ℓ i x) ⊆ L)
    (hx : ∀ x, site P ℓ i x ≠ 0)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 ((bs.toTroupe n c).wave u s) x) :
    noiseWeight n • (∑ j ∈ L, (phrase P ℓ i c n bs u j s +
        star (phrase P ℓ i c n bs u j s))) =
      fun x k => lacquer value n k • traceSlots P ℓ i ((bs.toTroupe n c).wave u s) x k := by
  funext x
  rw [← record _ _ _ _ _ hn x (hx _) (hf _ (hx _)), Pi.smul_apply, Finset.sum_apply]
  let y := Cyl.wrap x
  change _ • (∑ j ∈ L, (recital P ℓ i c n bs u j s y +
      star (recital P ℓ i c n bs u j s y))) = desk P ℓ i y *ᵥ _
  simp only [recital, ← spin, ← Matrix.mulVec_add, ← Matrix.mulVec_sum]
  by_cases hy : seat y = 0
  · rw [desk_zero _ _ _ hy, Matrix.zero_mulVec, Matrix.zero_mulVec, smul_zero]
  rw [bs.scaledJ_wave hn hc u s (rows y hy), map_smul, Matrix.mulVec_smul,
    injectVec_twiceRe, star_sum, Finset.sum_add_distrib]

theorem lacquer_polish (hn : n ≠ 0) (f : X → RawIx → ℂ) :
    coat value n (vanalyze (fun x k => lacquer value n k • f x k)) =
      liftRaw (vanalyze f) := by
  funext ⟨j, k⟩
  change ↑(lacquer value (brk (freq j)/n) k) * analyze (lacquer value n k • fun x => f x k) j =
    ↑(brk (freq j) ^ order k) * analyze (fun x => f x k) j
  rw [LinearMap.map_smul_of_tower, Pi.smul_apply, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  have he : order k = if value k then 1 else 0 := by cases k <;> rfl
  rw [lacquer, lacquer, he]
  split
  · rw [div_mul_cancel₀ _ hn, Real.rpow_one]
  · rw [mul_one, Real.rpow_zero]

theorem trace (s : Ω) (hn : n ≠ 0) (hc : c.Works) (L : Finset ℤ)
    (rows : ∀ x, seat x ≠ 0 → c.rowsAt (site P ℓ i x) ⊆ L)
    (hx : ∀ x, site P ℓ i x ≠ 0)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 ((bs.toTroupe n c).wave u s) x) :
    traceRaw P ℓ i ((bs.toTroupe n c).wave u s) =
      full value L n (phrase P ℓ i c n bs u) s := by
  rw [traceRaw_apply, ← lacquer_polish n hn, ← hear P ℓ i c n bs u s hn hc L rows hx hf,
    LinearMap.map_smul_of_tower, map_sum]
  simp only [map_add, ← vflipConj_vanalyze]
  rfl

end

/-! ## Closing the analytic argument -/

/-- Identification required of the explicit row-price on the disk.
It is the rule that its formula implements the changes of slice and
of spatial coordinates. It is insensitive to all extensions of the
geometry and data outside the visible domain.
-/
public structure Caption (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart)
    (d : Core) (n : ℝ) (j : ℤ) (p : Sym RawIx) : Prop where
  dark : ¬ Active P ℓ i c j → p = 0
  agrees (φ : X → X) (h : X → ℝ) (q : Temporal.JetSym) :
    Fits P ℓ i c j φ h → Differentiable ℝ φ → (∀ x, IsUnit (jacmat φ x).det) →
    Temporal.Identifies c d j h q → (∀ x, q (x, 0) = 0) →
    (scale j)^2 • pushSym φ (mark P ℓ i c j) (actual n q) = p

section
variable (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ) {Ω : Type}
  (bs : Backstage Ω) (u : Seed) {c : Chart} {j : ℤ}

theorem dark (hc : c.Works) (ha : ¬ Active P ℓ i c j) :
    phrase P ℓ i c n bs u j = 0 := by
  suffices ∀ s x, recital P ℓ i c n bs u j s x = 0 from funext fun _ => funext fun _ => this ..
  intro s x
  rw [recital]
  by_cases h : seat x = 0
  · rw [desk_zero _ _ _ h, Matrix.zero_mulVec]
  have : field P ℓ i c j x ∉ c.zone (1/10) := fun hy => ha ⟨x, seat_rad h, hy⟩
  rw [bs.slot_off n hc u this, Pi.zero_apply, Matrix.mulVec_zero]

theorem landed (hc : c.Works) (s : Ω) (φ : X → X) (h : X → ℝ)
    (hf : Fits P ℓ i c j φ h) (v : X → Jets ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hv : ∀ x, let y := Temporal.point c h x
      y ∈ c.zone (1/10) →
        ‖bs.slot n c u j (c.phys j y) s - lamp c y • v x‖ ≤ r)
    (x : X) (hx : ‖x‖ ≤ 1/2) :
    ∃ e : Jets ℂ, ‖e‖ ≤ r ∧
      phrase P ℓ i c n bs u j s x - scale j • (mark P ℓ i c j x *ᵥ v (φ x)) =
        desk P ℓ i x *ᵥ e := by
  refine ⟨bs.slot n c u j (site P ℓ i x) s - lamp c (field P ℓ i c j x) • v (φ x), ?_, ?_⟩
  · by_cases hy : field P ℓ i c j x ∈ c.zone (1/10)
    · specialize hv (φ x)
      dsimp only at hv
      rw [← (hf.2 x hy).eq_of_nhds] at hv
      unfold field at hv
      rw [hc.phys_coords] at hv
      exact hv hy
    · rw [bs.slot_off n hc u hy, lamp_off _ hc hy, zero_smul, Pi.zero_apply,
        sub_self, norm_zero]
      exact hr
  · rw [phrase, (recital_short ..).wrap_eq (hx.trans_lt (by norm_num)), recital,
      mark_eq, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, flare,
      mul_smul, smul_inv_smul₀ (scale_pos j).ne']

end

theorem spotted {b : Budget} {A : Hy Lens} {z : Hy (Jets ℂ)} {r : Hy ℝ}
    (ha : A ≲x[b] 1) (hz : z ≲x[b] r) : A *ᵥ z ≲x[b] r := by
  let L : Lens →L[ℝ] Jets ℂ →L[ℝ] RawIx → ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.mulVecBilin ℝ ℝ))
  exact (hz.cl (ha.cl_const L)).cost (by simp only [one_mul]; exact .rfl)

variable [Freq] [Later] {P : Hy Plan} {ℓ : Hy ℝ} {c : Hy Chart} {i : Side}
  {bs : Family (Backstage NoiseSlot)} {u : Hy Seed} {d : Hy Core}
  (hc : Hall P ℓ c) (hr : Temporal.ReadsAll c d bs u)

include hc hr

theorem on_pitch [Rf.SmoothFastAPI] {j : Hy ℤ} {p : Hy (Sym RawIx)}
    (hp : Ev (Caption P ℓ i c d N j p)) :
    Ships c.buffer (phrase P ℓ i c N bs u j) p (ticket c j) := by
  by_cases ha : Ev (Active P ℓ i c j)
  swap
  · apply Ships.zero.congr
    filter_upwards [hp, hc.valid.works, ev_not.mpr ha] with _ hp hc ha
    exact ⟨(dark _ _ _ _ _ _ hc ha).symm, (hp.dark ha).symm⟩
  obtain ⟨b, φ, h, ht⟩ := hc.track ha
  obtain ⟨q, U, Z, hq, hi, hz, he, ha⟩ := ht.reads hr
  have hv : Ev (∀ s, Played (phrase P ℓ i c N bs u j s)) := by
    have hd : Ev (∀ x, ContinuousAt (desk P ℓ i) x) :=
      ev_forall.mpr fun x => (desk_jet hc.toRoom i x 0).cd.mono fun h => h.continuousAt
    filter_upwards [hd, site_smooth i hc.toRoom, site_ne i hc.toRoom, hr.cont]
      with _ hd hs hn hc s
    exact played _ _ _ _ _ _ _ _ _ (continuous_iff_continuousAt.mpr hd)
      hs.continuous hn (hc j s)
  have shadow := from_time hq ht.buffer.le hz he
  refine (shadow.push_ships ht.buffer ht.pays ht.warp (ht.marked hc) hv ?_).congr ?_
  · intro s x hx
    have hland : Ev (∃ e : Jets ℂ, ‖e‖ ≤ (N^300)⁻¹ ∧
        phrase P ℓ i c N bs u j s x -
          scale j • (mark P ℓ i c j x *ᵥ vsynth (Z (unit s)) (φ x)) =
          desk P ℓ i x *ᵥ e) := by
      filter_upwards [hc.valid.works, ht.fits, ha, hx, Freq.high.pos] with _ hc hf ha hx hn
      exact landed _ _ _ _ _ _ hc s _ _ hf _ _ (by positivity) (fun z => ha z s) _ hx
    obtain ⟨e, he⟩ := ev_exists.mp hland
    obtain ⟨he, he'⟩ := ev_and.mp he
    exact ((spotted ((desk_jet hc.toRoom i x).val.mono sharp_le)
      (Pay.via he (by ugrow [oneN]))).cong he')
  · filter_upwards [hp, ht.fits, ht.warp.clean, ht.warp.det_unit, hi, hq.supp, hq.large]
      with _ hp hf hfd hu hi hs hl
    refine ⟨rfl, hp.agrees _ _ _ hf hfd.1 hu hi fun x => ?_⟩
    by_contra hn
    have hh : 2 / U ≤ rad (0:X) := (hs (x, 0) (subset_tsupport q hn)).1
    rw [rad_zero] at hh
    exact (show 0 < 2 / U by positivity).not_ge hh

/-- **Disk matching criterion.** Suppose the price on this disk
(on the positive-ambient branch, without the spatial order-one
weight on tensor values) is sharply rapid and splits into row prices
obeying `Caption`. Suppose the Plate symbol agrees after swapping
and reinstating the weights. Then we have covariance matching and
spectral tail tightness as desired. -/
public theorem matching [Rf.PairBoundsAPI] [Rf.SmoothFastAPI] [Rf.TargetAPI]
    {π : Plate} {p : Hy (Sym RawIx)} {row : Hy (ℤ → Sym RawIx)}
    (hp : Rf.RapidSym 0 p) (hrow : Ev (∀ j, Caption P ℓ i c d N j (row j)))
    (hs : Ev ((∑ j ∈ c.window 0, row j) = p)) (he : Ev (page value N p = π.spec)) :
    Matched P ℓ i c π ((bs.toTroupe N c).wave u) := by
  let f : Family (ℤ → Parts RawIx NoiseSlot) := phrase P ℓ i c N bs u
  let S : Hy (Finset ℤ) := c.window 0
  let g : Family (NoiseSlot → Tensor) := (bs.toTroupe N c).wave u
  have hd : Ev ((S : Set ℤ).Pairwise (fun j k => Disjoint (bs.dye j).labels (bs.dye k).labels)) := by
    filter_upwards [hr.exact] with _ hx
    obtain ⟨_, _, h, ha⟩ := hx
    exact h.separates ha
  have hf : Ev (∀ j ∈ S, Hue (bs.dye j) (f j)) := by
    filter_upwards [hr.exact] with _ hx
    obtain ⟨_, _, h, _⟩ := hx
    exact fun _ _ => hue _ _ _ _ _ _ _ h _
  have ht : Ev (∀ s, traceRaw P ℓ i (g s) = full value S N f s) := by
    filter_upwards [hc.valid.works, hc.rows i, site_ne i hc.toRoom, hr.wave, Freq.high.pos]
      with _ hc hw hx hf hn s
    exact trace _ _ _ _ _ _ _ _ hn.ne' hc _ hw hx (hf s)
  have ship (j : Hy ℤ) : Ships c.buffer (f j) (row j) (ticket c j) :=
    on_pitch hc hr (hrow.mono fun h => h j)
  constructor
  · have h := full_match value hd hf hs hp (ticket_sum c) (fun j _ => ship j)
    have hw : Ev (
        Rf.cov N (fun s => Rf.buf c.buffer N (full value S N f s)) -
          Rf.target N (page value N p) =
        Rf.cov N (fun s => crop P ℓ i c N (g s)) - Rf.target N π.spec) := by
      filter_upwards [ht, he] with _ ht he
      simp only [he, crop_apply, ht]
    exact ⟨Rf.PairBd.congr h.close hw, h.cost.congr hw⟩
  · intro s
    have hb := hc.buffer le_rfl
    refine (full_tail value hb.width hb.one (hc.valid.window_sub 0) s
      (fun j _ => (ship j).tail s)).congr ?_
    filter_upwards [ht] with _ ht
    change _ = crop P ℓ i c N (g s) - limited P ℓ i N (g s)
    rw [crop_apply, limited_apply, ht]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
