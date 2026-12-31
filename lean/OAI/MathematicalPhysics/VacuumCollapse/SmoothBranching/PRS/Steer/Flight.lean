module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Moment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab

/-!
# Rays and regularized cost-to-seam

On each side (`Lane`) consider reduced brightness following the
characteristic equation. Every positive-`z` ray connects to launch,
even if it turns. We give the gain and angle in the transfer
rule `Crossing`, computing regularized costs for this purpose:

* on the positive-q bridge, parameterize by y (`bridge`);
* to get through the horizon to the primary side use z
  (`toAnchor`).

The latter makes the near-horizon transfer kernel smooth
up to the corner after factoring out the power z^(2/κ).
`fire` translates the collar-trial construction to this setting,
requiring a payload formula under ray transfer for the forcing.

Then we label the rays for gas probes in the physical chart.
On the launching seam the similarity energy per unit angular
momentum is up to sign the ratio of radial to transverse spatial
momentum. We can therefore make launch probes which are angular
polynomials on frames, concentrated in shrinking label bands,
compatible with both charts. `payoff` evaluates transported
brightness from such a probe.

SB independent; low-energy probes in lieu of PRS I.E high angular controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Sphere Sphere.Radial
open Real (exp)

/-- One of the two radial charts of a stationary solution. -/
structure Lane where
  S : Box
  H : S.High 6
  i : Bool

namespace Lane
open scoped DecArith

variable (L : Lane)

abbrev q := L.S.q L.i
abbrev R := (L.S.p.rad L.i).R
abbrev κ := L.S.p.κ L.i
abbrev c := L.S.p.c L.i
abbrev m := L.S.p.m L.i
abbrev top := L.S.top L.i
abbrev flank := L.S.p.flank L.i
abbrev panel := L.S.panel L.i

def slope (y : ℝ) := -(L.S.p.rad L.i).k y

def weight := 2 * L.S.p.b L.i

def ρ (y : ℝ) := L.S.p.kReg L.i y / L.κ

def Y (x : ℝ) := L.S.p.yOf L.i (-x)

variable {y v x e z : ℝ}

/-! ## Geometry -/

theorem κ_pos : 0 < L.κ := L.H.pair.κ_pos _

theorem slope_c : L.slope L.c = L.κ := rfl
theorem q_c : L.q L.c = 0 := L.H.pair.q_c _

theorem weight_eq : L.weight = 2 / L.κ := (div_eq_mul_inv ..).symm

theorem c_lt : L.c < L.m := L.H.c_lt_mid _
theorem m_lt : L.m < L.top := L.H.mid_lt_top _
theorem m_in : L.m ∈ Ioo L.c L.top := ⟨L.c_lt, L.m_lt⟩

theorem q_pos (hy : y ∈ Ioo L.c L.top) : 0 < L.q y := L.H.q_pos hy.1 hy.2

theorem c_lt_of_pos (h : 0 < L.q y) : L.c < y := by
  by_contra! hy
  rcases hy.eq_or_lt with rfl | hy
  · rw [L.q_c] at h; exact lt_irrefl _ h
  · exact h.not_gt (L.H.pair.q_neg _ _ hy)

theorem slope_pos (hy : y ∈ L.flank) : 0 < L.slope y := neg_pos.mpr (Pair.k_neg_flank hy)

theorem deriv_q (hy : y < L.top) : HasDerivAt L.q (L.slope y) y :=
  (L.H.pair.frozen _ _ hy).dq

private theorem reg (hy : y < L.top) :
    Radial.RegularAt 6 (fun _ : ℝ => L.S.p.rad L.i) 0 y :=
  L.H.pair.smooth.high _ _ _ (L.H.small _) hy

private theorem slice {f : ℝ → ℝ}
    (h : ContDiffAt ℝ 6 (fun u : ℝ × ℝ => f u.2) (0, y)) :
    ContDiffAt ℝ 6 f y := h.comp (f := fun y => (0, y)) y (contDiffAt_const.prodMk contDiffAt_id)

theorem cd_q (hy : y < L.top) : ContDiffAt ℝ 6 L.q y := slice (L.reg hy).q
theorem cd_R (hy : y < L.top) : ContDiffAt ℝ 6 L.R y := slice (L.reg hy).R

theorem cd_slope (hy : y < L.top) : ContDiffAt ℝ 6 L.slope y := (slice (L.reg hy).k).neg

theorem ρ_eq {y} (hy : y ≠ L.c) :
    L.ρ y = (L.slope y - L.κ) / L.q y / L.κ := by
  rw [ρ, Pair.kReg, ite_eq_right hy, div_neg, ← neg_div, neg_sub]
  simp only [slope, κ, Pair.κ, neg_sub_neg, q, Box.q]

theorem cd_ρ (hy : y < L.top) : ContDiffAt ℝ 6 L.ρ y := by
  rcases eq_or_ne y L.c with rfl | hn
  · exact (L.H.pair.kReg _ 6 (Or.inr (L.H.small _))).div_const _
  refine ((((L.cd_slope hy).sub contDiffAt_const).div (L.cd_q hy) (L.H.q_ne hn hy)).div_const
    L.κ).congr_of_eventuallyEq ((eventually_ne_nhds hn).mono fun v hv => L.ρ_eq hv)

theorem rate_eq (hy : y < L.top) : L.ρ y * L.q y = L.κ⁻¹ * L.slope y - 1 := by
  rcases eq_or_ne y L.c with rfl | hn
  · rw [L.q_c, L.slope_c, mul_zero, inv_mul_cancel₀ L.κ_pos.ne', sub_self]
  rw [L.ρ_eq hn]
  field_simp [L.H.q_ne hn hy, L.κ_pos.ne']

theorem mono : StrictMonoOn L.q L.flank := L.H.pair.strictMonoOn_q _

theorem Y_q (hy : y ∈ L.flank) : L.Y (L.q y) = y := L.H.pair.yOf_neg_q hy

lemma has_anchor : ∃ a, L.c < a ∧ a < L.m ∧ a ∈ L.flank := by
  have hm := L.H.pair.mem_flank (le_refl L.c)
  exact (show ∀ᶠ a in 𝓝[>] L.c, L.c < a ∧ a < L.m ∧ a ∈ L.flank from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem (gt_mem_nhds L.c_lt) ((L.H.pair.isOpen_flank _).mem_nhds hm)))).exists

def anchor := L.has_anchor.choose

theorem c_anchor : L.c < L.anchor := L.has_anchor.choose_spec.1
theorem anchor_m : L.anchor < L.m := L.has_anchor.choose_spec.2.1
theorem anchor_flank : L.anchor ∈ L.flank := L.has_anchor.choose_spec.2.2

theorem flank_of_le (hy : y ≤ L.anchor) : y ∈ L.flank :=
  L.S.p.flank_lower L.i hy L.anchor_flank

theorem anchor_in : L.anchor ∈ Ioo L.c L.top := ⟨L.c_anchor, L.anchor_flank.1⟩

theorem q_anchor : 0 < L.q L.anchor := L.q_pos L.anchor_in

section
variable (hx : x ≤ L.q L.anchor)
include hx

theorem Y_anchor : L.Y x ≤ L.anchor :=
  (L.H.pair.yOf_inv L.anchor_flank (neg_le_neg hx)).2

theorem Y_flank : L.Y x ∈ L.flank := L.flank_of_le (L.Y_anchor hx)

theorem q_Y : L.q (L.Y x) = x :=
  (L.H.pair.yOf_inv L.anchor_flank (neg_le_neg hx)).1.trans (neg_neg x)

theorem cd_Y : ContDiffAt ℝ 6 L.Y x := by
  have h := L.H.pair.smooth.yOf_flank (Eventually.of_forall fun _ => L.H.pair)
    (L.Y_flank hx) ((L.q_Y hx).trans (neg_neg x).symm)
    (n := 6) (by decide) (L.reg (L.Y_flank hx).1).q
  exact h.comp (f := fun x => (0, -x)) x (contDiffAt_const.prodMk contDiffAt_id.neg)

theorem deriv_Y : HasDerivAt L.Y (L.slope (L.Y x))⁻¹ x := by
  have h := L.H.pair.deriv_yOf_flank (L.Y_flank hx) ((L.q_Y hx).trans (neg_neg x).symm)
  rw [slope, inv_neg, ← mul_neg_one]
  exact h.comp x (hasDerivAt_id' x).neg

end

theorem Y_zero : L.Y 0 = L.c := by
  rw [← L.q_c, L.Y_q (L.flank_of_le L.c_anchor.le)]

/-! ## Transfer rule

`y` = EF radius, `q` = metric potential, vanishing at horizon `c`
with slope `κ`. `z` = ray parameter, `e` = energy, satisfy
`q = z²/2 − e z`. With similarity time as parameter,
z' = q' z, y' = q + z²/2 = z(z−e), and the angular frame
moves along an arc at rate z.

Reduced brightness (`Field` with `Transport`) has rate 2
(logarithmic). We regularize, dividing by z^(2/κ), so its
rate becomes −2ρ q for the regular `ρ = (q'−κ)/(κ q)`.
And the angle rate after subtracting z'/κ is −z ρ q.
`Crossing` tracks both regularized costs.

In `Transport` and `Step`, the curve may be reparametrized,
`a` being the rate of similarity time.
-/

abbrev Field := ℝ → SO → ℝ → ℝ

def Transport (f : Field) : Prop :=
  ∀ (y u z : ℝ → ℝ) (t a : ℝ),
    y t < L.top → 0 < z t → Panel.Advects L.q y u z t a → ∀ g,
    let F t := f (y t) (g * SO.arc (u t)) (z t)
    HasDerivAt F (a * 2 * F t) t

def regVal (f : Field) (y : ℝ) (g : SO) (z : ℝ) :=
  z ^ (-L.weight) * f y g z

def angle (z w : ℝ) (C : Cost) := L.κ⁻¹ * (w - z) + C.2

/-- Cost to pass from one point of a ray to another, as an identity
for arbitrary transported fields. -/
def Crossing (y z v w : ℝ) (C : Cost) : Prop :=
  ∀ f, L.Transport f → ∀ g,
    L.regVal f y g z = exp C.1 * L.regVal f v (g * SO.arc (L.angle z w C)) w

theorem Crossing.trans {L : Lane} {y z v w r s : ℝ} {C D : Cost}
    (h : L.Crossing y z v w C) (h' : L.Crossing v w r s D) :
    L.Crossing y z r s (C + D) := by
  intro f hf g
  have ea : L.angle z s (C + D) = L.angle z w C + L.angle w s D := by
    rw [angle, angle, angle, Prod.snd_add]; rarith
  rw [h _ hf, h' _ hf, Prod.fst_add, Real.exp_add, mul_assoc, ea, SO.arc_add, mul_assoc (exp _)]

private lemma deriv_regVal {f} (hf : L.Transport f)
    {y u z : ℝ → ℝ} {t a} (hy : y t < L.top) (hz : 0 < z t)
    (hd : Panel.Advects L.q y u z t a) (g : SO) :
    let F t := L.regVal f (y t) (g * SO.arc (u t)) (z t)
    HasDerivAt F (-(a * (L.ρ (y t) * L.q (y t)) * 2) * F t) t := by
  dsimp only [regVal]
  have dz : HasDerivAt (fun s => z s ^ (-L.weight))
      (-(a * L.slope (y t) * (2 * L.κ⁻¹)) * z t ^ (-L.weight)) t := by
    convert (hd.dz.rpow_const (p := -L.weight) (Or.inl hz.ne')) using 1
    rw [(L.deriv_q hy).deriv, Real.rpow_sub_one hz.ne', L.weight_eq]
    field_simp
  convert! dz.mul (hf _ _ _ _ _ hy hz hd g) using 1
  rw [L.rate_eq hy]
  rarith

/-- Instantaneous leg data; C is the cost **rate**. -/
private structure Step (y z : ℝ → ℝ) (t a : ℝ) (C : Cost) : Prop where
  hy : y t < L.top
  hz : 0 < z t
  dy : HasDerivAt y (a * (L.q (y t) + z t ^ 2 / 2)) t
  dz : HasDerivAt z (a * L.slope (y t) * z t) t
  cost : C = (a * (L.ρ (y t) * L.q (y t))) • (2, -z t)

private lemma step {f} (hf : L.Transport f)
    {y z : ℝ → ℝ} {t a} {C : Cost} (h : L.Step y z t a C)
    {F : ℝ → Cost} (dF : HasDerivAt F C t) (b) (g : SO) :
    let u s := L.angle b (z s) (F s)
    HasDerivAt (fun s => exp (F s).1 * L.regVal f (y s) (g * SO.arc (u s)) (z s)) 0 t := by
  intro u
  rw [h.cost] at dF
  let r := a * (L.ρ (y t) * L.q (y t))
  have d₁ : HasDerivAt (fun s => (F s).1) (r * 2) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dF
  have d₂ : HasDerivAt (fun s => (F s).2) (r * -z t) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dF
  have hd : Panel.Advects L.q y u z t a := by
    refine ⟨h.dy, ?_, by rw [(L.deriv_q h.hy).deriv]; exact h.dz⟩
    convert! ((h.dz.sub_const b).const_mul L.κ⁻¹).add d₂ using 1
    unfold r; rw [L.rate_eq h.hy]
    rarith
  convert! d₁.exp.mul (L.deriv_regVal hf h.hy h.hz hd g) using 1
  unfold r
  rarith

private lemma crossing {b d : ℝ} (y z : ℝ → ℝ) (cst : ℝ → Cost)
    (h : ∀ t ∈ uIcc b d, ContDiffAt ℝ 6 cst t ∧ ∃ a, L.Step y z t a (cst t)) :
    L.Crossing (y b) (z b) (y d) (z d) (∫ t in b..d, cst t) := by
  intro f hf g
  let F s := ∫ t in b..s, cst t
  have dF (t) (ht : t ∈ uIcc b d) : HasDerivAt F (cst t) t := by
    have hc := (h t ht).1
    refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable ?_)
      ?_ hc.continuousAt
    · exact fun s hs => (h s (uIcc_subset_uIcc_left ht hs)).1.continuousAt.continuousWithinAt
    obtain ⟨S, hs, ho, ht⟩ := mem_nhds_iff.mp (hc.eventually (by decide))
    exact ContinuousOn.stronglyMeasurableAtFilter ho
      (fun s hu => by
        have cd : ContDiffAt ℝ 6 cst s := hs hu
        exact cd.continuousAt.continuousWithinAt) t ht
  let G s := exp (F s).1 * L.regVal f (y s)
    (g * SO.arc (L.angle (z b) (z s) (F s))) (z s)
  have eq : (∫ _ in b..d, (0 : ℝ)) = G d - G b := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) intervalIntegrable_const
    obtain ⟨a, ha⟩ := (h t ht).2
    exact L.step hf ha (dF t ht) _ _
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at eq
  change _ = G d
  rw [eq]
  simp [G, F, angle, SO.arc_zero]

/-! ## Bridge

In `q>0`, `z=plus q e`, use y as the independent variable.
`Route` carries the cost from y to the launching seam.
-/

private lemma step_bridge (hy : y ∈ Ioo L.c L.top) (e) :
    ∃ a, L.Step (fun t => t) (fun t => plus (L.q t) e) y a (toll (L.q y) (L.ρ y) e) := by
  have hp := L.q_pos hy
  have hg := pos_disc hp e
  have hz := plus_pos_of_pos hp e
  have hb := back_plus hp e
  refine ⟨1 / (plus (L.q y) e * disc (L.q y) e), hy.2, hz, ?_, ?_, ?_⟩
  · convert! hasDerivAt_id' y using 1
    field_simp
    unfold plus back at *
    rarith [hb]
  · convert! (deriv_plus_fst hp e).comp y (L.deriv_q hy.2) using 1
    field_simp
  · apply Prod.ext
    · rw [toll, Prod.smul_fst, Prod.smul_fst]
      simp only [smul_eq_mul]
      field_simp
      unfold plus back at *
      rarith [hb * L.ρ y]
    · rw [toll, Prod.smul_snd, Prod.smul_snd]
      simp only [smul_eq_mul]
      field_simp

def zL (e : ℝ) := plus (L.q L.m) e

theorem zL_pos (e) : 0 < L.zL e := plus_pos_of_pos (L.q_pos L.m_in) _

theorem energy_zL (e) : energy (L.q L.m) (L.zL e) = e := energy_plus_of_pos (L.q_pos L.m_in) _

def Route (y e z : ℝ) : Cost → Prop := L.Crossing y z L.m (L.zL e)

private lemma bridge_plus (hy : y ∈ Ioo L.c L.top) (e) :
    L.Route y e (plus (L.q y) e) (meter L.q L.ρ y L.m e) := by
  refine L.crossing (b := y) (d := L.m) (fun t => t) (fun t => plus (L.q t) e)
    (fun t => toll (L.q t) (L.ρ t) e) (fun t ht => ?_)
  have hm := ordConnected_Ioo.uIcc_subset hy L.m_in ht
  exact ⟨cd_toll (L.cd_q hm.2) (L.cd_ρ hm.2) contDiffAt_const (L.q_pos hm),
    L.step_bridge hm _⟩

theorem bridge (hy : y ∈ Ioo L.c L.top) (hz : 0 < z) (he : energy (L.q y) z = e) :
    L.Route y e z (meter L.q L.ρ y L.m e) := by
  subst e
  simpa only [plus_energy_pos (L.q_pos hy) hz] using L.bridge_plus hy (energy (L.q y) z)

/-! ## Flank to anchor

On the `q'>0` flank up to our `anchor` (a little beyond the horizon),
use z as the independent variable, solving `y = Y(back e z)`.
This works even through a turn. `nearCost` includes the additional
bridge cost from the anchor to the seam. Crucially, `cost`
itself extends through z=0, so `nearCost` is smooth through (0,0)
to the required order.
-/

def cost (e z : ℝ) : Cost :=
  let y := L.Y (back e z)
  (L.ρ y / L.slope y * (z / 2 - e)) • (2, -z)

private lemma step_flank (hz : 0 < z) (hx : back e z ≤ L.q L.anchor) :
    ∃ a, L.Step (fun t => L.Y (back e t)) (fun t => t) z a (L.cost e z) := by
  have hy := L.Y_flank hx
  have hp := L.slope_pos hy
  have db : HasDerivAt (back e) (z - e) z := by
    convert! (((hasDerivAt_id' z).pow 2).div_const 2).sub
      ((hasDerivAt_id' z).const_mul e) using 1
    ring
  refine ⟨1 / (L.slope (L.Y (back e z)) * z), hy.1, hz, ?_, ?_, ?_⟩
  · convert! (L.deriv_Y hx).comp z db using 1
    rw [L.q_Y hx]
    field_simp
    rw [back]; rarith
  · convert! hasDerivAt_id' z using 1
    field_simp
  · rw [L.q_Y hx, cost]
    congr 1
    field_simp
    unfold back
    rarith

private lemma back_le {w} (hz : 0 ≤ z) (hw : z ≤ w)
    (hb : back e w ≤ L.q L.anchor) :
    back e z ≤ L.q L.anchor := by
  unfold back at *
  rcases le_total z (2 * e) with h | h
  · rarith [hz * h, L.q_anchor]
  · have : 0 ≤ z + w - 2 * e := by rarith [hz, hw, h]
    rarith [hb, hw * this]

private lemma path_le {t} (ht : t ∈ uIcc z (plus (L.q L.anchor) e)) (hp : 0 ≤ t)
    (hb : back e z ≤ L.q L.anchor) :
    back e t ≤ L.q L.anchor :=
  (le_max_iff.mp ht.2).elim
    (fun h => L.back_le hp h hb) (fun h => L.back_le hp h (back_plus L.q_anchor e).le)

private lemma cd_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {e z : E → ℝ}
    (he : ContDiffAt ℝ 6 e x) (hz : ContDiffAt ℝ 6 z x)
    (hx : back (e x) (z x) ≤ L.q L.anchor) :
    ContDiffAt ℝ 6 (fun t => L.cost (e t) (z t)) x := by
  have hb : ContDiffAt ℝ 6 (fun t => back (e t) (z t)) x :=
    ((hz.pow 2).div_const 2).sub (he.mul hz)
  have hy := cdComp hb (L.cd_Y hx)
  have hf := L.Y_flank hx
  exact ((((cdComp hy (L.cd_ρ hf.1)).div (cdComp hy (L.cd_slope hf.1))
    (L.slope_pos hf).ne').mul ((hz.div_const 2).sub he)).smul
      ((contDiffAt_const (c := (2 : ℝ))).prodMk hz.neg) :)

def nearCost (x : ℝ × ℝ) : Cost :=
  (∫ t in x.2..plus (L.q L.anchor) x.1, L.cost x.1 t) + meter L.q L.ρ L.anchor L.m x.1

/-- A kernel smooth all the way to the corner. -/
theorem toAnchor (hy : y ≤ L.anchor) (hz : 0 < z) (he : energy (L.q y) z = e) :
    L.Route y e z (L.nearCost (e, z)) := by
  have hf := L.flank_of_le hy
  have hb : back e z = L.q y := by rw [← he, back_energy _ hz.ne']
  have hx : back e z ≤ L.q L.anchor :=
    hb.trans_le (L.mono.monotoneOn hf L.anchor_flank hy)
  have hc := L.crossing (b := z) (d := plus (L.q L.anchor) e)
    (fun t => L.Y (back e t)) (fun t => t) (L.cost e) (fun t ht => by
      have hp : 0 < t := lt_of_lt_of_le (lt_min hz (plus_pos_of_pos L.q_anchor _)) ht.1
      have ht' := L.path_le ht hp.le hx
      exact ⟨L.cd_cost contDiffAt_const contDiffAt_id ht', L.step_flank hp ht'⟩)
  rw [hb, L.Y_q hf, back_plus L.q_anchor, L.Y_q L.anchor_flank] at hc
  exact hc.trans (L.bridge_plus L.anchor_in e)

theorem exists_route (hy : y < L.top) (hz : 0 < z) (he : energy (L.q y) z = e) :
    ∃ C, L.Route y e z C := by
  rcases le_or_gt y L.anchor with h | h
  · exact ⟨_, L.toAnchor h hz he⟩
  · exact ⟨_, L.bridge ⟨L.c_anchor.trans h, hy⟩ hz he⟩

theorem cd_nearCost : ContDiffAt ℝ 6 L.nearCost (0, 0) := by
  refine ((ContDiffAt.integral (n := 6) (x := ((0 : ℝ), (0 : ℝ)))
    (r₀ := fun v => L.cost v.1.1 v.2) contDiffAt_snd
    (cd_plus contDiffAt_const contDiffAt_fst L.q_anchor) ?_ (by decide)).add
    (ContDiffAt.integral (r₀ := fun v => toll (L.q v.2) (L.ρ v.2) v.1.1)
      (contDiffAt_const (c := L.anchor)) (contDiffAt_const (c := L.m)) ?_ (by decide)) :)
  · intro t ht
    exact L.cd_cost contDiffAt_fst.fst contDiffAt_snd
      (L.path_le ht ((le_min le_rfl (plus_pos_of_pos L.q_anchor _).le).trans ht.1)
        (by simpa [back] using L.q_anchor.le))
  · intro t ht
    have h := ordConnected_Ioo.uIcc_subset L.anchor_in L.m_in ht
    exact cd_toll (cdComp contDiffAt_snd (L.cd_q h.2))
      (cdComp contDiffAt_snd (L.cd_ρ h.2)) contDiffAt_fst.fst (L.q_pos h)

/-! ## A small collar

We prepare to apply the moment cancellation to a collar across
the horizon. For each side the estimates are required on a run from
`-4` to just beyond the seam. We use the potential x=q as independent
variable on the collar.
-/

def track := Icc (-4) (L.m + 0.25)

theorem track_lt (hy : y ∈ L.track) : y < L.top := by
  apply hy.2.trans_lt
  unfold top Box.top
  rw [Pair.Y_eq L.S.p L.i]
  unfold m
  darith [L.H.pair.m_lower (!L.i)]

theorem track_c : L.track ∈ 𝓝 L.c := by
  have h : -4 < L.c := lt_trans (by norm_num) (L.H.pair.c_lower _)
  exact Icc_mem_nhds h (L.c_lt.trans (lt_add_of_pos_right _ (by norm_num)))

theorem m_track : L.m ∈ L.track :=
  ⟨(show L.c ∈ L.track from mem_of_mem_nhds L.track_c).1.trans L.c_lt.le,
    le_add_of_nonneg_right (by norm_num)⟩

def band (δ : ℝ) := Icc (L.c - δ) (L.c + δ)

structure Collar (δ : ℝ) : Prop where
  pos : 0 < δ
  safe : ∀ y ∈ L.band δ, y ≤ L.anchor
  runs : L.band δ ⊆ L.track

theorem eventually_collar : ∀ᶠ δ in 𝓝[>] 0, L.Collar δ := by
  have ev : ∀ᶠ y in 𝓝 L.c, y ≤ L.anchor ∧ y ∈ L.track :=
    (ge_mem_nhds L.c_anchor).and L.track_c
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp ev
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd
  have h y (hy : y ∈ L.band δ) := he (y := y) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> rarith [hy.1, hy.2, hd.2])
  exact ⟨hd.1, fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩

namespace Collar

variable {L} {δ : ℝ} (hc : L.Collar δ)
include hc

theorem span : L.c - δ ≤ L.c + δ := by rarith [hc.pos]
theorem left : L.c - δ ∈ L.band δ := ⟨le_rfl, hc.span⟩
theorem right : L.c + δ ∈ L.band δ := ⟨hc.span, le_rfl⟩
theorem center : L.c ∈ L.band δ := by constructor <;> rarith [hc.pos]

theorem flank (hy : y ∈ L.band δ) : y ∈ L.flank := L.flank_of_le (hc.safe _ hy)

theorem interval : Trial.Interval (L.q (L.c - δ)) (L.q (L.c + δ)) where
  neg := L.q_c ▸ L.mono (hc.flank hc.left) (hc.flank hc.center) (by rarith [hc.pos])
  pos := L.q_c ▸ L.mono (hc.flank hc.center) (hc.flank hc.right) (by rarith [hc.pos])

theorem q_mem (hy : y ∈ L.band δ) : L.q y ∈ Icc (L.q (L.c - δ)) (L.q (L.c + δ)) :=
  ⟨L.mono.monotoneOn (hc.flank hc.left) (hc.flank hy) hy.1,
    L.mono.monotoneOn (hc.flank hy) (hc.flank hc.right) hy.2⟩

theorem to_anchor (hx : x ∈ Icc (L.q (L.c - δ)) (L.q (L.c + δ))) :
    x ≤ L.q L.anchor :=
  hx.2.trans (L.mono.monotoneOn (hc.flank hc.right) L.anchor_flank (hc.safe _ hc.right))

theorem Y_mem (hx : x ∈ Icc (L.q (L.c - δ)) (L.q (L.c + δ))) : L.Y x ∈ L.band δ := by
  have ht := hc.to_anchor hx
  have hf := L.Y_flank ht
  constructor
  · rw [← L.mono.le_iff_le (hc.flank hc.left) hf, L.q_Y ht]; exact hx.1
  · rw [← L.mono.le_iff_le hf (hc.flank hc.right), L.q_Y ht]; exact hx.2

end Collar

variable {δ t Dlim : ℝ} {s : Steer.Pulse}

private def Separated (δ : ℝ) (s : Steer.Pulse) (t : ℝ) : Prop :=
  ∀ y ∈ L.track, |L.q y| ≤ 2 * (s.r t) ^ 2 → y ∈ Ioo (L.c - δ) (L.c + δ)

private lemma eventually_sep (s : Steer.Pulse) (hc : L.Collar δ) :
    ∀ᶠ t in 𝓝[>] 0, L.Separated δ s t := by
  let D := L.track \ Ioo (L.c - δ) (L.c + δ)
  have hD : IsCompact D := isCompact_Icc.diff isOpen_Ioo
  have ne : D.Nonempty := ⟨_, hc.runs hc.left, fun h => (lt_irrefl _ h.1)⟩
  obtain ⟨y, hy, hm⟩ := hD.exists_isMinOn ne
    (fun _ hx => (L.cd_q (L.track_lt hx.1)).continuousAt.abs.continuousWithinAt)
  have hp : 0 < |L.q y| :=
    abs_pos.mpr (L.H.q_ne (by rintro rfl; apply hy.2; constructor <;> rarith [hc.pos])
      (L.track_lt hy.1))
  filter_upwards [((s.r_tendsto.pow 2).const_mul 2).eventually
    (gt_mem_nhds (show 2 * (0 : ℝ) ^ 2 < |L.q y| by simpa using hp))] with t ht
  intro v hv hb
  by_contra h
  exact ht.not_ge ((hm ⟨hv, h⟩).trans hb)

private lemma persists (hc : L.Collar δ) (hs : L.Separated δ s t)
    (hy : y ∈ L.track) (hp : s.r t ^ 2 / 16 < L.q y)
    (hv : v ∈ uIcc y L.m) : s.r t ^ 2 / 16 < L.q v := by
  have hvt := ordConnected_Icc.uIcc_subset hy L.m_track hv
  have hl := L.c_lt_of_pos (lt_of_le_of_lt (by positivity) hp)
  have hvp : 0 < L.q v := L.q_pos ⟨(lt_min hl L.c_lt).trans_le hv.1, L.track_lt hvt⟩
  by_contra! hn
  have hs' := hs v hvt (by rw [abs_of_pos hvp]; rarith [hn, sq_nonneg (s.r t)])
  have ha := hc.safe v (Ioo_subset_Icc_self hs')
  have hle := (min_le_iff.mp hv.1).resolve_right (ha.trans_lt L.anchor_m).not_ge
  exact hn.not_gt (hp.trans_le (L.mono.monotoneOn
    (L.flank_of_le (hle.trans ha)) (L.flank_of_le ha) hle))

private structure Limits (B : ℝ) : Prop where
  ab (y : ℝ) : y ∈ L.track →
    |L.R y| ≤ B ∧ |L.m - y| ≤ B ∧ L.q y ≤ B ∧ |L.ρ y| ≤ B

private lemma exists_limits : ∃ B, 4 ≤ B ∧ L.Limits B := by
  let f y := max |L.R y| (max |L.m - y| (max (L.q y) |L.ρ y|))
  have cf : ContinuousOn f L.track := by
    intro y hy
    have h := L.track_lt hy
    apply ContinuousAt.continuousWithinAt
    exact ((L.cd_R h).continuousAt.abs.max ((continuousAt_const.sub continuousAt_id).abs.max
      ((L.cd_q h).continuousAt.max (L.cd_ρ h).continuousAt.abs)))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  refine ⟨max 4 B, le_max_left .., ⟨fun y hy => ?_⟩⟩
  rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  exact (le_abs_self (f y)).trans ((hB _ hy).trans (le_max_right _ _))

private lemma span (hc : L.Collar δ) (hs : L.Separated δ s t) (hb : L.Limits Dlim)
    (hy : y ∈ L.track) (hp : s.r t ^ 2 / 16 < L.q y) :
    s.Span Dlim t L.q L.ρ y L.m (L.R y) := by
  have sub := ordConnected_Icc.uIcc_subset hy L.m_track
  exact ⟨(hb.ab _ hy).1, (hb.ab _ hy).2.1,
    fun _ h => (L.cd_q (L.track_lt (sub h))).continuousAt.continuousWithinAt,
    fun _ h => (L.cd_ρ (L.track_lt (sub h))).continuousAt.continuousWithinAt,
    fun _ h => (hb.ab _ (sub h)).2.2.1, fun _ h => (hb.ab _ (sub h)).2.2.2,
    fun _ h => L.persists hc hs hy hp h⟩

/-! ## From transfer payload to trial prediction

Time to use the model (`Moment`). `Receives` says we can reconstruct
a stress vector `T` by integrating a payload from ray transfer. For
small z and energy this gives the model near kernel, with payload
`F ∘ key`. On the bridge we can instead use the y-route formula.
And the bridge persistence required by `Span` was verified above
(using collar monotonicity and separation). This gives `Fits` on
the entire track, hence the approximation by the near model.
Then `Trial.drill` gives the desired prediction on the collar;
we just have to account for changing from x back to y. -/

open MeasureTheory

def key (u : ℝ × ℝ) : Keys :=
  (L.R (L.Y (back u.1 u.2)), u.1, u.2, L.nearCost u)

theorem cd_key : ContDiffAt ℝ 6 L.key (0, 0) := by
  have hb : ContDiffAt ℝ 6 (fun u : ℝ × ℝ => back u.1 u.2) (0, 0) :=
    ((contDiffAt_snd.pow 2).div_const 2).sub (contDiffAt_fst.mul contDiffAt_snd)
  have hx : back 0 0 ≤ L.q L.anchor := by simpa [back] using L.q_anchor.le
  exact ((cdComp (cdComp hb (L.cd_Y hx)) (L.cd_R (L.Y_flank hx).1)).prodMk
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk L.cd_nearCost)) :)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Input from reading the wave source. -/
structure Receives (s : Steer.Pulse) (t : ℝ) (F : Keys → E) (T : ℝ → E) : Prop where
  cont : ContinuousOn T L.track
  value : ∀ y ∈ L.track, ∃ f : ℝ → E,
    Continuous f ∧ T y = (∫ z in Ioi (0 : ℝ), f z) ∧
    ∀ e z C, 0 < z → energy (L.q y) z = e → L.Route y e z C →
      f z = s.dose t e z (F (L.R y, e, z, C))

variable {F : Keys → E} {T : ℝ → E}

private lemma fits (hc : L.Collar δ) (hs : L.Separated δ s t) (hb : L.Limits Dlim)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hT : L.Receives s t F T) (hy : y ∈ L.track) :
    ∃ f : ℝ → E, T y = (∫ z in Ioi (0 : ℝ), f z) ∧ s.Fits Dlim (F ∘ L.key) F t (L.q y) f := by
  obtain ⟨f, cf, hf, h⟩ := hT.value _ hy
  have hv := L.track_lt hy
  refine ⟨f, hf, cf, ?_, ?_, ?_⟩
  · intro z hz hn
    obtain ⟨C, hC⟩ := L.exists_route hv hz rfl
    exact s.support ht.1 (fun e => hn (by rw [h _ _ _ hz rfl hC, Steer.Pulse.dose,
      e, mul_zero, zero_smul]))
  · rintro e z hz hr he rfl
    have ha := hc.safe _ (Ioo_subset_Icc_self (hs y hy (by
      have hb := s.back_bound (he.trans (s.w_le ht)) (by rwa [abs_of_pos hz])
      rwa [back_energy _ hz.ne'] at hb)))
    rw [h _ _ _ hz rfl (L.toAnchor ha hz rfl), Function.comp_apply, key,
      back_energy _ hz.ne', L.Y_q (L.flank_of_le ha)]
  · intro hp
    have hm : y ∈ Ioo L.c L.top := ⟨L.c_lt_of_pos (lt_of_le_of_lt (by positivity) hp), hv⟩
    exact ⟨_, _, _, _, _, rfl, L.span hc hs hb hy hp,
      fun _ _ hz _ he => h _ _ _ hz he (L.bridge hm hz he)⟩

private lemma approx [CompleteSpace E] (s : Steer.Pulse)
    (hc : L.Collar δ) (hF : ContDiff ℝ ∞ F) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ t in 𝓝[>] 0, ∀ T, L.Receives s t F T →
      Trial.Approx s (F ∘ L.key) (L.q (L.c - δ)) (L.q (L.c + δ)) D t (T ∘ L.Y) ∧
      (∀ y ∈ Icc (-4) (L.c - δ), T y = 0) ∧
      (∀ y ∈ Icc (L.c + δ) (L.m + 0.25), ‖T y‖ ≤ D * s.err t) := by
  obtain ⟨B, hB, hb⟩ := L.exists_limits
  have hK : ContDiffAt ℝ 0 (F ∘ L.key) (0, 0) :=
    ((hF.of_le (by decide)).comp_contDiffAt _ L.cd_key).of_le (by decide)
  obtain ⟨D, hD, hd⟩ := s.remainder hB hK hF
  refine ⟨D, hD, ?_⟩
  filter_upwards [L.eventually_sep s hc, Ioc_mem_nhdsGT zero_lt_one, hd] with t hs ht hv
  intro T hT
  have app (y) (hy : y ∈ L.track) : ‖T y - s.near (F ∘ L.key) t (L.q y)‖ ≤ D * s.err t ∧
      (L.q y ≤ 0 → T y = s.near (F ∘ L.key) t (L.q y)) := by
    obtain ⟨f, eq, hf⟩ := L.fits hc hs hb ht hT hy
    rw [eq]
    exact hv _ _ hf
  refine ⟨⟨hT.cont.comp (fun _ hx => (L.cd_Y (hc.to_anchor hx)).continuousAt.continuousWithinAt)
    (fun _ hx => hc.runs (hc.Y_mem hx)), ?_⟩, ?_, ?_⟩
  · intro x hx
    have h := app _ (hc.runs (hc.Y_mem hx))
    rwa [L.q_Y (hc.to_anchor hx)] at h
  · intro y hy
    have ht' : y ∈ L.track := ⟨hy.1, hy.2.trans (hc.runs hc.left).2⟩
    have hq : L.q y < 0 := L.H.pair.q_neg _ _ (show y < L.c by rarith [hy.2, hc.pos])
    exact ((app y ht').2 hq.le).trans (s.near_zero ht (lt_of_not_ge
      (fun h => hy.2.not_gt (hs y ht' h).1)))
  · intro y hy
    have ht' : y ∈ L.track := ⟨(hc.runs hc.right).1.trans hy.1, hy.2⟩
    have h := (app y ht').1
    rwa [s.near_zero ht (lt_of_not_ge (fun h => hy.1.not_gt (hs y ht' h).2)), sub_zero] at h

private def normal (A : ℝ → E) (x : ℝ) := (L.slope (L.Y x))⁻¹ • A (L.Y x)

private lemma regular_normal (hc : L.Collar δ) {A : ℝ → E}
    (h : ∀ y ∈ L.band δ, ContDiffAt ℝ 6 A y) :
    Trial.Regular (L.q (L.c - δ)) (L.q (L.c + δ)) (L.normal A) := by
  have cd x (hx : x ∈ Icc (L.q (L.c - δ)) (L.q (L.c + δ))) :
      ContDiffAt ℝ 6 (L.normal A) x := by
    have cy := L.cd_Y (hc.to_anchor hx)
    have hy := hc.Y_mem hx
    have hf := hc.flank hy
    exact (((cdComp cy (L.cd_slope hf.1)).inv (L.slope_pos hf).ne').smul
      (cdComp cy (h _ hy)) :)
  exact ⟨fun _ hx => (cd _ hx).continuousAt.continuousWithinAt,
    cd 0 ⟨hc.interval.neg.le, hc.interval.pos.le⟩⟩

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Collar trial with error budget `D` (including control of forcing
on the rest of the track). -/
structure Fired (δ : ℝ) (B : ℝ → E →L[ℝ] M) (T : ℝ → E) (u : M) (D : ℝ) : Prop where
  edge : ∀ v, v = L.c - δ ∨ v = L.c + δ →
    ‖u + ∫ y in L.c..v, B y (T y)‖ ≤ D
  zero : ∀ y ∈ Icc (-4) (L.c - δ), T y = 0
  bound : ∀ y ∈ Icc (L.c + δ) (L.m + 0.25), ‖T y‖ ≤ D

lemma Fired.mono {L : Lane} {B : ℝ → E →L[ℝ] M} {T : ℝ → E} {u : M} {D D' : ℝ}
    (h : L.Fired δ B T u D) (hle : D ≤ D') : L.Fired δ B T u D' :=
  ⟨fun v hv => (h.edge v hv).trans hle, h.zero, fun y hy => (h.bound y hy).trans hle⟩

private lemma bend (hc : L.Collar δ) {v : ℝ} (hv : v ∈ L.band δ)
    (B : ℝ → E →L[ℝ] M) (T : ℝ → E) :
    (∫ x in (0 : ℝ)..L.q v, L.normal B x ((T ∘ L.Y) x)) =
      ∫ y in L.c..v, B y (T y) := by
  have hi := ordConnected_Icc.uIcc_subset
    ⟨hc.interval.neg.le, hc.interval.pos.le⟩ (hc.q_mem hv)
  have ht x (hx : x ∈ uIcc 0 (L.q v)) := hc.to_anchor (hi hx)
  have eq := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun y => B y (T y))
    (fun x hx => (L.deriv_Y (ht x hx)).continuousAt.continuousWithinAt)
    (fun x hx => L.deriv_Y (ht x (Ioo_subset_Icc_self hx)))
    (fun x hx => inv_nonneg.mpr
      (L.slope_pos (L.Y_flank (ht x (Ioo_subset_Icc_self hx)))).le)
  rw [L.Y_zero, L.Y_q (hc.flank hv)] at eq
  exact eq

/-- Response kernel on the near payload (omitting the Jacobian
factor which is smooth and positive). -/
def tap (B : ℝ → E →L[ℝ] M) (F : Keys → E) (v : ℝ × ℝ) : M :=
  B (L.Y (back v.1 v.2)) (F (L.key v))

/-- Construct the trial prediction; it has nonnegligible
response on any sensor where the payload focuses. -/
theorem fire [CompleteSpace E] [CompleteSpace M]
    (s : Steer.Pulse) (hc : L.Collar δ) {B : ℝ → E →L[ℝ] M}
    (hB : ∀ y ∈ L.band δ, ContDiffAt ℝ 6 B y) (hF : ContDiff ℝ ∞ F) :
    ∃ u C, 0 ≤ C ∧ Trial.Detects s (L.tap B F) u ∧
      ∀ᶠ t in 𝓝[>] 0,
        ((∀ e, 0 < e → s.d e = 0) → u t = 0) ∧
        ∀ T, L.Receives s t F T → L.Fired δ B T (u t) (C * s.err t) := by
  have hK : ContDiffAt ℝ 6 (F ∘ L.key) (0, 0) :=
    (hF.of_le (by decide)).comp_contDiffAt _ L.cd_key
  obtain ⟨D, hD, hd⟩ := L.approx s hc hF
  obtain ⟨u, C, hC, detect, hm⟩ := Trial.drill s hc.interval hK (L.regular_normal hc hB) hD
  refine ⟨u, max C D, hC.trans (le_max_left ..), ?_, ?_⟩
  · intro P j hj test
    refine detect P j hj ?_
    simp only [normal, _root_.smul_apply, map_smul, smul_eq_mul]
    have hx : back 0 0 ≤ L.q L.anchor := by simpa [back] using L.q_anchor.le
    have pos := L.slope_pos (L.Y_flank hx)
    refine test.mul ?_ (inv_pos.mpr pos)
    exact ((cdComp (cdComp Steer.Pulse.cd_back (L.cd_Y hx))
      (L.cd_slope (L.Y_flank hx).1)).inv pos.ne').of_le (by decide)
  filter_upwards [hm, hd, self_mem_nhdsWithin] with t ht hv ht0
  refine ⟨ht.1, fun T hT => ?_⟩
  obtain ⟨app, zer, bnd⟩ := hv T hT
  have p := (s.err_pos ht0).le
  refine ⟨?_, zer, fun y hy =>
    (bnd y hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) p)⟩
  intro v he
  have hve : v ∈ L.band δ := he.elim (· ▸ hc.left) (· ▸ hc.right)
  rw [← L.bend hc hve]
  exact (ht.2 _ app _ (he.imp (congrArg L.q) (congrArg L.q))).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) p)

end Lane

open Render Render.Gas
open scoped _root_.Matrix
section

/-! ## Launch labels

We need a common energy label and angular frame for evaluating
launches in the two chart systems. Launches here are stationary,
functions only of spatial direction and momentum (with the `chi`
mask extension from unit momentum).

We use metric-independent labels (`raw`) since the launching seam
is exactly the time-zero sphere up to scaling. Cf. `Sphere.Lab`,
where launch coordinates are adapted to one chart of a stage.
-/

/-- Spatial momentum with unit transverse length and radial component `l`. -/
def raw (g : SO) (l : ℝ) : V 3 :=
  l • SO.ang g + g.val.col 0

/-- Length of such momentum. -/
def boost (l : ℝ) := Real.sqrt (1 + l ^ 2)

theorem boost_pos (l) : 0 < boost l := by unfold boost; positivity
theorem boost_sq (l) : boost l ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)

theorem dot_col (g : SO) : SO.ang g ⬝ᵥ g.val.col 0 = 0 := by
  change (g.valᵀ * g.val) 2 0 = _
  rw [SO.transpose_mul]; rfl

theorem dot_raw (g l) : SO.ang g ⬝ᵥ raw g l = l := by
  rw [raw, dotProduct_add, dotProduct_smul, SO.dot_ang, smul_eq_mul, mul_one, dot_col, add_zero]

theorem rad_raw (g l) : rad (raw g l) = boost l := by
  have h : g.val.col 0 ⬝ᵥ raw g l = 1 := by
    rw [raw, dotProduct_add, dotProduct_smul, dotProduct_comm, dot_col, smul_zero, zero_add]
    exact rad_eq_one.mp (SO.rad_col ..)
  rw [boost, rad]
  conv_lhs => arg 1; lhs; rw [raw]
  rw [add_dotProduct, h, smul_dotProduct, dot_raw, smul_eq_mul, add_comm, sq]

theorem raw_ne (g l) : raw g l ≠ 0 :=
  rad_pos_iff.mp ((rad_raw g l).symm ▸ boost_pos l)

theorem dot_dir_raw (g l) : SO.ang g ⬝ᵥ dir (raw g l) = l / boost l := by
  rw [dir, rad_raw, dotProduct_smul, dot_raw, smul_eq_mul, div_eq_inv_mul]

theorem fringe_raw_support {l} (h : fringe (l / boost l) ≠ 0) : |l| < 1 := by
  have hl : |l| < (1 / 2) * boost l := by
    have := fringe_support h
    rwa [abs_div, abs_of_pos (boost_pos l), div_lt_iff₀ (boost_pos l)] at this
  have hsq := pow_lt_pow_left₀ hl (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs, mul_pow, boost_sq] at hsq
  exact abs_lt_of_sq_lt_sq (by rarith [hsq]) zero_le_one

theorem fringe_raw_one {l} (h : |l| ≤ 1 / 4) : fringe (l / boost l) = 1 := by
  have hb : 1 ≤ boost l :=
    le_of_sq_le_sq (by rw [boost_sq]; rarith [sq_nonneg l]) (boost_pos l).le
  apply fringe_one
  rw [abs_div, abs_of_pos (boost_pos l)]
  exact (div_le_self (abs_nonneg _) hb).trans h

/-! ## Building smooth probes -/

private def basis (n u : V 3) : Mat 3 3 := (of ![u, n ⨯₃ u, n])ᵀ

private theorem basis_mem {n u : V 3}
    (hn : rad n = 1) (hu : rad u = 1) (ho : n ⬝ᵥ u = 0) :
    basis n u ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rad_eq_one] at hn hu
  have hh : (n ⨯₃ u) ⬝ᵥ n ⨯₃ u = 1 := by
    rw [cross_dot_cross, hn, hu, ho, zero_mul, sub_zero, mul_one]
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact hu
    · exact dot_cross_self n u
    · exact (dotProduct_comm u n).trans ho
    · exact (dotProduct_comm _ u).trans (dot_cross_self n u)
    · exact hh
    · exact (dotProduct_comm _ n).trans (dot_self_cross n u)
    · exact ho
    · exact dot_self_cross n u
    · exact hn
  · rw [basis, det_transpose]
    exact (triple_product_eq_det ..).symm.trans
      ((triple_product_permutation u _ n).trans hh)

private abbrev Z := V 3 × V 3

private theorem cd_basis {n u : Z → V 3} {z : Z}
    (hn : ContDiffAt ℝ ∞ n z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (fun z => basis (n z) (u z)) z := by
  have hv := (isBoundedBilinearMap_of_linear crossProduct).contDiffAt_comp
    (B := fun n u => n ⨯₃ u) hn hu
  refine contDiffAt_matrix.mpr fun i j => ?_
  fin_cases j
  · exact contDiffAt_pi.mp hu i
  · exact contDiffAt_pi.mp hv i
  · exact contDiffAt_pi.mp hn i

private def cosi (z : Z) := dir z.1 ⬝ᵥ z.2
private def offset (z : Z) := z.2 - cosi z • dir z.1
private def rawLabel (z : Z) := cosi z / rad (offset z)

private def frm (z : Z) : SO :=
  let b := basis (dir z.1) (dir (offset z))
  by classical exact if h : b ∈ specialOrthogonalGroup (Fin 3) ℝ then ⟨b, h⟩ else 1

variable {z : V 3 × V 3}

private theorem frm_eq (h : z.1 ≠ 0) (ho : offset z ≠ 0) :
    (frm z).val = basis (dir z.1) (dir (offset z)) := by
  dsimp only [frm]
  have hu : dir z.1 ⬝ᵥ dir (offset z) = 0 := by
    conv_lhs => rhs; rw [dir]
    rw [dotProduct_smul, offset, dotProduct_sub, dotProduct_smul,
      rad_eq_one.mp (rad_dir h), smul_eq_mul, smul_eq_mul, mul_one, cosi, sub_self, mul_zero]
  rw [dite_eq_left (basis_mem (rad_dir h) (rad_dir ho) hu)]

private theorem frm_geo (h : z.1 ≠ 0) (ho : offset z ≠ 0) :
    SO.ang (frm z) = dir z.1 ∧ (frm z).val.col 0 = dir (offset z) := by
  rw [SO.ang, frm_eq h ho]
  exact ⟨rfl, rfl⟩

private theorem offset_ne (hw : rad z.2 = 1) (hs : |cosi z| < 1) : offset z ≠ 0 := by
  intro h
  have hd : rad (dir z.1) ≤ 1 := by
    by_cases hz : z.1 = 0
    · simp [hz]
    · exact (rad_dir hz).le
  rw [sub_eq_zero.mp h, rad_smul] at hw
  exact hs.not_ge (hw ▸ mul_le_of_le_one_right (abs_nonneg _) hd)

theorem exists_raw {n w : V 3} (hn : rad n = 1) (hw : rad w = 1)
    (hs : |n ⬝ᵥ w| < 1) : ∃ g l, SO.ang g = n ∧ dir (raw g l) = w := by
  have hs' : |cosi (n, w)| < 1 := by rwa [cosi, dir_eq hn]
  have ho := offset_ne hw hs'
  obtain ⟨ha, hb⟩ := frm_geo (rad_pos_iff.mp (by rw [hn]; exact one_pos)) ho
  refine ⟨_, rawLabel (n, w), ha.trans (dir_eq hn), ?_⟩
  have hr := rad_pos_iff.mpr ho
  rw [← dir_smul hr, raw, ha, hb, smul_add, smul_smul, rawLabel, mul_div_cancel₀ _ hr.ne',
    rad_smul_dir, offset, add_sub_cancel, dir_eq hw]

private theorem invert (g l) : let z := (SO.ang g, dir (raw g l))
    rawLabel z = l ∧ frm z = g := by
  intro z
  have hb := boost_pos l
  have hn : rad z.1 = 1 := SO.rad_ang _
  have hs : cosi z = l / boost l := by rw [cosi, dir_eq hn]; exact dot_dir_raw ..
  have ho : offset z = (boost l)⁻¹ • g.val.col 0 := by
    rw [offset, hs, dir_eq hn]
    dsimp only [z]
    rw [dir, rad_raw, raw, smul_add, smul_smul, div_eq_inv_mul, add_sub_cancel_left]
  have hr : rad (offset z) = (boost l)⁻¹ := by
    rw [ho, rad_smul, abs_of_pos (inv_pos.mpr hb), SO.rad_col, mul_one]
  constructor
  · rw [rawLabel, hr, hs, div_inv_eq_mul, div_mul_cancel₀ _ hb.ne']
  · obtain ⟨ha, hc⟩ := frm_geo (z := z) (rad_pos_iff.mp (by rw [hn]; exact one_pos))
      (rad_pos_iff.mp (by rwa [hr, inv_pos]))
    refine SO.eq_of_ang_col (ha.trans (dir_eq hn)) ?_
    rw [hc, ho, dir_smul (inv_pos.mpr hb), dir_eq (SO.rad_col ..)]

private def stencilFn (d : ℝ → ℝ) (a : SO → ℝ) (z : Z) :=
  fringe (cosi z) * d (rawLabel z) * a (frm z)

private theorem cd_stencilFn {d : ℝ → ℝ} {a : SO → ℝ} {m}
    (hd : ContDiff ℝ ∞ d) (ha : APoly m a)
    (hn : z.1 ≠ 0) (hw : rad z.2 = 1) :
    ContDiffAt ℝ ∞ (stencilFn d a) z := by
  have dn := (contDiffAt_dir (k := ∞) hn).comp (g := dir) z contDiffAt_fst
  have dc : ContDiffAt ℝ ∞ cosi z := dn.dotProduct contDiffAt_snd
  by_cases hs : |cosi z| < 1
  · have ho := offset_ne hw hs
    have du : ContDiffAt ℝ ∞ offset z := contDiffAt_snd.sub (dc.smul dn)
    have dl : ContDiffAt ℝ ∞ rawLabel z :=
      dc.div ((contDiffAt_rad ho).comp (g := rad) z du) (rad_pos_iff.mpr ho).ne'
    have df : ContDiffAt ℝ ∞ (fun z => (frm z).val) z := by
      apply (cd_basis dn ((contDiffAt_dir ho).comp (g := dir) z du)).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually_ne hn,
        du.continuousAt.eventually_ne ho] with _ h1 h2 using frm_eq h1 h2
    exact ((fringe.contDiff.contDiffAt.comp z dc).mul (hd.contDiffAt.comp z dl)).mul
      (ha.contDiffAt (g := frm) fun i => df.matrix_elem i.1 i.2)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : 1 / 2 < |cosi z| := (by norm_num : (1 : ℝ) / 2 < 1).trans_le (not_lt.mp hs)
    filter_upwards [dc.continuousAt.abs (lt_mem_nhds h)] with z hz
    rw [stencilFn, not_ne_iff.mp (fun e => (fringe_support e).asymm hz), zero_mul, zero_mul]

/-- Prescription of a stencil's masked brightness at launch. -/
def Stamp (b : Launch) (d : ℝ → ℝ) (a : SO → ℝ) : Prop :=
  ∀ (g : SO) (l : ℝ),
    (pedestal ^ 2 * b) (SO.ang g) (dir (raw g l)) = d l * a g

theorem ang_ne (g : SO) : SO.ang g ≠ 0 :=
  rad_pos_iff.mp (by rw [SO.rad_ang]; exact one_pos)

theorem pedestal_raw (g l) :
    pedestal (SO.ang g) (dir (raw g l)) = fringe (l / boost l) := by
  rw [pedestal, extend_eq (ang_ne _), dir_eq (SO.rad_ang _), dir_dir, dot_dir_raw,
    rad_dir (raw_ne g l), chi_one, one_mul]

theorem stamp_one : Stamp 1 (fun l => fringe (l / boost l) ^ 2) (fun _ => 1) := by
  intro g l
  rw [mul_one, Pi.pow_apply, Pi.pow_apply, pedestal_raw, mul_one]

/-- Prescribe launch brightness (pedestal² times stencil) as
`d(label) × a(frame)` in an inner label band. -/
theorem exists_stamp {m} {d : ℝ → ℝ} {a : SO → ℝ}
    (hd : ContDiff ℝ ∞ d) (hs : ∀ l, d l ≠ 0 → |l| ≤ 1 / 4) (ha : APoly m a) :
    ∃ b, Stencil b ∧ Stamp b d a := by
  refine ⟨extend (stencilFn d a) mask, stencil_extend (fun _ _ hn hw =>
    cd_stencilFn hd ha (rad_pos_iff.mp (by rw [hn]; exact one_pos)) hw), fun g l => ?_⟩
  obtain ⟨h1, h2⟩ := invert g l
  rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, pedestal_raw,
    extend_eq (ang_ne _), rad_dir (raw_ne g l), mask_one, one_mul, dir_eq (SO.rad_ang _),
    dir_dir, stencilFn, h1, h2, cosi]
  dsimp only
  rw [dir_eq (SO.rad_ang _), dot_dir_raw]
  by_cases h : d l = 0
  · simp only [h, mul_zero, zero_mul]
  · rw [fringe_raw_one (hs l h), one_pow, one_mul, one_mul]

/-! ## In seam coordinates -/

open Real

/-- A seam of a panel sits on the launch surface; angular frames from
both chambers thus compare to a common label frame. -/
structure Seam (P : Panel) (m r : ℝ) : Prop where
  reg (g) : P.RegularAt 1 (0, m) g
  pos : 0 < r
  launch (s g) : P.atFrame (s, m) g = tx 0 ((exp (-s) * r) • SO.ang g)

variable {P : Panel} {m r : ℝ}

theorem Seam.tangent (h : Seam P m r) (g) (s : ℝ) (w : V 2) :
    P.frame (0, m) g *ᵥ pack4 s 0 w =
      tx 0 (r • (SO.up g *ᵥ w) + (-s * r) • SO.ang g) := by
  rw [Panel.frame, jacmat_mulVec]
  have ds := (hasDerivAt_id' (0 : ℝ)).mul_const s
  have dw := (hasDerivAt_id' (0 : ℝ)).smul_const w
  rw [one_mul] at ds
  rw [one_smul] at dw
  have d : HasDerivAt (fun t => pack4 (t * s) m (t • w)) (pack4 s 0 w) 0 :=
    ds.tx ((hasDerivAt_const _ m).tx dw)
  have hv := (h.reg g).map.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ d
    (by simp only [center4, zero_mul, zero_smul])
  simp only [Function.comp_def, Panel.map_pack4, h.launch] at hv
  have dn := ((SO.contDiff_param (k := 1) g).differentiable (by decide) 0).hasFDerivAt
    |>.comp_hasDerivAt_of_eq _ dw (by simp)
  have rhs := (ds.neg.exp.mul_const r).smul dn
  simp only [Function.comp_def, Pi.neg_apply, zero_mul, zero_smul, neg_zero, exp_zero, one_mul,
    SO.param_zero, SO.fderiv_param, SO.r_zero, mul_one, SO.c_zero, one_smul] at rhs
  exact hv.unique ((hasDerivAt_const _ (0 : ℝ)).tx rhs)

/-- The switch from chart frame to label frame. Sign `v = -σ`, with
`σ` the chart view sign. -/
def flip (v : ℝ) : SO := if v = 1 then 1 else SO.phase π

theorem ang_flip (g v) : SO.ang (g * flip v) = SO.ang g := by
  unfold flip; split
  · rw [mul_one]
  · exact SO.phase_ang ..

theorem col_flip {v : ℝ} (hv : |v| = 1) (g : SO) :
    (g * flip v).val.col 0 = v • g.val.col 0 := by
  rcases abs_eq (by exact zero_le_one) |>.mp hv with rfl | rfl
  · rw [flip, ite_eq_left rfl, mul_one, one_smul]
  · change (SO.up (g * flip (-1))).col 0 = _
    rw [flip, ite_eq_right (by norm_num), SO.phase_up_pi, neg_one_smul]; rfl

/-- Compare to the raw label momentum by testing against tangents
to the launching slice. -/
theorem Seam.seam_momentum (h : Seam P m r) {σ z : ℝ} (hv : |-σ| = 1)
    (hz : 0 < z) (g : SO) (q : ℝ) :
    momentum (P.frame (0, m) g) q σ (ax z) =
      (z / r) • raw (g * flip (-σ)) (-σ * energy q z) := by
  rw [momentum, raw, ang_flip, col_flip hv]
  have ext (a b : V 3) (e : ∀ X, a ⬝ᵥ X = b ⬝ᵥ X) : a = b := by
    funext i; simpa using e (Pi.single i 1)
  apply ext
  intro X
  apply mul_left_cancel₀ h.pos.ne'
  have ha := h.tangent g (-(SO.ang g ⬝ᵥ X)) ((SO.up g)ᵀ *ᵥ X)
  rw [neg_neg, mul_comm _ r, ← smul_smul, ← smul_add, SO.decomp] at ha
  rw [← smul_eq_mul, ← dotProduct_smul, ← Bichar.dot_tx_zero, ← ha,
    ← transpose_mulVec_dot, transpose_outCov _ _ (h.reg g).det, smul_dotProduct,
    arcCov, dot_pack4, dot_ax, ax_zero, dotProduct_comm (ax z), dot_ax,
    show ((SO.up g)ᵀ *ᵥ X) 0 = g.val.col 0 ⬝ᵥ X from rfl]
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [← mul_assoc r, mul_div_cancel₀ _ h.pos.ne',
    mul_add z, ← mul_assoc z, mul_left_comm z (-σ), energy, mul_div_cancel₀ _ hz.ne']
  rarith

theorem Seam.launch_zero (h : Seam P m r) (g) :
    P.atFrame (0, m) g = tx 0 (r • SO.ang g) := by
  simpa using h.launch 0 g

theorem Seam.reduced (h : Seam P m r) {σ z : ℝ} {b : Launch}
    {d : ℝ → ℝ} {a : SO → ℝ} {U : Light}
    (hv : |-σ| = 1) (hb : Stencil b) (hs : Stamp b d a)
    (hu : ∀ x : V 3, x ≠ 0 → U (tx 0 x) = (pedestal ^ 2 * b) x)
    (hz : 0 < z) (g : SO) (q : ℝ → ℝ) :
    let e := energy (q m) z
    P.reduced q σ U m g z = r ^ 2 / (1 + e ^ 2) ^ 2 * d (-σ * e) * a (g * flip (-σ)) := by
  intro e
  have ra : rad (tx 0 (r • SO.ang g)) = r := by
    have : rad (tx 0 (r • SO.ang g)) = rad (r • SO.ang g) := by
      rw [rad, dot_tx, zero_mul, zero_add]; rfl
    rw [this, rad_smul, abs_of_pos h.pos, SO.rad_ang, mul_one]
  have css := congrFun (hb.css_pedestal_sq_mul _ h.pos) (SO.ang g)
  rw [dilate_apply] at css
  have stamp := hs (g * flip (-σ)) (-σ * e)
  rw [ang_flip] at stamp
  rw [Panel.reduced, h.launch_zero, h.seam_momentum hv hz,
    phys, hu _ (smul_ne_zero h.pos.ne' (ang_ne _)), css, dir_smul (div_pos hz h.pos),
    ra, stamp, rad_smul, abs_of_pos (div_pos hz h.pos), rad_raw]
  have h4 : boost (-σ * energy (q m) z) ^ 4 = (1 + e ^ 2) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, boost_sq, mul_pow,
      ← sq_abs (-σ), hv, one_pow, one_mul]
  rw [mul_pow, h4]
  have := h.pos
  field_simp

/-- To see darkness on the pedestal, test the launch in the future-side
chart (no label flip). -/
theorem Seam.dark (h : Seam P m r) {U : Light} {f : ℝ → ℝ} {q}
    (hq : 0 < q) (hc : IsCSS U) (hu : ∀ X, Profile 1 (U X))
    (ha : ∀ g, ArcRoot (P.frame (0, m) g) q (-1)
      (promote 1 U (P.atFrame (0, m) g)) f)
    (hd : ∀ z, 0 < z → |energy q z| < 1 → f z = 0)
    {x p} (hne : pedestal x p ≠ 0) :
    U (tx 0 x) p = 0 := by
  have hx : x ≠ 0 := by
    rintro rfl; exact hne (congrFun phase_pedestal.at_zero p)
  have hp : p ≠ 0 := by
    rintro rfl; exact hne ((phase_pedestal.profile x).apply_zero (by decide))
  rw [pedestal, extend_eq hx, mul_ne_zero_iff] at hne
  obtain ⟨g, l, hn, hw⟩ := exists_raw (rad_dir hx) (rad_dir hp)
    ((fringe_support hne.2).trans (by norm_num))
  rw [← hn, ← hw, dot_dir_raw] at hne
  let z := plus q l
  have hz : 0 < z := plus_pos_of_pos hq l
  have he : energy q z = l := energy_plus_of_pos hq l
  have zm := (ha g).value_ax hz.le
  rw [hd z hz (he.symm ▸ fringe_raw_support hne.2), zero_div, zero_div,
    h.seam_momentum (by norm_num) hz, neg_neg, flip, ite_eq_left rfl, mul_one, one_mul, he,
    h.launch_zero, promote, dir_smul (div_pos hz h.pos), hw] at zm
  have hX : tx 0 (r • SO.ang g) ≠ 0 := fun e =>
    smul_ne_zero h.pos.ne' (ang_ne g) (by simpa using congrArg sp e)
  rw [div_eq_zero_iff] at zm
  rcases zm with zm | zm
  · have hu1 := congrFun (hc _ (div_pos h.pos (rad_pos_iff.mpr hx))) (tx 0 x)
    rw [dilate_apply, ← tx_smul, mul_zero, div_eq_mul_inv, mul_smul] at hu1
    rw [hu _ p, ← hu1, ← dir, ← hn, zm, mul_zero]
  · exact (mul_ne_zero (pow_ne_zero _ (rad_pos_iff.mpr hX).ne')
      (pow_ne_zero _ (rad_pos_iff.mpr (smul_ne_zero (div_pos hz h.pos).ne' (raw_ne g l))).ne')
      zm).elim

end

/-! ## Painted brightness -/

open Cyl

/-- Input from the rendered stationary brightness of an angular probe.
`T` is the resulting covariant stress. -/
structure Paint (S : Box) (d : ℝ → ℝ) (a : SO → ℝ) (U : Light) (T : V 4 → Mat 4 4) : Prop where
  start : ∃ b, Stencil b ∧ Stamp b d a ∧
    ∀ x, x ≠ 0 → U (tx 0 x) = (pedestal ^ 2 * b) x
  css : IsCSS U
  good : ∀ x, x ≠ 0 → ∀ p, rad p = 1 →
    DifferentiableAt ℝ (Function.uncurry U) (x, p) ∧ transport (met S.g) U x p = 0
  homo : ∀ x, x ≠ 0 → Homo (-4) (phys U x)
  continuous : ∀ x, x ≠ 0 → ∀ p, p ≠ 0 → ContinuousAt (phys U x) p
  tensor : ∀ x, x ≠ 0 → T x = Gas.tensor (met S.g x) (phys U x)
  scale : ∀ r : ℝ, 0 < r → ∀ x, x ≠ 0 → T (r • x) = (r ^ 2)⁻¹ • T x
  cont : ∀ x, x ≠ 0 → ContinuousAt T x

namespace Lane

variable (L : Lane) {y e z : ℝ}

def σ := Box.sign L.i
def turn := -L.σ
def radius := 0.125 / L.R L.m

theorem abs_turn : |L.turn| = 1 := by
  unfold turn σ Box.sign
  split <;> norm_num

theorem seam : Seam L.panel L.m L.radius where
  reg := L.H.regular_one L.m_lt
  pos := div_pos (by norm_num) (L.H.R_pos L.m_lt)
  launch s g := by
    unfold panel m radius R
    rw [L.H.atFrame_mid, smul_smul]
    congr 2
    ring

theorem station (hy : y < L.top) : L.panel.Station L.q L.σ (met L.S.g) y where
  similar := L.H.similar _
  cd_q := (L.cd_q hy).of_le (by decide)
  regular s g := (L.H.regular hy g).of_le (by decide)
  metric s g := (contDiffAt_met (L.H.g_cd (L.S.atFrame_ne _ _ _))).of_le (by decide)
  ne s g := L.S.atFrame_ne _ _ _
  chart := by
    filter_upwards [gt_mem_nhds hy] with v hv
    exact fun _ _ => ⟨_, L.H.view _ hv _⟩

def reduced (U : Light) : Field := L.panel.reduced L.q L.σ U

/-- Regularized multiplier from launch to observation. -/
def multiplier (e : ℝ) (C : Cost) :=
  exp C.1 * L.zL e ^ (-L.weight) * (L.radius ^ 2 / (1 + e ^ 2) ^ 2)

/-- In making the transfer, right multiply observation frame by
this to get the launch frame. -/
def twist (e z : ℝ) (C : Cost) :=
  SO.arc (L.angle z (L.zL e) C) * flip L.turn

variable [PlayAPI]
variable {d : ℝ → ℝ} {a : SO → ℝ} {U : Light} {T : V 4 → Mat 4 4}

theorem transport (h : Paint L.S d a U T) : L.Transport (L.reduced U) := by
  intro y u z t r hy hz hd g
  have st := L.station hy
  let p := g * SO.arc (u t)
  have good := h.good _ (st.ne 0 p) _
    (st.rad_rayDir (t := (0, y t)) p (z t))
  exact hd.reduced_deriv (g := g) (U := U) st
    (fun b hb x _ => congrFun (h.css b hb) x) good.1 good.2

/-- Reduced brightness from a prescribed launch, evaluated by
following a ray to the seam. -/
theorem payoff (h : Paint L.S d a U T) (hz : 0 < z) {C} (hc : L.Route y e z C) (g) :
    L.reduced U y g z =
      z ^ L.weight * L.multiplier e C * d (L.turn * e) * a (g * L.twist e z C) := by
  obtain ⟨b, hb, hs, hu⟩ := h.start
  have seam (g) : L.reduced U L.m g (L.zL e) =
      L.radius ^ 2 / (1 + e ^ 2) ^ 2 * d (L.turn * e) * a (g * flip L.turn) := by
    have t := L.seam.reduced (σ := L.σ) L.abs_turn hb hs hu (L.zL_pos e) g L.q
    dsimp only at t
    rw [L.energy_zL e] at t
    exact t
  have tr := hc _ (L.transport h) g
  rw [regVal, regVal, seam, Real.rpow_neg hz.le,
    inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hz _).ne'] at tr
  rw [tr, twist, ← mul_assoc g, multiplier]
  ring

end Lane

/-- The pedestal for probes is placed entirely in dark launch labels. -/
theorem dark {S : Box} (H : S.High 6) : pedestal * S.launch = 0 := by
  let L : Lane := ⟨S, H, true⟩
  have css : IsCSS S.root := fun _ ha => funext (H.root_css ha)
  funext x p
  change pedestal x p * S.root (tx 0 x) p = 0
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hn =>
    L.seam.dark (L.q_pos L.m_in) css H.root_profile
      (H.arc true (t := (0, L.m)) L.m_lt) (fun z hz he => by
        suffices h : (S.p.rad true).f L.m z = 0 from by rw [h, mul_zero]
        apply le_antisymm _ ((H.pair.frozen true _ L.m_lt).f_nonneg _)
        by_contra! hp
        have hs : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        rcases ((H.pair.gas true _ L.m_lt _ hz).mp hp).2 with h | h
        · exact (hs.trans h.1).not_gt ((le_abs_self _).trans_lt he)
        · exact (hs.trans h.1).not_gt ((neg_le_abs _).trans_lt he)) hn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer
