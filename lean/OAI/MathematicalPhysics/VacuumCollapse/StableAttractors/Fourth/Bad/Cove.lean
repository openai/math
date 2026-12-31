module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Register
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth.Depth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Punch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Zone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# Erase in mild sectors (EBad.4, ESector.1–2)

After the deep solves, erase the rest of the sources near the axis.
Output `Cove.middle_pass` (see `Register` for the format).

Use longitudinally wide comoving sectors with long lifespan.
The key: **one** corridor reaches from a seed to inverse-subpower
depth. Thus one local solve per row suffices to erase a chip everywhere
a target could still be reached in the corridor. "Targets" are all
points in the axis halo on level 47; "seeds" are the targets which
are also mild (`mild` includes a depth lower bound). This uses
`Opt.Mild.Plaza`, which gives us long optical charts through seeds
(not available in the deep phase).

* `Setup`: scale choices. `w` angular width, `δ` depth ceiling.
* `Setup.anchor`: set up wide coordinates through the seed.
* `Secure`: now we have the corresponding optical corridor.
  We work on the rectangle given by `cut` (wide-calibrated optical
  longitudinal coordinate in [−.06,.482]).
* `Landing`: wedge control, depth progress and accuracy through
  such a corridor. See `Setup.visit` (wide coordinates), then
  `Secure.visit` (also optical coordinates).
* `Access`: in the power limit, an effective corridor.
* `Access.belt_crest`: any target in the belt (admissible support)
  has clearance from all faces, because level 47 gives longitudinal
  clearance and axis halo gives end clearance.
* `Access.zone`: hence `punch` is effective on the target set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Cove

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

open Set Filter Wedge ER
open I Rough Depth Opt.Mild
open Ep (K H chartInv rates wedge rimWidth rimWidth_pos κ)

open scoped Dominance Price VDom

public abbrev R := Region.interior

variable [Epoch]

/-! ### Corridor design -/

-- Corridor currency J = K^σ. Optical buffers of inverse width J.

@[price_unfold] def σ := Ep.a * Epoch.big 49_000_000
lemma pos : 0 < σ := mul_pos Ep.a_pos (Epoch.big_pos _)

def J := K.power σ pos
lemma mag : K.Mag σ J.val := K.pow_mag σ

/-- Maximum duration. -/
def span [Cur] := transition / κ * Real.log K.val

section
variable [Cur]

-- Belt slopes: a single coefficient on both nondecreasing coordinates.
-- Enough confinement thanks to `tilt_le`, the smallness of maximum excursion.

def tilt (δ : ℝ) := δ ^ (0.2 : ℝ)

abbrev θ (p : X 4) := D.θ (chartInv p)
abbrev v (p : X 4) := D.v (chartInv p)

-- ρ in angular coordinates stays close to 1, hence ρ in spacetime is close to d.

def Uniform (w : ℝ) : Prop :=
  ∀ y z, rho rates y = 1 → dist z y ≤ 2*w → rho rates z ∈ Icc 0.999 1.001

-- Depths at which vacuum accuracy is potentially lacking are very small.

def Clipped : Prop :=
  ∀ y, ‖rel y‖ < K.val ^ (-Ep.α * Ep.p / 10) →
    rad y < 0.999 * (cutoff * Real.exp (κ * -2))

/-- Deterministic scale requirements (set with `setup`). -/
structure Setup (C w δ : ℝ) : Prop where
  scene : Scene C
  rate : rates.κ = κ
  large : 10000 ≤ rimWidth
  uniform : Uniform w
  small : w ≤ 1
  depth : δ ∈ Ioc 0 D.tail
  gap : J.val⁻¹ ≤ w/10000
  tilt_le : tilt δ * (1 + span) ≤ w/100
  coarse : cost ≤ J.val
  big : 2 ≤ A
  duration : A ^ budget * (2 + span) ≤ Real.log J.val
  threshold : threshold ≤ cutoff
  clipped : Clipped

/-- Center for seed p. Depth goes from the seed scale to δ
in time [p₀,T] and the seed is well placed in wide coordinates. -/
structure Anchor (p : X 4) (δ : ℝ) (c : Center) (T : ℝ) : Prop where
  ok : c.ok
  start : cutoff ≤ c.d (p 0)
  stop : c.d T = δ
  gap : p 0 + 2 ≤ T
  span : T ≤ p 0 + span
  vin : c.longCoord p 0 ∈ Icc (-0.052) 0.47
  screen (i : Fin 2) : c.longCoord p (screen i) = 0

def vec (a b s : ℝ) : X 4 := X.cons a (X.cons b (fun _ => s))

def cut (p : X 4) (T w δ : ℝ) (P : Plaza) : Cut where
  B := P.B
  lo := vec (-0.06) (p 0 - 1) (-(w/4))
  hi := vec 0.482 (T - 1) (w/4)
  r := P.r
  A := A
  u := tilt δ
  v := tilt δ

/-! ### Wide coordinates -/

lemma clocks (c : Center) (y : X 4) :
    c.longCoord y 1 = y 0 := sub_zero _

lemma forward (c : Center) (y : X 4) :
    c.longCoord y 0 = (c.d (y 0))⁻¹ * v y / rimWidth :=
  congrArg (· / rimWidth) (dil_first ..)

lemma cross (c : Center) (y : X 4) (i : Fin 2) :
    c.longCoord y (screen i) = adil rates (c.d (y 0))⁻¹ (θ y) i - c.y i := by
  fin_cases i <;> exact div_one _

lemma event_coord {C : ℝ} (h : Scene C) (c : Center) (y : X 4) :
    c.longEvent (c.longCoord y) = y := by
  have inv (z : X 4) : c.point 0 1 (c.label 0 1 z) = z :=
    (c.labels 0 1 rimWidth_pos.ne' (fun _ => one_pos)).2 z
  rw [Center.longEvent, Center.longCoord]
  simp only [Function.comp_apply, inv, com_uncom, h.right y]

lemma scalar (c : Center) (y : X 4) :
    v y = c.longCoord y 0 * (c.d (y 0) * rimWidth) := by
  rw [forward]
  have h : 0 < c.d (y 0) := depth_pos ..
  field_simp [rimWidth_pos.ne']

lemma jp : 0 < J.val⁻¹ := inv_pos.mpr J.pos

lemma span_pos : 0 < span :=
  mul_pos (div_pos transition_pos Ep.κ_pos) (Real.log_pos K.one_lt)

-- Properties of every point y of a corridor (throughout enlarged rectangle).
-- Here d is center depth and u is optical longitudinal coordinate.

structure Landing (y : X 4) (d u : ℝ) : Prop where
  depth : 0.999 * d ≤ rad y
  wedge : y ∈ Ep.wedge 50
  uncut : y ∈ Ep.Fill.uncut
  clears : y ∈ Ep.wedge 47 → u ≤ 0.475

namespace Setup

variable {C w δ : ℝ} (h : Setup C w δ)
include h

lemma wt : Weights rates := h.scene.sound.weights

lemma tiny : δ ≤ 0.1 := by price only [h.depth, h.scene.sound.tail_small]

lemma wp : 0 < w := by price only [h.gap, jp]

lemma jgap : J.val⁻¹ ≤ 0.0001 := by price only [h.gap, h.small]

lemma tilt_pos : 0 < tilt δ := Real.rpow_pos_of_pos h.depth.1 _

lemma d_small {d : ℝ} (pd : 0 < d) (sd : d ≤ δ) :
    d ^ (0.6 : ℝ) ≤ w/100 :=
  calc
    _ ≤ δ ^ (0.6 : ℝ) := Real.rpow_le_rpow pd.le sd (by norm_num)
    _ ≤ tilt δ := Real.rpow_le_rpow_of_exponent_ge h.depth.1 (by price only [h.tiny]) (by norm_num)
    _ ≤ _ := by price only [h.tilt_pos, h.tilt_le, span_pos]

lemma w47 {y : X 4} (hy : y ∈ wedge 47) (sm : ‖rel y‖ < D.patch) :
    v y ≤ (0.47 * rimWidth) * rad y := by
  have g : v y ≤ barrier rates (0.01 * 47 * rimWidth) (θ y) :=
    (((h.scene.level _ (Ep.levN 47)).wedge_mem y).mp hy).2 sm
  exact g.trans (h.wt.barrier_le_mul _ (by price only))

/-- Match depth at p to ρ. Being above lower barrier and in wedge then
places p in the desired longitudinal range. -/
lemma anchor {p : X 4} (hw : p ∈ wedge 47) (m : mild p) (sm : ‖rel p‖ < D.patch)
    (d : rad p * Real.exp (κ * 2) ≤ δ) :
    ∃ c T, Anchor p δ c T := by
  have start : cutoff ≤ rad p := m.2
  have pd := cutoff_pos.trans_le start
  obtain ⟨τ, T, now, stop⟩ := Depth.clocks h.rate (p 0) pd h.depth.1
  let c : Center := ⟨τ, adil rates (rad p)⁻¹ (θ p)⟩
  have cd : c.d (p 0) = rad p := now
  have gap : p 0 + 2 ≤ T := by
    apply (Depth.mono h.rate τ).le_iff_le.mp
    rwa [stop, Depth.shift h.rate, now]
  have dc : rad p ≤ δ := now ▸ stop ▸ (Depth.mono h.rate τ).monotone
      ((le_add_of_nonneg_right (by norm_num)).trans gap)
  refine ⟨c, T, ?_, start.trans now.ge, stop, gap, ?_, ?_, ?_⟩
  · exact (h.wt.rho_adil (inv_pos.mpr pd).le).trans (inv_mul_cancel₀ pd.ne')
  · exact elapsed h.rate (start.trans now.ge)
      (stop.le.trans (by price only [h.tiny]))
  · have lo : barrier rates (-0.05 * rimWidth) (θ p) ≤ v p := m.1
    have small : rad p ≤ 1 := dc.trans (by price only [h.tiny])
    have vb : (-0.052 * rimWidth) * rad p ≤ v p :=
      (h.wt.mul_le_barrier small (by price only [h.large])).trans lo
    have e := scalar c p
    rw [cd] at e
    constructor <;> apply le_of_mul_le_mul_right _ (mul_pos pd rimWidth_pos)
    · price only [vb, e]
    · price only [e, h.w47 hw sm]
  · intro i; rw [cross, cd]; exact sub_self _

/-- Geometry of all visits to the corridor, including the enlarged edges.
Everywhere there is accuracy clearance; when we are still at level 47,
we clear the top longitudinal face. -/
lemma visit {c : Center} {y : X 4} {d : ℝ} (ok : c.ok)
    (cd : c.d (y 0) = d)
    (dm : d ∈ Icc (cutoff * Real.exp (κ * -2)) δ)
    {u : ℝ} (du : |c.longCoord y 0 - u| ≤ 0.0001)
    (hu : u ∈ Icc (-0.0601) 0.4821)
    (scr : ∀ i : Fin 2, |c.longCoord y (screen i)| ≤ 2*w) :
    Landing y d u := by
  have z : c.longCoord y 0 ∈ Icc (-0.061) 0.483 := by price! only [hu, du]
  have pos : 0 < d := cd ▸ depth_pos ..
  have r : (rad y) ∈ Icc (0.999*d) (1.001*d) := by
    simp_rw [cross, cd] at scr
    have dist : dist (adil rates d⁻¹ (θ y)) c.y ≤ 2*w :=
      (dist_pi_le_iff (by price only [h.wp])).mpr scr
    have near := h.uniform _ _ ok dist
    rw [h.wt.rho_adil (inv_pos.mpr pos).le, inv_mul_eq_div] at near
    exact ⟨(le_div_iff₀ pos).mp near.1, (div_le_iff₀ pos).mp near.2⟩
  have sm : rad y ≤ 1 := by price only [r, dm, h.tiny]
  have vu := scalar c y
  rw [cd] at vu
  have vm : v y ∈ Icc (-0.061 * (d * rimWidth)) (0.483 * (d * rimWidth)) :=
    vu.symm ▸ ⟨mul_le_mul_of_nonneg_right z.1 (mul_pos pos rimWidth_pos).le,
      mul_le_mul_of_nonneg_right z.2 (mul_pos pos rimWidth_pos).le⟩
  -- Small depth and longitudinal control keep us in the cove,
  -- so wedge membership is decided purely by barrier.
  have cl : chartInv y ∈ D.cove (20 * D.tail) := by
    have dt := dm.2.trans h.depth.2
    refine ⟨show rad y ≤ _ by price only [pos, r, dt], ?_⟩
    change |v y| ≤ (0.01 * 50 * rimWidth - -0.05 * rimWidth + 2) * _
    rw [abs_le]; price only [vm, pos, dt, rimWidth_pos]
  have w50 : y ∈ wedge 50 :=
    (h.scene.wedge y).mpr ((h.scene.sound.wedge_on_cove cl).mpr (by
      change v y ≤ barrier rates (0.01 * 50 * rimWidth) (θ y)
      have le : v y ≤ (0.49 * rimWidth) * rad y := by price only [r, vm, pos, rimWidth_pos]
      exact le.trans (h.wt.mul_le_barrier sm (by price only [h.large]))))
  refine ⟨r.1, w50, ⟨h.scene.mono (Ep.levN 50) (Ep.levN 60) (by norm_num) w50, ?_⟩, ?_⟩
  · change _ ≤ ‖rel y‖
    have floor := (mul_le_mul_of_nonneg_left dm.1 (by norm_num : (0 : ℝ) ≤ 0.999)).trans r.1
    exact le_of_not_gt fun g => (h.clipped y g).not_ge floor
  · intro hy
    have le := h.w47 hy (h.scene.sound.cove_rel cl)
    have zb : c.longCoord y 0 ≤ 0.474 := by
      apply le_of_mul_le_mul_right _ (mul_pos pos rimWidth_pos)
      price only [le, vu, r, rimWidth_pos, pos]
    price! only [du, zb]

end Setup

lemma Anchor.range {p : X 4} {C w δ η T : ℝ} {c : Center}
    (a : Anchor p δ c T) (h : Setup C w δ) (d : δ ≤ η) :
    c.ok ∧ p 0 ∈ c.range η ∧ T ∈ c.range η ∧ p 0 ≤ T := by
  have le : p 0 ≤ T := by price only [a.gap]
  have now : threshold ≤ c.d (p 0) := h.threshold.trans a.start
  have end_ := a.stop.le.trans d
  have m := (Depth.mono h.rate c.time).monotone le
  exact ⟨a.ok, ⟨now, m.trans end_⟩, ⟨now.trans m, end_⟩, le⟩

/-! ### Optical corridor -/

omit [Epoch] [Cur] in
lemma tail_bound (x : X 4) {r d : ℝ} (nn : 0 ≤ r) (lt : r < d)
    (b : ∀ i, |x (screen i)| ≤ r) :
    ‖X.tail (X.tail x)‖ < d :=
  lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg nn).mpr fun i => by
    fin_cases i <;> [exact b 0; exact b 1]) lt

/-- Given an optical plaza for such a center. -/
structure Secure (C w δ : ℝ) (p : X 4) (c : Center) (T : ℝ) (P : Plaza) :
    Prop extends Setup C w δ where
  a : Anchor p δ c T
  plaza : Plaza.Valid probes w c (p 0) T P

section
omit [Cur]
variable (p : X 4) (T w δ : ℝ) (P : Plaza)

lemma width0 : (cut p T w δ P).width 0 = 0.542 := by
  change (0.482 : ℝ) - -0.06 = _; norm_num

lemma width1 : (cut p T w δ P).width 1 = T - p 0 :=
  sub_sub_sub_cancel_right ..

lemma lo (i) : (cut p T w δ P).lo (screen i) = -(w/4) := by fin_cases i <;> rfl
lemma hi (i) : (cut p T w δ P).hi (screen i) = w/4 := by fin_cases i <;> rfl

lemma widthY (i) : (cut p T w δ P).width (screen i) = w/2 := by
  rw [Corridor.width, hi, lo]
  ring

lemma midY (i) : (cut p T w δ P).mid (screen i) = 0 := by
  rw [Cut.mid, hi, lo]
  ring

end

namespace Secure

variable {C w δ T : ℝ} {p : X 4} {c : Center} {P : Plaza}
variable (h : Secure C w δ p c T P)
include h

lemma size (i) : (cut p T w δ P).width i ∈ Icc (2/J.val) J.val := by
  have x : 2 + span ≤ J.val :=
    calc
      _ ≤ A ^ budget * (2 + span) :=
        le_mul_of_one_le_left (by price only [span_pos])
          (one_le_pow₀ (by price only [h.big]))
      _ ≤ Real.log J.val := h.duration
      _ ≤ _ := Real.log_le_self J.pos.le
  rw [div_eq_mul_inv]
  induction i using optical
  · rw [width0]; price only [h.jgap, x, span_pos]
  · rw [width1]; price only [h.a.gap, h.a.span, h.jgap, x]
  · rw [widthY]; price only [h.gap, h.small, x, span_pos]

section
variable {x : X 4} (hx : x ∈ (cut p T w δ P).enlarge J.val)
include hx

lemma u : x 0 ∈ Icc (-0.0601) 0.4821 := by
  have lo : -0.06 - J.val⁻¹ ≤ x 0 := hx.1 0
  have hi : x 0 ≤ 0.482 + J.val⁻¹ := hx.2 0
  price only [lo, hi, h.jgap]

lemma t : x 1 ∈ Ioc (p 0 - 2) T := by
  have lo : p 0 - 1 - J.val⁻¹ ≤ x 1 := hx.1 1
  have hi : x 1 ≤ T - 1 + J.val⁻¹ := hx.2 1
  price only [lo, hi, h.jgap]

lemma lateral (i) : |x (screen i)| ≤ w/2 := by
  have lo : (cut p T w δ P).lo (screen i) - J.val⁻¹ ≤ x (screen i) := hx.1 _
  have hi : x (screen i) ≤ (cut p T w δ P).hi (screen i) + J.val⁻¹ := hx.2 _
  rw [Cove.lo] at lo
  rw [Cove.hi] at hi
  price! only [lo, hi, h.gap, h.wp]

lemma dom : x ∈ P.B.dom := by
  rw [h.plaza.dom]
  exact ⟨by price! only [h.u hx],
    ⟨(h.t hx).1, (h.t hx).2.trans_lt (lt_add_of_pos_right _ (by norm_num))⟩,
    tail_bound x (by price only [h.wp]) (by price only [h.wp]) (h.lateral hx)⟩

lemma upper : c.d (x 1) ≤ δ :=
  ((Depth.mono h.rate _).monotone (h.t hx).2).trans h.a.stop.le

lemma visit : Landing (P.B.y x) (c.d (x 1)) (x 0) := by
  obtain ⟨du, _, near⟩ := h.plaza.close x (h.dom hx)
  refine h.toSetup.visit h.a.ok (congrArg _ (h.plaza.time x (h.dom hx))) ⟨?_, h.upper hx⟩
    du (h.u hx) (fun i => ?_)
  · apply le_trans _ ((Depth.mono h.rate _).monotone (h.t hx).1.le)
    rw [sub_eq_add_neg, Depth.shift h.rate]
    exact mul_le_mul_of_nonneg_right h.a.start (Real.exp_pos _).le
  · have pos : 0 < c.d (x 1) := depth_pos ..
    price! only [near i, h.d_small pos (h.upper hx), h.lateral hx i, h.wp]

end

-- Conversely the seed has optical coordinates with margins.

lemma seed : p ∈ (cut p T w δ P).seed J.val := by
  have y : c.longCoord p ∈ rect 0.49 (w/2) (Plaza.times (p 0) T) := by
    refine ⟨by price! only [h.a.vin], ?_, tail_bound _ le_rfl (by price only [h.wp])
      (fun i => by rw [h.a.screen i, abs_zero])⟩
    rw [clocks, Plaza.times]
    price only [h.a.gap]
  obtain ⟨x, dom, eq⟩ : p ∈ P.B.patch :=
    event_coord h.scene c p ▸ h.plaza.cover y
  have near := h.plaza.close x dom
  rw [eq] at near
  obtain ⟨du, dt, dy⟩ := near
  rw [clocks] at dt
  have bound : x 1 ≤ T := dt.ge.trans ((le_add_of_nonneg_right (by norm_num)).trans h.a.gap)
  have ds := ((Depth.mono h.rate c.time).monotone bound).trans h.a.stop.le
  refine ⟨x, ⟨?_, ?_, ?_⟩, eq⟩
  · change x 0 ∈ Icc (-0.06 + 4*J.val⁻¹) (0.482 - 4*J.val⁻¹)
    price! only [du, h.a.vin, h.jgap]
  · change x 1 ∈ Icc (p 0 - 1 + 4*J.val⁻¹) (T - 1 - 4*J.val⁻¹)
    rw [← dt]
    price only [h.a.gap, h.jgap]
  · intro i
    rw [midY, widthY]
    have pos : 0 < c.d (x 1) := depth_pos ..
    price! only [dy i, h.d_small pos ds, h.a.screen i, h.wp]

open Topology

lemma time_vec {x : X 4} (dom : x ∈ P.B.dom) (v : X 4) :
    (P.B.J x).mv v 0 = v 1 := by
  let L : X 4 →L[ℝ] ℝ := Axes.coord 0
  have e : L ∘ P.B.y =ᶠ[𝓝 x] fun z => z 1 + 0 := eventually_of_mem
    (h.plaza.box.open_dom.mem_nhds dom) fun z hz => (h.plaza.time z hz).trans (add_zero _).symm
  change L ((P.B.J x).mv v) = _
  simpa only [L.fderiv] using Frame.clock h.plaza.box dom L.differentiableAt 0 e v

-- Plaza calmness gives screen velocity small relative to two clocks (ESector).

lemma bridges : (cut p T w δ P).Bridges J.val R.actual R.aux := by
  refine ⟨h.plaza.taken.1, h.plaza.taken.2.1, ?_, h.tilt_pos.le, h.tilt_pos.le, ?_⟩
  · intro x hx v hv
    have en := Cut.enlarge_rect hx jp.le
    have dom := h.dom en
    have t : 0 ≤ v 1 := by
      rw [← h.time_vec dom v]
      simpa only [single_dotProduct, one_mul] using! hv.2
    have neg : (P.B.metric x).bil v v ≤ 0 := by
      rw [Frame.metric_bil]
      exact mul_nonpos_of_nonneg_of_nonpos
        (inv_pos.mpr (h.plaza.box.depth_pos x dom)).le hv.1
    have dv : c.d (x 1) ^ (0.2 : ℝ) ≤ tilt δ :=
      Real.rpow_le_rpow (depth_pos ..).le (h.upper en) (by norm_num)
    obtain ⟨u, s⟩ := h.plaza.calm x dom v neg t
    refine ⟨u, t, fun i => (s i).trans ?_⟩
    change _ ≤ tilt δ * v 0 + tilt δ * v 1
    rw [← left_distrib, add_comm (v 0)]
    exact mul_le_mul_of_nonneg_right dv (add_nonneg t u)
  · intro i
    rw [width0, width1, widthY]
    change tilt δ * _ + tilt δ * _ + _ ≤ _
    price only [h.tilt_pos, h.tilt_le, h.wp, h.gap, h.a.span]

omit h in
lemma cost_pos : 0 < cost := Real.rpow_pos_of_pos H.pos _

lemma valid : (cut p T w δ P).Valid probes budget J.val := by
  refine ⟨h.plaza.box, h.size, fun _ => h.dom, ?_, h.big, ?_,
    fun x hx => h.plaza.low x (h.dom hx)⟩
  · exact fun x hx => (inv_anti₀ cost_pos h.coarse).trans (h.plaza.temporal x (h.dom hx))
  · rw [width0, width1]
    apply le_trans _ h.duration
    exact mul_le_mul_of_nonneg_left (by price only [h.a.span])
      (pow_nonneg (show 0 ≤ A by price only [h.big]) _)

end Secure
end

/-! ### Scale choices -/

open Metric in
lemma uniform {w : ℋ ℝ} (wt : Weights rates) (cv : Cv w 0) :
    Ev (Uniform w) := by
  obtain ⟨r, hr, u⟩ := mem_uniformity_dist.mp <|
    (isCompact_closedBall 0 1).uniformContinuousAt_of_continuousAt (rho rates)
      (fun _ _ => wt.rho_reg.continuous.continuousAt)
      (dist_mem_uniformity (by norm_num : (0 : ℝ) < 0.001))
  have sm : Ev (w < r/2) := cv (gt_mem_nhds (by price only [hr]))
  evt [sm]
  intro y z sphere d
  have dy : dist y 0 ≤ 1 := by
    rw [dist_zero_right]
    have n : len y = 1 := by simpa only [inv_one, adil_one] using (wt.rho_eq one_pos).mp sphere
    exact (norm_le_len _).trans n.le
  have : dist (rho rates y) (rho rates z) < 0.001 :=
    u (dist_comm z y ▸ d.trans_lt (by price only [sm])) dy
  price! only [sphere, this]

/-- Inputs to this stage on a generic epoch.
In particular, we have wide optical sectors. -/
public class Ready : Prop where
  geo : Ep.Wedges
  rate : rates.κ = κ
  charts : ∃ η w short long, Both probes η w short long
  actual : Ep.Fill.Smooth R.actual
  vacuum :
    (View.of K Ep.Fill.uncut).Null (R.frozen.F R.actual) ∧
    (View.of K Ep.Fill.uncut).Null (R.frozen.C R.actual)
  cost : A ^ budget ≤ Epoch.big 48_000_000
  small : (budget : ℝ) ≤ Epoch.big 10000

variable [Ladder] [Ready]

omit [Ready] in
lemma big : 2 ≤ A := by unfold A; price only

-- We can afford exponential growth at rate A^budget
-- over time costs like span. Hence the corridor is valid for Rough.

lemma duration : Ev (A ^ budget * (2 + span) ≤ Real.log J.val) := by
  have coeff := div_pos transition_pos Ep.κ_pos
  have huge : Ev (2 ≤ span) := (K.log_tendsto.const_mul_atTop coeff).eventually
    (eventually_ge_atTop _)
  have le : Epoch.big 48_000_000 * (2 * (transition / κ)) ≤ σ := by price only
  evt [huge]
  calc
    _ ≤ Epoch.big 48_000_000 * (2*span) :=
      mul_le_mul Ready.cost (by price only [huge]) (by price only [huge]) (Epoch.big_pos _).le
    _ ≤ _ := by
      change _ ≤ Real.log (K.val ^ σ)
      rw [span, ← mul_assoc 2, ← mul_assoc, Real.log_rpow K.pos]
      exact mul_le_mul_of_nonneg_right le (Real.log_pos K.one_lt).le

-- Choose δ with Room (subpower-inverse lower bound) by overspill:
-- test with δ tiny, so tilt beats w even after paying span (~log K).

lemma setup {C : ℝ} (g : Stage C) {w η : ℋ ℝ}
    (wroom : Room w) (cv : Cv w 0) (eroom : Room η) :
    ∃ δ : ℋ ℝ, Room δ ∧ Ev (Setup C w δ ∧ δ ≤ η) := by
  refine Room.spill (fun δ => Ev (Setup C w δ ∧ δ ≤ η))
    ⟨fun _ [_] δ => Setup C w δ ∧ δ ≤ η, fun _ => ⟨fun h _ => h, fun h => h 0⟩⟩ ?_
  intro δ pd tiny
  have slope : Ev (tilt δ * (1 + span) ≤ w/100) := by
    obtain ⟨b, neg, bd⟩ := tiny
    have sub : K.Bd 0 (1 + span) := by
      unfold span
      dominance only [K.log_mag, K.const_bd (transition / κ)]
    unfold tilt
    dominance only [pd, bd, neg, sub, wroom.1, wroom.2]
  have sm : Ev (w ≤ 1) := cv (ge_mem_nhds one_pos)
  have gap : Ev (J.val⁻¹ ≤ w/10000) := by vdom [mag, wroom.1, wroom.2]
  have raw : Ev Clipped := Ev.forall_imp.mpr fun y d => by
    have bd : K.Bd (-Ep.α * Ep.p / 10) (rel y) := by dominance only [d]
    unfold cutoff
    vdom [g.rad_size bd (by price only), Real.exp_pos (κ * -2)]
  evt [g.scene, g.geo.widthLarge 10000, uniform g.weights cv, sm, pd, tiny.lt g.tail, gap,
    slope, duration, raw, tiny.lt eroom] with scene large u sm pd depth gap slope duration raw end_
  refine ⟨⟨scene, Ready.rate, large, u, sm, ⟨pd, (le_abs_self _).trans depth.le⟩,
    gap, slope, ?_, big, duration, ?_, raw⟩, (le_abs_self _).trans end_.le⟩
  · rw [cost, Ep.H_pow]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only)
  · rw [threshold, Ep.H_pow]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only)

/-! ### A corridor through each mild point -/

structure Access (p : ℋ (X 4)) (C : ℝ) (w δ : ℋ ℝ) (c : ℋ Center) (T : ℋ ℝ)
    (P : ℋ Plaza) : Prop where
  stage : Stage C
  room : Room δ
  good : Plaza.Good probes w c (p 0) T P
  secure : Ev (Secure C w δ p c T P)

/-- Effective corridor through any seed. -/
lemma access {p : ℋ (X 4)} (hp : axis 47 p) (m : Ev (mild p)) :
    ∃ C w δ c T P, Access p C w δ c T P := by
  obtain ⟨C, g⟩ := stage Ready.geo
  obtain ⟨η, w, _, _, h⟩ := Ready.charts
  have cv : Cv w 0 := cv_zero_iff.mpr (by dominance only [h.small])
  obtain ⟨δ, room, clear⟩ := setup g ⟨h.pos.mono (fun i => i.2.1), h.mag.2.lo⟩ cv
    ⟨h.pos.mono And.left, h.mag.1.lo⟩
  have tiny := (g.halo p).mp hp.2
  have early := ((g.rad_tiny tiny).mul (K.const_bd (Real.exp (κ * 2)))).lt room
  have a : Ev (∃ c T, Anchor p δ c T) := by
    evt [hp.1, m, tiny.lt g.patch, clear, early] with hw m sm cl e
    exact cl.1.anchor hw m sm ((le_abs_self _).trans e.le)
  obtain ⟨c, c'⟩ := Ev.exists_iff.mp a
  obtain ⟨T, ac⟩ := Ev.exists_iff.mp c'
  have good := h.plaza c (p 0) T (by
    evt [ac, clear]
    exact ac.range clear.1 clear.2)
  refine ⟨_, _, _, _, _, _, g, room, good, ?_⟩
  evt [clear, ac, good.valid] with cl ac v
  exact ⟨cl.1, ac, v⟩

namespace Access

variable {p : ℋ (X 4)} {C : ℝ} {w δ : ℋ ℝ} {c : ℋ Center} {T : ℋ ℝ}
    {P : ℋ Plaza}
variable (h : Access p C w δ c T P)
include h

omit [Ladder] in
lemma armed : Armed R J σ (cut p T w δ P) := by
  have br := h.secure.mono Secure.bridges
  refine ⟨pos, mag, ?_, Ready.actual.size, br, h.secure.mono Secure.valid, ?_, ?_⟩
  · evt [Ready.actual.smooth, Ready.actual.temporal] with s t
    exact chron_of s t
  · intro k
    evt [h.secure, h.good.coarse k] with s b
    intro x hx
    have le := pow_le_pow_left₀ Secure.cost_pos.le s.coarse (k.length + 1)
    obtain ⟨g, m, t, a, r, i, d, e, j, l, f, v⟩ := b x (s.dom hx)
    exact ⟨g.trans le, m.trans le, t.trans le, a.trans le, r.trans le, i.trans le,
      d.trans le, e.trans le, j.trans le, l.trans le, f.trans le, v.trans le⟩
  · refine ⟨_, sub_lt_self _ one_pos, fun x hx => ?_⟩
    have u : Ev (P.B.y x ∈ Ep.Fill.uncut) := by
      evt [h.secure, hx] with s hx
      exact (s.visit hx).uncut
    exact ⟨View.bd_of.mp (Ready.vacuum.2.bd _) _ u, View.bd_of.mp (Ready.vacuum.1.bd _) _ u⟩

omit [Ladder] in
/-- Every target in the belt is in the crest: axis halo forces time early
because d tracks ρ. Level 47 keeps us from longitudinal outflow too. -/
lemma belt_crest {y : ℋ (X 4)} (hy : axis 47 y) (hb : Ev (y ∈ (cut p T w δ P).belt J.val)) :
    Ev (y ∈ (cut p T w δ P).crest J.val) := by
  have tiny := h.stage.rad_tiny ((h.stage.halo y).mp hy.2)
  have early := tiny.lt ((h.room.mul (Room.const (Real.exp_pos (κ * -2)))).div_const
    (by norm_num : (0 : ℝ) < 2))
  evt [hy.1, hb, early, h.secure, h.armed.safe] with hw hb early s safe
  obtain ⟨x, hx, eq⟩ := hb
  obtain ⟨r, _, _, cmp⟩ := s.visit (safe.rect_plus hx.1)
  change P.B.y x = y at eq
  rw [eq] at cmp r
  have t : x 1 ≤ T + (-2) := by
    apply (Depth.mono s.rate c.time).le_iff_le.mp
    rw [Depth.shift s.rate]
    change c.d (x 1) ≤ c.d T * _
    rw [s.a.stop]
    have pos : 0 < c.d (x 1) := depth_pos ..
    price! only [pos, r, early]
  rw [← eq]
  apply safe.crest_of_upper hx
  · change x 0 ≤ 0.482 - _
    price only [cmp hw, s.jgap]
  · change x 1 ≤ T - 1 - _
    price only [t, s.jgap]

omit [Ladder] in
lemma belt :
    Ev ((cut p T w δ P).belt J.val ⊆ wedge 50 ∩ {y | y 0 ∈ Icc (p 0 - 1) (p 0 + span)}) := by
  evt [h.secure, h.armed.safe] with s safe
  rintro y ⟨x, hx, rfl⟩
  have en := safe.rect_plus hx.1
  refine ⟨(s.visit en).wedge, ?_⟩
  change P.B.y x 0 ∈ Icc _ _
  rw [s.plaza.time x (s.dom en)]
  exact ⟨hx.1.1 1, (s.t en).2.trans s.a.span⟩

lemma seed :
    Ev (Metric.closedBall p (2 * K.val ^ (-radius)) ⊆ (cut p T w δ P).belt J.val) := by
  have cmp : Ev (2 * K.val ^ (-radius) ≤ J.val⁻¹ ^ 3) := by dominance only [mag, Ev.all J.pos]
  evt [h.secure, h.armed.safe, cmp] with s safe cmp
  exact fun _ hy => (safe.seed_ball s.seed (Metric.closedBall_subset_closedBall cmp hy)).1

-- A zone: belt intersected with the session time constraint from below.
-- The upper time constraint (on output) is automatic from `span`.

lemma zone {j : Job} {s : Session j} (plain : s.Plain) (clk : Ev (p ∈ s.clock 0.24)) :
    ∃ D, Zone s 50 0.24 0.27 (axis 47) p D := by
  let r : ℋ ℝ := s.lo 0.24
  refine ⟨(cut p T w δ P).belt J.val ∩ after r, ?_, ?_, ?_⟩
  · have buf : Ev (s.hi 0.24 + 1 + span ≤ s.hi 0.27) := s.hi_log _ _ _
    evt [h.belt, plain, clk, buf] with belt pl clk buf
    intro y hy
    obtain ⟨w, lo, hi⟩ := belt hy.1
    refine ⟨⟨w, ⟨(s.lo_mono (by norm_num : (0.24 : ℝ) ≤ 0.27)).trans hy.2,
      hi.trans ?_⟩, fun _ => pl.2.symm ▸ mem_univ y⟩, lo⟩
    exact (add_le_add_left (clk.2.trans (le_add_of_nonneg_right zero_le_one)) _).trans buf
  · evt [h.seed] with seed
    exact fun _ hy => ⟨seed hy.1, hy.2.1⟩
  · intro x b hx f bf
    obtain ⟨u, bu, eqn⟩ := h.armed.punch (by price only [hx]) bf (by
      evt [h.armed.safe] with safe
      exact safe.admissible (closed_after r) (safe.chron.after_stable r))
    -- Budget: the corridor cost in slope is absorbed by `radius`
    -- and even (order + 1) * σ is smaller than x.
    refine ⟨u, bu.weaken ?_ ?_, ?_⟩
    · exact add_le_add_right ((mul_le_mul_of_nonneg_right (add_le_add_left Ready.small 6)
        pos.le).trans (by price only)) _
    · have x' : x + (j.order + 1 : ℝ) * σ ≤ 2 * x :=
        (add_le_add_right (mul_le_mul_of_nonneg_right
          (add_le_add_left (Nat.cast_le.mpr (order_le j)) _) pos.le) _).trans (by price only [hx])
      exact add_le_add_right (le_trans (mul_le_mul (add_le_add_left Ready.small 6) x'
        (by price only [hx]) (by price only)) (by price only [hx])) _
    · intro y hy my
      evt [eqn, h.belt_crest hy (my.mono And.left)] with eqn m
      exact eqn m

end Access

/-- Mild phase. A job that uses this phase has plain session;
it comes with vanishing on any non-seed target from the deep phase. -/
public theorem middle_pass (j : Job) (s : Session j) (valid : s.Valid) : Middle s := by
  intro plain x b hx v hv blank
  apply Zone.cover hx Ready.geo wedge_refl valid hv (by norm_num) fitsAxis
  intro p hp nz
  have mh : Ev (mild p) := by
    by_contra n
    refine Ev.not_iff.mp nz (blank p ⟨⟨?_, hp.2⟩, Ev.not_iff.mpr n⟩)
    evt [hp.1, wedge_sub Ready.geo (Ep.levN 47) (Ep.levN 50) (by norm_num)] with w sub
    exact sub w
  obtain ⟨_, _, _, _, _, _, h⟩ := access hp mh
  apply h.zone plain
  evt [hv.supp, nz] with supp nz
  exact (supp (subset_tsupport _ nz)).1

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Cove
