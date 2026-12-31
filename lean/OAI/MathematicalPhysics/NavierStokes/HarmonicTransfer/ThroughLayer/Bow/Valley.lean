module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.CylinderCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Transport
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Thin layer in the valley

## Relative Bernoulli algebra on two graph traces

Almost parallel here means close graph heights and slopes (respectively),
not small slopes. If pressure difference is also tiny then for the two
traces:
* the difference of trace potentials evolves advected by the mean of the
two contravariant boundary velocities, up to tiny error;
* if that difference has small horizontal derivatives then the difference
of the two velocity traces is also small.

Pointwise calculation: test the Bernoulli identity at one graph with the
advective derivative determined by the other.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack
variable [Scale]

/-- Data at a real graph in the neck. -/
structure Brow where
  /-- Axial reference slope -/
  z : 𝓒
  /-- Radius on graph -/
  r : 𝓒
  /-- Graph radial slopes -/
  t : 𝓒
  x : 𝓒
  a : 𝓒
  /-- Vacuum velocity trace -/
  v : Trip 𝓒
  /-- Pressure -/
  p : 𝓒
  /-- Potential trace derivatives -/
  dt : 𝓒
  dx : 𝓒
  da : 𝓒

namespace Brow

/-- Horizontal speed components. -/
def u (i : Brow) := i.v.z / i.z
def w (i : Brow) := i.v.a / i.r

abbrev Day (z : 𝓒) := IsSelfAdjoint z

structure Good (i : Brow) : Prop where
  bern : i.p = -i.dt + i.v.r * i.t - i.v.square / 2
  radial : i.t + i.u * i.x + i.w * i.a = i.v.r
  dx : i.dx = i.v.r * i.x + i.v.z * i.z
  da : i.da = i.v.r * i.a + i.v.a * i.r
  z : ‖i.z‖ = 1
  r : ‖i.r‖ = 1
  size : ‖i.v‖ ≤ cost 10
  daylight : Day i.z ∧ Day i.r ∧ Day i.v.r ∧ Day i.v.z ∧ Day i.v.a

structure Pair (i j : Brow) : Prop where
  left : Good i
  right : Good j
  z : i.z = j.z
  width : ‖i.r - j.r‖ ≤ scalePowerNorm (-7)
  t : ‖i.t - j.t‖ ≤ scalePowerNorm (-7)
  x : ‖i.x - j.x‖ ≤ scalePowerNorm (-7)
  a : ‖i.a - j.a‖ ≤ scalePowerNorm (-7)
  load : ‖i.p - j.p‖ ≤ scalePowerNorm (-7)

variable {i j : Brow}

theorem day (r : 𝓡) : Day (r : 𝓒) := star_ofReal r

private theorem two : Day 2 := star_ofNat _

theorem size_three (v : Trip 𝓒) :
    ‖v.r‖ ≤ ‖v‖ ∧ ‖v.z‖ ≤ ‖v‖ ∧ ‖v.a‖ ≤ ‖v‖ :=
  ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

private theorem definite {v : Trip 𝓒} (hr : Day v.r) (hz : Day v.z) (ha : Day v.a) :
    ‖v‖ ^ 2 ≤ ‖v.square‖ := by
  change max ‖v.r‖ (max ‖v.z‖ ‖v.a‖) ^ 2 ≤ _
  rw [Trip.square, ← ofReal_cre hr, ← ofReal_cre hz, ← ofReal_cre ha]
  simp only [← map_pow (algebraMap 𝓡 𝓒), ← map_add (algebraMap 𝓡 𝓒), norm_algebraMap']
  generalize cre v.r = x
  generalize cre v.z = y
  generalize cre v.a = z
  have sq : MonotoneOn (· ^ 2) (Ici (0 : ℝ)) :=
    fun _ ha _ _ h => pow_le_pow_left₀ ha h 2
  rw [um_add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    um_add_nonneg (sq_nonneg _) (sq_nonneg _), max_assoc,
    sq.map_max (norm_nonneg x) (le_max_of_le_left (norm_nonneg y)),
    sq.map_max (norm_nonneg y) (norm_nonneg z),
    norm_pow, norm_pow, norm_pow]

namespace Good
variable (h : Good i)
include h

theorem axial : i.u * i.z = i.v.z :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mp (h.z.symm ▸ one_ne_zero))

theorem angular : i.w * i.r = i.v.a :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mp (h.r.symm ▸ one_ne_zero))

theorem speed : ‖i.u‖ ≤ cost 10 ∧ ‖i.w‖ ≤ cost 10 := by
  rw [u, w, norm_div, norm_div, h.z, h.r, div_one, div_one]
  exact ⟨(size_three _).2.1.trans h.size, (size_three _).2.2.trans h.size⟩

private theorem real : Day i.u ∧ Day i.w :=
  let d := h.daylight
  ⟨d.2.2.2.1.div d.1, d.2.2.2.2.div d.2.1⟩

end Good

/-- Bernoulli cross-test. -/
private def test (i j : Brow) :=
  (i.p + i.dt + j.u * i.dx + j.w * i.da + i.v.square / 2) -
    (i.v.r * j.v.r + i.v.z * j.v.z + i.v.a * j.v.a)

private theorem test_eq (hi : Good i) (hj : Good j) (hz : i.z = j.z) :
    test i j =
      i.v.r * ((i.t - j.t) + j.u * (i.x - j.x) + j.w * (i.a - j.a)) +
        i.v.a * j.w * (i.r - j.r) := by
  rw [test, hi.bern, hi.dx, hi.da, hz, ← hj.radial, ← hj.axial, ← hj.angular]
  ring

private theorem own (hi : Good i) : test i i = 0 := by rw [test_eq hi hi rfl]; ring

namespace Pair

variable (h : Pair i j)
include h

private theorem test_le : ‖test i j‖ ≤ scalePowerNorm (-6) := by
  rw [test_eq h.left h.right h.z]
  trop [h.width, h.t, h.x, h.a, h.right.speed, size_three i.v, h.left.size]

private theorem swap : Pair j i :=
  ⟨h.right, h.left, h.z.symm, um_symm h.width, um_symm h.t, um_symm h.x, um_symm h.a,
    um_symm h.load⟩

private theorem rate :
    ‖(i.dt - j.dt) + (i.u + j.u) / 2 * (i.dx - j.dx) + (i.w + j.w) / 2 * (i.da - j.da)‖ ≤
      scalePowerNorm (-6) := by
  have e : (i.dt - j.dt) + (i.u + j.u) / 2 * (i.dx - j.dx) + (i.w + j.w) / 2 * (i.da - j.da) =
      (test i j - test j i) / 2 - (i.p - j.p) := by
    have l := own h.left
    have r := own h.right
    unfold test Trip.square at *
    linear_combination l / 2 - r / 2
  rw [e]
  trop [h.test_le, h.swap.test_le, h.load]

theorem advect :
    ∃ x y : 𝓡, ‖x‖ ≤ cost 10 ∧ ‖y‖ ≤ cost 10 ∧
      ‖(i.dt - j.dt) + x * (i.dx - j.dx) + y * (i.da - j.da)‖ ≤ scalePowerNorm (-6) := by
  refine ⟨cre ((i.u + j.u) / 2), cre ((i.w + j.w) / 2), ?_, ?_, ?_⟩
  · trop [h.left.speed.1, h.right.speed.1]
  · trop [h.left.speed.2, h.right.speed.2]
  rw [ofReal_cre ((h.left.real.1.add h.right.real.1).div two),
    ofReal_cre ((h.left.real.2.add h.right.real.2).div two)]
  exact h.rate

private theorem u_error : ‖i.u - j.u‖ ≤ ‖i.v - j.v‖ := by
  rw [u, u, h.z, ← sub_div, norm_div, h.right.z, div_one]
  exact (size_three (i.v - j.v)).2.1

private theorem w_error : ‖i.w - j.w‖ ≤ max ‖i.v - j.v‖ (scalePowerNorm (-6)) := by
  rw [← mul_one ‖i.w - j.w‖, ← h.left.r, ← norm_mul, sub_mul, h.left.angular]
  have e : j.w * i.r = j.v.a + j.w * (i.r - j.r) := by rw [mul_sub, h.right.angular, add_sub_cancel]
  rw [e, ← sub_sub]
  trop [show ‖i.v.a - j.v.a‖ ≤ ‖i.v - j.v‖ from (size_three (i.v - j.v)).2.2,
    h.right.speed.2, h.width]

private theorem energy : (i.v - j.v).square =
    test i j + test j i + (i.u - j.u) * (i.dx - j.dx) + (i.w - j.w) * (i.da - j.da) := by
  change (i.v.r - j.v.r) ^ 2 + (i.v.z - j.v.z) ^ 2 + (i.v.a - j.v.a) ^ 2 = _
  have l := own h.left
  have r := own h.right
  unfold test at *
  linear_combination -l - r

theorem velocity (hx : ‖i.dx - j.dx‖ ≤ cost (-1.85)) (ha : ‖i.da - j.da‖ ≤ cost (-1.85)) :
    ‖i.v - j.v‖ ≤ cost (-1.85) := by
  have l := h.left.daylight.2.2
  have r := h.right.daylight.2.2
  have k := definite (v := i.v - j.v) (l.1.sub r.1) (l.2.1.sub r.2.1) (l.2.2.sub r.2.2)
  rw [h.energy] at k
  trop [k, h.test_le, h.swap.test_le, h.u_error, h.w_error, hx, ha]

end Pair
end Brow

/-!
## Across the valley

Here is where we use the second solution on the valley—coming from
our cylinder development—before imposing any coupling. For convenience
erase vertical (q) components globally since in the valley they are
zero anyway. The first step is propagation of the very small density
throughout this region.
-/

open scoped FastEnds
variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]
-- Common background for estimates in this setting.

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page
local notation "J#" => s.weakColumn
local notation "W#" => s.weakSurface

variable [PagesTheory]
variable {a : Cord} {q : SeedPair} {S : s.Tale} {c : s.Atmosphere} {x : Face}

/-- Crossing; work from now on with literally zero q-fields. -/
structure Ferry (a : Cord) (q : SeedPair) (S : s.Tale) (c : s.Atmosphere) : Prop
    extends Segment.Across s a q S c where
  valid : q.Good a
  w0 : S.film.w = 0
  wq : S.thread.wq = 0

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory]

theorem narrows (s : Segment) : Pool s (s.zone Valley) := pool_zone s broad_valley
theorem crossing (s : Segment) : Pool s (s.zone Belt) := pool_zone s broad_belt

theorem into : s.zone Belt ⊆ s.zone Valley := fun _ h => ⟨h.1, h.2.valley⟩
theorem downstream : s.zone Valley ⊆ s.zone Far := fun _ h => ⟨h.1, h.2.2⟩
theorem upstream : s.zone Valley ⊆ s.zone Core := fun _ h => ⟨h.1, h.2.1⟩

end

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem dry_up (hq : q.Good a) (h : s.Across a q S c) :
    ∃ T, Ferry a q T c ∧ s.Seq (s.zone Valley) S T := by
  let T := Story.mk (.mk S.film.u S.film.v 0 S.film.m S.film.h S.film.p)
    (.mk S.thread.wx S.thread.wa 0 S.thread.k) S.inner S.outer
  have rims (i) : T.rim i = S.rim i := by cases i <;> rfl
  have e : s.Seq (s.zone Valley) S T :=
    ⟨⟨.refl, .refl, h.dry.w, .refl, .refl, .refl⟩, ⟨.refl, .refl, h.dry.wq, .refl⟩,
     Page.RimEq.refl, Page.RimEq.refl⟩
  have z : ∀ b i, star ((0 : s.Bulk) b i) = 0 := fun _ _ => star_zero _
  refine ⟨T, ⟨?_, hq, rfl, rfl⟩, e⟩
  exact {
    real :=
      let r := h.real
      ⟨r.u, r.v, z, r.m, r.h, r.pressure, r.wx, r.wa, z, r.k,
        fun i => (rims i).symm ▸ r.rimH i, fun i => (rims i).symm ▸ r.rimP i⟩
    realAir := h.realAir
    low := ⟨h.low.bulk, fun i => (rims i).symm ▸ h.low.rim i⟩
    dry := ⟨.refl, .refl⟩
    laws := h.laws.congr (narrows s).patch .refl .refl e
    touch i := by unfold Segment.Touch; rw [rims]; exact h.touch i
    vacuum := h.vacuum
    seedStory := (e.symm.mono inter_subset_left).trans h.seedStory
    seedAir := h.seedAir
    rate := let r := h.rate; ⟨r.u, r.v, r.m, r.wx, r.wa, r.k, r.inner⟩
    positive := h.positive
    small := h.small }

namespace Reed
variable (r : Reed) {z : Set Face} {f g : s.Bulk}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
theorem zero : r.pull (s := s) 0 = 0 :=
  rfl

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
theorem agree (h : P#.Layer z f g) (hx : x ∈ z) (mem : x ∈ s.flimsy.dom) :
    r.pull f x = r.pull g x := by
  rw [r.pull_apply _ mem, r.pull_apply _ mem]
  exact layer_iff.mp h x hx _ _ _ r.hj _ r.hq

end Reed

namespace Ferry
variable (h : Ferry a q S c)
include h

section

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory]

theorem sails : Sailing (s.zone Valley) a c S :=
  ⟨(narrows s).patch, h.low, h.dry, h.laws, fun i => (h.vacuum i).mono upstream, h.touch _⟩

theorem w (hx : x ∈ s.zone Valley) :
    Bill (peg hx) (read S).w (cost 0.003 / (peg hx).time) := h.rate.u x hx

theorem v (hx : x ∈ s.zone Valley) :
    Bill (peg hx) S.film.v (cost 0.003 / (peg hx).time) := h.rate.v x hx

theorem wx (hx : x ∈ s.zone Valley) :
    Bill (peg hx) S.thread.wx (cost 0.01) := h.rate.wx x hx

theorem wa (hx : x ∈ s.zone Valley) :
    Bill (peg hx) S.thread.wa (cost 0.01) := h.rate.wa x hx

end

omit [PagesTheory] in
theorem u (hx : x ∈ s.zone Valley) : Bill (peg hx) S.film.u (cost 0.003) := by
  rw [← sub_add_cancel S.film.u s.cruise]
  exact ((h.w hx).add (peg hx).cruise).mono (by trop [(peg hx).facts])

omit [PagesTheory] in
theorem speed (hx : x ∈ s.zone Valley) (r : Reed) :
    ‖r.pull S.film.u x‖ ≤ cost 10 ∧ ‖r.pull S.film.v x‖ ≤ cost 10 :=
  ⟨(r.bill (h.u hx)).trans (by trop []),
   (r.bill (h.v hx)).trans (by trop [(peg hx).facts])⟩

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
private theorem big (hx : x ∈ s.zone Valley) :
    Bill (peg hx) S.film.m (cost 10) := h.rate.m x hx

omit [PagesTheory] in
private theorem cargo (hx : x ∈ s.zone Valley) (r : Reed) :
    Cargo x (r.pull S.film.m) (r.pull S.film.u) (r.pull S.film.v) where
  mem := hx.1
  real := r.real h.real.m
  speed _ hy := h.speed ((narrows s).back hy hx) r
  early _ hy he := by
    have k := (narrows s).back hy hx
    rw [r.agree h.seedStory.film.m ⟨k, he⟩ hy.mem]
    exact r.bill (p := peg k) (incoming_m (p := peg k) h.valid (downstream k))
  rough _ hy := by
    have k := (narrows s).back hy hx
    rw [← r.dx, ← r.da]
    exact ⟨(r.bill (h.big k).dxL).trans (by trop [(peg k).facts]),
      (r.bill (h.big k).daL).trans (by trop [])⟩
  div _ hy := by
    have z := r.agree h.laws.mech.mass ((narrows s).back hy hx) hy.mem
    rw [Page.continuity, h.w0, mul_zero, map_zero, add_zero, r.add, r.add, r.dt, r.dx, r.da,
      r.mul, r.mul, r.zero, TrigonometricField.add_apply,
        TrigonometricField.add_apply, TrigonometricField.zero_apply] at z
    rw [mul_comm (r.pull S.film.u), mul_comm (r.pull S.film.v)]
    exact z

omit [PagesTheory] in
theorem mass (hx : x ∈ s.zone Valley) : Bill (peg hx) S.film.m (scalePowerNorm (-8)) :=
  sharpen_lanes hx broad_valley (fun _ hy _ => h.big hy) fun _ hy _ r => (h.cargo hy r).bound

end Ferry

/-! ## Convert volume estimates to height -/

private def poly {F : Type} [CommRing F] (b c z : F) := z + b * z ^ 2 + c * z ^ 3

namespace Bill
variable {F : Type} [NormedCommRing F] [CompleteSpace F] [IsUltrametricDist F]
variable {p : Pin s} [NormedAlgebra 𝓒 F] [Meter p F]
variable {f g b c : F} (nb : ‖b‖ ≤ 1) (nc : ‖c‖ ≤ 1)
  (hb : Bill p b 1) (hc : Bill p c 1)
variable {m : ℝ}

omit [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout]
  [LayoutBounds] [PagesTheory] [CompleteSpace F] [IsUltrametricDist F] [NormedAlgebra 𝓒 F] in
private theorem mul_small (hf : ‖f‖ ≤ 1) (hg : ‖g‖ < 1) : ‖f * g‖ < 1 :=
  (norm_mul_le ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hf).trans_lt hg)

include nb nc hb hc

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
private theorem from_poly (nf : ‖f‖ < 1) (h : Bill p (poly b c f) m)
    (hm : m ≤ 1) : Bill p f m := by
  have n : ‖poly b c f‖ < 1 := by
    rw [poly, pow_succ' _ 2, sq]
    have k := mul_small nf.le nf
    exact um_add_lt (um_add_lt nf (mul_small nb k)) (mul_small nc (mul_small nf.le k))
  rw [← norm_neg] at nb nc
  suffices f = Cub.root (poly b c f) (-b) (-c) by
    rw [this]
    exact h.cubic hb.neg hc.neg n nb nc hm
  refine Cub.unique nb nc nf ((Cub.norm_root n nb nc).trans_lt n) ?_
  calc
    _ = poly b c f := by rw [poly]; ring
    _ = _ := by linear_combination -Cub.root_eq n nb nc

variable [NormOneClass F]

omit [NormOneClass F] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem diff_poly (nf : ‖f‖ < 1) (ng : ‖g‖ < 1)
    (hf : Bill p f 1) (hg : Bill p g 1)
    (h : Bill p (poly b c f - poly b c g) m) :
    Bill p (f - g) m := by
  let k := 1 + (b * (f + g) + c * (f * (f + g) + g * g))
  have nk : ‖k - 1‖ < 1 := by
    unfold k
    rw [add_sub_cancel_left]
    have j := um_add_lt nf ng
    exact um_add_lt (mul_small nb j) (mul_small nc
      (um_add_lt (mul_small nf.le j) (mul_small ng.le ng)))
  have j := hf.add' hg
  have hk : Bill p k 1 := one.add' ((hb.act j).add' (hc.act ((hf.act j).add' (hg.act hg))))
  rw [show poly b c f - poly b c g = k * (f - g) from by unfold k poly; ring] at h
  have v := (hk.inverse nk).mul h
  rwa [← mul_assoc, Ring.inverse_mul_cancel _ (near_unit nk), one_mul, one_mul] at v

end Bill

abbrev water (f : s.Ground) := G#.wall.area P#.dx f

abbrev waterL (f : s.Bulk) := (P#.wall G#.wall).area P#.dxL f

omit [LayoutBounds] [PagesTheory] in
private theorem water_eq (f : s.Ground) :
    G#.b * water f = poly (G#.Q P#) (G#.C P#) f := by
  rw [water, Wall.area_cubic, mul_add, mul_add, ← mul_assoc, Reel.b_mul_jac level, one_mul,
    ← mul_assoc, ← mul_assoc G#.b]
  rfl

omit [LayoutBounds] in
private theorem water_eqL (f : s.Bulk) :
    P#.lift G#.b * waterL f =
      poly (P#.lift (G#.Q P#)) (P#.lift (G#.C P#)) f := by
  rw [waterL, P#.area_layer, mul_add, mul_add, ← mul_assoc, ← P#.lift_mul, Reel.b_mul_jac level,
    P#.lift_one, one_mul, ← mul_assoc, ← mul_assoc (P#.lift G#.b)]
  rw [poly, Reel.Q, Reel.C, P#.lift_mul, P#.lift_mul]

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem water_read (S : s.Tale) :
    G#.b * water S.inner.h = G#.gi * (read S).H := by
  rw [Reel.b, mul_comm G#.ri, mul_assoc]
  rfl

open Column (reach_lt_one)

namespace Ferry
variable (h : Ferry a q S c)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem rim_small (i) : ‖(S.rim i).h‖ < 1 := (h.low.rim i).trans reach_lt_one

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem bulk_small : ‖S.film.h‖ < 1 := h.low.bulk.trans reach_lt_one

variable (hx : x ∈ s.zone Valley)

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem inner : Bill (peg hx) S.inner.h Column.reach :=
  sharpen hx broad_valley (M := cost 10) (fun y hy _ => h.rate.inner y hy)
    fun _ hy _ => (S.inner.h.jet hy.1).norm.trans (h.low.rim .inner).le

omit [LayoutBounds] [PagesTheory] in
theorem count : Bill (peg hx) (read S).H Column.reach :=
  ((peg hx).ri.mul ((peg hx).area (h.inner hx) reach_lt_one.le)).mono (by trop [(peg hx).facts])

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
private theorem rise :
    P#.Rises (s.zone Valley) (water S.inner.h) (waterL S.film.h) (water S.outer.h) S.film.m :=
  h.sails.ready.rises (narrows s).patch.sub

private theorem width_water :
    Bill (peg hx) (G#.b * water S.outer.h - G#.b * water S.inner.h) (scalePowerNorm (-8)) := by
  rw [← mul_sub]
  refine ((peg hx).b.mul ((h.mass hx).total.via ((narrows s).patch.isOpen.mem_nhds hx) ?_)).mono
    (by trop [(peg hx).facts])
  exact (h.rise.2.sub .refl).right (add_sub_cancel_left ..)

theorem height {M} (b : Bill (peg hx) (read S).H M)
    (n : scalePowerNorm (-8) ≤ M) (m : M ≤ 1) :
    (∀ i, Bill (peg hx) (S.rim i).h M) ∧ Bill (peg hx) S.film.h M := by
  have wi : Bill (peg hx) (G#.b * water S.inner.h) M := by
    rw [water_read]; exact ((peg hx).gi.mul b).mono (one_mul _).le
  constructor
  · intro i
    refine Bill.from_poly shape.Q shape.C (peg hx).quad (peg hx).cube (h.rim_small i) ?_ m
    rw [← water_eq]
    cases i with
    | inner => exact wi
    | outer =>
      have t := ((h.width_water hx).mono n).add' wi
      rwa [sub_add_cancel] at t
  · refine Bill.from_poly shape.lQ shape.lC (peg hx).quad.lift (peg hx).cube.lift h.bulk_small ?_ m
    rw [← water_eqL]
    refine Bill.viaL ?_ ((narrows s).patch.isOpen.mem_nhds hx) (Page.Layer.refl.mul h.rise.1)
    rw [mul_add, ← P#.lift_mul]
    exact wi.lift.add' (((peg hx).b.lift.mul (h.mass hx).mount).mono
      (by exact le_trans (by trop [(peg hx).facts]) n))

theorem rim (i) : Bill (peg hx) (S.rim i).h Column.reach :=
  (h.height hx (h.count hx) (by trop []) reach_lt_one.le).1 i

theorem bulk : Bill (peg hx) S.film.h Column.reach :=
  (h.height hx (h.count hx) (by trop []) reach_lt_one.le).2

theorem width : Bill (peg hx) (S.outer.h - S.inner.h) (scalePowerNorm (-8)) := by
  refine Bill.diff_poly shape.Q shape.C (peg hx).quad (peg hx).cube
    (h.rim_small .outer) (h.rim_small .inner)
    ((h.rim hx .outer).mono reach_lt_one.le) ((h.rim hx .inner).mono reach_lt_one.le) ?_
  rw [← water_eq, ← water_eq]
  exact h.width_water hx

/-! ## Pressure increment -/

omit [LayoutBounds] in
theorem primitive :
    P#.Rises (s.zone Valley) S.inner.p S.film.p S.outer.p (G#.source P# (s.weight a) S) :=
  h.sails.ready.rises_pressure shape h.sails.patch.sub h.bulk_small

theorem mild : Mild (peg hx) a S := by
  have e : (peg hx).rad = 1 := hx.2.1.norm_r
  refine ⟨h.valid.valid, h.low, h.w0, h.wq, (h.bulk hx).mono reach_lt_one.le,
    h.w hx, ?_, h.wx hx, h.wa hx, ?_⟩
  · rw [e, div_one]
    exact h.v hx
  · rw [e, div_one]
    exact h.rate.k x hx

theorem source : Bill (peg hx) (G#.source P# (s.weight a) S) (scalePowerNorm (-7)) :=
  ((h.mild hx).source (h.mass hx)).mono (by trop [])

theorem increment : Bill (peg hx) (S.outer.p - S.inner.p) (scalePowerNorm (-7)) :=
  (h.source hx).total.via (h.sails.patch.isOpen.mem_nhds hx)
    ((h.primitive.2.sub .refl).right (add_sub_cancel_left ..))

end Ferry

/-!
## Two moving traces in the valley

Form the pair of graph data, apply the relative Bernoulli calculation,
then propagate. Interpolate and return to the velocity traces.
-/

open Column Eye

/-- Looking at the graph at one point of the neck. -/
structure View (x : Face) (u : s.Ground) : Prop where
  core : Core x.1.2
  mem : x ∈ s.flimsy.dom
  real : star u = u
  low : ‖u‖ < reach

def altitude (x : Face) (u : s.Ground) := cre (u x)

def spot (x : Face) (u : s.Ground) := (x, altitude x u)

namespace View
variable {u : s.Ground} (h : View x u)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem value : (altitude x u : 𝓒) = u x := TrigonometricField.ofReal_cre_apply h.real x

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem small : ‖u x‖ < reach := (u.jet h.mem).norm.trans_lt h.low

omit [FarApart] [Layout] [LayoutBounds] [PagesTheory] in
theorem radius : ‖R x (u x)‖ = 1 := norm_R h.core h.small.le

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory]

theorem site : Site s.flimsy x (altitude x u) :=
  ⟨h.core, h.mem, (norm_cre_le _).trans_lt h.small⟩

theorem eval (f : Cloud s) : J#.eval u f x = f (spot x u) :=
  fld_eval_apply _ _ _ h.low h.mem h.value.symm f

theorem eval_strong (f) : J#.eval u (s.weakenSky f) x = f (spot x u) :=
  (h.eval _).trans (weakenSky_apply _ h.site.mem)

end

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem look : Look x W# P#.dx (P#.ev x) := Eye.look h.core h.mem

omit [Layout] [LayoutBounds] in
theorem bern (f : s.Ground) (v) :
    P#.bern W# u f v x =
      - P#.dt f x + v.r x * P#.dt u x - (v.via (TrigonometricField.ev x)).square / 2 := by
  have r := base_iff.mp (static.dt_r u) h.mem
  have z := base_iff.mp (static.dt_z u) h.mem
  have nr : W#.nr x = 1 := h.look.nr
  have nz : W#.nz x = 0 := h.look.nz
  simp only [Page.bern, TrigonometricField.sub_apply,
    TrigonometricField.add_apply, TrigonometricField.mul_apply, r, z, nr, nz,
    mul_one, mul_zero, add_zero, TrigonometricField.neg_apply,
      TrigonometricField.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

omit h [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem solve {r z k t p d a b c : 𝓒} (nr : ‖r‖ = 1) (nz : ‖z‖ = 1)
    (e : r * (z * a - k * b) - r * b * p - z * c * d - r * z * t = 0) :
    t + b / z * (k + p) + c / r * d = a := by
  have hr : r ≠ 0 := norm_ne_zero_iff.mp (nr.symm ▸ one_ne_zero)
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (nz.symm ▸ one_ne_zero)
  field_simp
  linear_combination -e

omit [Layout] [LayoutBounds] in
theorem radial (v) (e : P#.ev x (P#.kin W# u v) = 0) :
    P#.dt u x + v.z x / Z x * (Eye.X x + P#.dx u x) + v.a x / R x (u x) * P#.da u x = v.r x := by
  have k := ((static.kin domain u v).trans (.sub .refl (static.dt_area domain u))) x h.mem
  simp only [k, Wall.flux, Wall.jac, map_sub, map_mul, h.look.fluxH, h.look.fluxX,
    h.look.fluxA, h.look.r, h.look.g] at e
  exact solve h.radius (norm_Z h.core) e

variable {v : Haze s} {z : Set Face}
variable (vac : s.weakColumn.Vacuum z s.weakSurface v) (hx : x ∈ z)
include vac hx

section

omit [Layout] [LayoutBounds]

private theorem chain (i) :
    P#.dh i (J#.eval u v.φ) x =
      (J#.D i v.φ) (x, altitude x u) + P#.dh i u x * J#.eval u v.v.r x := by
  simpa only [TrigonometricField.add_apply,
    TrigonometricField.mul_apply, h.eval, spot, h.site.gh vac hx] using!
    congrArg (fun f : s.Ground => f x) ((J#.pair P# i).eval h.low v.φ)

theorem dx :
    P#.dx (J#.eval u v.φ) x =
      J#.eval u v.v.r x * (Eye.X x + P#.dx u x) + J#.eval u v.v.z x * Z x := by
  refine (h.chain vac hx .space).trans ?_
  simp only [show J#.D .space = J#.dx from rfl, show P#.dh .space = P#.dx from rfl,
    h.eval, spot, h.site.gx vac hx]
  ring

theorem da :
    P#.da (J#.eval u v.φ) x =
      J#.eval u v.v.r x * P#.da u x + J#.eval u v.v.a x * R x (u x) := by
  refine (h.chain vac hx .angle).trans ?_
  simp only [show J#.D .angle = J#.da from rfl, show P#.dh .angle = P#.da from rfl,
    h.eval, spot, h.site.ga vac hx, h.value]
  ring

end

end View

section

variable (S c) (i : Side)

/-- Trace potential and velocity. -/
def gaze := J#.eval (S.rim i).h (fog c i).φ
def windage := (fog c i).v.via (J#.eval (S.rim i).h)

/-- Graph data. -/
def brow (x : Face) : Brow where
  z := Z x
  r := R x ((S.rim i).h x)
  t := P#.dt (S.rim i).h x
  x := Eye.X x + P#.dx (S.rim i).h x
  a := P#.da (S.rim i).h x
  v := (windage S c i).via (TrigonometricField.ev x)
  p := (S.rim i).p x
  dt := P#.dt (gaze S c i) x
  dx := P#.dx (gaze S c i) x
  da := P#.da (gaze S c i) x

end

/-- Difference, evaluated on the two *different* graphs. -/
def gazette (S : s.Tale) (c : s.Atmosphere) := gaze S c .outer - gaze S c .inner

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
private theorem day {D : Type} {D₀ : ℕ → Type} [Model D D₀]
    [NormedAddCommGroup D] [NormedSpace 𝓡 D] {B : Tile D} {f : TrigonometricField B}
    (hf : star f = f) (z) : Brow.Day (f z) := by
  change star (f z) = _
  rw [← TrigonometricField.star_apply, hf]

namespace Ferry
variable (h : Ferry a q S c) (hx : x ∈ s.zone Valley)
include h hx

section

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory]

theorem view (i) : View x (S.rim i).h :=
  ⟨hx.2.1, hx.1, h.real.rimH _, h.low.rim _⟩

theorem gaze_at (i) : gaze S c i x = (c i).φ (spot x (S.rim i).h) :=
  (h.view hx i).eval_strong (c i).φ

theorem windage_at (i) :
    (brow S c i x).v = (c i).v.via (TrigonometricField.ev (spot x (S.rim i).h)) :=
  let v := h.view hx i
  Prod.ext (v.eval_strong (c i).v.r)
    (Prod.ext (v.eval_strong (c i).v.z) (v.eval_strong (c i).v.a))

end

omit [LayoutBounds] in
theorem good (i) : (brow S c i x).Good := by
  have v := h.view hx i
  have vac := h.sails.vacuum i
  let f := gaze S c i
  let u := windage S c i
  have m : P#.Meets (s.zone Valley) W# (S.rim i) f u := h.touch i
  exact {
    bern := (base_iff.mp m.pressure hx).trans (v.bern f u)
    radial := v.radial u ((m.kin x hx).trans (map_zero _))
    dx := v.dx vac hx
    da := v.da vac hx
    z := norm_Z v.core
    r := v.radius
    size := by
      have k := h.small i
      have hh := v.site.mem.2
      rw [h.windage_at hx]
      exact max_le (k.r x hx _ hh) (max_le (k.z x hx _ hh) (k.ang x hx _ hh))
    daylight := by
      have k := h.realAir i
      rw [h.windage_at hx]
      exact ⟨Brow.day _, (Brow.day _).add (day v.real _),
        day k.r _, day k.z _, day k.ang _⟩ }

theorem pair : Brow.Pair (brow S c .outer x) (brow S c .inner x) where
  left := h.good hx _
  right := h.good hx _
  z := rfl
  width := by
    change ‖(Eye.base x + S.outer.h x) - (Eye.base x + S.inner.h x)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← TrigonometricField.sub_apply]
    exact (h.width hx).jet.norm.trans (by trop [])
  t := by
    change ‖P#.dt S.outer.h x - P#.dt S.inner.h x‖ ≤ _
    rw [← TrigonometricField.sub_apply, ← map_sub]
    exact (h.width hx).dt.jet.norm.trans (by trop [(peg hx).facts])
  x := by
    change ‖(Eye.X x + P#.dx S.outer.h x) - (Eye.X x + P#.dx S.inner.h x)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← TrigonometricField.sub_apply, ← map_sub]
    exact (h.width hx).dx.jet.norm.trans (by trop [(peg hx).facts])
  a := by
    change ‖P#.da S.outer.h x - P#.da S.inner.h x‖ ≤ _
    rw [← TrigonometricField.sub_apply, ← map_sub]
    exact (h.width hx).da.jet.norm.trans (by trop [])
  load := (h.increment hx).jet.norm

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
private theorem early (he : x ∈ s.overlap) (i) : ‖gaze S c i x‖ ≤ cost (-1.86) := by
  have v := (h.view hx i).site.mem.2
  have k := small_air h.valid s i
  rw [h.gaze_at hx]
  have e : (c i).φ (spot x (S.rim i).h) = (q.oldAir s i).φ (spot x (S.rim i).h) :=
    (h.seedAir i).φ x ⟨hx, he⟩ _ v
  rw [e]
  exact (k.φ x hx.1 _ v).norm

private theorem stream :
    Stream x (gazette S c) (cost (-1.86) / tide x) := by
  obtain ⟨u, v, hu, hv, k⟩ := (h.pair hx).advect
  refine stream_of _ u v (hu.trans (by trop [])) (hv.trans (by trop [])) ?_
  have b : 1 ≤ tide x ∧ tide x ≤ cost 1 := (peg hx).facts.2.2
  simp only [gazette, map_sub, TrigonometricField.sub_apply]
  exact k.trans (by trop [b])

theorem bound : ‖gazette S c x‖ ≤ cost (-1.86) := by
  refine Flowing.bound ⟨hx.1, ?_, fun _ hy => h.stream ((narrows s).back hy hx)⟩
  intro y hy he
  have k := h.early ((narrows s).back hy hx) he
  rw [gazette, TrigonometricField.sub_apply]
  exact um_sub (k .outer) (k .inner)

theorem velocity : ‖(brow S c .outer x).v - (brow S c .inner x).v‖ ≤ cost (-1.85) := by
  have b := flash hx broad_valley (fun _ hy => h.bound hy)
  have e : (quick hx).time = 1 := rfl
  apply (h.pair hx).velocity
  · have k := b.dx.jet.norm
    rw [gazette, map_sub, TrigonometricField.sub_apply] at k
    exact k.trans (by trop [e])
  · have k := b.da.jet.norm
    rw [gazette, map_sub, TrigonometricField.sub_apply] at k
    exact k.trans (by trop [])

/-! ## Extend through the collar -/

open Fen

omit h hx [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem patch : Fen.Patch s (s.zone Valley) := zone broad_valley upstream

private theorem compare {f g : TrigonometricField s.skin.sky}
    (hf : Modest (s.zone Valley) f (cost 10))
    (e : ‖f (spot x S.outer.h) - g (spot x S.inner.h)‖ ≤ cost (-1.85)) :
    ‖(f - g) (spot x S.inner.h)‖ ≤ cost (-1.85) := by
  have k := vary patch (hf.dh patch) hx (h.view hx .outer).site.mem.2 (h.view hx .inner).site.mem.2
  change ‖f (spot x S.inner.h) - f (spot x S.outer.h)‖ ≤
    ‖altitude x S.inner.h - altitude x S.outer.h‖ * _ at k
  unfold altitude at k
  rw [norm_sub_rev (cre _), ← map_sub cre, ← TrigonometricField.sub_apply] at k
  have j : ‖(S.outer.h - S.inner.h) x‖ ≤ scalePowerNorm (-8) := (h.width hx).jet.norm
  exact um_trans (k.trans (by trop [j])) e

private theorem phi : ‖(c .outer - c .inner).φ (spot x S.inner.h)‖ ≤ cost (-1.85) := by
  have t := h.bound hx
  rw [gazette, TrigonometricField.sub_apply, h.gaze_at hx, h.gaze_at hx] at t
  exact h.compare hx (h.small _).φ (t.trans (by trop []))

private theorem radial : ‖(c .outer - c .inner).v.r (spot x S.inner.h)‖ ≤ cost (-1.85) := by
  have t := h.velocity hx
  rw [h.windage_at hx, h.windage_at hx] at t
  exact h.compare hx (h.small _).r ((le_max_left ..).trans t)

omit hx

theorem collar_estimate : Fen.Dry (s.zone Valley) (c .outer - c .inner) (cost (-1.82)) := by
  refine estimate patch ((h.sails.clear _).sub (h.sails.clear _)) ?_ (by trop [])
  intro _ _ _ x hx
  exact ⟨_, (h.view hx .inner).site.mem.2, (h.phi hx).trans (by trop []),
    Or.inl ((h.radial hx).trans (by trop []))⟩

theorem valley : s.ValleyBounds c where
  atm := h.collar_estimate
  jumpP x hx := by
    rw [Segment.jumpP, ← pot_sub, pot_at _ hx.1]
    exact h.collar_estimate.φ _ hx _ height_zero
  jumpF x hx := by
    rw [Segment.jumpF, ← flux_sub, flux_at _ hx.1]
    exact h.collar_estimate.radial_modest patch _ hx _ height_zero

end Ferry
end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
