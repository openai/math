module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.MeridiansInConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Realize
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Radial

/-!
# Placing the winding in physical (radius, height) space

Here we package the disk motion into a `Round` in physical coordinates
(`disk` below). At each disk instant we measure expansion against horizontal
speed of the wire at the last stroboscopic instant (an integer program time).

A frame of the disk reel is obtained by composing a torus winding
with a placement `F`, with controlled jets and nondegeneracy on the
polylog-clear region. We look at slope-to-arrow (the unit tangent to
the image) and slope-to-range (the image metric relative to horizontal
progress). Combined with a torus cutoff this lets us make a tally
against a test function of image state. Even evaluated at a slope
field with just first derivative bounds, it meets the observable
criteria of winding discrepancy.

The twist estimate says that close physical positions give close
arrows *up to sign*, Lipschitz in norm. We lift nearby points
isometrically and use the fiber relation (deck shift and possibly
a reflection).

## A torus cutoff

Supported polylog-distance away from centers; one on wires.
-/

open OAI.Analysis.AsymptoticField StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.MovingLoop.Loom.Terrain

open Analysis.AsymptoticField Set Filter Meridian
open scoped FastCol Topology

variable [Scale]

local notation "Jet" => StandardScale.VJet VScale.poly
attribute [local instance 100000] instModelProd

open Meridian.Long hiding speed
local notation "U" => VScale.poly.ball 1

def coin (x : 𝓡) := 1 - (circ (x + x)).1
def pan (x : Plane) := (coin x.1 + coin x.2) * clogN ^ 2

private lemma coin_lower {x : 𝓡} (hx : |x| ≤ 1 / 4) : 32 * x ^ 2 ≤ coin x := by
  have h : |2 * cpi * (x + x)| ≤ cpi := by
    rw [abs_mul, abs_of_pos two_mul_cpi_pos, ← two_mul x, abs_mul, abs_of_pos zero_lt_two]
    have := cpi_pos
    linear_combination 4 * cpi * hx
  have e : 2 / cpi ^ 2 * (2 * cpi * (x + x)) ^ 2 = 32 * x ^ 2 := by
    field_simp [cpi_ne_zero]
    ring
  rw [← e]
  exact le_sub_comm.mp (ccos_le_one_sub_mul_sq h)

lemma regular_pan : Regular pan := by unfold pan coin; fun_prop

lemma pan_center (k : Plane) (hk : Center k) : Function.Periodic pan k := by
  have p (x t : 𝓡) (h : t + t ∈ cInt) : coin (x + t) = coin x := by
    rw [coin, add_add_add_comm, circ_period h]; rfl
  exact fun x => by simp [pan, p _ _ hk.1, p _ _ hk.2]

lemma pan_clear {x} (h : 1 ≤ pan x) : PClear x := by
  intro c hc
  have e := pan_center c hc (x - c)
  rw [sub_add_cancel] at e
  rw [e, pan] at h
  have p (t) : coin t ≤ (2 * cpi * (t + t)) ^ 2 / 2 :=
    sub_le_comm.mp (one_sub_sq_div_two_le_ccos _)
  have g := h.trans (mul_le_mul_of_nonneg_right (add_le_add (p _) (p _)) (sq_nonneg _))
  ptrop [g, cpi_pos]

lemma pan_wind {w t} (h : Winding w t) (x) : 32 ≤ pan (w x) := by
  obtain ⟨c, hc, d⟩ := center_reduce (w x)
  have e := pan_center c hc (w x - c)
  rw [sub_add_cancel] at e
  rw [e, pan]
  have a := pow_le_pow_left₀ (inv_nonneg.mpr clogN_pos.le) (h.clearance x c hc) 2
  rw [sq_rad, rsq] at a
  rw [cmag_plane, max_le_iff] at d
  rw [← div_le_iff₀ (sq_pos_of_pos clogN_pos), div_eq_mul_inv, ← inv_pow]
  linear_combination coin_lower d.1 + coin_lower d.2 + 32 * a

def vista (x) := cstep (pan x - 2)
lemma vista_wind {w t} (h : Winding w t) (x) : vista (w x) = 1 :=
  cstep_one_of_one_le (by linarith [pan_wind h x])

lemma regular_vista : Regular vista := (regular_pan.sub (.const _)).cstep

lemma jet_vista (x) : Jet U vista x 1 := by
  have a : AvRegAt (fun x => coin x.1 + coin x.2) x :=
    ((AvRegAt.const limited_one).sub
      (Asymptotic.AvMapAt.circ (AvMapAt.id.fst.add AvMapAt.id.fst)).fst).add
      ((AvRegAt.const limited_one).sub
        (Asymptotic.AvMapAt.circ (AvMapAt.id.snd.add AvMapAt.id.snd)).fst)
  have j : Jet U pan x 1 :=
    ((a.jetNorm_ball _).mul (.const (A := 1) (by ptrop))).mono (by ptrop)
  exact (j.sub (.const (by ptrop))).offset.cstep

abbrev airy := {x | PClear x}

lemma airy_ball {x} (hx : x ∈ airy) : Metric.ball x 1 ⊆ airy := by
  intro y hy c hc
  have d : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy
  have e : rad (x - c) = rad ((y - c) - (y - x)) := by congr 1; abel
  have d1 : rad (y - x) ≺ₚ 1 := by ptrop (mode := fine) [d]
  ptrop [hx c hc, e, d1]

lemma airy_open : IsOpen airy := Metric.isOpen_iff.mpr fun _ hx =>
  ⟨1, zero_lt_one, airy_ball hx⟩

lemma low_vista {x} (hx : pan x < 2) : vista x = 0 := cstep_zero_of_nonpos (by linarith)

lemma fog {x} (hx : x ∉ airy) : vista =ᶠ[𝓝 x] (fun _ => 0) := by
  have l : pan x < 2 := (lt_of_not_ge (fun h => hx (pan_clear h))).trans (by norm_num)
  filter_upwards [(regular_pan.atPoint (x := x)).diff.continuousAt.eventually_lt continuousAt_const l]
    with y h
  exact low_vista h

lemma through_vista {f : Plane → 𝓡} (r : RegularOn f airy) : Regular (fun x => vista x * f x) := by
  apply regularOn_split uniqueDiffOn_univ regular_pan.ni regular_pan.continuousOn one_lt_two
  · exact (RegularOn.const 0).congr fun x hx => by rw [low_vista hx.2, zero_mul]
  · exact regular_vista.onSet.mul (r.mono fun _ hx => pan_clear hx.2.le)

/-!
## A placement of the torus

Keeping polylog jets and nondegeneracy at polylog-clear locations.
The slope parameter is free for now.
-/

structure Plateau (F : Plane → Plane) : Prop where
  reg : RegularOn F airy
  periodic : LatticePeriodic F
  even (x) : F (-x) = F x
  fiber {x y} : x ∈ airy → y ∈ airy → F x = F y → Deck (x - y) ∨ Deck (x + y)
  jet {x} : x ∈ airy → Jet U F x 1
  area {x} : x ∈ airy → 1 ≼ₚ Meridian.jac F x

namespace Plateau

variable {F : Plane → Plane} (h : Plateau F) {x : Plane}
include h

lemma upper (hx : x ∈ airy) (v) : rad (dirDerivWithin univ v F x) ≼ₚ rad v := by
  have d : VSpan .poly U (rad v) v := .of_unit (by ptrop) (fun _ h =>
    show cmag _ ≼ₚ _ from by ptrop [h])
  ptrop [((h.jet hx).offset.dirDerivWithin_span d).eval]

lemma lower (hx : x ∈ airy) (v) : rad v ≼ₚ rad (dirDerivWithin univ v F x) := by
  have e := wedge_fderiv F x v (perp v)
  rw [← dirDerivWithin_univ, ← dirDerivWithin_univ, wedge_perp, dot_self] at e
  ptrop [e, h.upper hx (perp v), h.area hx]

lemma norm (hx : x ∈ airy) (v) : ‖dirDerivWithin univ v F x‖ = ‖v‖ := by
  ptrop (mode := fine) [h.lower hx v, h.upper hx v]

lemma lift (hx : x ∈ airy) {z} (d : ‖F x - z‖ < 1) :
    ∃ y ∈ airy, F y = z ∧ ‖x - y‖ = ‖F x - z‖ := by
  have a := airy_ball hx
  have r := h.reg.mono a
  have j (u) (hu : u ∈ Metric.ball x 1) : JetBound {v | ‖v‖ ≤ 1} F u 1 :=
    by simpa using VJet.sharp (h.jet (a hu))
  have s : Function.Surjective (fun v => dirDerivWithin univ v F x) :=
    LinearMap.surjective_of_injective (f := (fderivWithin 𝓡 F univ x).toLinearMap)
      (AddMonoidHomClass.isometry_of_norm _ (h.norm hx)).injective
  obtain ⟨y, hy, e⟩ := unit_fill r j (h.norm hx) s (a := z)
    (by simpa [dist_eq_norm, norm_sub_rev] using d)
  subst z
  exact ⟨_, a hy, rfl, (unit_iso r j (h.norm hx) hy (Metric.mem_ball_self zero_lt_one)).symm⟩

end Plateau

abbrev Air := Plane × 𝓡
abbrev sky : Set Air := airy ×ˢ univ

def point (F : Plane → Plane) (q : Air) := dirDerivWithin univ (1, q.2) F q.1
def range (F : Plane → Plane) q := rad (point F q)
def arrow (F : Plane → Plane) q := (range F q)⁻¹ • point F q

namespace Plateau

variable {F : Plane → Plane} (h : Plateau F) {q : Air}
include h

lemma long (hq : q.1 ∈ airy) : 1 ≼ₚ range F q := by
  unfold range point
  ptrop [h.lower hq (1, q.2)]

lemma pos (hq : q.1 ∈ airy) : 0 < range F q := lt_of_le_of_ne (rad_nonneg _) (by
  show 0 ≠ range F q
  ctrop (mode := polylog) [h.long hq])

lemma ne (hq : q.1 ∈ airy) : point F q ≠ 0 := rad_pos.mp (h.pos hq)

lemma reg_point : RegularOn (point F) sky := by
  unfold point
  simp only [dirDerivWithin_univ]
  exact (h.reg.tangent_open airy_open).comp
    (RegularOn.id.fst.prod ((RegularOn.const 1).prod RegularOn.id.snd)) (fun _ hx => ⟨hx.1, trivial⟩)

lemma reg_range : RegularOn (range F) sky := Asymptotic.RegOn.rad h.reg_point (fun _ hx => h.ne hx.1)

lemma reg_arrow : RegularOn (arrow F) sky :=
  (h.reg_range.inv (fun _ hx => (h.pos hx.1).ne')).smul h.reg_point

lemma jet_point (hq : q.1 ∈ airy) (b : q.2 ≼ₚ 1) : Jet U (point F) q 1 := by
  have id := VJetOffset.id (x := q) (show (U : Set Air) ⊆ U from Subset.rfl)
  have a : VJetOffset .poly U (fun q => ((1, q.2) : Plane)) q 1 :=
    (.prod (.const _) id.snd)
  exact ((h.jet hq).offset.tangent (d := (1, q.2))
    (show cmag _ ≼ₚ _ from by ptrop [b])).comp (f := fun q : Air => (q.1, (1, q.2)))
      (id.fst.map.prod a.map)

lemma jet_range (hq : q.1 ∈ airy) (b : q.2 ≼ₚ 1) : Jet U (range F) q 1 :=
  Asymptotic.VJet.rad (h.jet_point hq b) (h.ne hq) (h.long hq)

lemma jet_arrow (hq : q.1 ∈ airy) (b : q.2 ≼ₚ 1) : Jet U (arrow F) q 1 :=
  (((h.jet_range hq b).inv (h.pos hq).ne' (h.long hq)).smul (h.jet_point hq b)).mono (by ctrop)

lemma point_deck {k} (hk : Deck k) (x s) : point F (x + k, s) = point F (x, s) :=
  periodic_dirDerivWithin (h.periodic k hk) _ _

lemma point_neg {x} (hx : x ∈ airy) (s) : point F (-x, s) = -point F (x, s) := by
  have d := ((HasRegularDerivAlongAt.id (x := x) (v := (1, s))).neg.after F
    (h.jet (PClear.neg hx)).reg).eqn
  rw [funext h.even, dirDerivWithin_neg_dir] at d
  exact neg_eq_iff_eq_neg.mp d.symm

def bill (F : Plane → Plane) (j : State → 𝓡) (q : Air) :=
  range F q * j (F q.1, arrow F q)

def tally (F : Plane → Plane) (j : State → 𝓡) (q : Air) :=
  vista q.1 * bill F j q

variable {j : State → 𝓡} (hj : Test j)
include hj

lemma reg_bill : RegularOn (bill F j) sky :=
  h.reg_range.mul (hj.reg.after
    ((h.reg.comp RegularOn.id.fst (fun _ hx => hx.1)).prod h.reg_arrow))

lemma jet_tally (b : q.2 ≼ₚ 1) : Jet U (tally F j) q 1 := by
  by_cases hx : q.1 ∈ airy
  · have p : PositiveOrderJetBound U Prod.fst q U := (VJetOffset.id Subset.rfl).fst.map
    have g := ((h.jet hx).comp p).prod (h.jet_arrow hx b)
    have k := (h.jet_range hx b).mul ((hj.jet g.eval).comp
      (f := fun q => (F q.1, arrow F q)) g.map)
    exact (((jet_vista _).comp p).mul k).mono (by ctrop)
  · have a : Jet U (fun _ => (0 : 𝓡)) q 1 := .const (by ptrop)
    apply a.congr
    filter_upwards [continuousAt_fst.eventually (fog hx)] with y hy
    simp [tally, hy]

variable {w b} (s : Slope b w)
include s

omit h hj in
lemma gentle (x) : (x, b x).2 ≼ₚ 1 := by simpa using (show b x ≼ₚ 1 from by ctrop [s.bound x])

omit h hj in
/-- Derivative costs after composition with the slope graph. -/
lemma push {E E₀ : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [Model E (fun _ => E₀)] [ModelNorm E (fun _ => E₀)]
    {f : Air → E} {x} (j : Jet U f (x, b x) 1) (v) :
    cmag (dirDerivWithin univ v (fun x => f (x, b x)) x) ≼ₚ rad v := by
  rw [((HasRegularDerivAlongAt.id.prod ((s.reg.atPoint (x := x)).cdat v)).after f j.reg).eqn]
  have step : VSpan .poly U (rad v) (v, dirDerivWithin univ v b x) :=
    .of_unit (by rw [dirDerivWithin_univ]; ptrop [s.deriv x v]) (fun _ h =>
      show cmag _ ≼ₚ _ from by ptrop [h])
  simpa using (j.offset.dirDerivWithin_span step).eval

lemma watch : Observable (fun x => tally F j (x, b x)) where
  periodic k hk x := by
    simp [tally, bill, arrow, range, vista, pan_center k hk.center x,
      s.periodic k hk x, h.point_deck hk, h.periodic k hk x]
  reg := through_vista ((h.reg_bill hj).comp
    (RegularOn.id.prod (s.reg.onSet)) (fun _ hx => ⟨hx, trivial⟩))
  bound x := (h.jet_tally hj (gentle s x)).scalar
  curl x := by
    have a := h.jet_tally hj (gentle s x)
    rw [← dirDerivWithin_univ]
    ptrop [push s a (0, 1)]

omit hj
variable {x y : Plane}
local notation "a(" x ")" => arrow F (x, b x)

lemma norm_arrow (hx : x ∈ airy) : ‖a(x)‖ ≤ 1 := by
  simpa using (h.jet_arrow (q := (x, b x)) hx (gentle s x)).cjet.norm

lemma arrow_period {k} (hk : Deck k) : a(x + k) = a(x) := by
  simp [s.periodic k hk x, arrow, range, h.point_deck hk]

lemma arrow_odd (hx : x ∈ airy) : a(-x) = -a(x) := by
  simp [s.even, arrow, range, h.point_neg hx]

lemma arrow_lip (hx : x ∈ airy) (d : ‖x - y‖ < 1) : ‖a(x) - a(y)‖ ≤ ‖x - y‖ := by
  have r : RegularOn (fun x => a(x)) airy :=
    h.reg_arrow.comp (RegularOn.id.prod (s.reg.onSet)) (fun _ hz => ⟨hz, trivial⟩)
  have yx : y ∈ airy := airy_ball hx (by simpa [dist_eq_norm, norm_sub_rev] using d)
  have m {t : 𝓡} (ht : t ∈ Icc 0 1) : y + t • (x - y) ∈ airy :=
    airy_ball yx (seg_ball (by simpa [dist_eq_norm]) ht)
  rw [← sub_zero (a(x) - _)]
  refine r.approx_sub airy_open (fun _ => m) (fun t ht => ?_)
  set z := y + t • (x - y)
  have j := h.jet_arrow (q := (z, b z)) (m ht) (gentle s z)
  rw [sub_zero]
  ptrop (mode := fine) [push s j (x - y)]

lemma twist (hx : x ∈ airy) (hy : y ∈ airy) :
    ‖a(x) - a(y)‖ ≤ ‖F x - F y‖ ∨ ‖a(x) + a(y)‖ ≤ ‖F x - F y‖ := by
  rcases lt_or_ge ‖F x - F y‖ 1 with d | d
  · obtain ⟨z, hz, e, g⟩ := h.lift hx d
    have l := h.arrow_lip s hx (g.trans_lt d)
    rw [g] at l
    rcases h.fiber hz hy e with c | c
    · left
      rwa [show z = y + (z - y) by abel, h.arrow_period s c] at l
    · right
      rwa [show z = -y + (z + y) by abel, h.arrow_period s c, h.arrow_odd s hy, sub_neg_eq_add] at l
  · left
    let : IsUltrametricDist Plane := ModelVectorSpace.ultraDist
    rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans (le_trans ?_ d)
    simpa using max_le (h.norm_arrow s hx) (h.norm_arrow s hy)

end Plateau

/-! ## Placing a wire -/

lemma wire_speed_regular {w : Slice} (hw : Regular w) : Regular (Long.speed w) := by
  unfold Long.speed
  rw [deriv_as_dirDerivWithin]
  exact (hw.cd uniqueDiffOn_univ _).fst

lemma wire_length {w : Slice} (hw : Regular w) :
    intervalIntegral 0 1 (Long.speed w) = (w 1).1 - (w 0).1 := by
  exact intervalIntegral_eq_sub (F := fun x => (w x).1) (hw.fst.ni.onSet) (fun x _ =>
    HasDerivAt.hasDerivWithinAt (hw.atPoint (x := x)).diff.hasDerivAt.fst)

lemma rewound {w i} (h : Winding w i) (c) : Winding (fun x => w (x + c)) i := by
  let v x := w (x + c)
  have dvd (x) : deriv v x = deriv w (x + c) := deriv_comp_add_const ..
  have s (x) : Long.speed v x = Long.speed w (x + c) := congrArg Prod.fst (dvd x)
  obtain ⟨k, hk, p⟩ := h.circuit
  have q (x) : v (x + 1) = v x + k := by unfold v; rw [add_right_comm, p]
  change Winding v i
  refine {
    reg := h.reg.after (RegularOn.id.add (.const c))
    clearance x := h.clearance _
    slope := ?_
    circuit := ⟨k, hk, q⟩
    speed_pos x := by rw [s]; exact h.speed_pos _
    length := ?_
    jet x := ?_
    discrepancy := ?_ }

  · obtain ⟨b, hb⟩ := h.slope
    refine ⟨b, ?_, hb.reg, hb.periodic, hb.even, hb.bound, hb.deriv⟩
    intro x
    rw [dvd, s]
    exact hb.tangent _
  · have e : (v 1).1 - (v 0).1 = (w 1).1 - (w 0).1 := by
      have d := p 0
      have e := q 0
      rw [zero_add] at d e
      rw [e, d]
      simp
    rw [e]
    exact h.length
  · rw [s]
    exact (h.jet (x + c)).comp (f := fun x => x + c)
      ((PositiveOrderJetBound.id (show 0 * _ ≼ₚ _ from by ctrop) Subset.rfl).add_const c)
  intro f hf hz x y
  let g s := f (w s) * Long.speed w s
  have r : Regular g := (hf.reg.after h.reg).mul (wire_speed_regular h.reg)
  have pg : Function.Periodic g 1 := fun x => by
    have e : (fun y => w (y + 1)) = fun y => w y + k := funext p
    have d : deriv w (x + 1) = deriv w x := by
      have a := congrArg (fun u => deriv u x) e
      simpa [deriv_comp_add_const] using a
    simp [g, p x, hf.periodic _ hk _, Long.speed, d]
  have e : (fun x => f (v x) * Long.speed v x) = fun x => g (c + x) := by
    ext t; rw [s, add_comm c]
  rw [e, intervalIntegral_shift_period r.ni pg] at hz
  rw [e, intervalIntegral_comp_add_left r.ni.onSet]
  exact h.discrepancy hf hz _ _

/-- Placement identity. -/
structure Thread (w f : Slice) (i : 𝓡) where
  F : Plane → Plane
  p : Plateau F
  wind : Winding w i
  at_wire (x) : F (w x) = f x

namespace Thread

variable {w f : Slice} {i : 𝓡} (d : Thread w f i)
include d

lemma air (x) : w x ∈ airy := pclear_of_bound (d.wind.clearance x)

variable {b} (s : Slope b w)

local notation "q(" x ")" => (w x, b (w x))
local notation "v(" x ")" => Long.speed w x

include s
lemma dir (x) : deriv f x = v(x) • point d.F q(x) := by
  have h : deriv w x = v(x) • (1, b (w x)) := by
    ext
    · simp [Long.speed]
    · rw [s.tangent]
      simp [mul_comm]
  conv_lhs => rw [← funext d.at_wire]
  have a := (d.p.jet (d.air x)).reg.diff.hasFDerivAt
  change deriv (d.F ∘ w) x = _
  rw [(a.comp_hasDerivAt x (d.wind.reg.atPoint (x := x)).diff.hasDerivAt).deriv, h, map_smul,
    point, dirDerivWithin_univ]

lemma rate (x) : speed f x = v(x) * Terrain.range d.F q(x) := by
  rw [speed, d.dir s, rad_smul, abs_of_pos (d.wind.speed_pos x)]
  rfl

lemma flag (x) : unit f x = arrow d.F q(x) := by
  rw [unit, d.dir s, d.rate s, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (d.wind.speed_pos x).ne']
  rfl

omit s

lemma upper (x) : speed f x ≼ₚ v(x) := by
  obtain ⟨b, s⟩ := d.wind.slope
  rw [d.rate s]
  ctrop [(d.p.jet_range (q := (w x, b (w x))) (d.air x) (Plateau.gentle s _)).scalar]

lemma lower (x) : v(x) ≼ₚ speed f x := by
  obtain ⟨b, s⟩ := d.wind.slope
  rw [d.rate s]
  ctrop [d.p.long (q := (w x, b (w x))) (d.air x)]

lemma balanced : Balanced f := by
  obtain ⟨b, s⟩ := d.wind.slope
  intro j hj
  let obs x := Plateau.tally d.F j (x, b x)
  have e : observe f j = fun x => obs (w x) * v(x) := by
    ext x
    rw [observe, d.rate s, state, d.flag s]
    simp [obs, Plateau.tally, Plateau.bill, d.at_wire, vista_wind d.wind]
    ring
  rw [e]
  exact fun hz _ => d.wind.discrepancy (d.p.watch hj s) hz _ _

lemma jet (x) : Jet (band f x) f x 1 := by
  have j := (d.p.jet (d.air x)).comp (f := w) (d.wind.jet x).map
  rw [funext d.at_wire] at j
  exact j.mono_set (fun u (hu : u * speed f x ≼ₚ 1) =>
    show u * v(x) ≼ₚ _ from by ctrop [hu, d.lower x])

lemma length (h : Static f) :
    total f ≼ₚ advance i ∧ advance i ≼ₚ total f := by
  have r := wire_speed_regular d.wind.reg
  have u := weight_intervalIntegral h.regular_s r (fun _ => (d.wind.speed_pos _).ne') d.upper 1
  have l := weight_intervalIntegral r h.regular_s (fun _ => (h.pos _).ne') d.lower 1
  unfold total
  rw [wire_length d.wind.reg] at u l
  constructor
  · ctrop [u, d.wind.length.1]
  · ctrop [l, d.wind.length.2]

lemma wheel (t) (r : Regular f) (p : Function.Periodic f 1) (B : ∀ x, cmag (f x) ≤ 1000)
    (R : ∀ x, 0 < (f x).1) (T : ∀ x, 1 ≼ₚ (f x).1) (lo : ∀ x, 1 ≼ₚ v(x))
    (hi : ∀ x, v(x) ≼ₚ advance (1.000001 * t))
    (l : advance t ≼ₚ advance i) (u : advance i ≼ₚ advance t) :
    Wheel t f := by
  have h : Static f :=
    ⟨r, p, B, R, fun x => by ctrop [lo x, d.lower x], d.jet, fun x => (d.jet x).fst.mono (T x)⟩
  obtain ⟨ll, uu⟩ := d.length h
  refine ⟨h, T, d.balanced, by ctrop [ll, u], by ctrop [l, uu], fun x y => ?_, fun x => ?_⟩
  · obtain ⟨b, s⟩ := d.wind.slope
    rw [d.flag s, d.flag s, ← d.at_wire, ← d.at_wire]
    exact d.p.twist s (d.air x) (d.air y)
  · ctrop [d.upper x, hi x]

end Thread

/-! ## Composing the placement -/

structure Lands (f : Plane → Plane) : Prop where
  av : AvReg f
  inj {x y} : Limited x → Limited y → f x = f y → x = y
  area {x} : Limited x → 1 ≼ₐ Meridian.jac f x

lemma Lands.comp {f g} (b : Lands g) (a : Lands f) : Lands (g ∘ f) where
  av := b.av.comp a.av
  inj hx hy e := a.inj hx hy (b.inj (a.av.limited hx) (a.av.limited hy) e)
  area hx := by
    have hy := a.av.limited hx
    rw [Function.comp_def, Meridian.jac_comp (b.av.reg hy).diff (a.av.reg hx).diff]
    ptrop [a.area hx, b.area hy]

lemma Lands.left {f g : Plane → Plane} (a : AvReg f) (b : AvReg g)
    (e : ∀ {x}, Limited x → g (f x) = x) : Lands f where
  av := a
  inj hx hy q := by rw [← e hx, ← e hy, q]
  area {x} hx := by
    have d := Meridian.jac_congr (f := fun x => g (f x)) (g := fun x => x)
      (x := x) ((aopen_limited.isOpen.eventually_mem hx).mono fun _ hz => e hz)
    have j := b (a.limited hx)
    rw [Meridian.jac_id, Meridian.jac_comp j.reg.diff (a.reg hx).diff] at d
    have k : Meridian.jac g (f x) ≼ₐ 1 := by
      rw [Meridian.jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ]
      ptrop [(j.cd (d := (1, 0)) (by ptrop)).limited, (j.cd (d := (0, 1)) (by ptrop)).limited]
    ptrop [d, k]

/-! To keep a globally well-behaved rendering map, continue the last step,
area-to-radius, smoothly and monotonically through the axis. Along the wire
we have plenty of room (first coordinate ≥ 1/8), so can use the modified
rendering for the twist and discrepancy lemmas unconditionally. -/

def cap (a : 𝓡) := 1 / 8 + cstep (16 * a - 1) * (2 * a - 1 / 8)
def tax (a) := (csqrt (cap a))⁻¹
def root (a) := csqrt (2 * (1 / 8)) + intervalIntegral (1 / 8) a tax
def board (x : Plane) : Plane := (root x.1, x.2)

lemma cap_low (a) : 1 / 8 ≤ cap a := by
  unfold cap
  rcases le_total (16 * a - 1) 0 with h | h
  · simp [cstep_zero_of_nonpos h]
  exact le_add_of_nonneg_right (mul_nonneg (cstep_nonneg _) (by linarith))

lemma cap_pos (a) : 0 < cap a := by linarith [cap_low a]

lemma tax_pos (a) : 0 < tax a := inv_pos.mpr (csqrt_pos.mpr (cap_pos a))

lemma av_cap : AvReg cap := by unfold cap; fun_prop (disch := ptrop)

lemma av_tax : AvReg tax := fun a ha =>
  ((av_cap ha).csqrt (cap_pos _) (by ptrop [cap_low a])).inv (by ptrop [cap_low a])

lemma regular_tax : Regular tax :=
  ((show Regular cap by unfold cap; fun_prop).csqrt (fun _ _ => cap_pos _)).inv
    (fun _ _ => (csqrt_pos.mpr (cap_pos _)).ne')

lemma av_root : AvReg root :=
  (AvReg.const (by ptrop)).add (.ci (f := fun _ => tax) (.const (by ptrop)) .id
    (av_tax.comp AvReg.id.snd))

lemma d_root (a) : HasDerivAt root (tax a) a :=
  (hasDerivAt_intervalIntegral regular_tax.ni _ _).const_add _

lemma root_strict : StrictMono root := by
  intro a b h
  have pos := intervalIntegral_pos h (regular_tax.ni.onSet) (fun _ _ => (tax_pos _).le)
    ⟨a, left_mem_Icc.mpr h.le, tax_pos a⟩
  unfold root
  rw [← intervalIntegral_add_adjacent (b := a) (c := b) (regular_tax.ni.onSet)
    (regular_tax.ni.onSet)]
  linarith

lemma root_hi {a} (ha : 1 / 8 ≤ a) : root a = csqrt (2 * a) := by
  rw [root, intervalIntegral_eq_sub (F := fun x => csqrt (2 * x)), add_sub_cancel]
  · fun_prop
  intro x hx
  have l := ((uIcc_of_le ha) ▸ hx : x ∈ Icc _ _).1
  have d : HasDerivAt (fun x : 𝓡 => 2 * x) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  have e : tax x = (2 * csqrt (2 * x))⁻¹ * 2 := by
    rw [tax, show cap x = 2 * x by rw [cap, cstep_one_of_one_le (by linarith)]; ring, mul_inv_rev]
    ring
  rw [e]
  exact ((hasDerivAt_csqrt (by linarith)).comp x d).hasDerivWithinAt

lemma board_half {x : Plane} (h : 1 / 8 ≤ x.1) : board x = half x := Prod.ext (root_hi h) rfl

lemma lands_board : Lands board where
  av := (av_root.comp AvReg.id.fst).prod AvReg.id.snd
  inj _ _ e := Prod.ext (root_strict.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  area {x} hx := by
    have d (v) : fderiv 𝓡 board x v = (v.1 * tax x.1, v.2) := by
      change fderiv 𝓡 (fun x : Plane => ((root ∘ Prod.fst) x, x.2)) x v = _
      rw [(((d_root x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv]
      rfl
    simp [Meridian.jac, d, wedge, tax]
    ptrop [cap_pos x.1, av_cap.limited hx.fst]

lemma plateau {p : Pillow} (hp : p.Good) {f} (a : Lands f) : Plateau (f ∘ p.proj) := by
  have nd {x} (hx : x ∈ airy) : ¬ Deck x := fun k => PClear.not_center hx k.center
  have lim {x} (hx : x ∈ airy) : Limited (p.proj x) := by
    ptrop [rsq_nonneg (p.proj x), hp.inside (nd hx)]
  exact {
    reg := a.av.regOn.comp (hp.reg.mono (fun _ => PClear.not_center)) (fun _ => lim)
    periodic := fun _ hk x => congrArg f (hp.deck x hk)
    even := fun x => congrArg f (hp.even x)
    fiber := fun hx hy e => (hp.fiber (nd hx) (nd hy)).mp (a.inj (lim hx) (lim hy) e)
    jet := fun hx => ((a.av (lim hx)).jetNorm_ball _).comp (hp.jet hx).map
    area := by
      intro x hx
      rw [Function.comp_def, Meridian.jac_comp (a.av.reg (lim hx)).diff (hp.jet hx).reg.diff,
        hp.area (PClear.not_center hx)]
      ptrop [a.area (lim hx), hp.J_fat] }

/-! ## Disk film -/

variable {t : 𝓡}

lemma ago (t : 𝓡) : Limited (t - cfloor t) := by
  actrop [(sub_cfloor_mem t).1, (sub_cfloor_mem t).2]

open Long.Transit (stage_floor stage₀)

lemma old (ht : t ∈ run) : advance (cfloor t) ≼ₚ advance t := by
  ctrop [advance_mono ht.1 (cfloor_le t), advance_pos (stage_floor ht).1.1]

lemma young (ht : t ∈ run) : advance t ≼ₚ advance (cfloor t) := by
  have l : Limited (advance (t - cfloor t)) :=
    Limited.cexp (Limited.mul (by actrop [gain_bounds]) (ago t))
  rw [advance_sub ht.1 (stage_floor ht).1.1] at l
  actrop [l, advance_pos (stage_floor ht).1.1]

variable [Score] [Session]

def line (d : Loop) (q : Plane) := Session.dp.F q.1 (d.path q.1 q.2)

omit [Score] [Session] in
lemma quick : ticks⁻¹ ≺ₐ 1 := by ctrop [ticks_squared]

variable {short d} (h : Geometry Session.dp short d)

include h
local notation "work" => Session.dw.works

lemma pos_box (ht : t ∈ run) (x) : Limited (d.path t x) := by
  obtain ⟨⟨a, b⟩, c, e⟩ := h.position ht x
  have hf : Limited (d.path t x).1 := by ptrop [a, b]
  have hs : Limited (d.path t x).2 := by ptrop [c, e]
  exact hf.prod hs

lemma line_reg : RegularOn (line d) (run ×ˢ univ) :=
  (work).reg_F.comp (RegularOn.id.fst.prod
    (h.reg.mono (prod_mono inter_subset_left Subset.rfl)))
    (fun _ hz => pos_box h hz.1 _)

lemma line_motion (ht : t ∈ run) (x) :
    HasRegularDerivAlongAt (t, x) (1, 0) (line d) (Session.dp.velocity t (line d (t, x))) := by
  have j := (work).reg_F.regAt (x := (t, d.path t x)) (Avg.tube_open.mem_nhds (pos_box h ht x))
  have m := cd_run h.reg (x := x) ht (h.motion ht x)
  exact (show HasRegularDerivAlongAt _ _ _ _ from ⟨j, (dirDerivWithin_univ _ _).trans
    ((work).intertwine _ _ (pos_box h ht x))⟩).comp
      (f := fun q : Plane => (q.1, d.path q.1 q.2))
      (.prod (by jets; rfl) m)

lemma snaps {j} (hj : j ∈ stages) (x) : line d (j, x) = d.path j x := by
  let X := d.path j x
  have l : Limited X := pos_box h hj.1 x
  have r : Regular (fun t => Session.dp.F t X) :=
    (work).reg_F.comp (RegularOn.id.prod (.const X)) (fun _ _ => l)
  simpa [line, X, (work).zero_F X l] using periodic_cInt r.ni
    (fun y => congrFun ((work).period_F y) X) hj.2 0

lemma room_line (ht : t ∈ run) (x) :
    1 / 8 ≤ (line d (t, x)).1 ∧ cmag (line d (t, x)) ≤ 100 := by
  obtain ⟨⟨a, b⟩, c, e⟩ := h.position ht x
  have l := pos_box h ht x
  rw [line, cmag_plane, max_le_iff, (work).scale_F _ _ l]
  obtain ⟨r, s⟩ := (work).range_scale quick t l
  have lo := (show (1 / 8 : 𝓡) = 1 / 2 * (1 / 4) by norm_num).trans_le
    (mul_le_mul a r.le (by norm_num) (by linarith))
  refine ⟨lo, ?_, ?_⟩
  · exact (abs_of_nonneg ((by norm_num : (0 : 𝓡) ≤ 1 / 8).trans lo)).trans_le
      ((mul_le_mul b s.le (by linarith) (by norm_num)).trans (by norm_num))
  change |(line d (t, x)).2| ≤ 100
  have k : |(line d (t, x)).2 - Session.dp.d t * (d.path t x).2| ≤ 1 := by
    unfold line
    dsimp
    have k := ((work).error_axial (t, d.path t x) l).scalar
    dsimp at k
    ptrop [k, quick]
  obtain ⟨u, v⟩ := (work).range_d t
  obtain ⟨g, h⟩ := abs_le.mp k
  exact abs_le.mpr ⟨by linarith only [g, mul_le_mul u c (by norm_num) (by linarith)],
    by linarith only [h, mul_le_mul v e (by linarith) (by norm_num)]⟩

lemma pos_line (ht : t ∈ run) (x) : 0 < (line d (t, x)).1 :=
  lt_of_lt_of_le (by norm_num) (room_line h ht x).1

variable (s : 𝓡)

lemma disk_reel : Reel Session.dp (wrap (line d) s) :=
  reel (line_reg h) (fun _ => pos_line h) (fun _ => line_motion h) _

local notation "f" => wrap (line d) s
local notation "w(" t ")" => (fun x => d.wire (cfloor t) (x + s))

/-- Rendering of a disk-stage wire: pillow, initial placement, short
flow from the last stage, averaging frame change, and conversion to radius. -/
def laid (ht : t ∈ run) : Thread w(t) (f t) (cfloor t) := by
  let g := d.step (t - cfloor t)
  have l : Lands g :=
    .left (h.step_avr.comp ((AvReg.const (ago t)).prod .id))
      (h.unstep_avr.comp ((AvReg.const (ago t)).prod .id)) (h.step_left_inv (ago t))
  have m := Lands.left ((work).av_F quick t) ((work).av_G quick t) (fun h => (work).left_inv _ _ h)
  have a := Lands.left h.atlas.place_avr h.atlas.unplace_avr h.atlas.left_inv
  refine ⟨_, plateau h.atlas.pillow (lands_board.comp (m.comp (l.comp a))),
    rewound (h.winding (stage_floor ht)) _, fun x => ?_⟩
  have e := h.transition (stage_floor ht) (ago t) (x + s)
  rw [add_sub_cancel] at e
  simp only [Function.comp_apply, g, ← h.placed (stage_floor ht), ← e]
  exact board_half (room_line h ht (x + s)).1

omit h [Score] [Session] in
lemma spin (t x) : Long.speed w(t) x = Long.speed (d.wire (cfloor t)) (x + s) := by
  rw [Long.speed, deriv_comp_add_const]
  rfl

lemma turn (ht : t ∈ run) : Wheel t (f t) := by
  refine (laid h s ht).wheel t ((disk_reel h s).slice ht) ?_
    (fun _ => ball_half (room_line h ht _).2)
    (fun _ => half_pos (pos_line h ht _)) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (young ht) (old ht)
  · intro x
    rw [wrap, add_right_comm x]
    simp only [wrap, line, h.period ht.1 (x + s)]
  · rw [wrap]
    ctrop [sq_half (pos_line h ht (x + s)), (room_line h ht (x + s)).1]
  · rw [spin]
    ctrop [h.expansion_lo stage₀ (stage_floor ht) (stage_floor ht).1.2 (x + s),
      (h.initial_rate (x + s)).2]
  · rw [spin]
    have a := h.expansion_hi stage₀ (stage_floor ht) (stage_floor ht).1.2 (x + s)
    rw [sub_zero] at a
    have small {t} (ht : t ∈ run) : 1.000001 * t ≼ₐ clogN := by
      rw [show (1.000001 : 𝓡) = 1000001 / 1000000 by norm_num]; ctrop [show t ≼ₐ _ from ht.1]
    ctrop [a, (h.initial_rate (x + s)).1, advance_pos (small (stage_floor ht).1),
      advance_mono (small ht) (mul_le_mul_of_nonneg_left (cfloor_le t) (by norm_num))]

lemma fans : Spreads f := by
  intro t u ht hu l x
  have a := (laid h s ht).upper x
  have b := (laid h s hu).lower x
  rw [spin] at a b
  have e : cfloor t ≤ cfloor u :=
    (le_cfloor (cfloor_mem _)).mpr ((cfloor_le t).trans l)
  ctrop [a, b, h.expansion_lo (stage_floor ht) (stage_floor hu) e (x + s)]

lemma disk_start (x) : f 0 x = half (short (x + s)) := by
  rw [wrap, snaps h stage₀, h.start]

theorem disk_round [Base] (e : d.atlas = Base.atlas) : Round f where
  toReel := disk_reel h s
  wheel := turn h s
  spread := fans h s
  threaded := by
    rw [← e]
    refine ⟨_, rewound (h.winding rounds_stages) s, fun x => ?_⟩
    rw [wrap, belt_half (pos_line h rounds_stages.1 _), snaps h rounds_stages,
      h.placed rounds_stages]

public theorem disk [Base] (e : d.atlas = Base.atlas) :
    ∃ g, Round g ∧ ∀ x, g 0 x = half (short (x + s)) :=
  ⟨_, disk_round h s e, disk_start h s⟩

end HarmonicTransfer.MovingLoop.Loom.Terrain

end

end OAI.MathematicalPhysics.NavierStokes
