module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Central
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.SolutionsFromReducedData
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Transfer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# From the cylinder to the central region

The last step here constructs `Central` from the span data of
`Central.lean`. We use the neck coordinate transfers in Transfer.

* Arrival: take the incoming rail story to the cylinder. Verify
  enough component identities (`test` packages the lane ones in
  `Known`) to apply mechanical converse with any choice of sheet.
  Thus we get `live`, i.e. cylinder equations, on the opening of the
  drum and exact matching on going back (`seam`): each rail point is
  on one of the sheets.
* Fresh rail story: define by transferring the corresponding
  fresh cylindrical one, then verify the bounds, equations,
  synchronization and disc property. Here fresh physical equations
  come by mechanical verification after propagation of `live` in
  the span data, and matching with the incoming story passes
  through the arrival snapshot (`coincide` and `joined`).

## Recovering the old solution on Keep

On the rail corresponding to the opening we already have a solution.
Ferry that incoming story to the cylinder and check
the criteria for `Gauge.Mechanics.converse`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Gauge FiberEquations
open scoped FastPack FastEnds

namespace Snap
open Neck Set

namespace Arrive
open Schwarz
open Segment (pre)

variable [Scale] [EmissionCurve] [Vacuum] [Layout]
variable {f : Snap pre} {w} {p} (h : f.Arrive w p)

/-- Checking compatibility, per lane. -/
structure Test (f : Snap pre) (S : pre.Tale) (b : Block) (i : Strip) (x : Lane)
    : Prop where
  m : S.film.m b i x = trim pre f.c.m b i x
  u : S.film.u b i x = (trim pre (f.c.field .u) - U • (1 : pre.Bulk)) b i x
  angular : ((1 + S.film.h) ^ 2 * S.film.v : pre.Bulk) b i x =
    trim pre (2 * f.c.Y * f.c.field .v) b i x
  w : S.film.w b i x = trim pre (f.c.field .w) b i x
  wx : S.thread.wx b i x = trim pre (f.c.field .wx) b i x
  wa : S.thread.wa b i x = trim pre (f.c.field .wa) b i x
  wq : S.thread.wq b i x = trim pre (f.c.field .wq) b i x
  branch : ‖S.film.h b i x‖ < 1 ∧ 0 < cre (S.thread.k b i x)

variable [Params] [EmissionCurve.Props] [FarApart] (a : 𝓡)

include h

theorem outer {x} (hx : x ∈ over pre opening) :
    (1 + ((into pre a).turn p.story).outer.h x) ^ 2 =
      play pre (2 * f.c.wall.y f.a .outer) x := by
  have d : Packet.eval (up (dn a x)).1 x.2 _ = _ := h.y _ (dn_zone a hx)
  rw [up_dn a (to_drum hx)] at d
  have g : ((into pre a).turn p.story).outer.h x = p.story.outer.h (dn a x) + _ :=
    into_lip a _ hx .outer
  rw [play_eval _ hx.1, map_mul, map_ofNat, d, ← mul_div_assoc,
    mul_div_cancel_left₀ _ two_ne_zero, g]
  rw [add_comm (p.story.outer.h _), ← add_assoc, add_sub_cancel]

theorem test (x) (hx : x ∈ over pre opening)
    (b i) (y) (hy : y ∈ yBand.dom) (q) (hq : q ∈ qBand.dom) :
    Test f ((into pre a).turn p.story) b i ((x, y), q) := by
  let S := (into pre a).turn p.story
  let v := dn a x
  let X : Lane := ((x, y), q)
  let V : Lane := ((v, y), q)
  change Test f S b i X
  have hv := dn_zone a hx
  have m : X ∈ pre.flimsy.qSlab.dom := ⟨⟨hx.1, hy⟩, hq⟩
  have n : V ∈ pre.flimsy.qSlab.dom := ⟨⟨hv.1.1, hy⟩, hq⟩
  have e := h.few b i V n hv
  have plainX : Short.up V = plainQ X :=
    congrArg (fun z => (((z, 0), y), q)) (up_dn a (to_drum hx))
  have k : v ∈ pre.keep := ⟨hv.1.1, hv.2⟩
  let cashV : GaugeCoeffs 𝓒 :=
    ⟨EmissionCurve.g (Short.axial V), (EmissionCurve.g (Short.axial V) : 𝓒)⁻¹,
      EmissionCurve.r (Short.axial V) - 1⟩
  have value : (into pre a).value X.1.1 = cashV.flip := by
    rw [into_value a m.1.1, cash, jac_eq hv.1.2, map_inv₀, shift_eq hv.1.2, map_sub, map_one]
  have d (j) : S.cell j b i X =
      cashV.flip.act (GaugeCoeffs.cellKind j) (p.story.cell j b i V) :=
    ((into pre a).turn_cell p.story j b i m).trans (by rw [value]; rfl)
  have height : S.film.h b i X = p.story.film.h b i V + (EmissionCurve.r (Short.axial V) - 1) :=
    (d .h).trans (sub_neg_eq_add ..)
  constructor
  · rw [trim_apply _ _ _ _ m, ← plainX]
    exact (d .m).trans e.m.symm
  · change _ = trim pre _ b i X - U • (1 : 𝓒)
    rw [trim_apply _ _ _ _ m, ← plainX, Algebra.smul_def, mul_one]
    exact (d .u).trans (eq_sub_iff_add_eq.mpr e.u.symm)
  · rw [trim_apply _ _ _ _ m, ← plainX]
    have g : S.film.v b i X = p.story.film.v b i V := d .v
    change (1 + S.film.h b i X) ^ 2 * S.film.v b i X = _
    rw [g, height, add_comm (p.story.film.h b i V), ← add_assoc, add_sub_cancel]
    exact e.l.symm
  · rw [trim_apply _ _ _ _ m]
    change _ = (f.c.motion b i).w _
    rw [h.w]
    exact (d .w).trans (h.good.dry.w v k b i y hy q hq)
  · rw [trim_apply _ _ _ _ m, ← plainX]
    exact (d .wx).trans e.wx.symm
  · rw [trim_apply _ _ _ _ m, ← plainX]
    exact (d .wa).trans e.wa.symm
  · rw [trim_apply _ _ _ _ m]
    change _ = (f.c.thread b i).wq _
    rw [h.wq]
    exact (d .wq).trans (h.good.dry.wq v k b i y hy q hq)
  · constructor
    · rw [height]
      apply um_add_lt
      · refine (TrigonometricField.norm_apply_le ..).trans_lt ?_
        exact (strip_norm_le _ _ _).trans_lt
          (h.good.low.bulk.trans (Real.exp_lt_one_iff.mpr (by norm_num)))
      · have z : ‖EmissionCurve.r (Short.axial V) - 1‖ < 1 := by
          rw [norm_sub_rev]
          exact hv.1.2.offset.trans_lt (by tfast)
        rw [← map_one (algebraMap 𝓡 𝓒), ← map_sub]
        simpa only [norm_algebraMap, norm_one, mul_one] using z
    · rw [show S.thread.k b i X = p.story.thread.k b i V from d .k]
      exact h.positive b i V n hv.2

variable [PagesTheory] [Mechanics] [CollarLaw] [Inflator] [InflateAPI]

theorem known : Known pre f.c f.a f.q opening ((into pre a).turn p.story) where
  quiet b i := by rw [h.w]; exact fun _ _ _ _ _ _ _ _ _ => rfl
  unit := h.unit
  pressure := h.pressure
  laws := h.enter_plays a _ h.good.laws
  touch := h.enter_touch a _ h.good.low (fun e => (h.good.tone.rimH e).real) h.good.touch
  m x hx b i y hy q hq := (h.test a x hx b i y hy q hq).m
  u x hx b i y hy q hq := (h.test a x hx b i y hy q hq).u
  angular x hx b i y hy q hq := (h.test a x hx b i y hy q hq).angular
  w x hx b i y hy q hq := (h.test a x hx b i y hy q hq).w
  wx x hx b i y hy q hq := (h.test a x hx b i y hy q hq).wx
  wa x hx b i y hy q hq := (h.test a x hx b i y hy q hq).wa
  wq x hx b i y hy q hq := (h.test a x hx b i y hy q hq).wq
  outer _ hx := h.outer a hx
  branch hx b i y hy q hq := (h.test a _ hx b i y hy q hq).branch

theorem live : f.live opening :=
  (Mechanics.converse h.arrival (h.known 0)).1

theorem eqn : (page pre).StoryEq (over pre opening) ((into pre a).turn p.story) f.cyl :=
  (Mechanics.converse h.arrival (h.known a)).2

theorem seam : pre.Seq (zone pre inning) f.reel p.story := by
  have m {x} (hx : x ∈ zone pre inning) : up x ∈ over pre opening :=
    ⟨up_mem hx.1.1, (up_drum hx.1).2, hx.2⟩
  apply Page.StoryEq.of_all
  · intro j x hx b i y hy q hq
    let a := x.1.2
    let X : Lane := ((x, y), q)
    have e : ((into pre a).turn p.story).cell j b i (upLane X) = f.cyl.cell j b i (upLane X) :=
      (h.eqn a).cell j _ (m hx) b i y hy q hq
    have k : upLane X ∈ pre.flimsy.qSlab.dom := ⟨⟨(m hx).1, hy⟩, hq⟩
    have d := dn_up hx.1.2 (x := x)
    have back : (into pre a).lane (upLane X) = X := congrArg (fun z => ((z, y), q)) d
    have v : (into pre a).value (upLane X).1.1 = (cash a).flip :=
      (into_value a k.1.1).trans (congrArg (fun z : Face => (cash z.1.2).flip) d)
    change f.reel.cell j b i X = p.story.cell j b i X
    rw [f.reel_cell _ _ _ (x := X) ⟨⟨hx.1.1, hy⟩, hq⟩, ← e,
      Gear.turn_cell _ _ _ _ _ k, back, v, GaugeCoeffs.undo' _ (cash_jk a)]
  · intro j x hx
    let a := x.1.2
    have e : ((into pre a).turn p.story).base j (up x) = f.cyl.base j (up x) :=
      (h.eqn a).base j _ (m hx)
    change f.reel.base j x = p.story.base j x
    rw [f.reel_base _ hx.1.1, ← e, Gear.turn_base _ _ _ (m hx).1, into_value a (m hx).1,
      dn_up hx.1.2, show (into pre a).map (up x) = x from dn_up hx.1.2]
    exact GaugeCoeffs.undo' _ (cash_jk a) ..

end Arrive

/-! ## Reading the layer of a reel -/

section Display

variable [Scale] [EmissionCurve] {s : Segment}
variable (f : Snap s) (b : Block) (i : Strip) {x : Lane}

theorem upLane_mem (hx : x ∈ s.flimsy.qSlab.dom) : upLane x ∈ s.flimsy.qSlab.dom :=
  ⟨⟨up_mem hx.1.1, hx.1.2⟩, hx.2⟩

theorem upQ_mem (hx : x ∈ s.flimsy.qSlab.dom) : Short.up x ∈ s.tile.physS.qSlab.dom :=
  Short.up_mem hx hx.1.1.1.1

theorem replay (g : s.tile.physS.FVol) (hx : x ∈ s.flimsy.qSlab.dom) :
    trim s g b i (upLane x) = g b i (Short.up x) :=
  trim_apply s g b i (upLane_mem hx)

variable [Params] [EmissionCurve.Props] [FarApart] [Vacuum]

theorem reel_v (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.film.v b i x = f.c.field .v b i (Short.up x) :=
  (f.reel_cell .v b i hx).trans (replay b i (f.c.field .v) hx)

theorem reel_w (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.film.w b i x = f.c.field .w b i (Short.up x) :=
  (f.reel_cell .w b i hx).trans (replay b i (f.c.field .w) hx)

theorem reel_wa (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.thread.wa b i x = f.c.field .wa b i (Short.up x) :=
  (f.reel_cell .wa b i hx).trans (replay b i (f.c.field .wa) hx)

theorem reel_wq (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.thread.wq b i x = f.c.field .wq b i (Short.up x) :=
  (f.reel_cell .wq b i hx).trans (replay b i (f.c.field .wq) hx)

theorem reel_k (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.thread.k b i x = f.c.field .k b i (Short.up x) :=
  (f.reel_cell .k b i hx).trans (replay b i (f.c.field .k) hx)

theorem reel_wx (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.thread.wx b i x = (cash (Short.axial x)).k * f.c.field .wx b i (Short.up x) :=
  (f.reel_cell .wx b i hx).trans (congrArg (_ * ·) (replay b i (f.c.field .wx) hx))

theorem reel_m (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.film.m b i x = (cash (Short.axial x)).j * f.c.field .m b i (Short.up x) :=
  (f.reel_cell .m b i hx).trans (congrArg (_ * ·) (replay b i (f.c.field .m) hx))

theorem reel_u (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.film.u b i x =
      (cash (Short.axial x)).k * (f.c.field .u b i (Short.up x) - U) := by
  refine (f.reel_cell .u b i hx).trans (congrArg (_ * ·) ?_)
  change trim s _ b i (upLane x) - U • (1 : 𝓒) = _
  rw [replay b i _ hx, Algebra.smul_def, mul_one]

theorem reel_h (hx : x ∈ s.flimsy.qSlab.dom) :
    f.reel.film.h b i x = height s f.c b i (upLane x) - (cash (Short.axial x)).offset :=
  f.reel_cell .h b i hx

theorem reads (hx : x ∈ s.flimsy.qSlab.dom)
    (e : Core (Short.axial x)) : Short.Reads f.reel f.c b i x := by
  let z := Short.axial x
  have coeff : (cash z).j = EmissionCurve.g z := congrArg (algebraMap 𝓡 𝓒) (jac_eq e)
  have reciproc (a : 𝓒) : (cash z).k * a = a / EmissionCurve.g z := by
    rw [div_eq_inv_mul, ← coeff, cash, map_inv₀]
  exact {
    u := (f.reel_u b i hx).trans (reciproc _)
    v := f.reel_v b i hx
    w := f.reel_w b i hx
    m := (f.reel_m b i hx).trans (congrArg (· * _) coeff)
    wx := (f.reel_wx b i hx).trans (reciproc _)
    wa := f.reel_wa b i hx
    wq := f.reel_wq b i hx
    k := f.reel_k b i hx
  }

end Display

/-! ## Global bounds and periodicity after changing coordinates -/

section Bounds

theorem shore_track {b i} (h : shore b i) : track b i ≠ .compact := by
  simp only [shore, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

variable [Scale] [EmissionCurve] {s : Segment}
open ChamberSolution GaugeCoeffs

theorem act_real (x) (v) {z : 𝓒} (h : star z = z) :
    star ((cash x).act v z) = (cash x).act v z := by
  cases v <;> simp [act, cash, h]

variable [Params] [EmissionCurve.Props]

theorem periodic_cash (x) : cash (x + EmissionCurve.per) = cash x := by
  rw [cash, periodic_jac, periodic_shift]
  rfl

variable [FarApart]

theorem act_bound {M} (hM : scalePowerNorm (-0.65) ≤ M) (x v) {z} (hz : ‖z‖ ≤ M) :
    ‖(cash x).act v z‖ ≤ M := by
  cases v with
  | scalar => exact hz
  | height =>
    refine um_sub hz ?_
    simpa [cash, norm_algebraMap] using (shift_jet x).norm.trans hM
  | speed | mass => simpa [act, cash, norm_algebraMap, norm_jac] using hz

variable [Vacuum] {f : Snap s}
section
variable (r : Regular s f.cyl)
include r

theorem poised (j b i) : Scroll.Poised (f.reel.cell j b i) where
  real := TrigonometricField.ext fun x hx => by
    rw [TrigonometricField.star_apply, f.reel_cell j b i hx]
    exact act_real _ _ (by rw [← TrigonometricField.star_apply, (r.cell j b i).1])
  periodic := by
    intro x hx hy
    rw [reel_cell _ _ _ _ hy, reel_cell _ _ _ _ hx]
    simp only [show (Frame.ez : Lane) = ((((0, 1), 0), 0), 0) from rfl,
      upLane, up, Schwarz.boost, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_zero,
      add_zero, smul_eq_mul, mul_one, periodic_cash, EmissionCurve.periodic_z _]
  angular := by
    intro x hx hy
    rw [reel_cell _ _ _ _ hy, reel_cell _ _ _ _ hx]
    let d : Lane := (((0, 2 * cpi), 0), 0)
    have e : upLane (x + d) = upLane x + d := by simp [upLane, up, d]
    rw [e, (r.cell j b i).2.2 (upLane_mem hx) (e ▸ upLane_mem hy)]
    simp

theorem poised_base (j) : star (f.reel.base j) = f.reel.base j :=
  TrigonometricField.ext fun x hx => by
    rw [TrigonometricField.star_apply, f.reel_base j hx]
    exact act_real _ _ (by rw [← TrigonometricField.star_apply, (r.base j).1])

theorem size : ‖f.reel‖ ≤ scalePowerNorm 100 := by
  apply le_trans (b := scalePowerNorm 1) _ (by tfast)
  have small : scalePowerNorm (-0.65) ≤ scalePowerNorm 1 := by tfast
  rw [Story.norm_le_iff]
  constructor
  · intro j
    rw [Segment.bulk_bound (Real.exp_pos _).le]
    intro b i x hx
    rw [reel_cell _ _ _ _ hx]
    exact act_bound small _ _ ((TrigonometricField.norm_apply_le ..).trans (r.cell j b i).2.1)
  · intro j
    exact TrigonometricField.norm_le fun x hx => by
      rw [reel_base _ _ hx]
      exact act_bound small _ _ ((TrigonometricField.norm_apply_le ..).trans (r.base j).2.1)

end

omit [EmissionCurve] [Params] [EmissionCurve.Props] [FarApart] [Vacuum] in
theorem cheap : scalePowerNorm (-0.65) ≤ Real.exp (-0.20) := by tfast

theorem narrow [Mechanics] (hv : f.c.Valid f.a) :
    ‖f.reel.film.h‖ ≤ Real.exp (-0.20) := by
  have t {g : s.Bulk} := Segment.bulk_bound (f := g) (Real.exp_pos (-0.20)).le
  rw [t]
  intro b i x hx
  rw [reel_h _ _ _ hx]
  exact act_bound cheap _ .height (t.mp (Mechanics.small hv) b i _ (upLane_mem hx))

theorem rim_jet {D E} {e} {x} (hx : x ∈ s.flimsy.dom)
    (m : PositiveOrderJetBound D up x E)
    (a : PositiveOrderJetBound D (fun y => y.1.2) x (steps EmissionCurve.neck))
    (j : JetBound E (rim s f.c f.a f.q e).h (up x) (Real.exp (-0.30))) :
    JetBound D (f.reel.rim e).h x (Real.exp (-0.20)) := by
  refine (((j.comp m).sub ((shift_jet _).comp a).ofReal).mono
    (max_le (Real.exp_le_exp.mpr (by norm_num)) cheap)).congr ?_
  filter_upwards [s.flimsy.isOpen.mem_nhds hx] with y hy
  rw [← story_rim]
  exact f.reel_base (.h e) hy

theorem narrow_rim [Mechanics] (hv : f.c.Valid f.a) (ask : Ask s f.c.wall f.a) (e) {x}
    (hx : x ∈ s.skin.dom) : JetBound s.skin.cap (f.reel.rim e).h x (Real.exp (-0.20)) := by
  refine rim_jet hx (up_skin s x) ?_ (Mechanics.rim_jet hv ask f.q e _ (up_mem hx)).1
  exact (PositiveOrderJetBound.id s.skin.zero_mem_cap (Subset.refl _)).fst.snd.mono fun _ h =>
    le_trans h (show ‖K‖⁻¹ ≤ EmissionCurve.neck by tfast)

variable [Mechanics] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

theorem Place.mark {w a} (h : f.Place w a) : s.Markings f.reel := by
  have r := Mechanics.regular h.valid h.layer h.ask h.real h.small
  exact {
    poised := .of_all (poised r) (poised_base r)
    size := size r
    narrow := narrow h.valid
    rim e _ := narrow_rim h.valid h.ask e
    quiet b i x hx k := by
      rw [reel_w _ _ _ hx]
      exact h.quiet b i _ (up_mem hx.1.1).1 trivial _ _ hx.1.2 _ hx.2 k
    marker b i x hx n _ := by
      have d := SkylineLaw.night_only hx.2 (n ▸ one_ne_zero)
      rw [reel_w _ _ _ hx]
      change (f.c.motion b i).w _ = _
      rw [h.layer.detuned b i (shore_track d)]
      rfl
  }

end Bounds

/-!
## Coarse rates through the valley

For comparison to the second solution there we can use quite slow
rates in time and space in the film. The axial velocity in rail
coordinates differs by an inverse metric factor; it is close enough
to 1 to preserve the estimate on velocity relative to cruise.
-/

section Valley

variable [Scale] {s : Segment}
open Segment

abbrev radius (x : Face) := (coarseFee x)⁻¹

theorem dirs (x) : coarseDirs x = box (radius x) (radius x) (‖physK‖⁻¹) :=
  Set.ext fun _ => and_assoc.symm

variable {x : Face}

theorem rad_pos : 0 < radius x := inv_pos.mpr coarse_pos

theorem fit (hx : x ∈ s.skin.dom) : radius x ≤ EmissionCurve.neck :=
  (inv_anti₀ (t_pos hx.1.1) (t_coarse hx.1.1)).trans ((t_span hx.1.1).le.trans
    ((floor_le hx.1.1).trans (by tfast)))

theorem shape (hx : x ∈ s.skin.dom) :
    Shape (radius x) (radius x) (‖physK‖⁻¹) :=
  ⟨rad_pos.le, rad_pos, pcap_pos.le, fit hx, mul_le_of_le_one_left rad_pos.le (by tfast)⟩

theorem proj_axis (hx : x ∈ s.skin.dom) :
    PositiveOrderJetBound (coarseDirs x) (fun y => y.1.2) x (steps EmissionCurve.neck) := by
  have i := PositiveOrderJetBound.id (x := x)
    (coarse_cap (v := x) s.flimsy.zero_mem_cap) (Subset.refl _)
  rw [dirs] at i ⊢
  exact i.fst.snd.mono fun _ h => le_trans h (fit hx)

theorem patch_width {z} (hz : ContinuationToEmission.farZ z) :
    radius x ≤ ContinuationToEmission.width x.1.1 z := by
  rw [ContinuationToEmission.width, ite_eq_left hz, max_comm ‖emissionTimescale‖, radius, coarseFee]
  rcases min_choice ‖physK‖ (cost 0.002 / tide x) with e | e
  · rw [e]; exact le_max_left ..
  · rw [e, inv_div]
    exact le_max_of_le_right (div_le_div_of_nonneg_left floor_pos.le (by tfast) (by tfast))

variable {X : Lane}

abbrev D (s : Segment) (X : Lane) := s.laneDirs (coarseDirs X.1.1)

theorem lane_id : PositiveOrderJetBound (D s X) (fun y => y) X (D s X) :=
  .id ⟨⟨coarse_cap s.flimsy.zero_mem_cap, yBand.tile.zero_mem_cap⟩,
    s.flimsy.qBand.tile.zero_mem_cap⟩ (Subset.refl _)

theorem qsmall : s.flimsy.qBand.tile.cap ⊆ steps (scalePowerNorm (-0.002)) :=
  fun _ h => le_trans h (norm_cpowN _).le

variable [EmissionCurve] [Params] [EmissionCurve.Props]

theorem buffered (hx : x ∈ s.zone Valley) : ‖(up x).1.2 - bar x.1.2‖ ≤ buffer := by
  exact Schwarz.boost_sub hx.1.1.1 (Schwarz.shy_core hx.2.1)

theorem far (hx : x ∈ s.zone Valley) : ContinuationToEmission.farZ (up x).1.2 := by
  rw [ContinuationToEmission.farZ, um_eq_of_near
    ((buffered hx).trans_lt (lt_of_lt_of_le (by tfast) hx.2.2))]
  exact le_trans (by tfast) hx.2.2

theorem off (hx : x ∈ s.zone Valley) : coarseDirs x ⊆ offDirs s (up x) := by
  intro v hv
  have a := coarse_in_far hx.1 hv
  refine ⟨⟨a.1, ?_⟩, hv.2.2.trans (by tfast)⟩
  rw [← far_eq hx.2 (buffered hx)]
  exact a.2.1

variable [FarApart]

theorem lift_dir (hx : x ∈ s.skin.dom) :
    PositiveOrderJetBound (coarseDirs x) up x (coarseDirs x) := by
  rw [dirs]
  exact up_box (shape hx) x

theorem through_patch (hx : X.1.1 ∈ s.zone Valley) :
    PositiveOrderJetBound (D s X) Short.up X (ContinuationToEmission.patch (Short.up X)) := by
  rw [D, dirs]
  refine (Short.up_box (shape hx.1) X yBand.tile.zero_mem_cap s.flimsy.qBand.tile.zero_mem_cap
    physAxis.zero_mem_cap).mono (fun _ h => ?_)
  have c := patch_width (x := X.1.1) (far hx)
  obtain ⟨⟨⟨⟨⟨t, z⟩, a⟩, p⟩, y⟩, q⟩ := h
  exact ⟨⟨⟨⟨⟨t.trans c, z.trans c⟩, a⟩, p⟩, y⟩, qsmall q⟩

variable [Vacuum]
variable {f : Snap s} {w : Cord} {a : s.Atmosphere}

theorem Place.dry [Layout] (h : f.Place w a) : s.Dry (s.zone Valley) f.reel := by
  have d (x) (hx : x ∈ s.zone Valley) b i y (hy : y ∈ yBand.dom) q (hq : q ∈ qBand.dom) :
      f.reel.film.w b i ((x, y), q) = 0 ∧ f.reel.thread.wq b i ((x, y), q) = 0 := by
    have k : ((x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨hx.1, hy⟩, hq⟩
    rw [reel_w _ _ _ k, reel_wq _ _ _ k]
    exact h.layer.far _ _ _ (upQ_mem k) (far hx)
  exact ⟨fun x hx b i y hy q hq => (d x hx b i y hy q hq).1,
    fun x hx b i y hy q hq => (d x hx b i y hy q hq).2⟩

variable [Layout] [LayoutBounds]

abbrev fee (x) := cost 0.003 / tide x

-- Check all coarse layer rates pointwise (so the jet composition
-- and common-cylinder estimates can be shared).
structure Priced (t : s.Tale) (b : Block) (i : Strip) (X : Lane) : Prop where
  u : JetBound (D s X) ((t.film.u - s.cruise) b i) X (fee X.1.1)
  v : JetBound (D s X) (t.film.v b i) X (fee X.1.1)
  m : JetBound (D s X) (t.film.m b i) X ContinuationToEmission.loose
  wx : JetBound (D s X) (t.thread.wx b i) X ContinuationToEmission.loose
  wa : JetBound (D s X) (t.thread.wa b i) X ContinuationToEmission.loose
  k : JetBound (D s X) (t.thread.k b i) X ContinuationToEmission.loose

theorem priced (h : f.Place w a) (b i)
    (hX : X ∈ s.flimsy.qSlab.dom) (hx : X.1.1 ∈ s.zone Valley) : Priced f.reel b i X := by
  have c := through_patch hx
  have m : PositiveOrderJetBound (D s X) Short.axial X (steps EmissionCurve.neck) :=
    ((proj_axis hx.1).comp_fst (fun _ h => h.1)).comp_fst (fun _ h => h.1)
  have r := ((recip_jet _).comp m).ofReal
  have fje (j) := (h.rate.field j b i _ (upQ_mem hX)).comp c
  obtain ⟨u, v⟩ := h.rate.glide b i _ (upQ_mem hX)
  have small : ContinuationToEmission.loose / max ‖emissionTimescale‖ ‖Frame.t
    (Short.up X)‖ ≤ fee X.1.1 := by
    rw [max_comm]
    exact div_le_div_of_nonneg_right (by tfast) floor_pos.le
  have n := s.flimsy.qSlab.isOpen.eventually_mem hX
  refine {
    u := ?_
    v := ((v.comp c).mono small).congr (n.mono fun _ => f.reel_v b i)
    m := ((((jac_jet _).comp m).ofReal.mul (fje .m)).mono (one_mul _).le).congr
      (n.mono fun _ => f.reel_m b i)
    wx := ((r.mul (fje .wx)).mono (one_mul _).le).congr (n.mono fun _ => f.reel_wx b i)
    wa := (fje .wa).congr (n.mono fun _ => f.reel_wa b i)
    k := (fje .k).congr (n.mono fun _ => f.reel_k b i)
  }
  -- The metric defect times cruise velocity also fits this fee.
  have cru : JetBound (D s X) (fun y => (Itin.lab b i).v y.2) X ‖P‖ :=
    JetBound.comp (((Itin.lab b i).jet _ hX.2).mono
      (max_le (by tfast) ((Itin.lab b i).speed _ hX.2)))
      (lane_id.snd.mono fun _ h => le_trans (qsmall h) (show scalePowerNorm _ ≤ 1 by tfast))
  have cheap : scalePowerNorm (-0.65) * ‖P‖ ≤ fee X.1.1 :=
    le_trans (by tfast) (div_le_div_of_nonneg_left (by tfast) floor_pos (floor_le hx.1.1.1))
  refine (((r.mul (u.comp c)).add (((recip_diff _).comp m).ofReal.mul cru.ofReal)).mono
    (max_le ((one_mul _).trans_le small) cheap)).congr ?_
  filter_upwards [n] with y hy
  rw [Pi.sub_apply, Pi.sub_apply, TrigonometricField.sub_apply,
    reel_u _ _ _ hy, s.cruise_apply _ _ hy]
  rw [Itin.lab_v, map_sub, map_sub, map_one]
  change _ = _ * (f.c.field .u b i (Short.up y) - design b i y.2) + _
  simp only [cash]
  ring

theorem Place.valley [Mechanics] (h : f.Place w a) : s.ValleyRates f.reel := by
  have p x (hx : x ∈ s.zone Valley) b i y (hy : y ∈ yBand.dom) q (hq : q ∈ qBand.dom) :
      Priced f.reel b i ((x, y), q) := priced h b i ⟨⟨hx.1, hy⟩, hq⟩ hx
  have c : ContinuationToEmission.loose ≤ cost 10 := by tfast
  have d : ContinuationToEmission.loose ≤ cost 0.01 := by tfast
  exact {
    u x hx b i y hy q hq := (p x hx b i y hy q hq).u
    v x hx b i y hy q hq := (p x hx b i y hy q hq).v
    m x hx b i y hy q hq := (p x hx b i y hy q hq).m.mono c
    wx x hx b i y hy q hq := (p x hx b i y hy q hq).wx.mono d
    wa x hx b i y hy q hq := (p x hx b i y hy q hq).wa.mono d
    k x hx b i y hy q hq := (p x hx b i y hy q hq).k.mono c
    inner x hx := by
      have j := (Mechanics.rim_jet h.valid h.ask f.q .inner _ (up_mem hx.1)).2 (far hx)
      exact (rim_jet hx.1 ((lift_dir hx.1).mono (off hx)) (proj_axis hx.1) j).mono (by tfast)
  }

end Valley

/-! ## Steps completing the cylinder records -/

open ContinuationToEmission Schwarz

variable [Scale] {s : Segment}

variable [Vacuum] [Mechanics] [EmissionCurve] [Params] [EmissionCurve.Props] [FarApart]
open Segment

theorem disc {p : 𝓡 → Snap s} (d : RigSlice p)
    (v : ∀ z, ‖z‖ < 1 → (p z).c.Valid (p z).a) : Disc (fun z => (p z).reel) :=
  (out s).disc (Mechanics.disc s v d.1 d.2.1 d.2.2)

variable {f : Snap pre} {g : Snap s}

theorem coincide (vf : f.c.Valid f.a) (vg : g.c.Valid g.a)
    (h : Matches FocusingFixedPoint.seam f g) : SameStory s.overlap f.reel g.reel := by
  have sync := Mechanics.sync Overlap.openSet vf vg h.state h.base h.pot
  apply SameStory.of_all
  · intro j x hx b i y hy q hq
    have m : ((x, y), q) ∈ pre.flimsy.qSlab.dom := ⟨⟨(overlap_keep hx).1, hy⟩, hq⟩
    have n : ((x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨hx.1, hy⟩, hq⟩
    rw [reel_cell _ _ _ _ m, reel_cell _ _ _ _ n]
    exact congrArg _ (sync.cell j b i _ (upLane_mem m) (upLane_mem n) hx.2)
  · intro j x hx
    rw [reel_base _ _ (overlap_keep hx).1, reel_base _ _ hx.1]
    exact congrArg _ (sync.base j _ (up_mem (overlap_keep hx).1) (up_mem hx.1) hx.2)

variable [PagesTheory] [CollarLaw] [Inflator] [InflateAPI] [Layout]

theorem joined {w p} (a : f.Arrive w p) (vg : g.c.Valid g.a)
    (h : Matches FocusingFixedPoint.seam f g) :
    s.Seq (s.zone Core ∩ s.overlap) g.reel (p.old s) := by
  have k := coincide a.valid vg h
  have l := fld_storyEq_iff.mp a.seam
  have n := same_old p s
  have m {x} (hx : x ∈ s.zone Core ∩ s.overlap) : x ∈ zone pre inning :=
    ⟨⟨(overlap_keep hx.2).1, hx.1.2⟩, (overlap_keep hx.2).2⟩
  apply fld_storyEq_iff.mpr
  apply SameStory.of_all
  · intro j x hx b i y hy q hq
    rw [← k.cell j x hx.2 b i y hy q hq, l.cell j x (m hx) b i y hy q hq,
      n.cell j x hx.2 b i y hy q hq]
  · intro j x hx
    rw [← k.base j x hx.2, l.base j x (m hx), n.base j x hx.2]

end Snap

open ContinuationToEmission Schwarz

public theorem central [PagesTheory] : WStep
    (Spans Mechanics FarApart LayoutBounds EmissionCurve.Props
      CollarLaw InflateAPI)
    (Central : CentralOK) := by
  apply Filter.Eventually.of_forall
  intros
  let : Central := ⟨fun s c => (fresh c s).reel⟩
  have placed {c : Call} (hc : c.OK) (s) :
      (fresh c s).Place c.cord (centralAir c s) :=
    (Spans.span hc).elim fun _ h => h.place s
  refine ⟨inferInstance, ⟨?run, ?rig, ?view⟩⟩
  case view =>
    exact fun c s b i _ hx => (fresh c s).reads b i hx
  case rig =>
    exact fun s _ d h => Snap.disc (Spans.rig d h s) (fun z hz => (placed (h z hz) s).valid)
  case run =>
    intro c hc s
    obtain ⟨_, h⟩ := Spans.span hc
    have p := h.place s
    have m := p.mark
    obtain ⟨plays, touch⟩ := p.forward (h.live h.arrive.live s) m.real m.low
    refine ⟨m, ?_, p.dry, plays, touch, Snap.joined h.arrive p.valid (h.seam s), p.valley⟩
    intro b i x hx
    rw [show center s c = (fresh c s).reel from rfl, Snap.reel_k _ _ _ hx]
    exact p.layer.positive b i _ (Snap.upQ_mem hx)

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
