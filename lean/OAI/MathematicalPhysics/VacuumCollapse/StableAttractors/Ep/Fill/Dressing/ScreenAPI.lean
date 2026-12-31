module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Channel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Fair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.AtlasAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeFlights -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibrationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteeringAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlanBook -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorBalance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# X tape supply

Implementation of `Screen`. Result: `screen_supply`
at the bottom.

* Master field (through `echo`, including our definition `film` of the Screen).
* Plot eligibility (through `Player.outer`).
* Generation and uniqueness (through `Session.compare`).
* Prefix agreement and dispersion (through `run`).
* Stability along a plot; conclusion (`good`).

Master is the extended inner chart. We choose the uncut U Loom
up to a threshold in the first gate; then switch to the provided cylinder fields.
We first construct master and record compatibility with both charts and echoes.

For a plot of trial fields we verify eligibility for the
tube builder machinery, i.e. we show we have an outer Reed.
Composition estimates through the halo must be uniform
in plot parameters. Near the inlet we get actual germ
agreement with the incoming Loom, so read estimates
directly from its tapes (including at tiny depth); where
the evolving trial takes over we use cylinder chart estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Dominance Price Tactic.Generic VDom

-- begin internal

section
namespace Projection
open ER Ribbon Cyl Set Filter Topology

section
variable [Epoch]

/-- Standing hypotheses available ‘usually’. -/
class Crew : Prop extends Tide where
  tapes : TapeBook tuned
  plans (l : ℋ Kit.Lens) : Ev l.Ok → PlanBook tuned l
  inner : UncutBook tuned
  atlas : ∃ C : ℝ, Ev (Kit.Atlas C)
  steering : Steering
  retarded : Retarded
  per : Ev (∀ s, Periodic (stationX s).a Δ)
  aux : Ev (∀ s, EqOn (stationX s).a (pullAux (cross s) (stationX s.other).a) over)

end

theorem crew : Usually (Tide → Crew) := by
  generic e =>
    intro tideinst
    have tuned_unit : Ev (‖tuned‖ ≤ 1) := Ev.all tuned_norm
    exact ⟨(demand% tapeBook) _ tuned_unit, (demand% planBook) _ tuned_unit,
      (demand% uncutBook) _ tuned_unit, demand% Kit.atlas, demand% steering,
      @(demand% retarded), demand% stationX_periodic, demand% stationX_aux⟩

variable [Epoch]

section
omit [Epoch]
variable {φ ψ : VecF} {a b : AuxF} {x : X 4}

lemma pullAux_id (a : AuxF) : pullAux id a = a := by
  funext x
  rw [pullAux, pullCov_id, pullConn_id, pullVec_id, pullCov_id]
  funext i
  cases i <;> rfl

lemma pullAux_congr (hφ : φ =ᶠ[𝓝 x] ψ) (h : a (φ x) = b (φ x)) :
    pullAux φ a x = pullAux ψ b x := by
  unfold pullAux
  congr 1
  · exact pullCov_congr hφ (congrArg _ h)
  · exact pullConn_congr hφ (congrArg _ h)
  · exact pullVec_congr hφ (congrArg _ h)
  · exact pullCov_congr hφ (congrArg _ h)

lemma pullAux_comp (hψ : CAt 2 ψ (φ x)) (hφ : CAt 2 φ x)
    (hψ' : (jac ψ (φ x)).det ≠ 0) (hφ' : (jac φ x).det ≠ 0) (a : AuxF) :
    pullAux (ψ ∘ φ) a x = pullAux φ (pullAux ψ a) x := by
  have d := hψ.diff (by simp)
  have e := hφ.diff (by simp)
  rw [pullAux, pullConn_comp hψ hφ hψ' hφ', pullCov_comp d e,
    pullCov_comp d e, pullVec_comp d e]
  rfl

lemma cross_round (s : Side) (hx : rad x ∈ Ioo 0 1.5) (g : TenF) (a : AuxF) :
    pullTen (cross s) (pullTen (cross s.other) g) x = g x ∧
    pullAux (cross s) (pullAux (cross s.other) a) x = a x := by
  have hy : rad (cross s x) ∈ Ioo 0 1.5 := by
    rw [rad_cross hx]
    have h := hx.1
    have k := hx.2
    constructor <;> price only [h, k]
  have e : cross s.other ∘ cross s =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_rad.continuousAt (isOpen_Ioo.mem_nhds hx)] with y hy'
    exact cross_cross hy'
  have c := cross_cAt (s := s) (k := 2) hx.1
  have d := cross_cAt (s := s.other) (k := 2) hy.1
  constructor
  · rw [← pullTen_comp (d.diff (by simp)) (c.diff (by simp)),
      pullTen_congr e rfl, pullTen_id]
  · rw [← pullAux_comp d c (cross_det hy) (cross_det hx), pullAux_congr e rfl, pullAux_id]

end

section
variable [Cur]

def aux : AuxF :=
  fun x => if rad x ≤ 0.75 then (stationX .inner).a x
    else pullAux (cross .inner) (stationX .outer).a x

/-- The master field. Pose fixed, auxiliary field from station.
On the inner side the metric switches at inner gate 0.18;
on the outer side use the trial throughout (choices agree on
the overlap, where we are always after that switch). -/
def main (g : Duo) : Loom where
  G x := if rad x ≤ 0.75 then
      (if gate .inner x < 0.18 then (uLoomOn tuned).G x else g .inner x)
    else pullTen (cross .inner) (g .outer) x
  a := aux
  pose := (uLoomOn tuned).pose

/-- Data for the chart transition. -/
structure Ready : Prop where
  pass : ∃ A, Pass A
  overlap : EqOn (stationX .inner).a (pullAux (cross .inner) (stationX .outer).a) over
  stat : Cocycle Δ station.g

/-- Master fields represented by cylinder fields, on desired side of switch. -/
@[mk_iff]
structure ProjectionOn (g : Duo) (s : Side) (x : X 4) : Prop where
  metric : (main g).G x = pullTen (readCylinder s) (g s) x
  aux : aux x = pullAux (readCylinder s) (stationX s).a x
  base : baseMaster x = pullTen (readCylinder s) (station.g s) x

variable {x : X 4} {g : Duo} {T : ℝ}

lemma Ready.left (r : Ready) (hg : Cocycle T g)
    (hx : rad x ≤ 1) (he : 0.18 ≤ gate .inner x) : ProjectionOn g .inner x := by
  simp only [projectionOn_iff, readCylinder, pullTen_id, pullAux_id,
    main, aux, baseMaster, ite_eq_right he.not_gt]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i h
    have hy : x ∈ over := ⟨by price only [h], hx⟩
    exact ⟨(hg.overlap .inner hy).symm, (r.overlap hy).symm, (r.stat.overlap .inner hy).symm⟩

lemma Ready.right (r : Ready) (hg : Cocycle T g)
    (hx : 0.5 ≤ rad x) : ProjectionOn g .outer x := by
  simp only [projectionOn_iff, readCylinder, main, aux, baseMaster]
  split
  · rename_i h
    have hy : x ∈ over := ⟨hx, h.trans (by norm_num)⟩
    obtain ⟨_, p⟩ := r.pass
    have e : 0.18 ≤ gate .inner x := (p.overlap_far hy).le.trans' (by norm_num)
    rw [ite_eq_right e.not_gt]
    exact ⟨hg.overlap .inner hy, r.overlap hy, r.stat.overlap .inner hy⟩
  · exact ⟨rfl, rfl, rfl⟩

end

lemma ready [Crew] : Ev Ready := by
  obtain ⟨A, p⟩ := passes
  evt [p, Crew.aux, stat_cycle] with p a g
  exact ⟨⟨A, p⟩, a .inner, g⟩

lemma link [Crew] {T : ℋ ℝ} {w : Trial} (hw : TrialOK T w) (s : Side) :
    Ev (∀ x ∈ quay s, maps s x →
      w.g s x = pullTen (toMaster s) (main w.g).G x ∧
      (stationX s).a x = pullAux (toMaster s) (main w.g).a x) := by
  evt [ready, hw.cocycle] with r h
  intro x hx hm
  cases s with
  | inner =>
    simp only [toMaster, pullTen_id, pullAux_id]
    obtain ⟨m, a, -⟩ := r.left h hx.1 (hx.2.trans' (by norm_num))
    simp only [readCylinder, pullTen_id, pullAux_id] at m a
    exact ⟨m.symm, a.symm⟩
  | outer =>
    have hr : rad x ≤ 1 := hx
    have hy : 0.5 ≤ rad (cross .outer x) := by
      rw [rad_cross hm]
      price only [hr]
    have j := r.right h hy
    rw [toMaster, pullTen_congr (EventuallyEq.refl ..) j.metric,
      pullAux_congr (a := (main w.g).a) (EventuallyEq.refl ..) j.aux]
    have k := cross_round .outer hm (w.g .outer) (stationX .outer).a
    exact ⟨k.1.symm, k.2.symm⟩

/-! ## Echoes -/

lemma aux_period [Cur] (hp : ∀ s, Periodic (stationX s).a Δ) :
    Periodic aux Δ := by
  have e : shift (-Δ) (stationX .outer).a = (stationX .outer).a := funext (hp .outer).neg
  have h := shift_pullAux (cross_tick .inner Δ) (stationX .outer).a
  rw [e] at h
  intro x
  rw [aux, aux, rad_add, hp .inner x]
  split
  · rfl
  · exact congrFun h x

lemma centers [Crew] {T : ℋ ℝ} {w : Trial} (hw : TrialOK T w) :
    Ev (∀ j k : ℤ, j * Δ = k * T →
      Function.Periodic (main w.g).center (j * Δ)) := by
  obtain ⟨_, p⟩ := passes
  evt [hw.cocycle, p, Crew.per, Crew.tapes.part.per_lab, Crew.inner.raw.maps.periodic]
    with h p a m b
  intro j k e c
  have off : X.cons (c+j*Δ) 0 = X.cons c 0 + X.cons (j*Δ) (0 : X 3) := by
    rw [← X.cons_add, add_zero]
  unfold Loom.center
  congr 1
  · have gate_p : Periodic (gate .inner) Δ := (p.start .inner).time
    change Periodic (uLoomOn tuned).G Δ at m
    have cross_p := cross_periodic (s := .inner) (h.periodic .outer)
    funext x
    simp only [main]
    rw [off, ← add_assoc, rad_add, gate_p.int_mul j, m.int_mul j,
      e, (h.periodic .inner).int_mul k, cross_p.int_mul k]
  · funext x
    rw [off, ← add_assoc]
    exact (aux_period a).int_mul _ _
  · funext x
    rw [← add_assoc]
    exact congrArg Prod.fst (b.int_mul _ _)

/-! ## Plotted and selected tapes -/

section
variable {n : ℕ} (P : HostPlot n)

def reed (p : ℋ (X n)) : Reed n where
  L q := main (P.g q)
  p := p
  R := H.val ^ P.slope
  pc _ := P.pc

def test (l : ℋ Kit.Lens) := (reed P 0).test (xRail l)

def tapes [Cur] (l : Kit.Lens) : X n → Tube :=
  fun q => (xRail l).build (main (P.g q)) (uSeedOn tuned l)

def fields [Cur] (l : Kit.Lens) : X n → Fields :=
  let c := (xRail l).c
  selector K (X n) c.s (H.val ^ P.slope) c.hi (Shutter.T c.s.r c.s.ℓ) (fun _ => P.pc)
    P.domain (tapes P l) (fun _ => uIncOn tuned l)

end

/-- Take the zero-parameter selections to define the output Screen. -/
def film : Screen where
  loom w := main w.g
  fields w := fun l => fields (solo w) l 0

lemma echo [Crew] {T : ℋ ℝ} {w : Trial} (hw : TrialOK T w) :
    Ev (∀ j k : ℤ, j * Δ = k * T → ∀ l : Kit.Lens, l.Ok →
      film.tape w (l.shift j) = film.tape w l ∧
      film.fields w (l.shift j) = film.fields w l) := by
  obtain ⟨_, a⟩ := Crew.atlas
  evt [a, Tide.shop.echo, Crew.tapes.echo, centers hw] with a c t h
  intro j k e l ok
  have ec : (xRail (l.shift j)).c.center = (xRail l).c.center + j * Δ := by
    change (l.shift j).leg.t = _
    rw [(a.lens_echo ok j).leg]
    rfl
  have es : (xRail (l.shift j)).c.s = (xRail l).c.s := rfl
  have em : (xRail (l.shift j)).mast = (xRail l).mast := (c l ok j).1
  have eh : (xRail (l.shift j)).c.hi = (xRail l).c.hi := (c l ok j).2.2.2
  have et : tapes (solo w) (l.shift j) = tapes (solo w) l := by
    funext q
    simp only [tapes, solo, Rail.build]
    rw [es, em, eh, ec, h j k e, (t l ok j).1]
  refine ⟨congrFun et 0, ?_⟩
  simp only [film, fields]
  rw [es, eh, et, (t l ok j).2.1]

open Gauge

/-! ## Chart estimates -/

section
omit [Epoch]

lemma aux_pull_sym {φ : ℋ VecF} {x : ℋ (X 4)} {a : ℋ AuxF}
    (hd : ordinary.Drift ⊤ φ x 1 1)
    (hi : ordinary.Sym ⊤ (fun y => (jac φ y).inv) x 1 1)
    (ha : ordinary.Sym ⊤ a (φ x) 1 1) :
    ordinary.Sym ⊤ (pullAux φ a) x 1 1 := by
  have j := hd.along_jac (l := ⊤) le_top
  have h := ha.comp hd.fits_one
  have pr (f : Fin 4 → IdA) : ordinary.Sym ⊤ (fun y i => a (φ y) (f i)) x 1 1 :=
    .pi fun _ => h.apply _
  have co (k : Fin 4) : ordinary.Sym ⊤ (fun y => pullConn φ (Raw.conn ∘ a) y k) x 1 1 := by
    unfold pullConn
    refine Sym.along_pack (.pi fun u => .pi fun v => .sum _ fun i _ => ?_)
    have t : ordinary.Sym ⊤ (fun y => (Raw.conn ∘ a) (φ y) i) x 1 1 :=
      .pi fun _ => h.apply _
    have b := ((t.along_unpack.pull j).apply u).apply v
    have c := ((hd.pd v (l := ⊤) le_top).pd u (l := ⊤) le_top).apply i
    exact (((hi.apply k).apply i).mul (b.add (c.mono (by dominance only)))).mono (by dominance only)
  refine .pi fun i => ?_
  cases i with
  | z i => exact ((j.tp.mv (pr .z)).apply i).mono (by dominance only)
  | b i => exact ((j.tp.mv (pr .b)).apply i).mono (by dominance only)
  | T i => exact ((hi.mv (pr .T)).apply i).mono (by dominance only)
  | conn k ij => exact (co k).apply ij

/-- Region where a particular chart field pays the estimates. -/
def Reach : Side → X 4 → Prop
  | .inner, x => rad x < 1
  | .outer, x => 0.5 < rad x ∧ rad x ≤ 1.4

lemma Reach.lt {s : Side} {x : X 4} (h : Reach s x) :
    rad (readCylinder s x) < 1 := by
  cases s
  · exact h
  change rad (cross .inner x) < 1
  rw [rad_cross ⟨h.1.trans' (by norm_num), lt_of_le_of_lt h.2 (by norm_num)⟩]
  price only [h.1]

lemma Reach.smooth {s : Side} {x : X 4} (h : Reach s x) :
    CAt ⊤ (readCylinder s) x := by
  cases s
  · exact contDiffAt_id
  · exact cross_cAt (h.1.trans' (by norm_num))

lemma reach_drift {s : Side} {x : ℋ (X 4)} {g : Gauge} (h : Ev (Reach s x)) :
    g.Drift ⊤ (readCylinder s) x 1 1 := by
  cases s
  · exact Drift.id
  · exact Fixed.cross_drift .inner (by norm_num) (h.mono fun h => ⟨h.1.le, h.2⟩)

lemma reach_aux {s : Side} {x : ℋ (X 4)} {a : ℋ AuxF} (h : Ev (Reach s x))
    (ha : ordinary.Sym ⊤ a (readCylinder s x) 1 1) :
    ordinary.Sym ⊤ (pullAux (readCylinder s) a) x 1 1 := by
  cases s with
  | inner => simpa only [readCylinder, pullAux_id]
  | outer =>
    refine aux_pull_sym (reach_drift h) ?_ ha
    have hp : Ev (rad x ∈ Ioo 0 1.5) := h.mono fun h =>
      ⟨h.1.trans' (by norm_num), lt_of_le_of_lt h.2 (by norm_num)⟩
    have hy : Ev (rad (readCylinder .outer x) ∈ Icc 0.1 1) := by
      evt [h, hp]
      refine ⟨?_, h.lt.le⟩
      rw [readCylinder, rad_cross hp]
      price only [h.2]
    refine (((Fixed.cross_drift .outer (k := ⊤) (by norm_num) hy).along_jac le_top).comp
      (reach_drift h).fits_one).congr ?_
    evt [hp]
    filter_upwards [continuous_rad.continuousAt (isOpen_Ioo.mem_nhds hp)] with y hy
    exact cross_inv hy
end

lemma reach_potential [Bed] {n : ℕ} {P : HostPlot n} {p : ℋ (X n)}
    {s : Side} {x : ℋ (X 4)} (h : Ev (Reach s x))
    (e : Ev (aux =ᶠ[𝓝 x] pullAux (readCylinder s) (stationX s).a)) :
    (reed P p).LocalPotential x := by
  unfold Reed.LocalPotential
  evt [Bed.good, h, e] with g h e
  have snd : ContinuousAt Prod.snd (p, x) := continuousAt_snd
  suffices hy : ∀ᶠ y in 𝓝 x, Reed.PotentialAt aux y from
    (snd.eventually hy :)
  -- In these local coordinates the covector is a gradient.
  have c := h.smooth.lower (l := 4) le_top
  have a := ((g.smooth s).ell _ h.lt.le).lower (l := 4) (by simp)
  have eq : (fun y => Raw.z (aux y)) =ᶠ[𝓝 x] grad4 ((station.par s).ell ∘ readCylinder s) := by
    filter_upwards [e, c.eventually (by simp), c.continuousAt.eventually (a.eventually (by simp))]
      with y ey cy ay
    rw [ey, pull_cov_grad (cy.differentiableAt (by simp)) (ay.differentiableAt (by simp))]
    rfl
  filter_upwards [eq.eventuallyEq_nhds, (a.comp x c).eventually (by simp)] with y ey cy
  exact ⟨_, cy, ey⟩

section
omit [Epoch]
lemma joint_pull {n : ℕ} {G : Gauge} {p : ℋ (X n)} {x : ℋ (X 4)} {φ : ℋ VecF}
    {f : ℋ (X n → TenF)} {R : ℋ ℝ} {c : ℋ (X n)}
    (d : G.Drift ⊤ φ x 1 1) (one : G.Dom (1 : ℋ ℝ) R)
    (joint : G.Sym ⊤ (Function.uncurry f) (p, φ x) (Sum.elim c fun _ => R) 1) :
    G.Sym ⊤ (fun z : X n × X 4 => pullTen φ (f z.1) z.2) (p, x)
      (Sum.elim c fun _ => R) 1 := by
  have h : G.Fits ⊤ φ x (fun _ => R) (fun _ => R) := by
    refine ⟨d.uc, fun w j hw k _ => ?_⟩
    obtain -|⟨i, v⟩ := w
    · exact (hw rfl).elim
    have he := d.fits_one.bound (i :: v) j hw k
    simp only [Axes.coord_pi, one_mul, List.map_cons, Pi.one_apply, List.prod_cons,
      List.map_const', List.prod_replicate] at he ⊢
    dominance only [he, one]
  have j : G.Sym ⊤ (jac φ ∘ Prod.snd) (p, x) (Sum.elim c fun _ => R) 1 :=
    ((d.along_jac le_top).cost fun _ => one).comp (f := Prod.snd) (x := (p, x)) Fits.snd_proj
  have u : G.Fits ⊤ (fun z : X n × X 4 => (z.1, φ z.2)) (p, x)
      (Sum.elim c fun _ => R) (Sum.elim c fun _ => R) :=
    Fits.fst_proj.prodMk (h.comp (x := (p, x)) (f := Prod.snd) Fits.snd_proj)
  have b := joint.comp (x := (p, x)) (f := fun z => (z.1, φ z.2)) u
  have k := (b.along_unpack.pull j).along_pack
  exact k.mono (by dominance only)
end

lemma hk {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
    {x : ℋ E} {f : ℋ (E → F)} {c : ℋ (ι → ℝ)} {w : ℋ ℝ} {m : Mask ι} {k : ℕ∞}
    (h : H.g.Sym k f x c w m) : K.g.Sym k f x c w m :=
  ⟨h.uc, fun v hv hm => by dominance only [h.bound v hv hm]⟩

/-- A plot at a base point. -/
structure Player {n : ℕ} (T : ℋ ℝ) (P : HostPlot n) (p : ℋ (X n)) : Prop where
  book : Booked T P
  here : Ev (p ∈ P.domain)

namespace Player
variable {n : ℕ} {T : ℋ ℝ} {P : HostPlot n} {p : ℋ (X n)} (h : Player T P p)
include h

lemma ok : TrialOK T (P.trial p) := h.book.here p h.here

lemma cost : K.g.Dom (1 : ℋ ℝ) (reed P p).R := by
  have hs : 0 < P.slope := h.ok.slope_pos
  change K.g.Dom (1 : ℋ ℝ) (H.val ^ P.slope)
  dominance only [hs]

variable [Crew] {x : ℋ (X 4)}

/-- Chart to use after the switch: representation of all the fields
on a joint germ, with affordable transition geometry (`Reach`). -/
lemma panel (hx : Ev (rad x ≤ 1.4)) (he : Ev (0.18 < gate .inner x)) :
    ∃ s : Side, Ev (Reach s x ∧ ∀ᶠ y in 𝓝 x, ∀ q, ProjectionOn (P.g q) s y) := by
  by_cases hr : Ev (rad x < 1)
  · refine ⟨.inner, ?_⟩
    evt [hr, he, ready, h.book.anchors] with hr he r a
    obtain ⟨_, j⟩ := r.pass
    refine ⟨hr, ?_⟩
    filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hr),
      (j.gate_cont _).continuousAt.eventually (le_mem_nhds he)] with y ry ey q
    exact r.left (a q).1 ry ey
  · refine ⟨.outer, ?_⟩
    evt [Ev.not_iff.mpr hr, hx, ready, h.book.anchors] with hr' hx r a
    have i : 0.5 < rad x := by price only [hr']
    refine ⟨⟨i, hx⟩, ?_⟩
    filter_upwards [continuous_rad.continuousAt.eventually (le_mem_nhds i)] with y ry q
    exact r.right (a q).1 ry

lemma late_sail [Ladder] (hx : Ev (rad x ≤ 1.4)) (he : Ev (0.18 < gate .inner x)) :
    (reed P p).Sail x := by
  obtain ⟨s, pe⟩ := h.panel hx he
  obtain ⟨r, e⟩ := Ev.and_iff.mp pe
  have t : Ev (readCylinder s x ∈ tube 1) := r.mono fun r => r.lt.le
  have d := reach_drift (g := K.g) r
  have ae : Ev (aux =ᶠ[𝓝 x] pullAux (readCylinder s) (stationX s).a) :=
    e.mono fun e => e.mono fun _ j => (j p).aux
  have a : ordinary.Sym ⊤ aux x 1 1 := by
    have := Bed.bounds
    exact (reach_aux (a := (stationX s).a) r (StationBounds.aux s _ t)).congr ae
  constructor
  · have low : K.g.Sym 300 (P.g p s - station.g s) (readCylinder s x)
        1 (salt ^ (0.01 : ℝ)) := by
      refine ((hk (h.ok.near s _ t)).lower (by norm_num)).mono ?_
      change K.g.Dom (1 * H.val ^ (-0.039 : ℝ)) _
      unfold salt
      dominance only
    refine (low.along_pull d le_top).congr ?_
    evt [e]
    filter_upwards [e] with y j
    change (main (P.g p)).G y - baseMaster y = _
    rw [pullTen_sub, (j p).metric, (j p).base]
    rfl
  · have k := joint_pull (f := fun q => P.g q s) d h.cost
      (hk (h.book.joint p h.here s _))
    unfold Reed.J
    refine (k.mask le_top).congr ?_
    evt [e]
    filter_upwards [continuousAt_snd.eventually e] with z j
    exact (j z.1).metric
  · exact a.lower le_top
  · exact (a.of_ordinary.cost fun _ => h.cost).comp (x := (p, x)) (f := Prod.snd) Fits.snd_proj
  · exact reach_potential r ae

end Player

/-! ## Gate-switch coherence -/

variable [Crew] {l : ℋ Kit.Lens} {t : ℋ ℝ} {x : ℋ (X 4)}

/-- Master Loom fields agree on a neighborhood whenever the two
trials are still indistinguishable through the gate. -/
lemma switch_late {s : Side} {a : ℋ ℝ}
    (hx : Halo l t x) (he : Ev (gate s x < a)) (ha : Ev (a ≤ 40)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ g g' : Duo, Late s a (g' - g) →
      (main g).G y = (main g').G y ∧ (main g).a y = (main g').a y) := by
  obtain ⟨_, p⟩ := passes
  evt [p, hx.compact, he, ha] with p cx he ha
  have hr := p.entry_inner s cx (he.le.trans ha)
  have r : rad x < 0.75 := lt_of_le_of_lt hr (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds r),
    (p.gate_cont _).continuousAt.eventually (gt_mem_nhds he)] with y ry ey g g' h
  have eq : g' .inner y = g .inner y := sub_eq_zero.mp (h y (ry.trans (by norm_num)) ey)
  simp only [main, ite_eq_left ry, eq, and_self]

lemma nimble (t : ℋ ℝ) : Nimble (uLoomOn tuned) t := by
  have h := (Crew.inner.raw.maps.close t).val
  simp only [Pi.sub_apply] at h
  have f : Fleck (uframeOn tuned t) (station.frame t) := by
    apply Fleck.of_not_lo
    dominance only [h]
  exact f.fst

section
variable [Ladder]

/-- Initial trial agrees with the uncut host on a prefix of the
halo, including all points at the switching boundary. -/
lemma stitched (hx : Halo l t x) (he : Ev (gate .inner x ≤ 32)) :
    Ev (∀ᶠ y in 𝓝 x, (uLoomOn tuned).G y = (main rootPair).G y ∧
                      (uLoomOn tuned).a y = aux y) := by
  obtain ⟨_, p⟩ := passes
  have r : Ev (rad x < 0.75) := by
    evt [p, hx.compact, he] with p hx' he
    exact (p.inlet_far hx' (he.trans (by norm_num))).trans (by norm_num)
  by_cases e : Ev (gate .inner x < 0.18)
  · evt [p, e, r]
    filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds r),
      (p.gate_cont _).continuousAt.eventually (gt_mem_nhds e)] with y ry ey
    simp only [main, aux, ite_eq_left ry, ite_eq_left ey]
    exact ⟨trivial, rfl⟩
  have ge : Ev (0.18 ≤ gate .inner x) := (Ev.not_iff.mpr e).mono fun h => not_lt.mp h
  have ht : Ev (0 ≤ t) := by
    by_contra h
    have k := hx.early ((Ev.not_iff.mpr h).mono fun h => (not_le.mp h).le) .inner
    apply Ev.const_iff.mp
    evt [k, ge]
    price only [k, ge]
  have fit := hx.warm_fit he (hx.toTick.warm ht) (nimble _)
  have cuff' : Ev (x ∈ cuff) := by
    evt [r, he, ge]
    exact ⟨r.le.trans (by norm_num), ge.trans' (by norm_num), he⟩
  evt [root_foot.collar.fit cuff' fit, r] with eq r
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds r), eq] with y ry eq
  simp only [main, aux, ite_eq_left ry, eq, ite_self]
  exact ⟨trivial, rfl⟩

lemma initial {a : ℋ ℝ} (hx : Halo l t x) (he : Ev (gate .inner x < a)) (ha : Ev (a ≤ 32)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ g : Duo, Late .inner a (g - rootPair) →
      (uLoomOn tuned).G y = (main g).G y ∧ (uLoomOn tuned).a y = (main g).a y) := by
  have j := stitched hx (by evt [he, ha]; exact he.le.trans ha)
  have k := switch_late hx he (ha.mono fun h => h.trans (by norm_num))
  evt [j, k]
  filter_upwards [j, k] with y jy ky g hg
  exact ⟨jy.1.trans (ky _ _ hg).1, jy.2⟩
end

/-! ## Through the cusp -/

abbrev old : Reed 0 := ⟨fun _ => uLoomOn tuned, 0, RI, 1⟩

lemma inner {l : ℋ Kit.Lens} (hl : Ev l.Ok) : old.Inner (rail l) :=
  Crew.tapes.full.inner hl

open Wedge

section
omit [Epoch] [Crew]

lemma widen {r R u d : ℝ} (b : Rates) (hr : 0 ≤ r) (h : r ≤ R) (hd : 0 < d) (i : Fin 4) :
    |twoCap b d r u i| ≤ |twoCap b d R u i| := by
  unfold twoCap
  induction i using Fin.cases with
  | zero => simp only [X.cons_zero]; price only [hr, h]
  | succ j =>
    rw [X.cons_succ, X.cons_succ]
    induction j using Fin.cases with
    | zero => simp only [X.cons_zero]; price only [hr, h]
    | succ k =>
      rw [X.cons_succ, X.cons_succ]
      have p : 0 < tVec b d k := Real.rpow_pos_of_pos hd _
      price only [p, hr, h]

/-- View a parametric estimate with no parameters in a new family,
constant in parameters but with widened costs. -/
lemma replot {n : ℕ} {p : ℋ (X n)} {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 0 × E → F)} {y : ℋ E} {c d : ℋ (ι → ℝ)} {q : ℋ (X n)} {w : ℋ ℝ}
    (h : K.g.Sym ⊤ f (0, y) (Sum.elim 1 c) w Mask.simple.left)
    (hc : ∀ i, K.g.Dom (c i) (d i)) :
    K.g.Sym ⊤ (fun z => f (0, z.2)) (p, y) (Sum.elim q d) w Mask.simple.left :=
  (h.onFiber.cost hc).comp (x := (p, y)) (f := Prod.snd) Fits.snd_proj

end

lemma chart_cont : Ev (ContinuousAt (uLoomOn tuned).chart x) := by
  have k := (Crew.inner.raw.maps.high_chart x).uc 0 le_top
  evt [k]
  simpa only [Pi.sub_apply, sub_add_cancel] using! k.continuousAt.add
    (continuousAt_id (x := x))

lemma small (hx : Halo l t x) (he : Ev (gate .inner x < 1)) : Ev (rad x < 0.5) := by
  obtain ⟨_, r⟩ := passes
  evt [r, hx.compact, he] with r cx he
  exact r.inlet_far cx (he.le.trans (by norm_num))

omit [Crew] in
lemma ri_pos : Ev (0 ≤ RI) := Ev.all (Real.rpow_nonneg (zero_le_one.trans H.one_lt.le) _)

namespace Player
variable {n : ℕ} {T : ℋ ℝ} {P : HostPlot n} {p : ℋ (X n)}
    (h : Player T P p)

include h

section
variable [Ladder]
omit [Crew]

lemma valid : (reed P p).Valid :=
  ⟨h.book.count, h.ok.slope_reed, fun _ =>
    ⟨⟨h.book.pos.mono fun i _ => i, fun _ => Dom.refl⟩, fun _ => Dom.refl⟩⟩

lemma bump : K.g.Dom RI (reed P p).R := by
  dominance only [h.valid.cap.mono fun h => h.1]

lemma pose (g : old.Pose t) : (reed P p).Pose t :=
  replot g (fun _ => h.bump)

end

omit h in
lemma fixed (hr : Ev (rad x < 0.5)) : (reed P p).Fixed x := by
  have e : Ev (aux =ᶠ[𝓝 x] baseLoom.a) := by
    evt [hr]
    filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hr)] with y ry
    rw [aux, ite_eq_left (ry.trans (by norm_num))]
    rfl
  refine ⟨?_, e, ?_⟩
  · unfold Reed.J
    refine Sym.zero.congr ?_
    evt [e]
    filter_upwards [continuousAt_snd.eventually e] with z ez
    exact sub_eq_zero.mpr ez
  · have r : Ev (Reach .inner x) := hr.mono fun hr => hr.trans (by norm_num)
    refine reach_potential r ?_
    simpa only [readCylinder, pullAux_id] using! e

variable [Ladder]

lemma aligned {y : ℋ (X 4)} (hx : Halo l t x) (he : Ev (gate .inner x < 1))
    (e : Ev ((uLoomOn tuned).chart y = x)) :
    Ev (∀ᶠ z in 𝓝 y, ∀ q,
      ((reed P p).L q).aligned z = (uLoomOn tuned).aligned z) := by
  evt [e, chart_cont (x := y), initial hx he (Ev.all (by norm_num)), h.book.anchors] with e c i a
  rw [← e] at i
  filter_upwards [c.eventually i] with z iz q
  exact (iz _ (a q).2).1.symm

lemma warm (hx : Halo l t x) (he : Ev (gate .inner x < 1))
    (hw : old.Warm x) : (reed P p).Warm x := by
  refine ⟨h.pose hw.pose, fixed (small hx he), ?_⟩
  unfold Reed.J
  refine (replot hw.metric (fun _ => h.bump)).congr ?_
  have e : Ev ((uLoomOn tuned).chart ((uLoomOn tuned).back x) = x) :=
    Crew.inner.raw.maps.right.mono fun k => k x
  evt [h.aligned hx he e] with a
  filter_upwards [continuousAt_snd.eventually a] with z az
  exact congrArg (· - _) (az z.1)

lemma cold {y : ℋ (X 4)}
    (hx : Halo l t ((uLoomOn tuned).chart ((rail l).toAligned y)))
    (he : Ev (gate .inner ((uLoomOn tuned).chart ((rail l).toAligned y)) < 1))
    (hw : old.Cold (rail l) y) : (reed P p).Cold (xRail l) y := by
  refine ⟨h.pose hw.pose, fixed (small hx he), ?_⟩
  obtain ⟨B, b, j, s⟩ := hw.seam
  refine ⟨fun _ => B 0, ?_, fun z hz => replot (j z hz) (fun _ => h.bump), ?_⟩
  · evt [b]
    have c : ContinuousAt (fun z => ((0 : X 0), z.2)) (p, y 0) :=
      continuousAt_const.prodMk continuousAt_snd
    exact c.eventually b
  · refine (replot s ?_).congr ?_
    · intro i
      apply Dom.of_le
      evt [ri_pos, h.valid.cap] with r cap
      exact widen _ r cap.1 (depth_pos ..) i
    · evt [h.aligned hx he (Ev.all rfl)] with a
      have c : ContinuousAt (rail l).toAligned y := (com_reg _ _ _ _).continuousAt
      filter_upwards [continuousAt_snd.eventually (c.eventually a)] with z az
      exact congrArg (fun v => v - _ - _) (az z.1)

lemma reads (ok : Ev l.Ok) (ht : Ev (t ∈ Icc (xRail l).c.s.lo 0)) :
    (reed P p).Reads (xRail l) t := by
  have inner_span : Ev (t ∈ Icc (rail l).c.s.lo (rail l).c.hi) := by
    obtain ⟨_, _, _, g⟩ := Dressing.book ok
    evt [ht, g]
    exact ⟨ht.1, ht.2.trans g.hi.le⟩
  have i := (inner ok).reads t inner_span
  have tick := tick_of_inner ok inner_span
  have e {z : ℋ (X 4)} (hz : Halo l t z) : Ev (gate .inner z < 1) :=
    (hz.early (ht.mono fun h => h.2) _).mono fun h => h.trans (by norm_num)
  constructor
  · intro frost y hy
    have j := (Tide.shop.per ok).halo.cold inner_span frost hy (nimble _)
    exact h.cold ⟨tick, j.1.near⟩ (e ⟨tick, j.1.near⟩) (i.1 frost y hy)
  · intro w y hy
    exact h.warm ⟨tick, hy⟩ (e ⟨tick, hy⟩) (i.2 w y hy)

omit h [Ladder] in
lemma dry (hx : Halo l t x) (w : ¬ Frost (xRail l) t)
    (he : Ev (gate .inner x < 1)) : Rail.Dry x := by
  have fit := hx.warm_fit (L := baseLoom) (he.mono fun h => h.le.trans (by norm_num))
    w (Fleck.refl _)
  exact ⟨(small hx he).mono (fun h => h.le.trans (by norm_num)),
    fit.aligned.mono (fun h => (interior_subset h).1), by
      change K.g.Dom (1 : ℋ ℝ) ‖(drum 100).rel (baseLoom.back x)‖
      dominance only [fit.warm w]⟩

lemma sail (hx : Halo l t x) (ht : Ev (0 ≤ t)) : (reed P p).Sail x := by
  by_cases he : Ev (0.18 < gate .inner x)
  · exact h.late_sail hx.compact he
  have en : Ev (gate .inner x ≤ 0.18) := (Ev.not_iff.mpr he).mono fun h => not_lt.mp h
  have e : Ev (gate .inner x < 1) := en.mono fun h => lt_of_le_of_lt h (by norm_num)
  have span : Ev (t ∈ Icc (rail l).c.s.lo (rail l).c.hi) :=
    Ev.and_iff.mpr ⟨hx.span.mono fun k => k.1,
      (hx.inner_room (e.mono fun h => h.le.trans (by norm_num))).le⟩
  have w := hx.toTick.warm ht
  have k := h.warm hx e (((inner hx.ok).reads t span).2 w x hx.near)
  have := Crew.steering
  refine k.sail h.valid (fun y f => dry ⟨hx.toTick, f.trans hx.near⟩ w ?_)
  vdom [en, (fleck_gate .inner f).not_lo]

lemma outer (ok : Ev l.Ok) : (reed P p).Outer (xRail l) := by
  refine ⟨h.valid, Ev.all (fun _ => rfl), fun _ => h.reads ok, ?_⟩
  intro t ht x hx
  refine h.sail ⟨⟨ok, ?_⟩, hx⟩ (ht.mono fun ht => ht.1)
  evt [ht, (zero_tick ok).span] with ht z
  exact ⟨z.1.trans ht.1, ht.2⟩

end Player
end Projection
end

/-!
## Solving on the plots; remaining steps

Use the eligibility (Outer) results to generate tapes at each trial.
Compare them through gate cuts, where the master germ agreement gives
exact retarded agreement on the two tube geometries. We clip both sides
to the cut and restrict the graphs to common prices and geometry;
graph uniqueness then gives field agreement up to negligible errors
at queried points.

Comparison against the initial (U) construction also transfers the
incoming datum as prescribed by the annular data. This pays dispersion.

Finally, along a short segment between two trials we compare fields
at fixed tape coordinates. The segment plot solutions are not literally
the chosen solutions even at the endpoints; we apply graph uniqueness
again to reconcile.
-/

section
namespace Projection
open ER Ribbon Cyl Set Filter Topology

variable [Epoch]

open Dressing.Screen (Match Ticket)

variable {l : ℋ Kit.Lens}

section
variable {n m : ℕ} {U : Test (Fin n)} {V : Test (Fin m)} {p : ℋ (X n)}

omit [Epoch] in
lemma restrict
    (hK : U.K = V.K) (hs : Ev (U.s = V.s)) (ht : Ev (U.taper = V.taper))
    (h : Ev (V.hi ≤ U.hi)) (r : U.K.g.Dom U.R V.R) :
    U.Slice V (fun _ : X m => p) (fun _ => none) := by
  refine ⟨hK, hs, h, r, ?_, by simp, ?_, by simp⟩
  · intro u
    apply Gauge.Dom.of_le
    evt [ht]
    simp [ht]
  · exact Ev.all ⟨0, by simp⟩
end

abbrev seed {n : ℕ} (l : ℋ Kit.Lens) : ℋ (X n → Seed) :=
  fun _ => uSeedOn tuned l

abbrev inc {n : ℕ} (l : ℋ Kit.Lens) : ℋ (X n → Incoming) :=
  fun _ => uIncOn tuned l

variable [Crew]

lemma oldbuild (ok : Ev l.Ok) : old.Builds l (rail l) (seed l) :=
  ⟨ok, .inl ⟨rfl, inner ok⟩, Crew.tapes.full.seed ok⟩

lemma oldprod (ok : Ev l.Ok) : old.Product (rail l) (seed l) :=
  (Tide.shop.inner ok (inner ok) (oldbuild ok).loaded).toProduct

namespace Player
variable [Ladder] {n : ℕ} {T : ℋ ℝ} {P : HostPlot n} {p : ℋ (X n)}
    (h : Player T P p) (ok : Ev l.Ok)
include h ok

lemma builds : (reed P p).Builds l (xRail l) (seed l) :=
  ⟨ok, .inr ⟨rfl, h.outer ok⟩,
    Reed.loaded_const (seed_bump (oldbuild ok).loaded.base h.bump).2⟩

lemma product : (reed P p).Product (xRail l) (seed l) :=
  Tide.shop.outer ok (h.outer ok) (h.builds ok).loaded

lemma incoming : (test P l).IncomingOK p (inc l) := by
  have g : (old.test (rail l)).IncomingOK old.p (inc l) := Crew.tapes.full.inc ok
  have k : ((reed P p).test (rail l)).IncomingOK p (inc l) :=
    g.slice (oldprod ok).test (Tide.shop.test ok h.valid).1
      (restrict (p := old.p) rfl (Ev.all rfl) (Ev.all rfl) (Ev.all le_rfl) h.bump)
      (Ev.all rfl)
  exact ⟨k.a, k.b, k.minus⟩

lemma graph : (test P l).Graph p (tapes P l) (inc l) (fields P l) := by
  refine Test.graph_selector (T := test P l) (h.product ok).test ?_ h.here
  intro q hq
  have k : Player T P q := ⟨h.book, hq⟩
  exact ⟨(k.product ok).geometry, k.incoming ok⟩

lemma fair {x : ℋ (X 4)} (hx : Ticket l x) : Fair (test P l) x :=
  hx.fair (Ev.all rfl) h.valid.cap (h.product ok).test

end Player

lemma solo_player [Ladder] {T : ℋ ℝ} {w : Trial} (hw : TrialOK T w) : Player T (solo w) 0 :=
  ⟨solo_booked hw, Ev.all trivial⟩

/-! ## Clipping to common prices -/

/-- Test used to restrict any tapes to a common prefix:
zero parameters, maximal budget and high endpoint supplied. -/
def clip (l : ℋ Kit.Lens) (t : ℋ ℝ) : Test (Fin 0) :=
  { old.test (rail l) with R := RX, hi := t }

structure Window (l : ℋ Kit.Lens) (t : ℋ ℝ) : Prop extends Tick l t where
  gap : Gap 0 t

variable {t : ℋ ℝ}

lemma cut_window {s : Side} {a : ℋ ℝ} (c : Cut s l a t) : Window l t :=
  ⟨c.toTick, c.positive⟩

lemma top_window (ok : Ev l.Ok) : Window l (xAlbum l).hi := by
  obtain ⟨_, c⟩ := exists_cut .inner ok (a := 1) (Ev.all (by norm_num))
  exact ⟨last_tick ok, c.positive.trans c.room⟩

omit [Crew] in
lemma Window.waist (h : Window l t) : InTime (xAlbum l).s t 0 := by
  refine ⟨0, Ev.and_iff.mpr ⟨Tariff.early 0, ?_⟩⟩
  simpa using h.gap.width l

lemma Window.cap (h : Window l t) : Ev (RI ≤ (clip l t).R ∧ (clip l t).R ≤ RX) :=
  (inner h.ok).cap.mono fun k => ⟨k.2, le_rfl⟩

lemma Window.valid (h : Window l t) : (clip l t).Valid := by
  have v : ({ old with R := RX } : Reed 0).Valid :=
    ⟨(inner h.ok).count, h.cap, fun i => Fin.elim0 i⟩
  have u := (Tide.shop.test h.ok v).1
  refine ⟨u.good, ?_, (h.toTick.depth h.gap.le).bd, u.taper_mag, u.taper_near, fun i => Fin.elim0 i⟩
  have k : Ev ((xAlbum l).s.lo ≤ -1) := Tariff.early _
  change Ev ((xAlbum l).s.lo + 1 ≤ t)
  evt [k, h.gap.le] with k i
  price only [k, i]

lemma Window.shutter (h : Window l t) : (clip l t).Shuttered :=
  ⟨h.valid, fun _ _ i => Fin.elim0 i, h.waist, Ev.all rfl⟩

lemma pass {x : ℋ (X 4)} (hx : Ticket l x) (e : Gap (x 3) t) :
    (clip l t).In x := by
  change InTube (xAlbum l).s t x
  refine ⟨(box_case hx.box).1, 0, Ev.and_iff.mpr
    ⟨hx.tick.span.mono (fun h => h.1), ?_⟩⟩
  simpa using e.width l

/-- Clipped session: both geometry and graph testing with the common prices. -/
structure Session (l : ℋ Kit.Lens) (t : ℋ ℝ) (g : ℋ Tube) (q : ℋ Fields) : Prop where
  geo : (clip l t).Geometry (0 : ℋ (X 0)) (fun _ => g)
  inc_ok : (clip l t).IncomingOK 0 (inc l)
  graph : (clip l t).Graph 0 (fun _ => g) (inc l) (fun _ => q)

lemma Window.restrict {n : ℕ} {U : Test (Fin n)}
    {p : ℋ (X n)} {g : ℋ (X n → Tube)} {q : ℋ (X n → Fields)}
    (m : Window l t) (v : U.Valid)
    (k : U.K = (clip l t).K) (s : Ev (U.s = (clip l t).s))
    (tp : Ev (U.taper = (clip l t).taper)) (h : Ev (t ≤ U.hi)) (r : Ev (U.R ≤ RX))
    (geo : U.Geometry p g) (i : U.IncomingOK p (inc l)) (graph : U.Graph p g (inc l) q) :
    Session l t (g p) (q p) := by
  have b : U.K.g.Dom U.R (clip l t).R := by
    change U.K.g.Dom U.R RX
    dominance only [r, v.good.pos.mono fun h => h.2.2.2.1]
  have sl := Projection.restrict (p := p) k s tp h b
  -- For geometry we slice the cheap tests instead.
  exact ⟨geo.slice v m.valid (Projection.restrict k s tp h b) (Ev.all rfl),
    i.slice v m.valid sl (Ev.all rfl),
    graph.slice v m.valid sl (Ev.all rfl)⟩

lemma oldsession (m : Window l t) (h : Ev (t ≤ (album l).hi)) :
    Session l t (uTubeOn tuned l) (uFieldsOn tuned l) :=
  m.restrict (oldprod m.ok).test rfl (Ev.all rfl) (Ev.all rfl) h
    ((inner m.ok).cap.mono fun i => i.2) (oldprod m.ok).geometry
    (Crew.tapes.full.inc m.ok) (Crew.tapes.full.graph m.ok)

variable [Ladder] {T : ℋ ℝ} {w w' : Trial} {x : ℋ (X 4)}

lemma Player.session {n : ℕ} {P : HostPlot n} {p : ℋ (X n)}
    (h : Player T P p) (m : Window l t) :
    Session l t (tapes P l p) (fields P l p) :=
  m.restrict (h.product m.ok).test rfl (Ev.all rfl) (Ev.all rfl)
    (m.span.mono fun i => i.2) (h.valid.cap.mono fun i => i.2)
    (h.product m.ok).geometry (h.incoming m.ok) (h.graph m.ok)

lemma played (m : Window l t) (hw : TrialOK T w) :
    Session l t (film.tape w l) (film.fields w l) :=
  (solo_player hw).session m

/-! ## Uniqueness on a clipped session -/

abbrev Agree (l : ℋ Kit.Lens) (t : ℋ ℝ) (g g' : ℋ Tube) :=
  (clip l t).Agree (0 : ℋ (X 0)) (fun _ => g) (fun _ => g')

section
variable {g g' : ℋ Tube} {q q' : ℋ Fields}

omit [Crew] [Ladder] in
lemma agree_eq (e : Ev (g = g')) : Agree l t g g' := by
  constructor
  · intro _ _
    evt [e]
    rw [e]; exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  · intro _ _
    evt [e]
    rw [e]; exact Eventually.of_forall fun _ => ⟨rfl, rfl, rfl, rfl⟩

omit [Crew] [Ladder] in
lemma fast {y : ℋ (Ten ℝ)}
    (h : ∀ n : ℕ, K.g.Dom y (Fair.score (clip l t) x (K.val ^ (-(n : ℤ))) 0)) :
    H.Negl y := by
  have k : K.Negl y := by
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    have w := h n
    unfold Fair.score at w
    dominance only [w, hn]
  dominance only [k]

lemma Session.compare (s : Session l t g q) (s' : Session l t g' q')
    (m : Window l t) (a : Agree l t g g')
    (hx : Ticket l x) (i : (clip l t).In x) :
    Match x g q g' q' ∧ H.Negl (q'.η x - q.η x) := by
  have f := hx.fair (Ev.all rfl) m.cap m.valid
  have j := s'.graph.unique (s.graph.agree m.valid s.geo s.inc_ok a) m.valid
  have e := (a.tube x i).mono fun h => h.self_of_nhds
  refine ⟨⟨e.mono fun h => h.1.symm, e.mono fun h => h.2.symm, ?_⟩, ?_⟩
  · intro ψ
    have p : H.Negl (q'.p x - q.p x) :=
      fast fun n => (f.p_est rfl (j n) i 0).val
    have h : H.Negl (q'.h (x, ψ) - q.h (x, ψ)) :=
      fast fun n => (f.h_est rfl (j n) i ψ 0).val
    unfold Fields.q
    vdom [p, h]
  · exact fast fun n => (f.noise_est rfl (j n) i 0).val

end

/-! ## Agreement through a cut -/

lemma agree_old (hw : TrialOK T w) {a b : ℋ ℝ}
    (cut : Cut .inner l b t) (gap : Gap b a) (ha : Ev (a ≤ 32))
    (late : Ev (Late .inner a (w.g - rootPair))) :
    Agree l t (uTubeOn tuned l) (film.tape w l) := by
  have k := Crew.retarded t (oldbuild cut.ok) ((solo_player hw).builds cut.ok)
    (Ev.all rfl) (Ev.all rfl) (Ev.and_iff.mpr ⟨cut.inner_room.le, cut.room.le⟩) (by
      intro y hy he
      have f := (oldprod cut.ok).footprint hy
      have hx : Halo l (y 3) _ := ⟨tick_of_inner cut.ok f.range, f.near⟩
      have e := ((cut.before hx (.inl he)).gap gap).lt
      evt [initial hx e ha, late] with i late
      exact i.mono fun _ h => h _ late)
  exact ⟨k.tube, k.base⟩

lemma prefix_match (hw : TrialOK T w) (hw' : TrialOK T w')
    {s : Side} {a b : ℋ ℝ} (cut : Cut s l b t)
    (gap : Gap b a) (ha : Ev (a ≤ 40)) (late : Ev (Late s a (w'.g - w.g)))
    (hx : Ticket l x) (before : Gap (x 3) t) :
    Match x (film.tape w l) (film.fields w l) (film.tape w' l) (film.fields w' l) := by
  have h := solo_player hw
  have le : Ev (t ≤ (xAlbum l).hi) := cut.room.le
  have k := Crew.retarded t (h.builds cut.ok) ((solo_player hw').builds cut.ok)
    -- Spell out the common pose to simplify definitional equality.
    (Ev.all rfl) (Ev.all (Eq.trans (b := (uLoomOn tuned).pose) rfl rfl))
    (Ev.and_iff.mpr ⟨le, le⟩) (by
      intro y hy he
      have f := (h.product cut.ok).footprint hy
      have hx : Halo l (y 3) _ := ⟨⟨cut.ok, f.range⟩, f.near⟩
      have e := switch_late hx ((cut.before hx (.inl he)).gap gap).lt ha
      evt [e, late]
      exact e.mono fun _ h => h _ _ late)
  have m := cut_window cut
  exact ((played m hw).compare (played m hw') m ⟨k.tube, k.base⟩ hx (pass hx before)).1

lemma collar_match (cut : Cut .inner l 31 t) (hx : Ticket l x) (before : Gap (x 3) t) :
    Match x (uTubeOn tuned l) (uFieldsOn tuned l) (film.tape first l) (film.fields first l) := by
  have m := cut_window cut
  have a := agree_old first_ok cut (a := 32) (Gap.real (by norm_num)) (Ev.all le_rfl)
    (Ev.all fun _ _ _ => sub_self _)
  exact ((oldsession m cut.inner_room.le).compare (played m first_ok) m a hx (pass hx before)).1

/-! ## Dispersion -/

lemma annular (hw : TrialOK T w) (ok : Ev l.Ok) :
    Ev (uIncOn tuned l = (uPlan tuned l).ann.incoming (xAlbum l).s
      (film.tape w l) (uLift tuned l)) := by
  obtain ⟨t, c⟩ := exists_cut .inner ok (a := 0.5) (Ev.all (by norm_num))
  have m := cut_window c
  have a := agree_old hw c (Gap.real (by norm_num)) (Ev.all (by norm_num)) hw.late
  have j := Test.Agree.incoming m.shutter (oldsession m c.inner_room.le).geo a
  exact Ev.mp (j _)
    ((Crew.plans l ok).inc.mono fun h b => h.trans (b _ _))

omit [Crew] [Ladder] [Epoch] in
lemma dispersed_congr {U : Test (Fin 0)} {g : ℋ Tube} {f f' : ℋ (X 4 → ℂ)}
    (d : U.Dispersed g f) (e : Ev (f' = f)) : U.Dispersed g f' := by
  intro u t h
  obtain ⟨D, n, a, b, c, k, p, j⟩ := d h
  refine ⟨D, n, a, b, c, k, p, fun y hy => (j y hy).congr ?_⟩
  evt [e]
  rw [e]

lemma disperse (hw : TrialOK T w) (ok : Ev l.Ok) :
    (film.test w l).Dispersed (film.tape w l)
      ((film.tape w l).chief (xAlbum l).s (uIncOn tuned l)) := by
  have m := top_window ok
  have ann : (clip l (xAlbum l).hi).AnnOK (0 : ℋ (X 0)) (fun _ => (uPlan tuned l).ann) := by
    refine (Crew.plans l ok).ann.mono rfl (Ev.all rfl) ?_ (fun i => Fin.elim0 i)
    change K.g.Dom RI (clip l (xAlbum l).hi).R
    dominance only [m.cap.mono fun h => h.1]
  change (clip l (xAlbum l).hi).Dispersed _ _
  refine dispersed_congr (Test.dispersed m.shutter (played m hw).geo ann (uLift tuned l)) ?_
  exact (annular hw ok).mono fun e => congrArg _ e

lemma run (hw : TrialOK T w) : film.Runs T w := by
  refine ⟨?_, Ev.all rfl, link hw, echo hw⟩
  intro l ok
  have h := solo_player hw
  refine ⟨h.outer ok, (h.builds ok).loaded, h.incoming ok, ?_, disperse hw ok⟩
  have e : (fun _ => film.fields w l : ℋ (X 0 → Fields)) =
      (fields (solo w) l : ℋ (X 0 → Fields)) := by
    funext _ u
    rw [show u = 0 from Subsingleton.elim ..]
    rfl
  rw [e]
  exact h.graph ok

/-! ## Stability along a plot -/

omit [Crew] [Ladder] in
/-- Mean value in one plot coordinate with the simple mask. -/
lemma travel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : ℝ} (f : ℋ (X 1 → F))
    (h : ∀ p : ℋ (X 1), Ev (p 0 ∈ Icc 0 1) →
      ∃ (d : ℋ (X 1)) (s : ℋ ℝ),
        K.g.Drift ⊤ f p d s Mask.simple ∧ H.Bd b (s * d 0)) :
    H.Bd b (f 1 - f 0) := by
  suffices g : H.g.Dom (f 1 - f 0) (H.val ^ b * ‖(1 : X 1) - 0‖) by
    dominance only [g]
  apply Gauge.dom_segment
  intro p hp
  have here : Ev (p 0 ∈ Icc 0 1) := by
    evt [hp]
    have pos : (0 : X 1) ≤ 1 := fun _ => zero_le_one
    have q := (convex_Icc _ _).segment_subset (left_mem_Icc.mpr pos) (right_mem_Icc.mpr pos) hp
    exact ⟨q.1 _, q.2 _⟩
  obtain ⟨d, s, k, w⟩ := h p here
  refine ⟨k.uc.diff le_top, fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  have v : K.g.Dom (pd 0 f p) (s * d 0) := by
    simpa only [pds, List.foldr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using k.bound [0] (by simp) le_top (by simp [Mask.mem_simple])
  dominance only [v, w]

/-- A segment of trial fields with a budget on the variation. -/
structure Crossing (T : ℋ ℝ) (P : HostPlot 1) (c : ℝ) : Prop where
  move {p : ℋ (X 1)} : Ev (p 0 ∈ Icc 0 1) → Player T P p
  rate : H.Bd (c + 0.001) P.rate

namespace Crossing
variable {P : HostPlot 1} {c : ℝ} (h : Crossing T P c) (hx : Ticket l x)
include h hx

lemma emb : H.Bd (c+0.005) ((tapes P l 1).emb x - (tapes P l 0).emb x) := by
  refine travel (fun z => (tapes P l z).emb x) ?_
  intro p hp
  have a := h.move hp
  have onX : On (xRail l) x := by
    evt [hx.box, hx.tick.span] with box t
    exact ⟨box.1, t.1, t.2⟩
  have k := (a.product hx.ok).drawn.patch onX (hx.tick.warm hx.pos)
  refine ⟨_, _, k.fw.high.onBase, ?_⟩
  change H.Bd _ ((reed P p).R⁻¹ * P.rate)
  dominance only [a.cost, h.rate]

lemma frame : H.Bd (c+0.005) (((tapes P l 1).frm x).inv - ((tapes P l 0).frm x).inv) := by
  refine travel (fun z => ((tapes P l z).frm x).inv) ?_
  intro p hp
  have a := h.move hp
  have f := a.fair hx.ok hx
  have k := (a.product hx.ok).geometry.frm_inv x (hx.test _) [] (by simp)
  refine ⟨_, _, k.drift.onBase, ?_⟩
  change H.Bd _ ((test P l).s.R0 ^ (0.000001 : ℝ) * 1 *
    (P.rate / (test P l).R ^ (0.5 : ℝ)))
  dominance only [f.R_pos, f.R0_pos, f.R0_mag, h.rate]

lemma control {p : ℋ (X 1)} (hp : Ev (p 0 ∈ Icc 0 1)) :
    Fair (test P l) x ∧
    (test P l).Bounds p (fields P l) ∧
    H.Bd (c-0.6) (Fair.score (test P l) x 1 0 * P.rate) := by
  have a := h.move hp
  have f := a.fair hx.ok hx
  refine ⟨f, ((a.graph hx.ok).strong f.valid (a.product hx.ok).geometry
    (a.incoming hx.ok)).toBounds, ?_⟩
  unfold Fair.score
  dominance only [h.rate]

lemma wave (ψ : ℋ ℝ) : H.Bd (c-0.6)
    ((fields P l 1).q x ψ - (fields P l 0).q x ψ) := by
  unfold Fields.q
  simp only [add_sub_add_comm]
  apply Scale.Bd.add
  · refine travel (fun z => (fields P l z).p x) ?_
    intro p hp
    obtain ⟨f, b, d⟩ := h.control hx hp
    exact ⟨_, _, (f.p_est rfl b (hx.test _) 0).drift.onBase, d⟩
  · refine travel (fun z => (fields P l z).h (x, ψ)) ?_
    intro p hp
    obtain ⟨f, b, d⟩ := h.control hx hp
    exact ⟨_, _, (f.h_est rfl b (hx.test _) ψ 0).drift.onBase, d⟩

lemma noise : H.Bd (c-0.6) ((fields P l 1).η x - (fields P l 0).η x) := by
  refine travel (fun z => (fields P l z).η x) ?_
  intro p hp
  obtain ⟨f, b, d⟩ := h.control hx hp
  exact ⟨_, _, (f.noise_est rfl b (hx.test _) 0).drift.onBase, d⟩

/-- Reconciliation at a fixed parameter with the solo solution:
the selectors may differ but are negligible apart. -/
lemma solo_match (hw : TrialOK T w) {p : ℋ (X 1)} (hp : Ev (p 0 ∈ Icc 0 1))
    (e : Ev (P.g p = w.g)) :
    Match x (tapes P l p) (fields P l p) (film.tape w l) (film.fields w l) ∧
    H.Negl ((film.fields w l).η x - (fields P l p).η x) := by
  have m := top_window hx.ok
  refine ((h.move hp).session m).compare (played m hw) m (agree_eq ?_) hx (box_case hx.box)
  evt [e]
  rw [tapes, e]
  rfl

lemma stable (hw : TrialOK T w) (hw' : TrialOK T w')
    (e : Ev (P.g 0 = w.g)) (e' : Ev (P.g 1 = w'.g)) :
    Screen.StableAt c x (film.tape w l) (film.fields w l)
      (film.tape w' l) (film.fields w' l) := by
  obtain ⟨a, b⟩ := h.solo_match hx hw (Ev.all (left_mem_Icc.mpr zero_le_one)) e
  obtain ⟨a', b'⟩ := h.solo_match hx hw' (Ev.all (right_mem_Icc.mpr zero_le_one)) e'
  constructor
  · vdom [a.emb, a'.emb, h.emb hx]
  · vdom [a.frame.mono (congrArg Mat.inv), a'.frame.mono (congrArg Mat.inv), h.frame hx]
  · intro ψ
    vdom [a.field ψ, a'.field ψ, h.wave hx ψ]
  · vdom [b, b', h.noise hx]

end Crossing

theorem good : film.Good := by
  constructor
  · exact fun hw => run hw
  · intro T w w' hw hw' c hc hb step l x hx
    have s : Step T w w' c := ⟨hw, hw', hb, hc, step⟩
    have k : Crossing T (bridge w w' c) c :=
      ⟨fun hp => ⟨s.booked, hp⟩,
        by change H.Bd _ (H.val ^ (c+0.001)); dominance only⟩
    exact k.stable hx hw hw' (Ev.all (by simp [bridge])) (Ev.all (by simp [bridge]))
  · intro T w w' hw hw' s a ha late l x hx b t cut gap before
    exact prefix_match hw hw' cut gap (ha.mono fun h => h.2.trans (by norm_num)) late hx before
  · exact fun _ _ hx _ cut => collar_match cut hx

end Projection
end

-- end internal

public section

/-- The tape supply. -/
theorem screen_supply : Usually (Tide → ∃ S : Screen, S.Good) := /-impl-/ by
  generic e =>
    intro tideinst
    have : Projection.Crew := (demand% Projection.crew) tideinst
    have : Ladder := demand% ladder
    exact ⟨Projection.film, Projection.good⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
