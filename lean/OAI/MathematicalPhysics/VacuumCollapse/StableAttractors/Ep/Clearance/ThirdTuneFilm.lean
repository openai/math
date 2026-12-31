module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellHam
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneShop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change

/-!
# Advancing in a moving frame

The Hamiltonian flow estimate by the wedge shell estimate, using
only low orders on the Hamiltonian side. We roll two films:

* `sheet`, the aligned reference (wide station extension).
* `aligned0`, the final light metric for propagation (cf.
  `print0` after centering).

Between them is `ground`, the aligned host metric.
Sheet and ground are aligned (zero skew) and satisfy
the mildness estimates everywhere; their gap is small everywhere.
To use aligned0 at some point we need good clearance information
there: mildness, and a gap with ground gaining depth-factor
squared (important because we don't have alignment).

Also: `pack`, `develop`, etc.: conversion between comoving
and print frames, particularly the phase bounds at test depth
(`prism_occurs`). See `Advance` (short propagation),
`Strip` (long flights), `Projection` (back to Eulerian).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

noncomputable section
open scoped Dominance VDom
open Gauge Ray Set
open scoped Accelerate

variable {G : ℋ (X 4 → Mat 4)} {s t : ℋ ℝ} {Z : ℋ (Phase 3)}

variable [Epoch] [Ladder]

/-! ## Ground -/

open Wedge Filter Topology Cyl
open ER (tensor tensor_pullTen)

abbrev Glass := Lens.SoftWind cut

variable {x : ℋ (X 4)}

lemma Glass.mild (g : Glass G x) : Lens.Mild G x :=
  ⟨g.adm, g.low.lower (room_for 3)⟩

def ground : ℋ (X 4 → Mat 4) := pullMetric chart (tensor gHost)

omit [Ladder] in
lemma aligned_pull [Cur] : aligned0 = pullMetric chart (tensor g0) :=
  funext (tensor_pullTen _ _)

namespace Desk
variable (d : Desk)
include d

lemma aligned_glass (r : Regular (chart x)) : Glass aligned0 x where
  low := by
    simp only [aligned_pull]
    exact (d.forward.machine x).pull (r.plate d) .low
  adm := d.align_adm

lemma axial_glass (r : H.Bd (-0.01) (rel x)) : Glass aligned0 x :=
  d.aligned_glass (axis_regular d (axis_aligned d r)).2

lemma read_low {P : Gauge} {A : ℋ (X 4 → Mat 4)} {v : ℋ ℝ}
    (a : P.Sym cut A (chart x) 1 v) : P.Sym cut (pullMetric chart A) x 1 v := by
  have c := d.forward.primary x
  have i := a.comp ((c.lower (le_self_add ..)).of_ordinary.fits_one)
  exact i.pull_bounded (c.along_jac le_rfl).of_ordinary

lemma ground_gap {v : ℋ ℝ} (a : Gap g0 gHost (chart x) v) :
    K.g.Sym cut (aligned0 - ground) x 1 v := by
  simp only [aligned_pull, ground]
  exact (d.read_low a.tensor).congr (.all (by
    intro _
    exact .of_eq (funext fun y => (Mat.sub_pull _ _ _).symm)))

end Desk

/-! ## Comoving estimates

Single application of the shell estimate, reusable along an extended
segment in a low-order stability argument later.
-/

abbrev roll (f : GField) (u : ℝ) : GField :=
  pullMetric (com focus rates u) f

abbrev D (u t : ℝ) := Wedge.depth rates u t
abbrev gain (u t : ℝ) := D u t ^ shellGain rates

abbrev imageOf (u t : ℝ) (Z : Phase 3) :=
  com focus rates u (event t Z)

structure Patch (P : Gauge) (Z : ℋ (Phase 3)) : Prop where
  top : P.Dom Z 1
  neg : Ev (Z.2 0 < 0)
  lo : P.Dom (1 : ℋ ℝ) (Z.2 0)

structure Windowed (P : Gauge) (u t : ℋ ℝ) (Z : ℋ (Phase 3)) : Prop extends Patch P Z where
  depth : P.Dom (D u t) 1

structure Film (A : ℋ GField) : Prop where
  fields (y : ℋ (X 4)) : Glass A y
  aligned : Ev (∀ t, skew cfg rates (fun v => A (X.cons t v)) = 0)

lemma Desk.base_film (d : Desk) : Film ground where
  fields _ :=
    { low := d.read_low (sym_tensor (host_ord d _))
      adm _ := d.chart_adm _ ((host_air d.host.raw.host).adm _) }
  aligned := d.tape.part.host_tracks.aligned

variable {P : Gauge} {u : ℋ ℝ} {A B : ℋ GField}

def cell (P : Gauge) (u t : ℋ ℝ) (Z : ℋ (Phase 3)) : Shell 0 where
  G := P
  k := 2
  c := cfg
  b := rates
  τc := u
  p := 0
  x := event t Z
  pc := 1
  R := 1
  cap := 1

namespace Windowed
open scoped Price
variable (h : Windowed P u t Z)
include h

omit [Ladder] in
lemma ok (d : Desk) : (cell P u t Z).Ok := by
  refine ⟨d.good, h.depth, ?_, .refl, fun _ => .refl⟩
  change P.Dom (X.tail (X.cons t Z.1)) 1
  simpa only [X.tail_cons] using h.top.fst

omit [Ladder] in
lemma mom : (cell P u t Z).Momentum Z.2 :=
  ⟨h.neg, h.lo, h.top.snd⟩

lemma good (p : Glass G (imageOf u t Z)) :
    Ev (Ray.Good (roll G u) 0 t Z) := by
  evt [p.mild.temporal, h.neg] with m n
  refine good_null.mpr ⟨(chart_com _ _ _ _).temporalAt m, ?_⟩
  exact fun r => n.ne (congrFun r 0)

omit h in
lemma room : 2 + (cfg.N : ℕ∞) + 2 ≤ cut := by
  have : (cfg.N+4)*7 ≤ root := by change (Epoch.num alpha_stage + 4) * 7 ≤ root; price only
  exact_mod_cast (show 2 + cfg.N + 2 ≤ cut by unfold cut; omega)

lemma main (d : Desk) (f : Film A) : (cell P u t Z).Main (fun _ => A) :=
  Shell.plainMain (h.ok d) (fun y _ =>
    ⟨.of_ordinary ((f.fields y).low.lower room), (f.fields y).time, ((f.fields y).adm y).size⟩)
    (f.aligned.mono fun e => .of_forall e)

omit [Ladder] in
lemma fine (d : Desk) {r : ℋ ℝ} (gap : P.Sym 3 B (imageOf u t Z) 1 r) :
    (cell P u t Z).Fine 1 (fun _ => B) r :=
  Shell.fine_of_sym (h.ok d) 1 .refl .refl (Shell.sym_lift gap)
    (by simp only [one_pow, mul_one]; exact .refl)

lemma input (d : Desk) (f : Film A) (p : Glass G (imageOf u t Z))
    (gap : P.Sym 3 (G-A) (imageOf u t Z) 1 (D u t ^ 2)) :
    (cell P u t Z).Input 1 (fun _ => G) (fun _ => A) := by
  refine ⟨h.main d f, h.fine d gap, ?_, (p.adm _).size⟩
  evt [p.time] with he
  exact (show ContinuousAt Prod.snd ((cell P u t Z).p, (cell P u t Z).y)
    from continuousAt_snd).eventually he

omit h [Ladder] in
lemma unfold_phase {f : ℋ (X 0 → X 4 × X 3 → Phase 3)} {e : ℋ ℝ}
    (b : (cell P u t Z).PhaseSym Z.2 f e) :
    P.Sym 2 (fun p => f 0 (event p.1 p.2, p.2.2)) (t, Z) 1 e := by
  have a := Lens.unit_drift P 2 (t, Z)
  have c := (a.fst.prodMk a.snd.fst).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  exact b.at_param.comp (x := (t, Z)) (f := fun p => (event p.1 p.2, p.2.2)) <|
    (c.prodMk a.snd.snd).fits (by rintro (_|_) <;> exact Dom.const ((1 : ℝ)*1))

lemma wind (d : Desk) (f : Film A) (p : Glass G (imageOf u t Z))
    (gap : P.Sym 3 (G-A) (imageOf u t Z) 1 (D u t ^ 2)) :
    P.Sym 2 (Function.uncurry (rhs (roll G u) 0)) (t, Z) 1 (gain u t) := by
  have k := ((h.input d f p gap).pass (h.ok d)).rhs (h.ok d) h.mom
  simpa only [Shell.rhs, event, X.cons_zero, X.tail_cons, Prod.mk.eta] using! unfold_phase k

/-- Compare a local metric to a background aligned everywhere.
`near` is stronger than usual on purpose — only used in literal
clearance tubes. -/
lemma compare (d : Desk) (f : Film A) (p : Glass G (imageOf u t Z)) (b : Film B)
    {e : ℋ ℝ} (small : P.Dom e 1)
    (near : P.Sym 3 (G-A) (imageOf u t Z) 1 (e * D u t ^ 2))
    (plain : ∀ x : ℋ (X 4), P.Sym cut (A-B) x 1 e) :
    P.Sym 2 (Function.uncurry (rhs (roll G u) 0) - Function.uncurry (rhs (roll B u) 0))
      (t, Z) 1 (e * gain u t) := by
  have m : (cell P u t Z).Pair 1 (fun _ => G) (fun _ => A) (fun _ => B) (fun _ => B) e := by
    refine ⟨h.input d f p (near.mono (by dominance only [small])),
      (h.main d b).input 1, ?_, ?_⟩
    · have n : 2 + ((cfg.N + 2 : ℕ) : ℕ∞) ≤ cut := by
        simpa only [Nat.cast_add, Nat.cast_ofNat, ← add_assoc] using room
      exact Shell.regular_of_sym (h.ok d) 1 .refl .refl
        (fun y _ => Shell.sym_lift ((plain y).lower n))
        (by simp only [one_pow, mul_one]; exact .refl)
    · simp only [sub_self, sub_zero]
      exact h.fine d near
  have k := (m.compare (h.ok d)).rhs (h.ok d) h.mom
  simpa only [Pi.sub_apply, Shell.rhs, event, X.cons_zero, X.tail_cons, Prod.mk.eta]
    using! unfold_phase k

end Windowed

/-! ## The reference film

We also use `wind` with the wide station metric. Its global
extension agrees at the axis, which is enough to deduce
the zero-skew condition. The aligned host metric
(`ground`) is close everywhere, not just at the probe.
-/

abbrev sheet : ℋ GField := pullMetric station.orbit.phi stationI

section
open scoped Tactic.Generic

structure Booth : Prop extends Press where
  rates_eq : Ev (station.v = rates)
  winds : Ev station.Winds

omit [Epoch] [Ladder] in
lemma booth : Usually Booth := by
  generic[4] e =>
    exact ⟨demand% press, demand% station_rates, demand% station_winds⟩

namespace Booth
open scoped EO
variable (p : Booth)
include p

local notation "φ" => (station.orbit.phi)

lemma reference_low (x : ℋ (X 4)) : ordinary.Drift (cut + 1) φ x 1 1 :=
  p.toDesk.forward.secondary x

lemma sheet_adm (x : ℋ (X 4)) : ordinary.Adm (sheet x) := by
  have s : 1 ≤ (cut : ℕ∞) + 1 := by enat_omega
  exact (p.air.adm _).pull_jac ((p.reference_low x).lower s)
    ((p.toDesk.reverse.secondary _).lower s)
    (p.winds.mono fun a => a.charted.left) (.all (fun _ => rfl))

lemma inner_low (x : ℋ (X 4)) : ordinary.Sym cut (stationI ∘ φ) x 1 1 :=
  (p.stock_low _).comp (((p.reference_low x).lower (le_self_add ..)).fits_one)

lemma inner_gap (x : ℋ (X 4)) :
    ordinary.Sym cut ((tensor gHost ∘ chart)-(stationI ∘ φ)) x 1 sep := by
  have a := p.toDesk.forward
  have h : (cut : ℕ∞) ≤ (cut + 1) := le_self_add ..
  have l := (a.primary x).lower h
  have r := (a.secondary x).lower h
  have e := Sym.comp_sub_one (g := tensor gHost) ((a.soft x).lower h) l r (fun y _ =>
    (sym_tensor ((p.host.raw.host.low y).lower roll_le)).drift)
  have c := (stock_gap p.host.raw.host _).comp r.fits_one
  simpa [Function.comp_def] using! e.add c

lemma reference_gap (x : ℋ (X 4)) : ordinary.Sym cut (ground-sheet) x 1 sep := by
  have a := p.toDesk.forward
  exact (p.inner_gap x).pull_delta_bounded (p.inner_low x)
    ((a.primary x).along_jac le_rfl) ((a.secondary x).along_jac le_rfl)
    (a.derivative x) (by dominance only)

lemma axis_germ (t : ℋ ℝ) :
    Ev (sheet =ᶠ[𝓝 (X.cons t focus)] station.orbit.aligned) := by
  have work1 : Ev (φ (X.cons t focus) ∈ work 1) := (axis_regular p.toDesk (by
    change H.Bd _ (φ (X.cons t focus) - φ (X.cons t focus))
    simp only [sub_self]; exact .zero)).1
  evt [wide_germ p.toDesk (work_larger work1 (by norm_num)),
    p.toDesk.forward.diff0 (X.cons t focus)] with e c
  filter_upwards [c.continuousAt.eventually e] with y h
  exact congrArg (·.pull (jac φ y)) h

lemma film : Film sheet where
  fields x :=
    { low := (p.inner_low x).pull_bounded ((p.reference_low x).along_jac le_rfl)
      adm := p.sheet_adm }
  aligned := by
    apply Ev.forall_iff.mpr
    intro t
    evt [p.axis_germ t, p.winds, p.rates_eq] with h w e
    rw [← e, ← w.skew_zero t]
    unfold skew
    simp only [sub_left_inj]
    apply Source.read_congr
    have c : ContinuousAt (fun u => X.cons t u.1) Source.pole := by fun_prop
    filter_upwards [c.eventually h] with u e
    rw [e]

lemma sheet_wind (w : Windowed P u t Z) :
    P.Sym 2 (Function.uncurry (rhs (roll sheet u) 0)) (t, Z) 1 (gain u t) :=
  w.wind p.toDesk p.film (p.film.fields _) (by simp only [sub_self]; exact Sym.zero)

end Booth

end

/-! ## Weights and scale comparisons -/

section
omit [Ladder]

lemma D_pos (u t : ℋ ℝ) : Ev (0 < D u t) := .all (depth_pos _ _ _)

lemma D_mag (hs : K.Mag (-j) (D u s)) (h : ordinary.Dom (t-s) 1) : K.Mag (-j) (D u t) := by
  unfold D at hs ⊢
  have m : Ev (depth rates u s * depth rates s t = depth rates u t) := .all (depth_mul ..)
  dominance only [hs, m, (depth_span h).1, (depth_span h).2]

omit [Epoch] in
lemma Patch.near {Y : ℋ (Phase 3)} (b : Patch P Z) (h : ¬ P.Dom (1 : ℋ ℝ) ‖Y-Z‖) : Patch P Y :=
  ⟨by vdom [b.top, h], by vdom [h, b.lo, b.neg], by vdom [h, b.lo]⟩

lemma power (d : Desk) : 0 < shellGain rates :=
  mul_pos (by norm_num) (d.good.weights 0).1

lemma gain_bd (d : Desk) (h : P.Dom (D u s) 1) : P.Dom (gain u s) 1 := by
  unfold gain; dominance only [power d, h, D_pos u s]

end

/-! ## Conversion between frames -/

section
omit [Ladder]

/-- Phase dilation from comoving to print, including the rescaling of
all momenta by a factor `r`. -/
def pack (d r : ℝ) : Phase 3 →L[ℝ] Phase 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Ray.dil r (dilPhase rates d z)
      map_add' := by
        intro x y
        simp [Ray.dil, dilPhase, dil_add]
      map_smul' := by
        intro b x
        simp [Ray.dil, dilPhase, dil_smul, smul_comm r b] }

lemma pack_apply (d r : ℝ) (z : Phase 3) : pack d r z = Ray.dil r (dilPhase rates d z) := rfl

lemma pack_freq (d r : ℝ) (z : Phase 3) :
    (pack d r z).2 0 = r * (d⁻¹ * z.2 0) :=
  congrArg (r * ·) (dil_first rates _ _)

lemma pack_pair {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (z : Phase 3) :
    pack d r (pack d⁻¹ r⁻¹ z) = z := by
  simp [pack_apply, dilPhase, Ray.dil, dil_smul, dil_dil_inv hd, dil_inv_dil hd, hr.ne']

/-- Transfer from the moving frame `u` to the print frame
centered at `b`, at pitch `r`. -/
lemma develop {G H : GField} {s t b u r : ℝ} {z : Phase 3}
    (hc : ∀ x, G (x + X.cons b focus) = H x)
    (hr : 0 < r) (f : Flows (roll G u) 0 (s+b) (t+b) z) :
    Flows H 0 s t (pack (D u (s+b)) r z) ∧
    flow H 0 s t (pack (D u (s+b)) r z) =
      pack (D u (t+b)) r (flow (roll G u) 0 (s+b) (t+b) z) := by
  obtain ⟨g, e⟩ := f.map_cot_null (fun _ _ => chart_com ..)
  have cot_eq (v z) : cot (com focus rates u) v z =
      dilPhase rates (D u v) z + (focus, 0) := by
    simp [cot_com_at, dilPhase, D, add_comm]
  have mass : ∀ x, (0 : X 4 → ℝ) (x + X.cons b focus) = (0 : X 4 → ℝ) x := fun _ => rfl
  rw [cot_eq, flows_translate hc mass] at g
  rw [cot_eq, cot_eq, flow_translate hc mass] at e
  exact ⟨g.to_dil hr, (g.flow_dil hr).trans (congrArg (Ray.dil r) (add_right_cancel e))⟩

lemma prism_wt (i : Fin 3) : prismX i = j * wt rates i := by
  induction i using Fin.cases with
  | zero => rw [wt_zero, prismX_zero, mul_one]
  | succ i => rw [wt_succ, prismX_succ]; rfl

lemma prism_occurs {d r : ℋ ℝ}
    (dp : Ev (0 < d)) (rp : Ev (0 < r)) (hd : K.Mag (-j) d) (hr : K.Mag (-j) r) :
    TestBox (pack d r Z) ↔ Patch K.g Z := by
  have sign : Ev ((pack d r Z).2 0 < 0 ↔ Z.2 0 < 0) := by
    evt [dp, rp]
    rw [pack_freq]
    simp [mul_neg_iff, rp, rp.not_gt, dp, dp.not_gt]
  have pos (i) : K.Bd (-prismX i) ((pack d r Z).1 i) ↔ K.g.Dom (Z.1 i) 1 := by
    rw [prism_wt]
    change K.Bd _ (d ^ wt rates i * Z.1 i) ↔ _
    constructor <;> intro h <;> dominance only [dp, hd, h]
  have ang (i) : K.Bd (-prismP i) ((pack d r Z).2 i.succ) ↔ K.g.Dom (Z.2 i.succ) 1 := by
    rw [prismP, prism_wt]
    change K.Bd _ (r * (d⁻¹ ^ wt rates i.succ * Z.2 i.succ)) ↔ _
    constructor <;> intro h <;> dominance only [dp, hd, hr, h]
  have f := Ev.all (pack_freq d r Z)
  constructor
  · intro b
    have y : K.g.Dom Z.1 1 := .pi (fun i => (pos i).mp (b.pos i))
    have z : K.Mag 0 (Z.2 0) := by dominance only [f, hd, hr, b.dir.mag]
    refine ⟨y.prodMk (.pi ?_), ?_, by dominance only [z]⟩
    · exact Fin.cases (by dominance! only [z]) (fun i => (ang i).mp (b.dir.angle i))
    · evt [sign, b.dir.neg] with e n; exact e.mp n
  · intro b
    refine ⟨fun i => (pos i).mpr (by vdom [b.top]), ?_, ?_, fun i => (ang i).mpr (by vdom [b.top])⟩
    · evt [sign, b.neg] with e n; exact e.mpr n
    · have m : K.Mag 0 (Z.2 0) := by vdom [b.top, b.lo]
      dominance only [f, hd, hr, m]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
