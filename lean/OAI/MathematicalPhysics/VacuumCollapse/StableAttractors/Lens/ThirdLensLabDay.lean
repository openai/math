module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensBench
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensCompass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Projecting the ribbon; lab day

The rest of the optical test of a design leg begun in Compass. Now
read out the ribbon estimates in lab variables:

* Field and patch data. In particular, even after final smoothing,
  the halo sees exactly the host unless near the bend, in a slab of
  width O(shutter).
* `Force`: tail estimates for capture.
* `Glass`: hollow estimates in the turned waist chart; supplies
  in particular the tape comparison `actual`.

Key to the first two is working in the tape region near the bend,
with power-small longitudinal displacement (`Dot`). The aim's U reads
phase label exactly on the sheet of zero screen coordinate, with
matching differential. Off the sheet the differential error pays for
grazing the fast phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

noncomputable section

-- begin internal

section
local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

-- Uniform context for estimates in a test (see Compass).

set_option linter.unusedSectionVars false
open scoped Accelerate

open Ep hiding design
open Filter Topology Gauge

namespace Run
open scoped Dominance EvRW VDom
open Kit Set Lab Ribbon
variable [Epoch] [Ingredients] [Ladder] [Run]

abbrev testCard := reel.test label

variable {q p x : ℋ (X 4)} {u t : ℋ ℝ}

/-! ## The sheet and its aim -/

lemma label_ok (h : Active u) : testCard.Label u :=
  h.mono (fun e => (e.trans (by linarith only [e, abs_nonneg (u)] : _ ≤ 8 * shutter)))

lemma d_mag (h : ¬ K.Lo 0 t) : K.Mag 0 (cell.s.d t) := by
  have c : Cv t 0 := cv_zero_iff.mpr fun b => h (by vdom [Dom.of_ordinary (G := K.g) b])
  have d : Cv (cell.s.d t) 1 := by simpa using! (c.const_mul Ep.rates.κ).rexp
  exact ⟨by vdom [Dom.of_ordinary (G := K.g) d.dom], lower d zero_lt_one⟩

lemma Dot.warm (h : Dot q) : ¬ Frost (rail label) (q 3) :=
  not_not.mpr (show _ ≲ cell.s.d (q 3) by vdom [(d_mag h.ruling).lo])

lemma Dot.patch (h : Dot q) :
    (reel.reed label).Patch (rail label) (fun _ => tube.emb) (fun _ => tube.back) q :=
  (product valid).drawn.patch h.on h.warm

namespace Dot
variable (h : Dot q)
include h

lemma fw : K.g.Drift ⊤ tube.emb q (fun _ => RI) RI⁻¹ :=
  h.patch.fw.high.onFiber

lemma bw : K.g.Drift ⊤ tube.back (tube.emb q) (fun _ => RI) RI⁻¹ :=
  (h.patch.right _ (by simp only [dist_self]; evt []; positivity)).1.high.onFiber

lemma det : K.Mag 0 (jac tube.emb q).det := h.patch.fw.det

lemma left : Ev (tube.back ∘ tube.emb =ᶠ[𝓝 q] id) := by
  evt [h.patch.left] with e
  exact (continuousAt_const.prodMk continuousAt_id).eventually e

lemma right : Ev (tube.emb ∘ tube.back =ᶠ[𝓝 (tube.emb q)] id) := by
  evt [(h.patch.right (tube.emb q) (by simp only [dist_self]; evt []; positivity)).2.1] with e
  exact (continuousAt_const.prodMk continuousAt_id).eventually e

lemma temporal : Ev (TemporalAt 2 rawMaster (tube.emb q)) := by
  simpa [E] using (patch_at h.near).temporal

end Dot

lemma ax_dot (h : Active u) : Dot (ax u) := by
  have z : Ev (xx (ax u) = 0) := by evt []; funext i; simp [xx, tx, ax]
  exact ⟨h, by vdom [z], by change ¬ K.Lo 0 (0 : ℋ ℝ); pay []⟩

lemma incident : Near (Ray.event 0 approach + offset) := by
  have e : Ev (tube.emb (ax rin) = Ray.event 0 approach) := by
    simpa [Focus.guide, Tube.mapX, turn_ax, rin] using focus.entrance
  have a : Active rin := by unfold Active rin; vdom
  evrw [← e]
  exact (ax_dot a).near

lemma aim_near (h : Near (x+offset)) :
    K.g.Drift 2 aim.aim x (fun _ => 1) 1 :=
  have i := incident
  (focus.aim (by unfold Near at h i; vdom [h, i])).1

lemma U_near (h : Near x) : K.g.Drift 2 U x (fun _ => 1) 1 := by
  unfold U; simp only [sub_eq_add_neg]
  apply Drift.translate
  exact (aim_near (by simpa)).apply 0

def cast [Cur] := aim.aim ∘ tube.emb

lemma Dot.cast_bound (h : Dot q) :
    K.g.Drift 2 cast q (fun _ => RI) RI⁻¹ := by
  have b := aim_near (show Near (tube.emb q + offset) from h.near)
  exact (b.raise_unit (t := RI) (by pay [])).comp (h.fw.lower le_top).fits_inv

lemma Dot.cast_D (h : Dot q) :
    K.g.Sym 1 (fderiv ℝ cast) q (fun _ => RI) 1 :=
  h.cast_bound.D_shift (by decide) (fun _ => by pay [])

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma seg_len {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x y : F} {a b r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖a • x + b • y‖ ≤ r := by
  simpa using convex_closedBall (0 : F) r (by simpa : x ∈ Metric.closedBall 0 r)
    (by simpa : y ∈ Metric.closedBall 0 r) ha hb e

lemma Dot.seg (h : Dot p) (k : Dot q) (e : Ev (x ∈ segment ℝ p q)) : Dot x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Active
    evt [h.front, k.front, e] with a b e
    obtain ⟨_, _, c, d, r, z⟩ := e; rw [← z]
    exact seg_len (x := p 0) (y := q 0) c d r a b
  · evt [h.screen, k.screen, e] with a b e
    obtain ⟨_, _, c, d, r, z⟩ := e; rw [← z]
    exact seg_len (x := xx p) (y := xx q) c d r a b
  · have a : Ev (‖x 3‖ ≤ max ‖p 3‖ ‖q 3‖) := by
      evt [e]
      obtain ⟨_, _, c, d, r, z⟩ := e; rw [← z]
      exact seg_len c d r (le_max_left ..) (le_max_right ..)
    vdom [a, h.ruling, k.ruling]

lemma cast_lip (h : Dot q) (k : Dot p) :
    cast q - cast p ≲ ‖q-p‖ :=
  dom_segment' fun x e =>
    let m := k.seg h e
    ⟨m.cast_bound.uc.diff (by decide),
      by simpa using m.cast_D.val.eval (show q-p ≲ _ from Dom.self_norm)⟩

lemma cast_D_lip (h : Dot q) (k : Dot p) :
    fderiv ℝ cast q - fderiv ℝ cast p ≲ RI * ‖q-p‖ :=
  dom_segment' fun x e =>
    let m := k.seg h e
    let d := m.cast_D
    ⟨d.uc.diff le_rfl,
      by simpa only [one_mul] using (d.drift.d1 le_rfl).eval (Dom.self_norm (x := q-p))⟩

/-! ### Reading the sheet -/

def spine (x : X 4) := ixt (x 0) 0 (x 3)

lemma spine_dot (h : Dot q) : Dot (spine q) := by
  refine ⟨h.front, ?_, h.ruling⟩
  unfold spine; simp only [xx_ixt, norm_zero]; vdom

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma spine_gap : q-spine q ≲ ‖xx q‖ := by
  apply Dom.pi
  intro i
  cases i using tx_cases
  · change q 0 - q 0 ≲ _; vdom
  · rename_i j
    have e : Ev ((q-spine q) (tx j) = xx q j) := by
      evt []; exact sub_eq_self.mpr (congrFun (xx_ixt ..) j)
    vdom [e]
  · change q 3 - q 3 ≲ _; vdom

lemma rides (h : Dot q) : Ev (cast (spine q) 0 = q 0 ∧
    xx (cast (spine q)) = aim.Y (aim.guide tube (q 0)) ∧
    jac cast (spine q) 0 = Pi.single 0 1) :=
  (focus.sheet h.front).rides _ h.ruling

lemma U_read (q : ℋ (X 4)) : Ev (U (E q) = cast q 0) := by
  evt []; unfold U E; rw [add_sub_cancel_right]; rfl

lemma Dot.U_err (h : Dot q) : U (E q) - q 0 ≲ ‖xx q‖ := by
  vdom [U_read q, (rides h).mono And.left, cast_lip h (spine_dot h), spine_gap (q := q)]

lemma y_cast (h : Dot q) (k : Dot p) :
    xx (cast q) - xx (cast p) ≲ ‖q-p‖ :=
  Dom.pi fun i => (cast_lip h k).coord (tx i)

lemma y_lip (a : Active u) (b : Active t) :
    aim.Y (aim.guide tube u) - aim.Y (aim.guide tube t) ≲ ‖u-t‖ := by
  simp only [Focus.guide, Tube.mapX, turn_ax]
  simpa only [ax, ← X.cons_sub, X.norm_cons, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    using! y_cast (ax_dot a) (ax_dot b)

lemma sep_err (h : Dot q) (a : Active (U (E q))) :
    sep (E q) ≲ ‖xx q‖ := by
  unfold sep
  have e : Ev (aim.Y (E q-offset) = xx (cast q)) := by
    evt []; unfold E; rw [add_sub_cancel_right]; rfl
  vdom [e, (rides h).mono (fun z => z.2.1), h.U_err,
    y_cast h (spine_dot h), spine_gap (q := q), y_lip a h.front]

abbrev pull [Cur] (q v : X 4) := fderiv ℝ tube.back (tube.emb q) v

lemma rewind (h : Dot q) (v : ℋ (X 4)) :
    Ev (Moves (fun x => tube.back (x-offset)) (E q) v q (pull q v)) := by
  evt [h.left, h.bw.uc.diff le_top] with l b
  exact (((Moves.id (E q) v).sub (.const _ _ offset)).change
    (add_sub_cancel_right ..) (sub_zero _)).trans
      ((Moves.of_diff b).change l.eq_of_nhds rfl)

/-- U-tangent directions graze the fast phase to within O(screen distance),
up to the chart loss RI. -/
lemma tangent (h : Dot q) (v : ℋ (X 4)) (b : v ≲ 1)
    (d : Ev (fderiv ℝ U (E q) v = 0)) :
    pull q v ≲ 1 ∧ pull q v 0 ≲ RI * ‖xx q‖ := by
  let w : ℋ (X 4) := pull q v
  have wb : w ≲ 1 := (h.bw.d1 le_top |>.eval b).trans (by pay [])
  refine ⟨wb, ?_⟩
  have z : Ev (fderiv ℝ cast q w 0 = 0) := by
    evt [d, rewind h v, h.right, h.cast_bound.uc.diff (by decide)] with d r e c
    have f : U =ᶠ[𝓝 (E q)] fun x => cast (tube.back (x-offset)) 0 := by
      have t : Tendsto (· - offset) (𝓝 (E q)) (𝓝 (tube.emb q)) := by
        simpa [E] using (continuousAt_id (x := E q)).sub_const offset
      filter_upwards [t.eventually e] with x a using congrArg aim.U a.symm
    exact ((r.trans ((Moves.of_diff c).apply 0)).congr f).velocity.symm.trans d
  have s : Ev (fderiv ℝ cast (spine q) w 0 = w 0) := by
    evt [rides h] with e
    rw [← jac_mv, Mat.mv, e.2.2]
    simp [Pi.single_apply]
  have a := ((cast_D_lip h (spine_dot h)).eval wb).coord 0
  change fderiv ℝ cast q w 0 - fderiv ℝ cast (spine q) w 0 ≲ _ at a
  change w 0 ≲ _
  evrw [s, z] at a
  dominance only [a, spine_gap (q := q)]

/-! ### The nice fields: localization even after final smoothing -/

lemma sighting (h : Halo x) (a : ¬ Ev (realG =ᶠ[𝓝 x] host)) :
    ∃ y : ℋ (X 4), signal y ∧ K.Negl (x-y) := by
  have r : Ev (∃ y : X 4, dist y x < glossRad ∧ uWavesOn knob y ≠ 0) := by
    evt [Ev.not_iff.mpr a, ray_germ h, tapes.total] with a e t
    by_contra! d
    apply a; refine e.trans ?_
    have n : gUNiceOn knob =ᶠ[𝓝 x] gHostNiceOn knob := by
      apply narrow_local
      intro y l
      rw [t, Pi.add_apply, d y l, add_zero]
    exact n.mono fun _ k => congrArg ER.unpack k
  obtain ⟨y, b⟩ := Ev.exists_iff.mp r
  exact ⟨y, Ev.not_iff.mp (b.mono fun h g => h.2 g.eq_of_nhds),
    by vdom [b.mono And.left, glossRad_negl]⟩

lemma same (h : Halo x) (a : ¬ Ev (realG =ᶠ[𝓝 x] host)) :
    Near x ∧ Ev (|U x| ≤ 7.05 * shutter) := by
  obtain ⟨y, s, d⟩ := sighting h a
  obtain ⟨q, k, e, b⟩ := signal_location (halo_change h (by vdom [d])) s
  evrw [e] at d
  have n := k.near
  constructor
  · unfold Near; unfold Near at n; vdom [n, d]
  have lip : U x - U (E q) ≲ 1 * ‖x-E q‖ := by
    apply dom_diff Dom.self_norm
    intro z l
    have p := U_near (show Near z by unfold Near; unfold Near at n; vdom [n, d, l])
    exact ⟨p.uc.diff (by decide), p.d1_one (by decide)⟩
  vdom [d, lip, b, k.U_err, k.screen]

/-! ## Wave estimates on the pocket -/

open ER

lemma tested : testCard.Valid := (product valid).test

lemma graph : testCard.Graph 0 (fun _ => tube) (reel.inc label) (fun _ => fields) :=
  full.graph valid

lemma strong :
    testCard.Strong 0 (fun _ => tube) (reel.inc label) (fun _ => fields) :=
  graph.strong tested (product valid).geometry (full.inc valid)

lemma bounds : testCard.Bounds (0 : ℋ (X 0)) (fun _ => fields) :=
  strong.toBounds

lemma Dot.inside (h : Dot q) : testCard.In q :=
  ⟨h.box.mono And.left, 0, by simpa using! h.box.mono (fun b => b.2)⟩

-- Read a test-card jet on its tape variables; write the gauge as K.g.

local notation "readCard" => Sym.onFiber (P := K.g)

lemma size : Ev (testCard.s.ℓ = ℓ) := price_eq.mono fun e => congrArg waist e

lemma taper : Ev (testCard.taper = tp) := size.mono fun e => congrArg (Shutter.T _) e

lemma wave_period : Ev (cell.s.lam = lam) := size.mono fun e => congrArg (diffB * ·^2) e

-- Screen cost interpolates from maximal on axis to a softer price off it;
-- localization factor zoom decays off axis.

abbrev fee [Cur] (x : X 4) := testCard.s.W RI x
abbrev zoom [Cur] (x : X 4) := testCard.s.rh x

lemma fee_low : RI ≲ fee q := (tested.W q).2.1

lemma fee_high : fee q ≲ ℓ⁻¹ := by
  evrw [← size]; exact (tested.W q).2.2

lemma fee_tail (b : ℓ ^ (0.95 : ℝ) ≲ ‖xx q‖) :
    fee q ≲ ℓ ^ (-0.951 : ℝ) := by
  change max RI (diffB / (diffB * testCard.s.ℓ + ‖xx q‖)) ≲ _
  evrw [size]
  exact Dom.max (by pay []) (by pay [b])

lemma zoom_le : zoom q ≲ 1 ∧ zoom q * ‖xx q‖ ≲ diffB * ℓ := by
  unfold zoom Span.rh
  evrw [size, show Ev (testCard.s.B = diffB) from .all rfl]
  constructor <;> pay []

lemma dt (h : Dot q) : K.Mag 0 (testCard.s.dt (q 3)) := by
  change K.Mag 0 (cell.s.d (q 3) ^ (Source.m Ep.rates))
  pay [d_mag h.ruling, show Ev (0 < cell.s.d (q 3)) from .all (Real.exp_pos _)]

lemma tape_sym : K.g.Sym ⊤ cell.tape q (fun _ => RI) 1 :=
  Case.sym_tape (show shutter⁻¹ ≲ _ by pay []) (show width⁻¹ ≲ _ by pay [])

lemma caps (h : Dot q) (i : Fin 4) :
    testCard.s.slow testCard.R q i ≲ RI ∧
    testCard.s.edge testCard.R q i ≲ fee q := by
  have d : cell.s.d (q 3) ≲ testCard.s.par q i := (tested.par h.inside.2 i).2.2
  have e :
      testCard.s.slow testCard.R q i * testCard.s.par q i ≲ RI ∧
      testCard.s.edge testCard.R q i * testCard.s.par q i ≲ fee q :=
    (tested.caps h.inside.2 i).2.2.2.2.2
  constructor
  · dominance only [d, d_mag h.ruling, e.1]
  · dominance only [d, d_mag h.ruling, e.2]

lemma frm (h : Dot q) :
    K.g.Sym ⊤ (fun y => (tube.frm y).inv) q (fun _ => RI) RI := by
  have d := (product valid).geometry.frm_inv _ h.inside [] (by simp)
  have a : K.g.Sym ⊤ (fun y => (tube.frm y).inv) q (testCard.s.slow RI q)
      (R0 ^ (0.000001 : ℝ) * 1) :=
    d.onFiber
  exact (a.cost (fun i => (caps h i).1)).mono (by pay [])

-- Low-frequency and oscillatory parts, recorded (cell tape applied),
-- in spacetime frame at the tape point.

def edge [Cur] (y : X 4) : Mat 4 :=
  cell.tape y • Mat.pull (unpack (fields.p y)) (tube.frm y).inv

def beat [Cur] (z : X 4 × ℝ) : Mat 4 :=
  cell.tape z.1 • Mat.pull (unpack (fields.h z)) (tube.frm z.1).inv

lemma edge_sym (h : Dot q) :
    K.g.Sym ⊤ edge q (fun _ => fee q) (soft * ℓ * tp (q 0)^2) := by
  have d : K.g.Sym ⊤ (tensor fields.p) q (fun _ => fee q) (testCard.pRad q) := by
    apply tensor_sym; apply Sym.pi; intro i
    refine ((readCard (bounds.p i q h.inside 0)).cost (fun j => (caps h j).2)).mono ?_
    change 1 * _ / (fee q) ^ band i * _ ≲ _
    pay [fee_low (q := q)]
  refine ((tape_sym.cost (fun _ => fee_low)).smul
    (d.pull ((frm h).cost (fun _ => fee_low)))).mono ?_
  unfold Ribbon.Test.pRad
  change 1 * (RI * ((testCard.s.dt _ ^ _ * testCard.s.ℓ * _ * RI ^ _) * RI)) ≲ _
  evrw [taper, size]
  pay! [dt h, show Ev (0 < testCard.s.dt (q 3)) from .all (Real.rpow_pos_of_pos (Real.exp_pos _) _)]

lemma pcap (i : Fin 4) : testCard.s.core testCard.R i ≲ pCap i := by
  change testCard.s.core RI i ≲ _
  unfold Span.core pCap; evrw [size]
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last] <;> pay []

def tune [Cur] : Fin 4 ⊕ Unit → ℝ :=
  Sum.elim (fun _ => ℓ⁻¹) (fun _ => 1)

lemma beat_sym (h : Dot q) (ψ : ℋ ℝ) :
    K.g.Sym ⊤ beat (q, ψ) tune (soft * ℓ^(1.5 : ℝ) * tp (q 0) * zoom q) := by
  have k := readCard (bounds.h q h.inside ψ 1)
  have d : K.g.Sym ⊤ (fun z => unpack (fields.h z)) (q, ψ) tune _ :=
    .pi fun _ => .pi fun _ => (k.apply _).cost (by
      rintro (i | i)
      · exact (pcap i).trans (pCap_top i)
      · exact .refl)
  have p : K.g.Fits ⊤ Prod.fst (q, ψ) tune (fun _ => ℓ⁻¹) := Fits.id.fst
  refine (((tape_sym.cost (fun _ => by pay [])).comp p).smul
    (d.pull (p.then_sym ((frm h).cost (fun _ => by pay []))))).mono ?_
  unfold Ribbon.Test.hRad
  change 1 * (RI * ((1 * (testCard.s.dt _ * testCard.s.ℓ ^ _ * _ * RI ^ _) *
    (testCard.s.rc q * zoom q)^1) * RI)) ≲ _
  evrw [taper, size]
  have d : testCard.s.rc q ≲ 1 := (tested.rc h.inside).2.1
  pay! [dt h, d]

omit [Epoch] [Ingredients] [Ladder] [Run] in
lemma unframed (f : Mat 4) (g : Ten ℝ) :
    unpack (inBase f g) = Mat.pull (unpack g) f.inv :=
  unpack_pack_eq (Mat.Symm.pull (unpack_swap _) _)

lemma movies_aux [Cur] (x : X 4) (z : ℝ) :
    cell.tape x • unpack (inBase (tube.frm x) (fields.q x z)) =
      edge x + beat (x, z) := by
  rw [unframed]
  unfold edge beat
  rw [← smul_add, ← Mat.add_pull]; rfl

abbrev film [Cur] (q : X 4) := edge q + beat (q, q 0 / lam)
abbrev waves := (tensor (uWavesOn knob) : ℋ Field)

lemma movies (h : Dot q) :
    Ev (waves =ᶠ[𝓝 (E q)] (fun x => film (tube.back (x-offset)))) := by
  evt [recording h.box, wave_period] with r l
  filter_upwards [r] with x e
  change unpack (uWavesOn knob x) = _
  rw [e]
  let z := tube.back (x-offset)
  change cell.tape z • unpack (inBase _ (fields.q z (z 0 / cell.s.lam + 0))) = _
  rw [movies_aux, add_zero, l]

/-! ### Projecting the acceleration -/

lemma velocity (h : Dot q) (v : ℋ (X 4)) :
    Ev (Moves waves (E q) v (film q)
      (fderiv ℝ edge q (pull q v) +
        fderiv ℝ beat (q, q 0 / lam) (pull q v, pull q v 0 / lam))) := by
  evt [movies h, rewind h v, (edge_sym h).uc.diff le_top,
    (beat_sym h (q 0 / lam)).uc.diff le_top] with g r a b
  let w := pull q v
  have dk : Moves (fun x => x 0 / lam) q w (q 0 / lam) (w 0 / lam) := by
    simpa [div_eq_mul_inv] using ((Moves.id q w).apply 0).mul (.const _ _ lam⁻¹)
  exact (r.trans ((Moves.of_diff a).add
    (((Moves.id q w).pair dk).trans (.of_diff b)))).congr g

-- A direct all-component bound for variation with phase frozen;
-- differentiating phase costs 1/lam, paid by localization × grazing.

lemma beat_lip (h : Dot q) (ψ : ℋ ℝ) (v : ℋ (X 4)) (b : v ≲ 1)
    (d : v 0 ≲ RI * ‖xx q‖) :
    fderiv ℝ beat (q, ψ) (v, v 0 / lam) ≲
      soft^2 * ℓ^(0.5 : ℝ) * tp (q 0) := by
  have a := beat_sym h ψ
  have z := (a.pd (.inr ()) (l := 0) le_top).val
  change _ ≲ _ * 1 at z
  have c (i) : soft * ℓ^(1.5 : ℝ) * tp (q 0) * zoom q * tune i ≲
      soft * ℓ^(0.5 : ℝ) * tp (q 0) := by
    rcases i with i | i <;> simp only [tune, Sum.elim_inl, Sum.elim_inr] <;>
      pay [(zoom_le (q := q)).1]
  have k := (a.drift.D_shift (l := 0) le_top c).val.eval (b.prodMk Dom.zero)
  evrw [show Ev (fderiv ℝ beat (q, ψ) (v, v 0 / lam) =
      fderiv ℝ beat (q, ψ) (v, 0) + (v 0 / lam) • pd (.inr ()) beat (q, ψ)) by
    evt []; unfold pd; rw [← map_smul, ← map_add]
    congr 1; simp]
  pay! [z, k, d, (zoom_le (q := q)).2]

lemma V_nn' (u : ℋ ℝ) : Ev (0 ≤ V u) := .all (Shutter.V_nonneg shutter_pos _)

abbrev env [Cur] (u : ℝ) := V u + ℓ ^ (0.91 : ℝ)

lemma taper_env (u : ℋ ℝ) : tp u ^ 2 ≲ env u := by
  unfold env
  refine (pulse.T_V u).trans ?_
  change V u + ℓ ^ 60 ≲ _
  pay [V_nn' u]

lemma overlap (h : Dot q) : tp (q 0)^2 ≲ env (U (E q)) := by
  have d : tp (q 0) ≲ tp (U (E q)) :=
    .of_ordinary (pulse.T_near _ _ (by pay [h.U_err, h.screen]))
  pay [d, taper_env (U (E q))]

lemma env_lo (u : ℋ ℝ) : ℓ ^ (0.91 : ℝ) ≲ env u := by
  unfold env; pay [V_nn' u]

lemma screen (h : Dot q) (a : Ev (|q 0| ≤ 7 * shutter))
    (d : Ev (7.5 * shutter < |U (E q)| ∨ ℓ ^ (0.95 : ℝ) ≤ ‖sep (E q)‖)) :
    ℓ ^ (0.95 : ℝ) ≲ ‖xx q‖ := by
  have b : Ev (|U (E q)| ≤ 7.5 * shutter) := by vdom [h.U_err, h.screen, a]
  vdom [d, b, sep_err h (by unfold Active; vdom [b])]

lemma remainder (h : Halo x) :
    K.g.Sym ⊤ (realG - host - waves) x (fun _ => 1) (ℓ ^ 30) := by
  obtain ⟨a, b⟩ := smooth_noise h (r := ℓ ^ 30) (by pay [])
  refine (a.sub b).congr ?_
  evt [tapes.total] with e
  have p : uRaw = hostRaw + waves := by unfold uRaw; rw [e]; rfl
  change _ =ᶠ[𝓝 x] realG - uRaw - (host - hostRaw)
  rw [p]
  exact (show realG - host - waves = _ by abel).eventuallyEq

-- Here r budgets both terms: slow background modulation of rate `fee`
-- (the `edge`), and the fast carrier at the better of the two target rates.

lemma write_deriv (h : Dot q)
    {r : ℋ ℝ} (lo : ℓ ^ (0.005 : ℝ) ≲ r) (hi : soft*ℓ*fee q ≲ r)
    {v : ℋ (X 4)} (b : K.Bd 0 v) (d : Ev (fderiv ℝ U (E q) v = 0)) :
    fderiv ℝ (realG-host) (E q) v ≲ r * env (U (E q)) := by
  have c : v ≲ 1 := by pay [b]
  obtain ⟨bw, t⟩ := tangent h v c d
  have s := remainder h.halo
  have k := ((s.uc.diff le_top).and (velocity h v)).mono fun z =>
    ((Moves.of_diff z.1).add z.2).velocity
  change Ev (fderiv ℝ ((realG-host-waves)+waves) _ _ = _) at k
  simp only [sub_add_cancel] at k
  evrw [k]
  have e := env_lo (U (E q))
  refine Dom.add (((s.drift.d1_one le_top).eval c).trans (by pay [lo, e])) (Dom.add ?_ ?_)
  · exact (((edge_sym h).drift.d1 le_top).eval bw).trans (by pay [hi, overlap h])
  · exact (beat_lip h _ _ bw t).trans (by pay [lo, overlap h, e])

lemma write (h : Dot q) (a : Ev (|q 0| ≤ 7 * shutter)) : Force (E q) := by
  refine ⟨?_, write_deriv h (by pay []) (by pay [fee_high (q := q)]), ?_⟩
  · have l : waves (E q) ≲ ℓ ^ (0.99 : ℝ) := by
      evrw [(velocity h 0).mono (·.value)]
      unfold film
      pay! [(edge_sym h).val, (beat_sym h (q 0 / lam)).val, (zoom_le (q := q)).1, tp_bd (q 0)]
    have m : realG (E q) - host (E q) - waves (E q) ≲ ℓ ^ 30 := (remainder h.halo).val
    pay [m, l]
  · exact fun b d z => write_deriv h .refl (by pay [fee_tail (screen h a z)]) b d

lemma force (h : Near x) : Force x := by
  by_cases s : signal x
  · obtain ⟨_, k, e, a⟩ := signal_location (halo_near h) s
    evrw [e]; exact write k a
  -- No signal: only the remainder survives.
  have g : Ev (waves =ᶠ[𝓝 x] 0) := (not_not.mp s).mono fun e =>
    e.mono fun _ he => congrArg unpack he
  have p : K.g.Sym ⊤ (realG-host) x (fun _ => 1) (ℓ^30) :=
    (remainder (halo_near h)).congr (g.mono fun e => by
      simpa using (EventuallyEq.refl _ (realG-host)).sub e.symm)
  have d {v : ℋ (X 4)} (b : K.Bd 0 v) := (p.drift.d1_one le_top).eval (show v ≲ 1 by pay [b])
  exact ⟨p.val.trans (by pay []),
    fun b _ => (d b).trans (by pay [V_nn' (U x)]),
    fun b _ _ => (d b).trans (by pay [V_nn' (U x)])⟩

/-! ## The hollow

Compare in the turned waist chart. Here q is in the hollow in
**turned** variables; τ q is the tape point of the previous section.
-/

namespace Window
open scoped Est

variable (h : Hollow q)
include h

lemma test_hollow : testCard.Hollow q := by
  refine ⟨label_ok h.1, ?_⟩
  change Ev (‖xx q‖ ≤ testCard.s.ℓ ∧ _ ≤ testCard.s.ℓ)
  evt [size, h.2] with e b
  rw [e]
  have d : ‖X.tail q‖ ≤ ℓ := b.trans (by linarith only [ell_pos])
  exact ⟨(pi_norm_le_iff_of_nonneg ell_pos.le).mpr
    (fun i => (norm_le_pi_norm (X.tail q) i.castSucc).trans d),
    (norm_le_pi_norm (X.tail q) 2).trans d⟩

abbrev τ [Cur] := turn aim.O

lemma half_box : Ev (‖xx (τ q)‖ ≤ width/2) := by
  have d : Ev (2*testCard.s.ℓ ≤ width/2) := by evrw [size]; pay []
  evt [orth, (test_hollow h).2, d] with a b d
  unfold τ
  rw [xx_turn]
  exact (orth_mv_norm a _).trans ((mul_le_mul_of_nonneg_left b.1 (by norm_num)).trans d)

lemma dot : Dot (τ q) := by
  have k : Ev (|q 3| ≤ testCard.s.ℓ) := (test_hollow h).2.mono And.right
  refine ⟨h.1, by vdom [half_box h], ?_⟩
  evrw [size] at k
  change ¬ K.Lo 0 (q 3); pay [k]

abbrev map [Cur] := tube.mapX aim.O

omit h in
lemma twist : K.g.Fits ⊤ τ q (fun _ => RI) (fun _ => RI) := by
  refine Drift.fits (s := RI⁻¹) ?_ (fun _ => by pay [])
  unfold τ; simp only [turn_eq]
  refine Drift.of_linear (turnM aim.O).clm (fun i => ?_)
  have n : turnM aim.O ≲ 1 :=
    Dom.of_le (by evt [orth] with a; simpa using orth_norm _ (turnM_orth _ a))
  exact (n.mv (.const _)).trans (by pay [])

lemma chart : K.g.Drift ⊤ map q (fun _ => RI) RI⁻¹ := (dot h).fw.comp twist

lemma global : K.g.Drift ⊤ patch q (fun _ => RI) RI⁻¹ :=
  (chart h).add (.const _)

lemma chart_jac : K.g.Sym ⊤ (jac map) q (fun _ => RI) 1 :=
  Sym.pi fun i => Sym.pi fun j => ((chart h).pd j le_top).apply i |>.mono (by pay [])

lemma rank : K.Mag 0 (jac map q).det := by
  have z : Ev ((turnM aim.O).det * (turnM aim.O).det = 1) := by
    evt [orth] with a
    simpa [Mat.det_mm, Mat.det_tp] using congrArg Mat.det (turnM_orth _ a)
  have t : Ev ((jac map q).det =
      (jac tube.emb (τ q)).det * (turnM aim.O).det) := by
    evt [(dot h).fw.uc.diff le_top] with d
    change (jac (tube.emb ∘ turn aim.O) q).det = _
    rw [jac_comp d (turn_reg _ _ 1).diff1, Mat.det_mm, jac_turn]
  vdom [t, z, (dot h).det]

lemma det : Ev ((jac map q).det ≠ 0) := by vdom [rank h]
lemma back : Ev (∀ᶠ z in 𝓝 q, tube.back (map z) = τ z) := by
  evt [(dot h).left] with l; exact (turn_reg _ _ 0).continuousAt.eventually l

lemma map_near : Near (patch q) := (dot h).near
lemma halo : Halo (patch q) := (dot h).halo

lemma master_metric : Ev (MetricAt 2 rawMaster (map q)) :=
  (dot h).temporal.mono fun t => t.metricAt

lemma gm : Ev (MetricAt 2 G q) := by
  evt [master_metric h, (chart h).uc 3 le_top, det h] with t c d
  exact t.pull c d

lemma physical_metric : Ev (MetricAt 2 Lab.physical (patch q)) := by
  evt [temporal (halo h)] with a
  apply TemporalAt.metricAt; exact a.smul (by est) (Real.exp_pos _)

lemma rm : Ev (MetricAt 2 rad q) := by
  evt [physical_metric h, (global h).uc 3 le_top, jac_patch_eq, det h] with t c e d
  exact t.pull c (by rw [e]; exact d)

lemma ric_low : K.Negl (ric rad q) := by
  have e : Ev (ric rad q = (ric Lab.physical (patch q)).pull (jac map q)) := by
    evt [physical_metric h, (global h).uc 3 le_top, jac_patch_eq, det h] with t c e d
    rw [← e] at d ⊢
    exact ric_pull t c d
  evrw [e]
  intro a
  exact .of_dom (((ricci (halo h) a).dom.pull (chart_jac h).val).trans (by pay []))

lemma base : Ev (tube.base.metric =ᶠ[𝓝 (map q)] fun x => hostRaw (x+offset)) := by
  simpa [patch] using host_metric (halo h)

lemma fac : K.g.Sym ⊤ factor (map q) (fun _ => 1) 1 :=
  Sym.of_ordinary (by simpa [patch] using factor_sym (map_near h))

lemma base_high : K.g.Sym ⊤ rawMaster (map q) (fun _ => RI) 1 := by
  have a : K.g.Sym ⊤ tube.base.metric (map q) (fun _ => RI) 1 :=
    (Sym.translate (tensor_sym (test.uncut.raw.host.high (seat_macro (halo h))))).congr (base h)
  exact ((((fac h).cost (fun _ => by pay [])).smul a).mono (by pay []))

lemma ambient : K.g.Sym ⊤ G q (fun _ => RI) 1 :=
  (((base_high h).comp ((chart h).fits (fun _ => by pay []))).pull (chart_jac h)).mono (by pay [])

/-! Edge and waist bounds from hollow estimates. -/

omit h in
lemma shuttered : testCard.Shuttered :=
  have d : Dot (ax 0) := ax_dot (by unfold Active; vdom)
  ⟨tested, fun _ _ i => Fin.elim0 i, d.inside.2, .all rfl⟩

abbrev lens_plan [Cur] := uPlan knob label

omit h in
lemma display :
    testCard.WaistEst (0 : ℋ (X 0)) (fun _ => lens_plan.ann) (fun _ => P) ∧
    testCard.HollowEst (0 : ℋ (X 0)) (fun _ => osc) := by
  unfold P osc
  evrw [show Ev (aim.O = lens_plan.ann.O) from plan.rotation]
  apply Ribbon.Test.waist_est (lift := fun _ => uLift knob label) shuttered
    (product valid).geometry plan.fermi plan.ann
  change testCard.Strong 0 (fun _ : X 0 => tube)
    (fun _ => lens_plan.ann.incoming testCard.s tube (uLift knob label)) _
  evrw [← show Ev (uIncOn knob label =
    lens_plan.ann.incoming testCard.s tube (uLift knob label)) from plan.inc]
  exact strong

omit h in
lemma display_loss : testCard.hollowLoss ≲ soft := by
  change RI ^ (10 ^ 35 : ℝ) ≲ _
  pay []

lemma p_sym : K.g.Sym ⊤ P q pCap (soft * ℓ * tp (q 0)^2) :=
  ((readCard (display.1.all q (test_hollow h))).cost pcap).mono (by
    evrw [size, taper]; pay [display_loss])

lemma p_rest (i j) (n : i ≠ 0 ∨ j ≠ 0) :
    K.g.Sym ⊤ (fun y => P y i j) q pCap (soft * ℓ^2 * tp (q 0)^2) :=
  ((readCard (display.1.rest q (test_hollow h) i j n)).cost pcap).mono (by
    evrw [size, taper]; pay [display_loss])

lemma p_step (i : Fin 2) :
    pd (tx i) P q 0 0 - pd (tx i) P (ax (q 0)) 0 0 ≲ 1 := by
  have d {z : ℋ (X 4)} (hz : Hollow z) :
      pd (tx i) P z 0 0 - Lab.W (z 0) * lens_plan.ann.w i ≲ 1 :=
    (readCard (display.1.grad z (test_hollow hz) i)).val.trans (by
      evrw [size, taper]; pay [tp_bd (z 0)])
  have b : Hollow (ax (q 0)) := ⟨h.1, h.2.mono fun e => by
    simpa [ax] using (norm_nonneg _).trans e⟩
  apply ((d h).sub (d b)).congr
  evt []; exact sub_sub_sub_cancel_right ..

lemma mixed (i) : K.Bd 0 (pd 3 (pd (tx i) P) q 0 0) :=
  .of_dom ((readCard (display.1.mixed q (test_hollow h) i)).val.trans (by
    evrw [size, taper]; pay [tp_bd (q 0)]))

lemma osc_sym (ψ : ℋ ℝ) :
    K.g.Sym ⊤ osc (q, ψ) hCap (soft * ℓ ^ (1.5 : ℝ) * tp (q 0)) := by
  refine ((readCard (display.2.all q (test_hollow h) ψ)).cost ?_).mono ?_
  · rintro (i | i)
    · exact (pcap i).trans (pCap_sly i)
    · exact Dom.refl
  · evrw [size, taper]; pay [display_loss]

lemma h_rest (i j) (a : i ≠ 0) (b : j ≠ 0) (ψ : ℋ ℝ) :
    osc (q, ψ) i j ≲ soft * ℓ ^ (2.5 : ℝ) :=
  (readCard (display.2.rest q (test_hollow h) ψ i j a b)).val.trans (by
    evrw [size, taper]; pay [display_loss, tp_bd (q 0)])

omit h in
lemma per : Ev (Cyc.Per osc) := by
  evt [graph.per] with e; intro x ψ
  unfold osc Tube.hX pullMetric natural Tube.push
  simp only
  rw [e 0]

def scan [Cur] (q : X 4) : Mat 4 →ₗ[ℝ] Mat 4 where
  toFun g := (factor (map q) • g).pull (jac map q)
  map_add' := by intros; rw [smul_add, Mat.add_pull]
  map_smul' := by intros; rw [smul_comm, Mat.smul_pull]; rfl

def develop [Cur] (q : X 4) : Ten ℝ →ₗ[ℝ] Mat 4 where
  toFun w := scan q (Mat.pull (unpack w) (tube.frm (τ q)).inv)
  map_add' := by intros; rw [← map_add, ← Mat.add_pull]; rfl
  map_smul' := by intros; rw [RingHom.id_apply, ← map_smul, ← Mat.smul_pull]; rfl

omit h in
lemma develop_osc [Cur] (x : X 4) (ψ : ℝ) (e : tube.back (map x) = τ x) :
    osc (x, ψ) = develop x (fields.h (τ x, ψ)) := by
  change scan x (unpack (inBase _ (fields.h (tube.back (map x), ψ)))) = _
  rw [unframed, e]
  rfl

lemma h_cont : Ev (Continuous (fun t => fields.h (τ q, t))) := by
  refine (show Ev (∀ t, ContinuousAt (fun s => fields.h (τ q, s)) t) from ?_).mono
    (fun d => continuous_iff_continuousAt.mpr d)
  rw [Ev.forall_iff]; intro t
  exact (readCard (bounds.h _ (dot h).inside t 0)).uc.continuous.mono fun a =>
    a.comp (continuousAt_const.prodMk continuousAt_id)

omit h [Epoch] [Ingredients] [Ladder] [Run] in
lemma mean_map_zero {f : X 4 × ℝ → Ten ℝ} {g : X 4 × ℝ → Mat 4} {x y : X 4}
    (m : Cyc.mean f y = 0) (c : Continuous (fun t => f (y, t)))
    (L : Ten ℝ →ₗ[ℝ] Mat 4) (e : ∀ t, g (x, t) = L (f (y, t))) :
    Cyc.mean g x = 0 := by
  have a := Cyc.mean_clm c L.toContinuousLinearMap
  rw [m, map_zero] at a
  exact (Cyc.mean_congr (g := fun z => L (f (y, z.2))) e).trans a

lemma mean : Ev (Cyc.mean osc q = 0) := by
  evt [graph.mean, back h, h_cont h] with m b c
  exact mean_map_zero (congrFun (m 0) (τ q)) c (develop q)
    (fun t => develop_osc q t b.self_of_nhds)

/-! Tape and raw pullback. -/

def tail [Cur] (x : X 4) := osc (x, x 0 / lam)
def noise [Cur] (x : X 4) := scan x ((realG-uRaw) (patch x))

omit h in
lemma exposure [Cur] (x : X 4) (e : tube.back (map x) = τ x) :
    scan x (film (τ x)) = cell.tape (τ x) • (P x + tail x) := by
  rw [tail, develop_osc _ _ e, film, edge, beat, map_add, map_smul, map_smul, smul_add]
  have a : P x = scan x (Mat.pull (unpack (fields.p (τ x))) (tube.frm (τ x)).inv) := by
    change scan x (unpack (inBase _ (fields.p (tube.back (map x))))) = _
    rw [unframed, e]
  rw [a]; rfl

lemma portrait : Ev ((fun x => rad x - low x - tail x) =ᶠ[𝓝 q] fun x =>
    noise x + (cell.tape (τ x)-1) • (P x + tail x)) := by
  evt [jac_patch_eq, movies (dot h), back h, base h, tapes.total,
    (global h).uc.continuous, (chart h).uc.continuous] with j w b r t cp cm
  change waves =ᶠ[𝓝 (patch q)] _ at w
  have e : uRaw = hostRaw + waves := by unfold uRaw; rw [t]; rfl
  filter_upwards [cp.eventually w, b, cm.eventually r] with x ex k m
  have wx : waves (patch x) = film (τ x) := by
    rw [ex]; change film (tube.back ((map x + offset)-offset)) = _
    rw [add_sub_cancel_right, k]
  have rx : rad x = scan x (realG (patch x)) := by
    unfold rad pullMetric Lab.physical Transmit.physical
    rw [j, show 2*(design.t-patch x 0) = -2 * map x 0 by
      change 2*(_ - (map x 0 + design.t)) = _; ring]
    rfl
  have g : low x = scan x (hostRaw (patch x)) + P x := congrArg (fun z => scan x z + P x) m
  rw [rx, g, noise, e, Pi.sub_apply, Pi.add_apply, wx, map_sub, map_add,
    exposure x k, sub_smul, one_smul]
  abel

lemma noise_sym : K.g.Sym ⊤ noise q (fun _ => RI) (ℓ ^ 30) := by
  have d := (smooth_noise (halo h) (r := ℓ ^ 30) (by pay [])).1
  exact ((((fac h).comp ((chart h).fits (fun _ => by pay []))).smul
    (d.comp ((global h).fits (fun _ => by pay [])))).pull (chart_jac h)).mono (by pay [])

omit h in
lemma tape_hollow : K.g.Sym ⊤ (fun y => cell.tape (τ y)-1) q (fun _ => RI) 1 :=
  (tape_sym.comp twist).sub (.fixed 1)

omit h in
lemma rate (i) : RI ≲ fast i := by pay [fast_bot i]

lemma tape_error : K.g.Sym ⊤ (fun x => (cell.tape (τ x)-1) • (P x + tail x)) q fast (ℓ ^ 10) := by
  by_cases a : Ev (|q 0| ≤ 4 * shutter)
  · refine Sym.zero.congr ?_
    evt [a, half_box h, tape_length (dot h).ruling] with a b t
    have w : 0 < width := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos H.pos _) _
    have c : cell.Clear (τ q) := ⟨⟨a, b⟩, t⟩
    filter_upwards [(turn_reg _ _ 0).continuousAt.eventually
      (Case.tape_germ_one (c := cell) shutter_pos w c)] with x e
    change cell.tape (τ x) = 1 at e
    rw [e, sub_self, zero_smul]
  · have b := tp_tail (u := q 0) (by
      evt [Ev.not_iff.mpr a] with a
      linarith only [a, shutter_pos])
    have d : K.g.Sym ⊤ P q fast (ℓ ^ 10) :=
      ((p_sym h).cost pCap_fast).mono (by pay [b])
    have z : K.g.Sym ⊤ tail q fast (ℓ ^ 10) :=
      (phase_fits.then_sym (osc_sym h _)).mono (by pay [b])
    exact ((tape_hollow.cost rate).smul (d.add z)).mono (by pay [])

lemma image : Glass q where
  ambient := (ambient h).cost (fun _ => by pay [])
  gm := gm h
  rm := rm h
  ric := ric_low h
  jac_patch := by evrw [jac_patch_eq]; exact (chart_jac h).cost (fun _ => by pay [])
  uc_patch := (global h).uc
  back := back h
  rank := by evrw [jac_patch_eq]; exact rank h
  p := p_sym h
  p_rest := p_rest h
  p_step := p_step h
  mixed := mixed h
  h := osc_sym h
  h_rest := h_rest h
  mean := mean h
  actual :=
    ((((noise_sym h).cost rate).mono (by pay [])).add
      (tape_error h)).congr (portrait h)

end Window

/-! ## Test complete -/

lemma ready : Lab.Ready :=
  let ⟨a, b, c, d⟩ := speeds
  let ⟨w, m, n⟩ := span_of_compact compact
  ⟨model_reg, test.uncut.nice.host.regular,
    model_low, host_low, host_vs, ok, w, m, n, a, c, b, d,
    live, coeff, Window.image, fun e => fields_at e (same e), patch_at,
    Window.per, focus⟩

lemma armed : Lab.Armed := ⟨force, sky⟩

end Run

lemma lab [Epoch] [Ingredients] : LabDay where
  bench := Ingredients.bench
  test {k p i g} t a := by
    let : Run := ⟨k, p, i, g, t, a⟩
    exact ⟨Run.ready, Run.armed, Run.safe, Run.nominal, Run.halo_tip⟩

end

-- end internal

/-- Usually, for any choice of test data, we can successfully make a test
with them (supply `Lab.Ready`, `Lab.Armed`, and regional properties). -/
public theorem labDay : Usually LabDay := /-impl-/
  Ingredients.usually.mono fun _ => lab

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
