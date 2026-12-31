module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Optics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScreenPoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrioAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenPolarizationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Split geometry and direction choice

We split the outgoing null covector at the seat center. Each half
pulls through the respective label map; the two label covectors
give the fast directions. All transverse geometry is stable;
compare to the reference centered at the print vertex, using
the same split parameters `xy`. Our parameters lie in boxes
selected *only* using the loom array: Tilt gives initial boxes
on which reference and nearby directions are admissible, then
polarization yields sub-boxes with pairwise independent columns.
Here we establish admissibility of directions, estimates and
exact splittings.

We also exploit this geometry in a neighborhood. The A phase
gives the level `s`. Using it together with the B label as coordinates,
we read the outgoing eikonal on level zero as a label phase `beta`
(parameter = spatial covector near the reference pole). This will program
the B modulation. With central parameter its label gradient agrees *exactly*
with our B direction at center. Lastly, we divide the mismatch (B phase
minus eikonal) by `s`, giving `mu` (one for that parameter and point), with
estimates. See `Seated`
lemmas `s_dot`, `recover`, `beta_center`, `mu_cap`, `mismatch`.

Inputs: as in Optics, plus
* `Anchor` (reference geometry),
* `Ep.SightKit` (beams; two carriers not parallel, and outgoing
  covectors stay apart from both),
* `Ep.TiltKit` (boxes for admissibility).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Est EvRW Price VDom

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive EstAuto

variable [Epoch]

/-- Reference glass data from FlightFilm. -/
class Anchor : Prop where
  valid (c : Tint) : Glass.Valid (refGlass c) vertex
  row (c : Tint) : Ev ((refGlass c).j vertex.1 0 = dtCov)

theorem nom_metric [Cur] (c : Tint) : tensor (Ep.nom c.sender).g = metric c :=
  Ep.nom_tensor _

theorem ref_metric [Cur] (c : Tint) : tensor (refGlass c).g = metric c :=
  nom_metric c

variable {c : Tint} {p : ℋ (Canvas c)} {q : ℋ (Seat c)}

theorem Ready.member (hp : Ready p) (j : ℋ (Fin 3)) :
    Ev (p.aim.loom j ∈ Ep.looms) :=
  hp.loom.mono fun h => (h _).1

theorem Ready.sender (hp : Ready p) (j : ℋ (Fin 3)) :
    Ev ((p.aim.loom j).sender = c.sender) :=
  hp.loom.mono fun h => (h _).2

theorem Seated.member (hq : Seated q) : Ev (q.loom ∈ Ep.looms) :=
  hq.toReady.member q.j

theorem Seated.sender (hq : Seated q) : Ev (q.loom.sender = c.sender) :=
  hq.toReady.sender q.j

/-! ## Polarization boxes -/

omit [Epoch] in
private theorem box_bd {xy : ℋ (X 2)} (h : Ev (Trio.Box xy)) : K.Bd 0 xy := by
  refine Scale.Bd.pi fun i => ?_
  have hi : Ev (xy i ∈ Set.Icc (0.015 : ℝ) 0.025) := h.mono fun g => g i
  vdom [hi]

section

variable [Anchor] [Ep.TiltKit]

namespace Ready

theorem fits (hp : Ready p) (j : ℋ (Fin 3)) :
    Trio.Fits K (p.seat j).ref (refGlass c) vertex where
  toRegular := Ep.TiltKit.regular (hp.member j)
  valid := Anchor.valid _
  time := Anchor.row _
  freq := (Around.mag (w := pole) Around.refl :)
  metric := by
    evt [hp.sender j] with h
    rw [ref_metric]
    change Ep.print0 (p.aim.loom j).sender 0 = _
    rw [h]
    rfl
  cov := by
    evt [hp.sender j] with h
    rw [Glass.cov, ref_metric]
    change Ray.cov (Ep.print0 (p.aim.loom j).sender 0) 0 pole = _
    rw [h]
    rfl

private def seeds [Cur] (p : Canvas c) (j : Fin 3) : Trio.Tile :=
  (Ep.tiltXY (p.aim.loom j), Ep.tiltRadius)

variable (hp : Ready p)
include hp

/-- `Aim.chosenTiles` are robust polarization subboxes of the tilt boxes. -/
private theorem chosen :
    Trio.Chosen K (fun j => (p.seat j).ref) (refGlass c) vertex
      (seeds p) (Aim.chosenTiles p.aim.loom) := /-impl-/ by
  unfold Aim.chosenTiles
  evrw [hp.sender 0]
  refine Trio.chosen_select (fun j => hp.fits j) ?_
  intro j
  refine ⟨Ep.TiltKit.pos, Ep.TiltKit.mag, ?_⟩
  evt [Ep.TiltKit.box] with h
  intro z hz
  exact h (p.aim.loom j) z (dist_eq_norm z _ ▸ hz)

theorem radius : K.Mag 0 (Aim.radius p.aim.loom) :=
  (hp.chosen.wide 0).mag

theorem offset : K.Bd 0 (Aim.offset p.aim.loom) := by
  refine Scale.Bd.pi fun j => box_bd ?_
  have w := hp.chosen.wide j
  evt [w.box, w.pos] with b r
  exact b (Metric.mem_closedBall_self r.le)

private theorem ball {j : ℋ (Fin 3)} (hj : Ev (j ∈ p.aim.slots)) :
    Ev ((p.seat j).xy ∈ Trio.Tile.ball (Aim.chosenTiles p.aim.loom j)) := by
  evt [hp.box, hj, hp.chosen.same, (hp.chosen.wide 0).pos] with b hj h r
  rw [Trio.Tile.ball, Metric.mem_closedBall, h j 0, dist_eq_norm]
  change ‖(Aim.offset p.aim.loom j + Aim.radius p.aim.loom • p.aim.uv j) -
      Aim.offset p.aim.loom j‖ ≤ Aim.radius p.aim.loom
  change 0 < Aim.radius p.aim.loom at r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r.le]
  exact mul_le_of_le_one_right r.le (b j hj)

/-- Pairwise nondegeneracy of reference polarization columns at our selected splits. -/
theorem wedge {i j : Fin 3} (hi : Ev (i ∈ p.aim.slots)) (hj : Ev (j ∈ p.aim.slots))
    (ne : i ≠ j) : K.Mag 0 (Trio.wedge (p.seat i).pol (p.seat j).pol) :=
  hp.chosen.mag ne (hp.ball hi) (hp.ball hj)

theorem tilted {j : ℋ (Fin 3)} (hj : Ev (j ∈ p.aim.slots)) :
    Ev (‖(p.seat j).xy - Ep.tiltXY (p.aim.loom j)‖ ≤ Ep.tiltRadius) := by
  have h : Ev (∀ j, Trio.Tile.ball (Aim.chosenTiles p.aim.loom j) ⊆ (seeds p j).ball) := by
    rw [Ev, Filter.eventually_all]
    exact hp.chosen.sub
  evt [h, hp.ball hj] with h b
  rw [← dist_eq_norm]
  exact h j b

end Ready

namespace Seated
variable (hq : Seated q)
include hq

theorem fits : Trio.Fits K q.ref (refGlass c) vertex := hq.toReady.fits q.j

theorem tilted : Ev (‖q.xy - Ep.tiltXY q.loom‖ ≤ Ep.tiltRadius) :=
  hq.toReady.tilted hq.mem

theorem xy_box : Ev (Trio.Box q.xy) := by
  evt [Ep.TiltKit.box, hq.tilted] with h b
  exact h _ _ b

theorem xy_bd : K.Bd 0 q.xy := box_bd hq.xy_box

theorem pol_mag : K.Mag 0 q.pol :=
  hq.fits.mag_pol hq.xy_box

theorem ref_dust : DustArgs.Regular K (q.ref.dustArgs q.xy) :=
  hq.fits.dustArgs hq.xy_box

end Seated

end

/-! ## Label geometry -/

namespace Seated
open scoped BdRewrite

theorem beam_member (hq : Seated q) (i : Bool) : Ev (q.beam i ∈ Ep.fibres) :=
  hq.member.mono fun h => Ep.beam_mem_fibres.mpr h

theorem beam_sender (hq : Seated q) (i : Bool) : Ev ((q.beam i).sender = c.sender) :=
  hq.sender.mono fun h => (Loom.sender_beam _ _).trans h

theorem beam_metric (hq : Seated q) (i : Bool) :
    Ev (Ep.print0 (q.beam i).sender = metric c) :=
  (hq.beam_sender i).mono fun h => congrArg _ h

theorem ref_eq (hq : Seated q) : Ev (q.ref =
    (metric c 0, (q.eye false).cov 0, (q.eye true).cov 0, mom c (post, 0))) := by
  evt [hq.sender] with h
  change (_, _, _, _) = (_, _, _, Ray.cov (metric c (event c (post, 0))) 0 (track c (post, 0)).2)
  rw [event_post, track_zero, h]
  rfl

variable [Ep.SightKit]

theorem eye_ok (hq : Seated q) (i : Bool) : Sight.Ok (q.eye i) (Ep.nom c.sender) := by
  evrw [← hq.beam_sender i]
  exact Ep.SightKit.ok (hq.beam_member i)

variable {x : ℋ (X 4)}

theorem eye_point (hq : Seated q) (i : Bool) (hx : Here x) : Ep.SightPoint (q.beam i) x :=
  Ep.SightKit.point (hq.beam_member i) hx

theorem cov_cap (hq : Seated q) (i : Bool) (hx : Here x) : K.Sym Ep.z 0 (q.eye i).cov x :=
  (hq.eye_point i hx).cov_sym

theorem row_cap (hq : Seated q) (i : Bool) (hx : Here x) :
    K.Sym Ep.z 0 (Ep.labelRows (q.beam i)) x :=
  (hq.eye_point i hx).rows_sym

theorem cross (hq : Seated q) (hx : Here x) :
    K.Lo 0 ((metric c x).inv.bil ((q.eye false).cov x) ((q.eye true).cov x)) := by
  evrw [← hq.beam_metric false]
  refine Ep.SightKit.cross (hq.beam_member false) (hq.beam_member true) ?_ ?_ hx
  · exact Ev.all ((Loom.sender_beam _ _).trans (Loom.sender_beam _ _).symm)
  · exact Ev.all (Loom.beam_ne _)

theorem cov_close [Ladder] (hq : Seated q) {y : ℋ (X 4)} (i : Bool) (hx : Here x) (hy : Here y) :
    K.Bd (-0.7*l) ((q.eye i).cov x - (q.eye i).cov y) :=
  cap_close hx.around hy.around (fun _ h => hq.cov_cap i h.here)

variable [Ep.Photo]

theorem Y_sends (hq : Seated q) (i : Bool) : Sends (q.eye i).Y 0 (q.label i) := by
  have g : Sends (q.eye i).Y q.center (q.label i) :=
    Sends.of_glide (fun x hx =>
      (hq.eye_ok i).Y_reg x (hq.center_here.around.trans hx).here) Around.refl
  exact g.move hq.center_here.around.symm Around.refl

/-- Vary the B label by v (used to vary label and level together in `recover`). -/
private theorem dY_preimage (hq : Seated q) {v : ℋ (X 3)} (hv : K.Bd 0 v) :
    ∃ u : ℋ (X 4), K.Bd 0 u ∧ Ev (fderiv ℝ (q.eye true).Y q.center u = v) := by
  refine ⟨(Ep.labelRows (q.beam true) q.center).tp.mv v, ?_, ?_⟩
  · est [(hq.row_cap true hq.center_here).kval]
  evt [(hq.eye_point true hq.center_here).rows_left] with h
  replace h := congrArg Mat.tp h
  rw [Mat.tp_mm, Mat.tp_tp, Mat.tp_one] at h
  unfold Seat.eye Ep.sight
  rw [← jac_mv, ← Mat.mm_mv, h, Mat.one_mv]

private theorem outLo (hq : Seated q) (i : Bool) :
    K.Lo 0 ((metric c q.center).inv.bil ((q.eye i).cov q.center) q.trio.k) := by
  change K.Lo _ ((metric c q.center).inv.bil _ (Ray.cov (metric c q.center) 0 (track c q.place).2))
  evrw [← hq.beam_metric i]
  exact Ep.SightKit.outLo (hq.beam_member i) hq.center_here hq.track_dir

/-! ## The split -/

variable [ShortRoutes]

omit [Epoch] in
private theorem trioBd {g : ℋ (Mat 4)} {a b k : ℋ (X 4)} {d : ℝ}
    (hg : K.Bd d g) (ha : K.Bd d a) (hb : K.Bd d b) (hk : K.Bd d k) :
    K.Bd d (g, a, b, k) :=
  hg.prodMk (ha.prodMk (hb.prodMk hk))

/-- Conditioning for the actual split. -/
theorem trio (hq : Seated q) : Trio.Regular K q.trio := by
  have hx := hq.center_here
  have ab : K.Lo 0 (q.trio.dot q.trio.A q.trio.B) := hq.cross hx
  have ak : K.Lo 0 (q.trio.dot q.trio.A q.trio.k) := hq.outLo false
  have bk : K.Lo 0 (q.trio.dot q.trio.B q.trio.k) := hq.outLo true
  have g : Ev (IsLorentz q.trio.g) := (metric_temporal c hx).mono fun t => t.lorentz
  refine ⟨?_, ?_, ?_, ab, ak, bk⟩
  · have null (i : Bool) :
        Ev ((metric c q.center).inv.bil ((q.eye i).cov q.center) ((q.eye i).cov q.center) = 0) := by
      evrw [← hq.beam_metric i]
      exact (hq.eye_point i hx).null
    evt [g, null false, null true, hq.centered.null, ab.ne_zero, ak.ne_zero, bk.ne_zero]
      with h A B k x y z
    exact ⟨h, A, B, k, x, y, z⟩
  · exact trioBd (metric_bd c hx) (hq.cov_cap false hx).kval
      (hq.cov_cap true hx).kval hq.centered.mom_bd
  · exact (metric_inv_bd c hx).det_lo (g.mono fun t => t.det)

theorem trio_close [Ladder] (hq : Seated q) : K.Bd (-0.7*l) (q.trio - q.ref) := by
  have hx := hq.center_here
  have g := (metric_sends c).go hx.around
  evrw [hq.ref_eq]
  exact (trioBd (g.mono (by price only)) (hq.cov_close false hx here_zero)
    (hq.cov_close true hx here_zero) (hq.mom_close.mono (by price only)) :)

theorem part_ortho (hq : Seated q) (i : Bool) :
    Ev (q.trio.dot (q.part i) ((q.eye i).cov q.center) = 0) := by
  evt [hq.trio.good] with g
  unfold Trio.dot
  have beam : (q.eye i).cov q.center = q.trio.beam i := by cases i <;> rfl
  rw [g.lorentz.symm.inv.bil, beam]
  exact g.ortho _ _

/-- Label modulation frequencies pull back to the split covectors. -/
theorem pull_dir (hq : Seated q) (i : Bool) :
    Ev ((jac (q.eye i).Y q.center).tp.mv (q.dir i) = q.part i) := by
  have h := (hq.eye_point i hq.center_here).project
  evrw [hq.beam_metric i] at h
  evt [h, hq.part_ortho i] with h g
  exact h _ g

theorem pull_dot (hq : Seated q) (i : Bool) :
    Ev (∀ v : X 4, q.dir i ⬝ᵥ fderiv ℝ (q.eye i).Y q.center v = q.part i ⬝ᵥ v) := by
  evt [hq.pull_dir i] with h
  intro v
  rw [← jac_mv, ← h, ← Mat.dot_tp_mv, dotProduct_comm]

theorem across_lo (hq : Seated q) (i : Bool) :
    K.Lo 0 (q.trio.dot (q.part i) ((q.eye (!i)).cov q.center)) := by
  suffices h : K.Lo 0 (q.trio.dot ((q.eye (!i)).cov q.center) q.trio.k) by
    apply h.congr
    evt [hq.trio.good, hq.part_ortho (!i)] with g e
    have tot : q.part i + q.part (!i) = q.trio.k := by
      cases i
      · exact Trio.total _ _
      · exact (add_comm _ _).trans (Trio.total _ _)
    unfold Trio.dot at e ⊢
    rw [g.lorentz.symm.inv.bil, ← tot, Mat.bil_add_left, e, add_zero]
  exact hq.outLo (!i)

variable [Anchor] [Ep.TiltKit]

theorem part_bd (hq : Seated q) (i : Bool) : K.Bd 0 (q.part i) :=
  hq.trio.bd_part hq.xy_bd i

theorem self_mag (hq : Seated q) (i : Bool) :
    K.Mag 0 (q.trio.dot (q.part i) (q.part i)) :=
  hq.trio.mag_part hq.xy_box i

theorem across_mag (hq : Seated q) (i : Bool) :
    K.Mag 0 (q.trio.dot (q.part i) ((q.eye (!i)).cov q.center)) := by
  refine ⟨?_, hq.across_lo i⟩
  change K.Bd 0 ((metric c q.center).inv.bil _ _)
  est [metric_inv_bd c hq.center_here, hq.part_bd i, (hq.cov_cap (!i) hq.center_here).kval]

omit [Epoch] in
private theorem separation (T : Trio) (xy : X 2) (g : T.Good) (h : Trio.Box xy) :
    let a := T.part xy false
    0 < T.dot a a ∧ 100 * T.dot a a < 2 * T.dot T.k (-a) := by
  intro a
  let b := T.part xy true
  have split : T.dot b b = 2 * T.dot T.k (-a) + T.dot a a := by
    have : b = T.k - a := by rw [← T.total xy]; abel
    unfold Trio.dot
    have hk : T.g.inv.bil T.k T.k = 0 := g.k
    rw [this, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_sub_right, hk,
      Mat.bil_neg_right, g.lorentz.symm.inv.bil a T.k]
    ring
  have ha := g.dot_part xy xy false
  have hb := g.dot_part xy xy true
  simp only [Trio.Xcoord, Trio.Ycoord] at ha hb
  price +defeq only [split, ha, hb, h 0, h 1, g.pos]

/-- Frequency asymmetry; used for level transversality and the Ret divisor. -/
theorem separation_center (hq : Seated q) :
    Ev (0 < q.trio.dot (q.part false) (q.part false) ∧
        100 * q.trio.dot (q.part false) (q.part false) <
          2 * q.trio.dot q.trio.k (-q.part false)) := by
  evt [hq.trio.good, hq.xy_box] with g b
  exact separation _ _ g b

/-! ## Direction admissibility -/

variable [Ladder] (hq : Seated q)
include hq

theorem part_close (i : Bool) : K.Bd (-0.7*l) (q.part i - q.ref.part q.xy i) :=
  hq.trio.part_close hq.xy_bd i (by price only) hq.trio_close

theorem dir_close (i : Bool) : K.Bd (-0.7*l) (q.dir i - Ep.baseDir q.loom q.xy i) := by
  have hr := cap_close hq.center_here.around here_zero.around (fun _ h => hq.row_cap i h.here)
  unfold Seat.dir
  change K.Bd _ (_ - (Ep.labelRows (q.beam i) 0).mv (q.ref.part q.xy i))
  bdrew +defeq [hr, ← hq.part_close i] only [Scale.Bd.pi hq.part_bd, (hq.row_cap i here_zero).kval]
  simp only [sub_self]
  exact Scale.Bd.zero

/-- Frequencies admissible by closeness to reference and box selection. -/
theorem good_dir (i : Bool) : Loom.GoodDir q.loom i (q.dir i) := by
  refine Ep.TiltKit.dir hq.member hq.tilted (u := 1) (by dominance only) ?_
  simp only [one_smul]
  dominance only [hq.dir_close i]

theorem dir_bd (i : Bool) : K.Bd 0 (q.dir i) := (hq.good_dir i).bd

theorem blank_ready : Spot.Ready c q.blank where
  tint := by
    evt [hq.sender] with h
    unfold Spot.tint Seat.blank
    simp only [h]
    cases c <;> rfl
  loom := hq.member
  time := hq.valid_time.and (Ev.all (event_time c q.place))
  space := hq.center_prism.pos.bd.mono (by price only)
  dir := hq.good_dir
  card := by
    intro i
    simp only [Seat.blank, Pi.zero_apply, Multiset.card_zero, Nat.cast_zero]
    dominance only
  atom := by
    intro _ _ h
    have : Ev False := h.mono fun g => Multiset.notMem_zero _ g
    exact (Ev.const_iff.mp this).elim

end Seated

/-! ## Screen coordinates -/

open Ret (grad)

theorem s_center [Cur] (q : Seat c) : q.s q.center = 0 := by
  simp [Seat.s, Seat.imprint, Seat.label]

theorem imprint_dot [Cur] (q : Seat c) (y v : X 3) :
    fderiv ℝ q.imprint y v = q.dir false ⬝ᵥ v := by
  unfold Seat.imprint
  rw [fderiv_dot (differentiableAt_const _) (differentiableAt_id.sub_const _)]
  simp [fderiv_sub_const]

namespace Seated

variable [Ep.SightKit] [Ep.Photo] [ShortRoutes] [Anchor] [Ep.TiltKit] [Ladder]
variable (hq : Seated q)
include hq

theorem imprint : Sends q.imprint (q.label false) 0 where
  go {y} hy := Here.around (((hq.dir_bd false).dot hy).mono (by price only))
  glide {y} _ :=
    Glide.dot ((Gauge.Drift.kid _).sub (Gauge.Drift.const _)) (hq.dir_bd false)

theorem s_sends : Sends q.s 0 0 := by
  have h := hq.imprint.comp (hq.Y_sends false)
  exact ⟨fun hx => Here.around (h.go hx).here.neg, fun hx => (h.glide hx).neg⟩

theorem grad_s {x : ℋ (X 4)} (hx : Here x) :
    K.Sym Ep.z 0 (grad q.s) x :=
  Gauge.Sym.pi (hq.s_sends.glide hx.around).pd

theorem s_dot :
    Ev (∀ v, fderiv ℝ q.s q.center v = -(q.part false ⬝ᵥ v)) := by
  have hx := hq.center_here.around
  have f := hq.Y_sends false
  evt [(f.glide hx).diff, (hq.imprint.glide (f.go hx)).diff,
    hq.pull_dot false] with h g e
  intro v
  unfold Seat.s
  rw [fderiv_fun_neg, fderiv_fun_comp _ g h]
  simp [imprint_dot, e]

theorem grad_center : Ev (grad q.s q.center = -q.part false) := by
  evt [hq.s_dot] with h
  exact grad_eq fun v => by rw [h, neg_dotProduct]

theorem record : Sends q.record 0 (q.label true, 0) :=
  (hq.Y_sends true).pair hq.s_sends

/-- Vary level while keeping B label fixed; use transversality with B rays. -/
private theorem ds_preimage :
    ∃ u : ℋ (X 4), K.Bd 0 u ∧ K.Mag 0 (fderiv ℝ q.s q.center u) ∧
      Ev (fderiv ℝ (q.eye true).Y q.center u = 0) := by
  have hx := hq.center_here
  refine ⟨(metric c q.center).inv.mv ((q.eye true).cov q.center), ?_, ?_, ?_⟩
  · est [metric_inv_bd c hx, (hq.cov_cap true hx).kval]
  · refine (hq.across_mag false).neg.congr ?_
    evt [hq.s_dot] with h
    unfold Trio.dot
    rw [h, Mat.bil_eq_dot]
    rfl
  · have a := (hq.eye_point true hx).along
    evrw [hq.beam_metric true] at a
    evt [a]
    rw [← jac_mv]
    exact a

/-- Invert label+level chart on the print patch. -/
theorem recover : Reverses q.record q.recover 0 (q.label true, 0) := by
  have hx := hq.center_here.around
  have ds := hq.s_sends.glide hx
  refine hq.record.reverse hx (by simp [X]) ?_
  intro v hv
  obtain ⟨u, ub, du⟩ := hq.dY_preimage hv.fst
  obtain ⟨r, rb, dsr, dr⟩ := hq.ds_preimage
  refine ⟨u + ((v.2 - fderiv ℝ q.s q.center u) / fderiv ℝ q.s q.center r) • r,
    by dominance +defeq only [ub, rb, dsr, ds.derivative ub, hv.snd], ?_⟩
  evt [du, dr, dsr.2.ne_zero, ds.diff, ((hq.Y_sends true).glide hx).diff] with du dr h d f
  unfold Seat.record
  rw [f.fderiv_prodMk d, ContinuousLinearMap.prod_apply]
  simp [du, dr, div_mul_cancel₀ _ h]

theorem recover_center : Ev (q.recover (q.label true, 0) = q.center) := by
  simpa only [Seat.record, s_center, Seat.label] using hq.recover.left hq.center_here.around

/-! ### Eikonal in screen coordinates -/

theorem theta : Sends q.theta ((pole, q.label true), 0) 0 := by
  have i := Sends.id ((pole, q.label true), (0 : ℝ))
  exact ((phi_sends c).comp (i.fst.fst.pair
    (hq.recover.toSends.comp (i.fst.snd.pair i.snd))) :)

theorem theta_center :
    Ev (∀ (v : X 3) (r : ℝ),
      fderiv ℝ q.theta ((q.aim.w, q.label true), 0) ((0, v), r) = q.dir true ⬝ᵥ v - r) := by
  -- d theta = p · d recover. Split p=a+b. On variations,
  -- a equals minus d level, b equals pullback of B label covector.
  let y : ℋ (X 3 × ℝ) := (q.label true, 0)
  have hr := (hq.recover.toSends.glide (Around.refl (a := y))).diff
  have hg : Ev (q.record ∘ q.recover =ᶠ[nhds y] id) :=
    Around.refl.germ fun _ hx => hq.recover.right hx
  have hw := hq.w_here
  have hx := hq.center_here.around
  have hd := (hq.record.glide hx).diff
  have ht := (hq.theta.glide ((hw.pair Around.refl).pair Around.refl)).diff
  have hf := ((phase_sends c hw).glide hx).diff
  evt [hq.recover_center, hg, hr, hd, ht, hf, hq.s_dot, hq.center_mom, hq.pull_dot true]
    with hc hg hr hd ht hf hs hm hp
  -- Given label and level variation, pull back to u.
  intro v r
  let u := fderiv ℝ q.recover y (v, r)
  have one := Tangent.id y (v, r)
  have rec' := Tangent.atPoint hr (v, r)
  change q.recover y = q.center at hc
  -- (Y,s) ∘ recover = id, so (dY u, ds u) = (v,r).
  have back := Tangent.atPoint hd u
  have push := rec'.seq (by rw [hc]; exact back)
  have inv := push.unique one hg
  rw [inv] at back
  have dy : fderiv ℝ (q.eye true).Y q.center u = v := back.fst.eqn
  have ds : fderiv ℝ q.s q.center u = r := back.snd.eqn
  -- Thus theta derivative = <p,u> = v·B dir − r.
  have ty := (((Tangent.const q.aim.w).pair one.fst).pair one.snd).push ht
  have dt : fderiv ℝ q.theta ((q.aim.w, q.label true), 0) ((0, v), r) =
      fderiv ℝ (fun y => phi c (q.aim.w, y)) q.center u :=
    ty.unique (rec'.seq (by rw [hc]; exact Tangent.atPoint hf u)) (Filter.EventuallyEq.refl _ _)
  have tot : q.part false + q.part true = q.trio.k := Trio.total _ _
  replace ds := (hs u).symm.trans ds
  specialize hp u
  rw [dy] at hp
  rw [dt, ← grad_dot, hm, ← tot, add_dotProduct, ← hp]
  price +defeq only [ds]

theorem beta : Sends q.beta (pole, q.label true) 0 :=
  hq.theta.comp ((Sends.id _).pair (Sends.const Around.refl))

theorem target : Sends q.target (pole, q.label true) 0 := by
  have i := Sends.id (pole, q.label true)
  exact ((foot_sends c).comp (i.fst.pair
    (hq.recover.toSends.comp (i.snd.pair (Sends.const Around.refl)))) :)

/-- This gradient in B labels is exactly our B modulation frequency. -/
theorem beta_center :
    Ev (∀ v, fderiv ℝ q.beta (q.aim.w, q.label true) (0, v) = q.dir true ⬝ᵥ v) := by
  have g := hq.theta.glide ((hq.w_here.pair Around.refl).pair Around.refl)
  evt [g.diff, hq.theta_center] with d e
  intro v
  refine (((Tangent.id _ _).pair (Tangent.const 0)).push d).eqn.trans ?_
  exact (e v _).trans (sub_zero _)

theorem target_screen {w : ℋ (X 3)} {x : ℋ (X 4)} (hx : Here x) (hs : Ev (q.s x = 0)) :
    Ev (q.target (w, (q.eye true).Y x) = foot c (w, x)) := by
  evt [hq.recover.left hx.around, hs] with h hs
  unfold Seat.target
  rw [← hs]
  exact congrArg (fun y => foot c (w, y)) h

theorem mu_center : Ev (q.mu (q.aim.w, q.center) = 1) := by
  evt [hq.theta_center] with h
  have dh : pd (.inr ()) q.theta ((q.aim.w, q.label true), 0) = -1 := by
    rw [pd, axis_inr]
    simpa using! h 0 1
  unfold Seat.label at dh
  simp [Seat.mu, s_center, Seat.record, dh]

/-! ## Dividing by the level -/

/-- Arguments along the segment (for the integral defining `mu`). -/
private def stage [Cur] (q : Seat c) (v : (X 3 × X 4) × ℝ) :=
  ((v.1.1, (q.record v.1.2).1), v.2 * q.s v.1.2)

private theorem stages {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc 0 1)) :
    Sends (stage q) ((pole, 0), t) ((pole, q.label true), 0) := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have i := Sends.id ((pole, (0 : X 4)), t)
  have v := hq.s_sends.comp i.fst.snd
  have f := i.fst.fst.pair (hq.record.fst.comp i.fst.snd)
  refine f.pair ?_
  have ht0 : K.Bd 0 t := by vdom [ht]
  refine Sends.of_glide (fun z hz => ?_) ?_
  · have a := (v.glide hz).ksym ((v.go hz).here.mono (by price only))
    have b := (i.snd.glide hz).cap (by vdom +defeq [hz.snd, ht0])
    exact ((b.kmul a).kmono (by price only)).drift
  · exact Here.around ((ht0.mul (v.go Around.refl).here).mono (by price only))

theorem mu_cap {p : ℋ (X 3 × X 4)} (hp : Around (pole, 0) p) :
    K.Sym Ep.z 0 q.mu p := by
  let f : ℋ (X 3 × X 4 → ℝ → ℝ) :=
    fun y t => pd (.inr ()) q.theta (stage q (y, t))
  have h (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 1)) :
      K.Sym Ep.z 0 (Function.uncurry f) (p, t) := by
    have s := hq.stages ht
    have a := hp.pair (Around.refl (a := t))
    exact (s.glide a).kthen ((hq.theta.glide (s.go a)).pd _)
  have step (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 1)) :
      K.Sym Ep.z 0 (fun y => f y t) p := by
    have k := (Sends.id _).pair (Sends.const (a := (pole, (0 : X 4))) (Around.refl (a := t)))
    exact (k.glide hp).kthen (h t ht)
  have g := Gauge.sym_intervalIntegral (fun t ht => (h t ht).uc) step
  simp only [sub_zero, one_mul] at g
  exact g.neg

theorem mu_close {p : ℋ (X 3 × X 4)} (hp : Around (pole, 0) p) :
    K.Bd (-0.7*l) (q.mu p - 1) := by
  evrw [← hq.mu_center]
  exact cap_close hp (hq.w_here.pair hq.center_here.around) fun _ h => hq.mu_cap h

omit [Epoch] hq in
private theorem divide {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] (g : E × ℝ → ℝ) (x : E) (r : ℝ)
    (h : ∀ t ∈ Set.uIcc 0 r, DifferentiableAt ℝ g (x, t) ∧ ContinuousAt (pd (.inr ()) g) (x, t)) :
    g (x, 0) = g (x, r) + (-(∫ t in (0 : ℝ)..1, pd (.inr ()) g (x, t*r))) * r := by
  let d := fun t => pd (.inr ()) g (x, t)
  have a (t : ℝ) := (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have deriv : ∀ t ∈ Set.uIcc 0 r, HasDerivAt (fun t => g (x, t)) (d t) t := by
    intro t ht
    simp only [d, pd, axis_inr]
    exact (h t ht).1.hasFDerivAt.comp_hasDerivAt _ (a t)
  have c : ContinuousOn d (Set.uIcc 0 r) :=
    fun t ht => ((h t ht).2.comp (a t).continuousAt).continuousWithinAt
  change _ = _ + (- ∫ t in (0 : ℝ)..1, d (t*r)) * r
  rw [neg_mul, mul_comm, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right,
    zero_mul, one_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt deriv c.intervalIntegrable]
  abel

/-- Exact division by level on the print patch. -/
theorem mismatch {w : ℋ (X 3)} {x : ℋ (X 4)} (hw : Around pole w) (hx : Here x) :
    Ev (q.beta (w, (q.eye true).Y x) = phi c (w, x) + q.mu (w, x)*q.s x) := by
  let p : ℋ (X 3 × X 3) := (w, (q.eye true).Y x)
  have g : Ev (∀ t ∈ Set.uIcc 0 (q.s x),
      DifferentiableAt ℝ q.theta (p, t) ∧ ContinuousAt (pd (.inr ()) q.theta) (p, t)) := by
    rw [Ev.forall_iff]
    intro t
    rw [Ev.imp_iff]
    intro ht
    have i := hq.record.go hx.around
    have ht' : Around 0 t := Around.refl.segment i.snd (by simpa only [segment_eq_uIcc] using! ht)
    have d := hq.theta.glide ((hw.pair i.fst).pair ht')
    exact d.diff.and (d.pd _).uc.continuous
  evt [g, hq.recover.left hx.around] with g h
  have e : q.theta ((w, (q.eye true).Y x), q.s x) = phi c (w, x) :=
    congrArg (fun y => phi c (w, y)) h
  rw [← e]
  exact divide _ _ _ g

end Seated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
