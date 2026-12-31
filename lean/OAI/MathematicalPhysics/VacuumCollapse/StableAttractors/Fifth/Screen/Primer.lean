module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Session
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Force
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenPolarizationAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Palette
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Frozen principal column

One shot at calibration input. Improve channel and hence outgoing
bounds to cost zero. On slice near target, identify leading term of
the outgoing amplitude `H`:

* Ret reduces to jump factor times density at ray crossing and
  conormal parameter zero.
* This uses one resonant pixel. Canon calibration gives dust,
  multipliers and payload.
* Ray crossing near spot center; payload read at the **exact**
  slice point. Freeze jump and multipliers to spot center; dust to
  reference geometry.

Thus a simple principal term: the payload times a fixed scalar unit
times reference dust column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Dominance Price VDom

open Ep (K l calBurst darkWindow)
open ER Canon
open scoped Accelerate

variable [Epoch] {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
variable {m : ℋ Pixel} {x : ℋ (X 4)}

/-! ## Nominal repainting -/

abbrev table [Cur] (q : Seat c) (i : ℤ) (m : Pixel) :=
  calibrate m.polar (calBurst i c m) (darkWindow q.loom) m.payload

section
variable [Ladder] [Ep.BurstKit]

theorem Exhibit.cal (hm : Exhibit q m) (i : ℋ ℤ) (hx : Here x) :
    K.Bd 0 (kernel (actual c (scene c) i) m x) ∧
    K.Bd (-0.4*l) (kernel (actual c (scene c) i) m x - table q i m x) := by
  obtain ⟨h, f⟩ := (Session.still_prepared q i).lights hm
  exact (h.calibration f hx :)

/-- Renewed cost zero cap on the channel by calibration value bound. -/
public theorem nominal (q : ℋ (Seat c)) (i : ℋ ℤ) : Channel q 0 (actual c (scene c) i) := by
  let g := actual_channel q (scene_ok c) i
  refine ⟨fun hm x hx => ?_, g.plot, g.mute⟩
  have stay (y : ℋ (X 4)) (hy : K.Bd (-c.h) (y - x)) : Here y := by vdom [hx, hy, gaps c]
  exact Ret.renew (fun y hy => g.sym hm (stay y hy)) (fun y hy => (hm.cal i (stay y hy)).1)

end

/-! ## The resonant pixel at zero: calibration table, factoring out multipliers -/

/-- At a given event: resonant pixel, conormal parameter zero. -/
public abbrev Seat.targetPixel [Cur] (q : Seat c) (k : X 3) (b : Glyph) (x : X 4) :=
  q.resonant k b (x, 0)

abbrev pigments [Cur] (q : Seat c) (k : X 3) (b : Glyph) (x : X 4) : DustArgs :=
  let p := (q.targetPixel k b x).polar
  (invTen ((Ep.nom c.sender).g x), (p.eye false).cov x, (p.eye true).cov x,
   p.freq false x, p.freq true x)

abbrev complexify : Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

abbrev payload [Cur] (q : Seat c) (k : X 3) (b : Glyph) (x : X 4) : ℂ :=
  ∏ j : Slot, (q.targetPixel k b x).payload j ((q.eye j.1).Y x)

theorem table_factors [Cur] (q : Seat c) (k : X 3) (b : Glyph) (i : ℤ) (x : X 4) :
    table q i (q.targetPixel k b x) x =
      (q.four x * payload q k b x) • complexify (pigments q k b x).column := by
  have pos (j : Slot) : (q.targetPixel k b x).polar.pos j = j.2 := by
    rcases j with ⟨_ | _, _ | _⟩ <;> rfl
  funext t
  rw [table, calibrate]
  simp only [pos]
  rw [Finset.prod_mul_distrib, mul_comm]
  rfl

-- Tuple wrapper keeps the bound in a concrete type.

omit [Epoch] in
theorem pigmentsBd {u : ℋ (Ten ℝ)} {a b f g : ℋ (X 4)} {d : ℝ}
    (hu : K.Bd d u) (ha : K.Bd d a) (hb : K.Bd d b)
    (hf : K.Bd d f) (hg : K.Bd d g) :
    K.Bd d (fun [Cur] => ((u, a, b, f, g) : DustArgs)) :=
  hu.prodMk (ha.prodMk (hb.prodMk (hf.prodMk hg)))

-- Arithmetic of freezing to leading order.

theorem freeze {f f' j j' a : ℋ ℂ} {u v w : ℋ (Ten ℂ)}
    (hf : K.Bd (-0.7*l) (f - f')) (hj : K.Bd (-0.7*l) (j - j'))
    (hu : K.Bd (-0.7*l) (u - v)) (hf' : K.Bd 0 f') (hj' : K.Bd 0 j')
    (hv : K.Bd 0 v) (ha : K.Bd 0 a)
    (h : K.Bd (-0.4*l) (w - (f * a) • u)) :
    K.Bd (-0.4*l) (j • w - (a * (j' * f')) • v) := by
  have pos : 0 < l := Epoch.tiny_pos _
  bdrew [h]
  bdrew [hj, hf, hu]
  refine Scale.Bd.zero.congr (Ev.all ?_)
  intro
  rw [smul_smul, ← mul_assoc, mul_comm _ a, sub_self]

/-! ## Scalar multipliers -/

namespace Seated
variable (hq : Seated q)
include hq

section
variable [Ep.FaceKit]

theorem four_estimate (hx : Here x) :
    K.Sym (0.8*l) 0 q.four x ∧ K.Lo 0 (q.four x) := by
  let m : ℋ (Slot → X 4 → ℂ) :=
    fun i y => turn i.2 (Ep.printM (q.beam i.1) i.2 y)
  have one (i : Slot) : K.Sym (0.8*l) 0 (m i) x ∧ K.Lo 0 (m i x) := by
    rcases i with ⟨a, t⟩
    obtain ⟨h, g⟩ := Ep.FaceKit.multiplier (hq.beam_member a) t hx
    cases t
    · refine ⟨(h.clm Complex.conjCLE.toContinuousLinearMap :), ?_⟩
      change K.Lo 0 (star _)
      simpa only [Scale.Lo, norm_star] using g
    · exact ⟨h, g⟩
  suffices ∀ a : Finset Slot, K.Sym (0.8*l) 0 (fun y => ∏ i ∈ a, m i y) x ∧
      K.Lo 0 (∏ i ∈ a, m i x) from this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨.kconst (by dominance), by dominance⟩
  | @insert i a hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨(one i).1.kmul₀ ih.1, by dominance only [ih.2, (one i).2]⟩

theorem four_mag (hx : Here x) : K.Mag 0 (q.four x) :=
  ⟨(hq.four_estimate hx).1.kval, (hq.four_estimate hx).2⟩

theorem four_close [Ladder] [Ep.Photo] (hx : Here x) (h : K.Bd (-c.h) (x - q.center)) :
    K.Bd (-0.7*l) (q.four x - q.four q.center) :=
  cap_lip hx.around hq.center_here.around (fun _ hw => (hq.four_estimate hw.here).1)
    h (by price only [gaps c])

end

variable [Ladder] [Ep.Photo] [Ep.SightKit] [Ep.TiltKit] [Anchor] [ShortRoutes]

theorem jump_mag (hk : Wide q.page k) (hx : Here x) :
    K.Mag 0 (jump (q.front k) x) := by
  unfold jump
  dominance only [hq.b_mag hk hx, Real.pi_pos]

theorem jump_close (hk : Wide q.page k) (hx : Here x) :
    K.Bd (-0.7*l) (jump (q.front k) x - jump (q.front q.aim.ξ) q.center) := by
  unfold jump
  bdrew [hq.b_close hk hx] only [hq.b_mag hk hx, hq.b_mag hq.central hq.center_here]
  vdom []

/-- Unit jump times four multipliers, frozen at the spot center. -/
public theorem scalar_mag [Ep.FaceKit] : K.Mag 0 q.scalar := by
  unfold Seat.scalar
  dominance +defeq only [hq.four_mag hq.center_here, hq.jump_mag hq.central hq.center_here]

end Seated

/-! ## Reading payload at the screen -/

abbrev query [Cur] (q : Seat c) (k : X 3) (b : Glyph) (x : X 4) :=
  b (q.target (Aim.dir k, (q.eye true).Y x))

variable [Ladder] [Ep.Photo] [Ep.SightKit]

namespace Seated
variable (hq : Seated q) (hx : Here x) (hn : K.Bd (-c.h) (x - q.center))
include hq hx hn

theorem masks (j : Bool) :
    Ev (q.cut j ((q.eye j).Y x) = 1 ∧ Ep.bias q.blank j ((q.eye j).Y x) = 1) := by
  have h : K.Bd (-c.h) ((q.eye j).Y x - q.label j) :=
    (hq.Y_sends j).lip hx.around hq.center_here.around hn
  refine Ev.and (mask_one (by dominance only [h, gaps c])) ?_
  have gap : Ep.r < c.h := by cases c <;> dsimp only [Tint.h, Tint.r] <;> price
  have v : Ev (mask Ep.r (q.label j) ((q.eye j).Y x) = 1) :=
    mask_one (by dominance only [h, gap])
  evt [v]
  change (mask Ep.r (q.label j) ((q.eye j).Y x) : ℂ) = 1
  rw [v, Complex.ofReal_one]

theorem payload_eq (k : ℋ (X 3)) (b : ℋ Glyph) :
    Ev (payload q k b x = query q k b x) := by
  unfold query
  evt [hq.masks hx hn false, hq.masks hx hn true] with a c'
  rw [payload, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Pixel.payload, Seat.targetPixel, Seat.resonant, Seat.pix]
  simp [a, c']

end Seated

/-! ## Freezing the dust column -/

variable [Ep.TiltKit] [Anchor] [ShortRoutes]

namespace Shot
open scoped EvRW
variable (s : Shot q k b)
include s

theorem freq_close (j : Bool) (hx : Here x) :
    K.Bd (-0.7*l) ((q.targetPixel k b x).polar.freq j x - q.ref.part q.xy j) := by
  have h := s.seated
  have r : K.Bd (-0.7*l) (ratio (q.nu k (x, 0)) j - 1) := by
    cases j
    · simp only [ratio, Seat.nu, sub_zero]
      exact s.mu_close hx
    · simp only [ratio]
      vdom []
  have line := h.line_close j (s.wide.dir_here.pair hx.around)
  unfold Seat.targetPixel Seat.resonant
  evrw [h.frequency s.wide b true (ν := q.nu k (x, 0)) j hx]
  open scoped ActualSize in bdrew [line, r] only [h.part_bd j]
  simpa only [one_smul] using h.part_close j

theorem pigments_close (hx : Here x) :
    K.Bd (-0.7*l) (pigments q k b x - q.ref.dustArgs q.xy) := by
  have u : K.Bd (-0.7*l) ((metric c x).inv - (metric c 0).inv) :=
    ((metric_inv_sends c).go hx.around).mono (by price)
  have g := Scale.Bd.of_dom (u.dom.clm packCLM)
  have cov (j : Bool) := s.seated.cov_close j hx here_zero
  have z := pigmentsBd g (cov false) (cov true) (s.freq_close false hx) (s.freq_close true hx)
  refine z.congr ?_
  evt [s.seated.ref_eq] with e
  rw [map_sub, e, ← nom_metric]
  rfl

theorem dust_close (hx : Here x) :
    K.Bd (-0.7*l) (complexify (pigments q k b x).column - complexify (q.ref.dust q.xy)) := by
  have u := (s.seated.ref_dust.close (by price) (s.pigments_close hx)).2
  simp only [← map_sub]
  exact (Scale.Bd.of_dom (u.dom.clm complexify) :)

/-! ## Principal column -/

variable [Ep.BurstKit] [Ep.PrintKit]

/-- Pass to outgoing wave, with leading term at every outgoing point. -/
public theorem nom (i : ℋ ℤ) (hx : Ret.Out x) :
    K.Sym c.h 0 (q.H k b (scene c) i) x ∧
    K.Bd (0 - l / 2)
      (q.H k b (scene c) i x - Ret.lead (q.front k) (q.paint k b (scene c) i) x) := by
  let f := nominal q i
  exact (s.setup (scene_ok c) i).outgoing (f.density s)
    (s.solution (scene_ok c) i) hx (f.density_cap s (s.setup_nom.patch_screen hx.1))

theorem paint_lead (hx : Here x) (hn : K.Bd (-c.h) (x - q.center)) (i : ℋ ℤ) :
    K.Bd (-0.4*l) (q.paint k b (scene c) i (x, 0) -
      (q.four x * query q k b x) • complexify (pigments q k b x).column) := by
  have e : K.Negl (q.paint k b (scene c) i (x, 0) -
      kernel (actual c (scene c) i) (q.targetPixel k b x) x) :=
    (nominal q i).resonates s (p := (x, 0)) hx (by dominance)
  have px : Exhibit q (q.targetPixel k b x) := s.resonant hx (by dominance)
  have h := (px.cal i hx).2
  simp only [table_factors] at h
  evrw [s.seated.payload_eq hx hn k b] at h
  vdom [h, e]

variable [Ep.FaceKit]

theorem projected (hx : Here x) (hn : K.Bd (-c.h) (x - q.center)) (i : ℋ ℤ) :
    K.Bd (-0.4*l) (jump (q.front k) x • q.paint k b (scene c) i (x, 0) -
      (query q k b x * q.scalar) • complexify (q.ref.dust q.xy)) := by
  have g := s.seated
  have d := Scale.Bd.of_dom (g.ref_dust.bd_column.dom.clm complexify)
  exact (freeze (g.four_close hx hn) (g.jump_close s.wide hx)
    (s.dust_close hx) (g.four_mag g.center_here).1 (g.jump_mag g.central g.center_here).1
    d (s.unit _).kval (s.paint_lead hx hn i) :)

/-- Principal term of outgoing amplitude on slice near target. -/
public theorem principal (i : ℋ ℤ) {z : ℋ (X 3)} (hz : Near q.page z) :
    K.Bd (-0.1*l) (q.H k b (scene c) i (X.cons 0 z) -
      (b z * q.scalar) • (fun j => (q.ref.dust q.xy j : ℂ))) := by
  let x : ℋ (X 4) := X.cons 0 z
  have g := s.seated
  have hx : Here x := hz.out.here g.toReady
  have e : K.Bd (-0.4*l) (Ret.lead (q.front k) (q.paint k b (scene c) i) x -
      (b z * q.scalar) • complexify (q.ref.dust q.xy)) := by
    refine (s.projected (g.screen_here s.wide hx) (g.screen_near s.wide hz.out) i).congr ?_
    evt [g.screen_target s.wide hx, foot_slice c s.wide.dir_here (hz.here g.toReady)] with a f
    rw [query, a, show x = X.cons 0 z from rfl, f]
    rfl
  change K.Bd _ (q.H k b (scene c) i x - (b z * q.scalar) • complexify (q.ref.dust q.xy))
  vdom +zeta [(s.nom i (hz.out.out g.toReady)).2, e]

end Shot

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
