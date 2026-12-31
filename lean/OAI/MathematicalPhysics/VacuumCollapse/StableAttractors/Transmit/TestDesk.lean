module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Sounder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Workbench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActualAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensMimicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitScan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Prep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError

/-!
# The reading desk at trial apertures

We now combine the nominal programming and trial control
(`Workbench`), the sills and single-leg realization from outside
Transmit, and the estimates in `Scan`. This is where we prove all
the needed estimates for the reading; in particular we finish
the optical part of the input for simultaneous tuning.

Much of the work here is setting up the section charts:

* Lift labels to contact charts on the sections. Validate derivatives
  and the contact identity.
* Pinning, i.e., identifying their linearizations with the
  corresponding ideal charts at the required power precision.
  We reduce this to first derivatives of labels and second derivatives
  of phase at a reference point. `Bookmark` supplies the geometric bounds.
* Chart estimates at interior seams (quadratic labels) and gates
  (labeling API; `Dock` organizes the comparison with preliminary sills).
  `Reclock` handles changes of label origin and the screen rotation.
* Putting it together; the charts have the required pinning
  (agreement with the ideal design up to a small power) and
  stability in controls.

Then we derive the tuning estimates and prepare to use the rig even
after passing from the uncut to the low-pass metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Dominance Entries Est EvRW Price

open Ep
open scoped Cache Accelerate SpaceMemo EstAuto

@[expose] public section
open scoped Tactic.Generic

/-- Collect assumptions on the live setup with trial optics and
the sills. -/
class Desk [Epoch] : Prop extends Live, Ladder, TrialOptics, PreliminarySills where
  sills {k : ℋ Knob} : Ev (‖k‖ ≤ 1) → ActualSills k

theorem desk : Usually Desk := by
  generic e =>
    have := demand% live
    have := demand% ladder
    have := demand% trialOptics
    have := demand% preliminarySills
    exact ⟨fun hk => (demand% actualSills) _ hk⟩

variable [Epoch]

/-- The bookkeeping at the two sills, including echo shifts. -/
structure Handshake (p : ℋ Port) (k : ℋ Knob) (i : ℋ ℤ) (s t : ℋ Sill) : Prop where
  time : Ev (s.time = gateTime + mark i)
  out_time : Ev (t.time = (gateTime + mark (board.shift p)) + mark i)
  pose : Ev ((startCard k p).send = s.pose (optic.label p) (optic.chirp p))
  out_pose : Ev (∀ y, (endCard k p).send ((matrixGoal p).mv y) =
    t.pose (optic.label (board.dst p)) (optic.chirp (board.dst p)) (txTarget p y))
  frame : H.Bd (-0.2)
    (s.coframe.inv.mm (optic.label p).frame - (gate p).frame stationI)
  out_frame : H.Bd (-0.2)
    ((t.coframe.inv.mm (optic.label (board.dst p)).frame).mm (spin (optic.tx p).R)
       - (dest p).frame stationI)

end

open Mat
open Sill (Near Calm Regular nearestInv sym_jac near_zero
  sym_jac_sub lower_cv)

/-! ## The cotangent card of section labels -/

namespace Card

/-- A regular change of coordinates on the section. -/
structure Patch (f : ℋ LabelFn) (o : ℋ (X 3)) : Prop where
  regular : Regular f o
  center : Cv (f o) 0
  bounded : ordinary.Dom o 1

namespace Patch

variable {f : ℋ LabelFn} {o x y : ℋ (X 3)} {w z : ℋ Pose}
variable (s : Patch f o)
include s

theorem image (hx : Near x o) : Cv (f x) 0 :=
  near_zero.mp (Near.trans (s.regular.near hx) (near_zero.mpr s.center))

theorem inv_arg (hy : Cv y 0) : Near y (f o) :=
  (near_zero.mpr hy).trans (near_zero.mpr s.center).symm

theorem image_inv (hy : Cv y 0) : Near (nearestInv f o y) o :=
  s.regular.inv_near (s.inv_arg hy)

theorem sym (hx : Near x o) : ordinary.Sym ⊤ f x (fun _ => 1) 1 :=
  (s.regular.drift hx).sym (s.image hx).dom

theorem sym_inv (hy : Cv y 0) :
    ordinary.Sym ⊤ (nearestInv f o) y (fun _ => 1) 1 := by
  apply (s.regular.inv.drift (s.inv_arg hy)).sym
  bdrew [(s.image_inv hy).dom]
  exact s.bounded

theorem launch (hw : Cv w 0) :
    ordinary.Sym ⊤ (sectionLift f o).launch w (fun _ => 1) 1 := by
  have hy : Cv w.1 0 := hw.fst_nhds
  dsimp only [sectionLift, lift]
  est [hw.dom, s.sym_inv hy, sym_jac (s.sym (s.image_inv hy)).drift]

theorem base : Near (sectionLift f o).base.1 o :=
  s.image_inv cv_const

theorem first (hz : Near z (sectionLift f o).base) : Near z.1 o :=
  Near.trans hz.fst_nhds s.base

theorem encode (hz : Near z (sectionLift f o).base) :
    ordinary.Sym ⊤ (sectionLift f o).encode z (fun _ => 1) 1 := by
  have bz : ordinary.Dom z 1 := by
    bdrew [hz.dom]
    exact (s.launch cv_const).val
  have hx := s.first hz
  dsimp only [sectionLift, lift]
  est [s.sym hx, sym_jac (s.sym hx).drift, sym_jac (s.sym_inv (s.image hx)).drift]

theorem backward (hx : Near x o) :
    Ev ((jac (nearestInv f o) (f x)).mm (jac f x) = Mat.one 3) := by
  evt [(s.sym hx).uc.diff le_top, (s.sym_inv (s.image hx)).uc.diff le_top,
    s.regular.left_germ hx] with f g h
  rw [← jac_comp g f, jac_congr h, jac_id]

theorem forward (hy : Cv y 0) :
    Ev ((jac f (nearestInv f o y)).mm (jac (nearestInv f o) y) = Mat.one 3) := by
  evt [(s.sym (s.image_inv hy)).uc.diff le_top, (s.sym_inv hy).uc.diff le_top,
    s.regular.right_germ (s.inv_arg hy)] with f g h
  rw [← jac_comp f g, jac_congr h, jac_id]

theorem left (hw : Cv w 0) :
    Ev ((sectionLift f o).encode ((sectionLift f o).launch w) = w) := by
  have hy : Cv w.1 0 := hw.fst_nhds
  evt [s.regular.right (s.inv_arg hy), s.forward hy] with h m
  dsimp only [sectionLift, lift]
  rw [h, add_sub_cancel_left, ← mm_mv, ← tp_mm, m, tp_one, one_mv]

theorem right (hx : Near z.1 o) :
    Ev ((sectionLift f o).launch ((sectionLift f o).encode z) = z) := by
  evt [s.regular.left hx, s.backward hx] with h m
  dsimp only [sectionLift, lift]
  rw [h, ← mm_mv, ← tp_mm, m, tp_one, one_mv, add_sub_cancel]

theorem ok : Ok (sectionLift f o) where
  launch := s.launch
  encode := s.encode
  left := s.left
  right hz := s.right (s.first hz)
  contact {z} hz := by
    have hx := s.first hz
    evt [s.backward hx, (s.sym hx).uc.diff le_top,
      (s.encode hz).uc.diff le_top] with m hf hd
    intro v
    have d : (fderiv ℝ (sectionLift f o).encode z v).1 = (jac f z.1).mv v.1 := by
      rw [jac_mv]
      exact DFunLike.congr_fun
        (hd.hasFDerivAt.fst.unique (hf.hasFDerivAt.comp z hasFDerivAt_fst)) v
    rw [d]
    dsimp only [sectionLift, lift]
    rw [dotProduct_comm (Mat.mv _ (_ - _)), dot_tp_mv, ← mm_mv,
      m, one_mv, sub_dotProduct]
    exact (add_sub_cancel _ _).symm

end Patch

/-- Phase Hessian of a label chart. -/
def curvature (f : LabelFn) (x : X 3) : Mat 3 :=
  jac (fun y => jac f y 2) x

def onSheet (f : LabelFn) (x : X 3) : Pose := (x, jac f x 2)

theorem sheet (f g : LabelFn) (x : X 3) :
    (lift f g).encode (onSheet f x) = horizontal (f x) := by
  dsimp only [lift, onSheet]
  rw [sub_self, mv_zero]
  rfl

/-- At a point of the phase sheet the derivative is the linear label change
with the phase Hessian correction. -/
theorem sheet_derivative {f g : LabelFn} {x : X 3}
    (hf : DifferentiableAt ℝ f x)
    (hp : DifferentiableAt ℝ (fun y => jac f y 2) x)
    (hg : DifferentiableAt ℝ (jac g) (f x))
    (hi : (jac f x).inv = jac g (f x)) :
    fderiv ℝ (lift f g).encode (onSheet f x) =
      liftIn (jac f x) (curvature f x) := by
  let z := onSheet f x
  have a := hf.hasFDerivAt.comp (f := Prod.fst) z hasFDerivAt_fst
  have b := hasFDerivAt_snd.sub (hp.hasFDerivAt.comp (f := Prod.fst) z hasFDerivAt_fst)
  have c : DifferentiableAt ℝ (fun w : Pose => (jac g (f w.1)).tp.clm) z :=
    let d := hg.comp (f := f ∘ Prod.fst) z a.differentiableAt
    (Mat.clmEquiv (d := 3) (e := 3)).differentiableAt.comp z
      ((Mat.smooth_tp.differentiable (by simp)).differentiableAt.comp z d)
  refine (a.prodMk (c.hasFDerivAt.clm_apply b)).fderiv.trans ?_
  dsimp only [z, onSheet, Function.comp_apply, Pi.sub_apply]
  rw [sub_self, map_zero, add_zero]
  apply ContinuousLinearMap.ext; intro w
  rw [liftIn_apply, curvature, hi, jac_mv, jac_mv]
  rfl

end Card

namespace Card

theorem Ok.calmLaunch {c : ℋ Card} (h : Ok c) : Calm c.launch 0 :=
  fun _ hx => (h.launch (near_zero.mp hx)).drift

theorem Ok.calmDerivative {c : ℋ Card} (h : Ok c) :
    Calm (fderiv ℝ c.encode) c.base :=
  fun _ hx => (sym_der (h.encode hx).drift).drift

variable [Epoch]

/-- It suffices to check pinning at a slightly displaced point,
for instance when centering a card at an offset. -/
theorem Ok.pin {c : ℋ Card} (h : Ok c) {e : ℋ Endpt} {z w : ℋ Pose}
    (hz : Ev (c.launch w = z)) (hw : H.Bd (-0.2) w)
    (pose : H.Bd (-0.2) (z - e.z))
    (der : H.Bd (-0.2) (fderiv ℝ c.encode z - e.exit stationI)) :
    Pinned c e := by
  have near : Near w 0 := by
    rw [near_zero, cv_zero_iff]
    dominance only [hw]
  have d : ordinary.Dom (z - c.base) ‖w‖ := by
    evrw [← hz]
    exact h.calmLaunch.lip near (by simp only [sub_zero]; dominance only)
  have near' : Near z c.base := d.cv_zero (by simpa using (near_zero.mp near).norm)
  refine ⟨h, ?_, ?_⟩
  · bdrew [← d] only [hw]
    exact pose
  · bdrew [← h.calmDerivative.lip near' d] only [hw]
    exact der

/-- Uniform data for a marked section. -/
structure Bookmark (e : ℋ Endpt) : Prop where
  bound : ordinary.Dom e.z.1 1
  row : Ev ((e.label stationI).1 2 = e.z.2)
  label : ∃ b : Mat 3 × Mat 3, b.1.det ≠ 0 ∧ Cv (e.label stationI) b
  symm : Ev (e.label stationI).2.Symm

/-- Pinning via the two jets at the marked position. -/
theorem Patch.pin {f : ℋ LabelFn} {o : ℋ (X 3)} (s : Patch f o)
    {e : ℋ Endpt} (m : Bookmark e)
    (hx : Near e.z.1 o)
    (hy : H.Bd (-0.2) (f e.z.1))
    (hj : H.Bd (-0.2) (jac f e.z.1 - (e.label stationI).1))
    (hp : H.Bd (-0.2) (curvature f e.z.1 - (e.label stationI).2)) :
    Pinned (sectionLift f o) e := by
  let x : ℋ (X 3) := e.z.1
  apply s.ok.pin (z := onSheet f x) (w := horizontal (f x))
  · simpa only [sectionLift, sheet] using
      s.right (z := onSheet f x) hx
  · exact hy.prodMk .zero
  · have a : H.Bd (-0.2) (x-x) := by simp only [sub_self]; exact .zero
    have b : H.Bd (-0.2) (jac f x 2 - e.z.2) := by
      evrw [← m.row]
      exact .of_dom (hj.dom.clm (ContinuousLinearMap.proj 2))
    exact a.prodMk b
  · have d : Ev (fderiv ℝ (sectionLift f o).encode (onSheet f x) =
        liftIn (jac f x) (curvature f x)) := by
      have a := s.sym hx
      have b := (sym_jac a.drift).apply 2
      have c := sym_jac (s.sym_inv (s.image hx)).drift
      evt [a.uc.diff le_top, b.uc.diff le_top, c.uc.diff le_top, s.backward hx]
        with a b c h
      exact sheet_derivative a b c (inv_eq_left_inv h)
    evrw [d]
    obtain ⟨b, hd, hb⟩ := m.label
    have r : Reg 1 (fun p => liftIn p.1 p.2) b := by est
    have u : H.Bd (-0.2) ((jac f x, curvature f x) - e.label stationI) :=
      hj.prodMk hp
    have near : Near (jac f x, curvature f x) (e.label stationI) :=
      cv_zero_iff.mpr (by dominance only [u])
    have g : Cv (jac f x, curvature f x) b := by
      simpa using near.add hb
    exact .of_dom (r.stable g hb u.dom)

end Card

/-! ## Quadratic charts at interior seams -/

namespace Card

theorem jac_quad (B : Mat 3) {P : Mat 3} (hp : P.Symm) (o x v : X 3) :
    (jac (quadLabels B P o) x).mv v =
      B.mv v + Pi.single 2 (v ⬝ᵥ P.mv (x-o)) := by
  let dot := dotCLM (Fin 3)
  let add : ℝ →L[ℝ] X 3 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2
  have a := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const o
  have p := P.clm.hasFDerivAt.comp x a
  have d := (dot.hasFDerivAt.comp x a).clm_apply p
  have d := d.mul_const (2:ℝ)⁻¹
  have g := (B.clm.hasFDerivAt.comp x a).add (add.hasFDerivAt.comp x d)
  rw [jac_mv]
  refine (DFunLike.congr_fun g.fderiv v).trans ?_
  change B.mv v + Pi.single 2
    (2⁻¹ * ((x-o) ⬝ᵥ P.mv v + v ⬝ᵥ P.mv (x-o))) = _
  rw [← bil_eq_dot, hp.bil, bil_eq_dot]
  rw [← two_mul, inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem quad_jets (B : Mat 3) {P : Mat 3} (hp : P.Symm) (o : X 3) :
    jac (quadLabels B P o) o = B ∧ curvature (quadLabels B P o) o = P := by
  constructor
  · exact Mat.ext_mv fun _ => by simp [jac_quad B hp]
  · have e : (fun x => jac (quadLabels B P o) x 2) =
        fun x => B 2 + P.mv (x-o) := by
      funext x i
      have t := congrFun (jac_quad B hp o x (Pi.single i 1)) 2
      simpa [Mat.mv, Pi.single_apply] using t
    rw [curvature, e]
    refine Mat.ext_mv fun v => ?_
    have p := P.clm.hasFDerivAt.comp o ((hasFDerivAt_id o).sub_const o)
    rw [jac_mv]
    exact DFunLike.congr_fun (p.const_add (B 2)).fderiv v

theorem Bookmark.pin [Epoch] {e : ℋ Endpt} (m : Bookmark e) :
    Pinned (atMark stationI e) e := by
  let B : ℋ (Mat 3) := (e.label stationI).1
  let P : ℋ (Mat 3) := (e.label stationI).2
  let o : ℋ (X 3) := e.z.1
  let f : ℋ LabelFn := quadLabels B P o
  have h : Ev (f o = 0) := Ev.all (by intro; simp [f, quadLabels])
  have jets : Ev (jac f o = B ∧ curvature f o = P) :=
    m.symm.mono fun hp => quad_jets B hp o
  rw [Ev.and_iff] at jets
  obtain ⟨b, hd, hc⟩ := m.label
  have bc : Cv B b.1 := hc.fst_nhds
  have pc : Cv P b.2 := hc.snd_nhds
  have hp : Patch f o := by
    refine ⟨⟨?_, ?_⟩, ?_, m.bound⟩
    · intro y hy
      have ho : ordinary.Dom o 1 := m.bound
      have h : ordinary.Dom y 1 := by bdrew [hy.dom]; assumption
      let L := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2
      change ordinary.Drift ⊤
        (fun x => B.mv (x-o) + L (((x-o) ⬝ᵥ P.mv (x-o)) / 2))
        y (fun _ => 1) 1
      est [bc.dom, pc.dom]
    · evrw [jets.1]
      exact lower_cv (Sill.cv_det bc) hd
    · exact near_zero.mp (.of_eq h)
  apply hp.pin m Near.refl
  · change H.Bd _ (f o)
    evrw [h]
    exact .zero
  · change H.Bd _ (jac f o - B)
    evrw [jets.1]
    simp only [sub_self]
    exact .zero
  · change H.Bd _ (curvature f o - P)
    evrw [jets.2]
    simp only [sub_self]
    exact .zero

end Card

/-! ## Rebasing an exit card -/

namespace Card

theorem derivative_rebase {c : Card} (A : Mat 3) (d : X 3) {z : Pose}
    (hdl : DifferentiableAt ℝ c.encode z) :
    fderiv ℝ (c.rebase A d).encode z =
      (align A.inv).comp (fderiv ℝ c.encode z) :=
  ((align A.inv).hasFDerivAt.comp z
    (hdl.hasFDerivAt.sub_const (horizontal d))).fderiv

variable [Epoch]

structure Reclock (A : ℋ (Mat 3)) (d : ℋ (X 3)) : Prop where
  anchored : Ev (Anchored A)
  norm : ordinary.Dom (align A) 1
  inv : ordinary.Dom (align A.inv) 1
  tiny : H.Bd (-0.2) d

namespace Reclock

variable {A : ℋ (Mat 3)} {d : ℋ (X 3)} {c : ℋ Card}
variable (h : Reclock A d)
include h

theorem small : Cv (horizontal d) 0 := by
  have hd : Cv d 0 := cv_zero_iff.mpr (by dominance only [h.tiny])
  simpa only [map_zero] using hd.post horizontal.continuous.continuousAt

theorem near {w : ℋ Pose} (hw : Cv w 0) :
    Cv (align A w + horizontal d) 0 := by
  have u := h.norm.eval (Gauge.Dom.self_norm (x := w))
  have v := u.cv_zero (by simpa using hw.norm)
  simpa using v.add h.small

theorem base (g : Ok c) :
    Near (c.rebase A d).base c.base :=
  g.calmLaunch.near (near_zero.mpr (h.near cv_const))

theorem ok (g : Ok c) : Ok (c.rebase A d) where
  launch hw := by
    dsimp only [rebase]
    est [hw.dom, h.norm, h.small.dom, g.launch (h.near hw)]
  encode hz := by
    dsimp only [rebase]
    est [h.inv, h.small.dom, g.encode (Near.trans hz (h.base g))]
  left hw := by
    evt [g.left (h.near hw), h.anchored] with eq a
    dsimp only [rebase]
    rw [eq, add_sub_cancel_right, align_inv a.pos.ne']
  right hz := by
    evt [g.right (Near.trans hz (h.base g)), h.anchored] with eq a
    dsimp only [rebase]
    rw [align_after_inv a.pos.ne', sub_add_cancel, eq]
  contact {z} hz := by
    have hz' := Near.trans hz (h.base g)
    evt [g.contact hz', (g.encode hz').uc.diff le_top, h.anchored] with q hd a
    intro v
    rw [derivative_rebase A d hd, ContinuousLinearMap.comp_apply, a.inv.phase]
    dsimp only [rebase]
    rw [align_pair a.inv.pos.ne']
    change _ = _ + ((c.encode z).2 - 0) ⬝ᵥ _
    rw [sub_zero]
    exact q v

theorem similar {c' : ℋ Card} (g : Similar c c') :
    Similar (c.rebase A d) (c'.rebase A d) :=
  fun _ hw => g (h.near hw)

theorem pin {e e' : ℋ Endpt} (g : Pinned c e)
    (pair : Ev (e'.z = e.z ∧ e'.exit stationI = (align A.inv).comp (e.exit stationI))) :
    Pinned (c.rebase A d) e' := by
  obtain ⟨hz, he⟩ := Ev.and_iff.mp pair
  apply (h.ok g.toOk).pin (z := c.base) (w := align A.inv (- horizontal d))
  · evt [h.anchored] with a
    dsimp only [rebase]
    rw [align_after_inv a.pos.ne', neg_add_cancel]; rfl
  · have u := (h.tiny.dom.clm horizontal).neg
    apply Scale.Bd.of_dom
    simpa only [one_mul] using h.inv.of_ordinary.eval u
  · evrw [hz]
    exact g.base
  · have hd := (g.encode Near.refl).uc.diff le_top
    evrw [he, hd.mono fun hv => derivative_rebase A d hv]
    simp only [← ContinuousLinearMap.comp_sub]
    apply Scale.Bd.of_dom
    let L := ContinuousLinearMap.compL ℝ Pose Pose Pose
    simpa only [one_mul] using! (h.inv.clm L).of_ordinary.eval g.derivative.dom

end Reclock
end Card

/-! ## Nearby labels -/

namespace Card

variable {f g : ℋ LabelFn} {x : ℋ (X 3)} {d : ℋ ℝ}

/-- Recover the two comparison jets from a symbol estimate. -/
theorem jets_close
    (hf : ordinary.Drift ⊤ f x (fun _ => 1) 1)
    (hg : ordinary.Drift ⊤ g x (fun _ => 1) 1)
    (h : ordinary.Sym ⊤ (f-g) x (fun _ => 1) d) :
    ordinary.Dom (jac f x - jac g x) d ∧
    ordinary.Dom (curvature f x - curvature g x) d := by
  have j := sym_jac_sub hf hg h
  refine ⟨j.val, ?_⟩
  exact (sym_jac_sub ((sym_jac hf).apply 2).drift
    ((sym_jac hg).apply 2).drift (j.apply 2)).val

/-- Comparing lifted charts in the launch direction. -/
theorem Patch.close {o p : ℋ (X 3)} (hf : Patch f o) (hg : Patch g p)
    (hd : Cv d 0) (hp : Near o p)
    (h : ∀ {x : ℋ (X 3)}, Near x o → ordinary.Sym ⊤ (f-g) x (fun _ => 1) d)
    {w : ℋ Pose} (hw : Cv w 0) :
    ordinary.Dom ((sectionLift f o).launch w - (sectionLift g p).launch w) d := by
  have hy : Cv w.1 0 := hw.fst_nhds
  let a : ℋ (X 3) := nearestInv f o w.1
  let b : ℋ (X 3) := nearestInv g p w.1
  have ha : Near a o := hf.image_inv hy
  have hb : Near b p := hg.image_inv hy
  have u : ordinary.Dom (a-b) d :=
    (hf.regular.close_inv hg.regular hd hp.symm h (hf.inv_arg hy)).val
  have calm : Calm g b := fun _ hx => hg.regular.drift (hx.trans hb)
  have j : ordinary.Dom (jac f a - jac g b) d := by
    bdrew [← calm.jac.lip ((ha.trans hp).trans hb.symm) u] only
    exact (jets_close (hf.regular.drift ha) (hg.regular.drift (ha.trans hp)) (h ha)).1
  have v : ordinary.Dom (jac f a 2 + (jac f a).tp.mv w.2 -
      (jac g b 2 + (jac g b).tp.mv w.2)) d := by
    bdrew [j] only [hw.dom, hw.dom.snd]
    simp only [sub_self]
    exact .zero
  exact u.prodMk v

end Card

/-! ## Bookmarks in the station -/

section

open Card

variable [Epoch] [TxBase]

theorem bookmark {e : ℋ Endpt} {e₀ : Endpt}
    (hc : Cv e e₀) (g : e₀.Good flatI) :
    Bookmark e := by
  have u : Close (lay e e₀) := hc
  have w : Ev (e.Good stationI) := ambient.good_end u g
  have f : Ev (Flowing stationI) := ambient.ev
  have v := g.valid ambient.limit
  refine ⟨hc.dom.snd.fst, ?_, ⟨e₀.label flatI, v.jbase, ?_⟩, ?_⟩
  · evt [w, f]
    exact (w.pointing f).row
  · have r : Reg 1 (fun y => Endpt.label y stationMet) e₀ :=
      .pair ((ambient.frame Reg.id g).jbase v)
        (ambient.gammaDot Reg.id.time Reg.id.endZ g.ne)
    exact r.close u
  · evt [w, f]
    exact (f.flows e.time e.time w.ne).start.Γdot_symm

theorem pinned_shift (c : ℋ Card) (e : ℋ Endpt) (i : ℋ ℤ) :
    Pinned c (e.shift (mark i)) ↔ Pinned c e := by
  have eq : Ev ((e.shift (mark i)).exit stationI = e.exit stationI) := by
    evt [TxBase.periodic] with p
    have out (x : Endpt) :
        x.exit stationI = liftIn (x.label stationI).1 (x.label stationI).2 := rfl
    rw [out, out, Endpt.shift_label (p i)]
  constructor
  · intro h; exact ⟨h.toOk, h.base, by evrw [← eq]; exact h.derivative⟩
  · intro h; exact ⟨h.toOk, h.base, by evrw [eq]; exact h.derivative⟩

theorem atMark_shift (e : ℋ Endpt) (i : ℋ ℤ) :
    Ev (atMark stationI (e.shift (mark i)) = atMark stationI e) := by
  evt [TxBase.periodic] with p
  rw [atMark, Endpt.shift_label (p i)]
  rfl

theorem Access.bookmark {p : ℋ Port} (h : Access p) : Bookmark (gate p) :=
  let ⟨_, hc, r⟩ := h.ripe
  Transmit.bookmark hc (r.toRaw.good ambient.limit)

end

/-! ## Gate charts -/

namespace Card

theorem near_tail {s t : ℋ Sill} {d : ℋ ℝ} (h : Sill.Close s t d) :
    Near (X.tail s.x) (X.tail t.x) :=
  (h.dx.clm (X.tailL 3)).cv_zero h.small

variable [Epoch]

/-- Dock a gate chart on the ideal marked section.
Here `s` is the preliminary sill and `t` the actual one. -/
structure Dock (e : ℋ Endpt) (s t : ℋ Sill) (G : ℋ Met) (l : ℋ Label) (c : ℋ Chirp) : Prop where
  mark : Bookmark e
  pre : Sill.Ready s stationI l c
  ready : Sill.Ready t G l c
  close : Sill.Close t s (H.val ^ (-0.47 : ℝ))
  frame_eq : Ev (e.frame stationI = s.frame l)
  center : Ev (e.z = s.center l)
  time : Ev (e.time = s.time)

namespace Dock

variable {s t : ℋ Sill} {G : ℋ Met} {e : ℋ Endpt}
  {l : ℋ Label} {c : ℋ Chirp}
variable (h : Dock e s t G l c)
include h

theorem origin : Ev (e.z.1 = X.tail s.x) :=
  h.center.mono fun z => congrArg Prod.fst z

theorem near : Near (X.tail t.x) e.z.1 :=
  (near_tail h.close).trans (Near.of_eq h.origin).symm

theorem frame : H.Bd (-0.2) (t.frame l - e.frame stationI) := by
  evrw [h.frame_eq]
  dominance only [h.ready.close_frame h.pre h.close]

theorem patch : Patch (t.labels l c) (X.tail t.x) where
  regular := h.ready.labels
  center := cv_zero_iff.mpr (by dominance only [h.ready.label_center])
  bounded := by
    bdrew [h.near.dom]
    exact h.mark.bound

variable [Ladder]

theorem pin : Pinned (sectionLift (t.labels l c) (X.tail t.x)) e := by
  have n := (near_tail h.close).symm
  have u := h.ready.close_labels h.pre h.close n
  have v := jets_close (h.ready.labels.drift n) (h.pre.labels.drift Near.refl) u
  apply h.patch.pin h.mark h.near.symm
  · evrw [h.origin]
    have z : ordinary.Dom (t.labels l c (X.tail s.x) - s.labels l c (X.tail s.x))
        (H.val ^ (-0.47 : ℝ)) := u.val
    bdrew [z] only
    dominance only [h.pre.label_center]
  · dsimp only [Endpt.label]
    evrw [h.origin, h.frame_eq]
    bdrew [v.1] only
    dominance only [h.pre.jac_label]
  · dsimp only [Endpt.label]
    evrw [h.origin, h.time, h.center]
    bdrew [v.2] only
    exact .of_dom (h.pre.hess_label.of_ordinary.trans (by dominance only))

omit [Ladder] in
theorem similar {t' : ℋ Sill} {G' : ℋ Met} (h' : Dock e s t' G' l c)
    (d : ∀ b : ℝ, b < 0 → Sill.Close t t' (K.val ^ b)) :
    Similar (sectionLift (t.labels l c) (X.tail t.x))
      (sectionLift (t'.labels l c) (X.tail t'.x)) := by
  intro w hw b
  let a := min b (-1)
  have da := d a (lt_of_le_of_lt (min_le_right ..) (by norm_num))
  have u := h.patch.close h'.patch da.small (near_tail da)
    (fun hx => h.ready.close_labels h'.ready da hx) hw
  dominance only [u, show a ≤ b from min_le_left ..]

end Dock
end Card

namespace Access

open Card

variable [Epoch] {p : ℋ Port} (h : Access p)
include h

theorem has : Ev (board.HasPort p) :=
  h.ready.mono GateReady.has

theorem gate_mem : Ev (p.gate ∈ board.gates) :=
  h.has.mono fun hp => hp.elim (·.1) (·.1)

variable [TxBase] [PreliminarySills] {k : ℋ Knob}

theorem dock (s : ActualSills k) :
    Dock (gate p) (sillPre p.gate) (sillOn k p.gate) (ER.tensor (gHostNiceOn k))
      (optic.label p) (optic.chirp p) where
  mark := h.bookmark
  pre := PreliminarySills.ready_base h.has
  ready := s.ready_base h.has
  close := s.close h.gate_mem
  frame_eq := by
    have f : Ev (Flowing stationI) := ambient.ev
    evt [h.ready, f, PreliminarySills.seat_eq h.gate_mem] with r f seat
    rw [r.raw.frame f, Sill.frame, seat.2]
    rfl
  center := by
    evt [PreliminarySills.seat_eq h.gate_mem] with seat
    rw [Sill.center, Sill.cov, seat.1, seat.2]
    rfl
  time := by
    evt [h.ready, PreliminarySills.seat_eq h.gate_mem] with r seat
    rw [Sill.time, seat.1]
    exact r.time.symm

theorem pin [Ladder] (s : ActualSills k) :
    Pinned (startCard k p) (gate p) :=
  (h.dock s).pin

theorem similar (s : ActualSills k) {k' : ℋ Knob} (s' : ActualSills k')
    (hk' : Ev (‖k'‖ ≤ 1)) (d : K.Negl (k-k')) :
    Similar (startCard k p) (startCard k' p) :=
  (h.dock s).similar (h.dock s') (s.stable h.gate_mem hk' d)

end Access

/-! ## The exit card

Re-clock the destination gate chart by offsetting and changing the
screen labels. This absorbs the frame rotation.
-/

theorem screen_anchored {R : Mat 2} (hr : R.IsRot) :
    Anchored (onScreen R.tp) := by
  have d : (onScreen R.tp).det = 1 := by
    entries (defs := [onScreen]) [hr.2]
  exact ⟨d.symm ▸ one_pos, by entries (defs := [onScreen])⟩

theorem spun_change (G : Met) (e : Endpt) {R : Mat 2} (hr : R.IsRot)
    (f : (e.spun R).frame G = (e.frame G).mm (spin R)) :
    (e.spun R).z = e.z ∧
    (e.spun R).exit G = (align (onScreen R.tp).inv).comp (e.exit G) := by
  refine ⟨rfl, ?_⟩
  rw [Endpt.exit, f]
  exact ContinuousLinearMap.ext fun w =>
    toJac_mm (screen_anchored hr).pos.ne' (jbase_spin _ hr) _ _ _ w

namespace Active

open Card

variable [Epoch] {p : ℋ Port} (h : Active p)
include h

theorem rot : Ev ((optic.tx p).R.IsRot) :=
  h.ok.mono fun g => g.2.2

theorem spin_bound : ordinary.Dom (spin (optic.tx p).R) 1 := by
  obtain ⟨R, hc, _⟩ := h.rotation
  have r : Reg 1 spin R := Reg.id.spin
  exact (hc.post r.cat.continuousAt).dom

theorem anchored : Ev (Anchored (shade p)) :=
  h.rot.mono fun hr => screen_anchored hr

theorem offset_bound [Ladder] : H.Bd (-0.2) (txOffset p) := by
  have e : H.Bd (-0.2) (txOffset p - H.val⁻¹ • (optic.tx p).d) := by
    dominance only [Ev.all (offset_error p)]
  bdrew [e] only
  dominance only [h.offset]

theorem reclock [Ladder] : Reclock (shade p) (txOffset p) := by
  obtain ⟨R, hc, hr⟩ := h.rotation
  have r : Reg 1 (fun r => onScreen r.tp) R := by unfold onScreen; est
  have a := screen_anchored hr
  have i : Reg 1 (fun r => (onScreen r.tp).inv) R := by
    est; exact a.pos.ne'
  exact ⟨h.anchored, (hc.post (r.align a.pos.ne').cat.continuousAt).dom,
    (hc.post (i.align a.inv.pos.ne').cat.continuousAt).dom, h.offset_bound⟩

variable [TxBase]

theorem door_frame :
    Ev ((door p).frame stationI =
      ((gate (board.dst p)).frame stationI).mm (spin (optic.tx p).R)) := by
  have f : Ev (Flowing stationI) := ambient.ev
  evt [f, h.rot, h.right.ready] with f r g
  rw [door, (g.raw.spun r).frame f, g.raw.frame f]
  rfl

variable [Ladder] [PreliminarySills] {k : ℋ Knob}

theorem pin (s : ActualSills k) :
    Pinned (endCard k p) (dest p) := by
  refine (pinned_shift _ (door p) _).mpr (h.reclock.pin (h.right.pin s) ?_)
  evt [h.rot, h.door_frame] with r f
  exact spun_change _ _ r f

theorem similar (s : ActualSills k) {l : ℋ Knob} (s' : ActualSills l)
    (hl : Ev (‖l‖ ≤ 1)) (d : K.Negl (k-l)) :
    Similar (endCard k p) (endCard l p) :=
  h.reclock.similar (h.right.similar s s' hl d)

end Active

/-! ## Handshakes at both gates -/

section

variable [Epoch] [Cur]

theorem gate_send (p : Port) (s : Sill) :
    (gateCard p s).send = s.pose (optic.label p) (optic.chirp p) := by
  funext y
  dsimp only [Card.send, gateCard, Card.lift, Sill.pose]
  refine Prod.ext rfl ?_
  change _ + Mat.mv _ 0 = _
  rw [mv_zero, add_zero]
  rfl

theorem target_send {p : Port} (h : (shade p).det ≠ 0) (k : Knob) (y : X 3) :
    (endCard k p).send ((matrixGoal p).mv y) =
      (startCard k (board.dst p)).send (txTarget p y) := by
  dsimp only [Card.send, endCard, Card.rebase]
  rw [align_horizontal, ← map_add, matrixGoal, mm_mv, inv_mv_mv h]
  rfl

end

section

variable [Epoch] [TxBase] [PreliminarySills]

public theorem Active.handshake {p : ℋ Port} (h : Active p)
    {k : ℋ Knob} (s : ActualSills k) (i : ℋ ℤ) :
    Handshake p k i ((sillOn k p.gate).shift (mark i))
      ((sillOn k (board.dst p).gate).shift (mark (i + board.shift p))) where
  time := by
    evt [s.time h.left.gate_mem] with t
    rw [Sill.time_shift, t]
  out_time := by
    evt [s.time h.right.gate_mem] with t
    rw [Sill.time_shift, t, mark_add]
    abel
  pose := Ev.all (by intro; rw [startCard, gate_send, Sill.pose_shift])
  out_pose := by
    evt [h.anchored] with a
    intro y
    rw [target_send a.pos.ne', startCard, gate_send, Sill.pose_shift]
  frame := by
    simp only [Sill.coframe_shift]
    exact (h.left.dock s).frame
  out_frame := by
    have d : Ev ((dest p).frame stationI = (door p).frame stationI) :=
      TxBase.periodic.mono fun r => Endpt.shift_frame (r _)
    evrw [d, h.door_frame]
    simp only [Sill.coframe_shift, ← sub_mm]
    apply Scale.Bd.of_dom
    simpa only [mul_one] using!
      (h.right.dock s).frame.dom.mm h.spin_bound.of_ordinary

end

/-! ## Localization to one cell -/

section

attribute [local ev_congr] cv_congr_ev

derive_ev Card.Ok, Card.Pinned, Card.Similar

open Card

variable [Epoch] {p : ℋ Port} {k : ℋ Knob}

theorem book_cases (p : ℋ Port) (i : ℋ ℕ) :
    Ev (i = 0 ∧ ∀ k, book k p i = startCard k p) ∨
    Ev (i = (nominal p).count ∧ ∀ k, book k p i = endCard k p) ∨
    Ev (∀ k, book k p i = atMark stationI ((nominal p).seam i)) := by
  rw [← Ev.or_iff, ← Ev.or_iff]
  evt []
  by_cases a : i = 0
  · exact .inl ⟨a, fun _ => by rw [book, ite_eq_left a]⟩
  right
  by_cases b : i = (nominal p).count
  · exact .inl ⟨b, fun _ => by rw [book, ite_eq_right a, ite_eq_left b]⟩
  · exact .inr fun _ => by rw [book, ite_eq_right a, ite_eq_right b]

variable [Live] [Ladder] [PreliminarySills]

theorem Active.pinned (h : Active p) (s : ActualSills k)
    (i : ℋ ℕ) (m : ℋ ℤ) {e : ℋ Endpt} (g : Bookmark e)
    (he : Ev (e.shift (mark m) = (nominal p).seam i)) :
    Pinned (book k p i) e := by
  rcases book_cases p i with a | b | c
  · have eq : Ev ((nominal p).seam i = gate p) := by
      evt [a, h.ideal.fits] with a f
      rw [a.1, f.start]
    rw [← pinned_shift _ _ m]
    evrw [he, eq, a.mono fun a => a.2 k]
    exact h.left.pin s
  · have eq : Ev ((nominal p).seam i = dest p) := by
      evt [b, h.ideal.fits] with b f
      rw [b.1, f.stop]
    rw [← pinned_shift _ _ m]
    evrw [he, eq, b.mono fun b => b.2 k]
    exact h.pin s
  · evrw [c.mono fun c => c k, ← he, atMark_shift e m]
    exact g.pin

end

open Card

variable [Epoch] {n : ℕ}
variable {p : ℋ Port} {i : ℋ ℕ} {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n}
variable {k l : ℋ Knob} {g h : ℋ Met}

section
variable [Desk]

/-- All seam cards model their ends. -/
theorem Channel.model (v : Channel p i c c₀) (hk : Ev (‖k‖ ≤ 1)) :
    Pinned (book k p i) c.left ∧ Pinned (book k p (i+1)) c.right := by
  have r : Reg 1 (fun y => y) c₀ := Reg.id
  have h := v.tracks
  have l : Cv c.left c₀.left := v.cv.post r.left.cat.continuousAt
  have r' : Cv c.right c₀.right := v.cv.post r.right.cat.continuousAt
  have f := v.active.ideal.fits.and v.here
  have s := Desk.sills hk
  exact ⟨v.active.pinned s _ i (bookmark l h.left)
      (f.mono fun z => (z.1.fits z.2).left),
    v.active.pinned s _ i (bookmark r' h.right)
      (f.mono fun z => (z.1.fits z.2).right)⟩

theorem similar_cards (h : Active p) (hk : Ev (‖k‖ ≤ 1)) (hl : Ev (‖l‖ ≤ 1))
    (d : K.Negl (k-l)) (i : ℋ ℕ) :
    Similar (book k p i) (book l p i) := by
  have s := Desk.sills hk
  have s' := Desk.sills hl
  rcases book_cases p i with a | b | c
  · evrw [a.mono fun a => a.2 k, a.mono fun a => a.2 l]
    exact h.left.similar s s' hl d
  · evrw [b.mono fun b => b.2 k, b.mono fun b => b.2 l]
    exact h.similar s s' hl d
  · evrw [c.mono fun c => c k, c.mono fun c => c l]
    intro w _
    simp only [sub_self]
    exact .zero

end

/-! ## Tuning estimates and verification of the rig -/

open Program

@[expose] public section

/-- Settings (knob and metric) where the single-leg estimates are available. -/
structure Plugs (k : ℋ Knob) (g : ℋ Met) : Prop where
  unit : Ev (‖k‖ ≤ 1)
  mimic {p : ℋ Port} {i : ℋ ℕ} :
    Ev (board.IsWire p) → Ev (i < (txWire k.1 p).n) →
    Leg.Mimic ((txWire k.1 p).leg i) g stationI (aperture (lensPrice p))

/-- Comparing two settings. -/
structure Change (k : ℋ Knob) (g : ℋ Met) (l : ℋ Knob) (h : ℋ Met) : Prop where
  left : Plugs k g
  right : Plugs l h
  close : K.Negl (k-l)
  moves {p : ℋ Port} {i : ℋ ℕ} :
    Ev (board.IsWire p) → Ev (i < (txWire k.1 p).n) →
    Leg.Indistinguishable ((txWire k.1 p).leg i) ((txWire l.1 p).leg i)
      g h (aperture (lensPrice p))

end

theorem zoom_ok (p : ℋ Port) : Zoom (aperture (lensPrice p)) := by
  have ha : 0 ≤ apε ∧ apε ≤ 0.001 := by unfold apε; price only
  have e : Ev (lensPrice p = 0.80) ∨ Ev (lensPrice p = 0.98) := by
    rw [← Ev.or_iff]
    evt []
    unfold lensPrice
    split
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨Ev.all (Real.rpow_pos_of_pos H.pos _), ?_, ?_⟩ <;>
    rcases e with e|e <;> evrw [e] <;> dominance only [ha]

def testScan [Cur] (k : Knob) (g : Met) (p : Port) (i : ℕ) (c : Cell txJ n) : Scan n :=
  (rig k g p).scan i (c.tryAt p i k.1)

public theorem Plugs.fst (t : Plugs k g) : Ev (‖k.1‖ ≤ 1) :=
  t.unit.mono fun hk => le_trans (norm_fst_le k) hk

theorem Change.fst (t : Change k g l h) : K.Negl (k.1-l.1) :=
  fun b => (t.close b).mono_left (Ev.all (norm_fst_le (k-l)))

theorem Channel.idx (t : Channel p i c c₀) (a : ℋ TxKnob) (j : Fin n) :
    Ev ((nominal p).off i + j < (txWire a p).n) := by
  evt [t.here] with hc
  rw [(trial_shape p a).2]
  exact hc.bound j

variable [Desk]

theorem Plugs.scan (t : Plugs k g) (v : Channel p i c c₀) :
    Scan.Good (testScan k g p i c) c₀ where
  cv := (v.view t.fst).cv
  limit := v.limit
  anchored := (v.active.ideal.fits.and v.here).mono fun z => (z.1.fits z.2).anchored
  left := (v.model t.unit).1
  right := (v.model t.unit).2
  zoom := zoom_ok p
  mimic j := by
    have m := t.mimic v.active.isWire (v.idx k.1 j)
    evrw [v.tx k.1 j] at m
    exact m

theorem Change.scan (t : Change k g l h) (v : Channel p i c c₀) :
    Scan.Similar (testScan k g p i c) (testScan l h p i c) where
  scale := Ev.all rfl
  brief := Ev.all rfl
  close := by
    change K.Negl (c.tryAt p i k.1 - c.tryAt p i l.1)
    dominance only [v.lip t.left.fst t.right.fst, t.fst]
  left := similar_cards v.active t.left.unit t.right.unit t.close i
  right := similar_cards v.active t.left.unit t.right.unit t.close (i+1)
  moves j := by
    have m := t.moves v.active.isWire (v.idx k.1 j)
    evrw [v.tx k.1 j, v.tx l.1 j] at m
    exact m

theorem Plugs.error (t : Plugs k g) :
    K.g.Dom (txScale • (measure k g - k.1)) shutter :=
  Report.error t.fst fun v => (t.scan v).mismatch

public section

theorem Change.negl (t : Change k g l h) :
    K.Negl (measure k g - measure l h) :=
  Report.stable t.fst fun v =>
    (t.left.scan v).stable (t.right.scan v) (t.scan v)

theorem Plugs.running (t : Plugs k g) (solved : K.Negl (measure k g))
    (hp : Active p) : Rig.Running (rig k g p) p where
  safe := hp.trial_safe t.fst
  zoom := zoom_ok p
  localize := by
    intro i hi
    obtain ⟨n, c, c₀, v⟩ := hp.channel hi
    exact ⟨n, c.tryAt p i k.1, c₀, v.view t.fst, t.scan v,
      Report.extract (k := k.1) (f := samples k g) v solved⟩

theorem Desk.trial (hk : Ev (‖k‖ ≤ 1)) : Plugs k (actual k) :=
  ⟨hk, TrialOptics.mimic hk⟩

theorem small (t : Ev (‖k‖ ≤ 1)) : Ev (‖k.1 - sound k‖ ≤ 1) :=
  Report.small (Desk.trial t).error

theorem stable (t : Ev (‖k‖ ≤ 1)) (s : Ev (‖l‖ ≤ 1)) (d : K.Negl (k-l)) :
    K.Negl (sound k - sound l) :=
  have h : Change k (actual k) l (actual l) :=
    ⟨Desk.trial t, Desk.trial s, d, TrialOptics.stable t s d⟩
  h.negl

theorem trim (t : Ev (‖k‖ ≤ 1)) (solved : K.Negl (sound k)) :
    K.g.Dom (txScale * ‖k.1‖) shutter :=
  Report.trim (Desk.trial t).error solved

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
