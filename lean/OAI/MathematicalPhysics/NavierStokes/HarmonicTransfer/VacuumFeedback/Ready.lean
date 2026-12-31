module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AtWork
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BackAPI
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VacuumFeedbackFeedback
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Comparison
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpoolMomentGuarantees
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.Analysis.AsymptoticField.Integer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.VacuumFeedback

open Analysis.AsymptoticField
open scoped FastPack

section

variable [Scale]

/-!
## Difference estimates on a strip

Routine algebra for estimating through-layer errors in symbol classes.
-/

/-- Two fields with cost at most `k` and difference at most the
fraction `d` of this. -/
structure Twin (t : Track) (d : ℝ) (x y : PhysQ) (k : ℝ) : Prop where
  pos : 0 ≤ d
  left : TrackFit .wide t x k
  right : TrackFit .wide t y k
  delta : TrackFit .wide t (x - y) (d * k)

namespace Twin

variable {t : Track} {d e k l : ℝ} {x y a b : PhysQ}

lemma of_delta (hd : 0 ≤ d) (he : d ≤ 1) (hy : TrackFit .wide t y k)
    (h : TrackFit .wide t (x - y) (d * k)) : Twin t d x y k :=
  ⟨hd, sub_add_cancel x y ▸
    (h.mono (mul_le_of_le_one_left hy.nonneg he)).add_same hy, hy, h⟩

lemma mono (h : Twin t d x y k) (e : k ≤ l) : Twin t d x y l :=
  ⟨h.pos, h.left.mono e, h.right.mono e, h.delta.mono (mul_le_mul_of_nonneg_left e h.pos)⟩

lemma weaken (h : Twin t d x y k) (he : d ≤ e) : Twin t e x y k :=
  ⟨h.pos.trans he, h.left, h.right, h.delta.mono (mul_le_mul_of_nonneg_right he h.left.nonneg)⟩

lemma neg (h : Twin t d x y k) : Twin t d (-x) (-y) k :=
  ⟨h.pos, h.left.neg, h.right.neg, neg_sub_neg x y ▸ neg_sub x y ▸ h.delta.neg⟩

lemma add (h : Twin t d x y k) (g : Twin t d a b l) :
    Twin t d (x + a) (y + b) (max k l) := by
  refine ⟨h.pos, h.left.add g.left, h.right.add g.right, ?_⟩
  rw [add_sub_add_comm]
  exact (h.mono (le_max_left ..)).delta.add_same (g.mono (le_max_right ..)).delta

lemma sub (h : Twin t d x y k) (g : Twin t d a b l) :
    Twin t d (x - a) (y - b) (max k l) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

lemma double (h : Twin t d x y k) : Twin t d (2 * x) (2 * y) k := by
  rw [two_mul, two_mul]
  exact max_self k ▸ h.add h

lemma mul (h : Twin t d x y k) (g : Twin t d a b l) :
    Twin t d (x * a) (y * b) (k * l) := by
  refine ⟨h.pos, h.left.mul g.left, h.right.mul g.right, ?_⟩
  rw [← sub_add_sub_cancel (x * a) (y * a), ← sub_mul, ← mul_sub]
  exact TrackFit.add_same (mul_assoc d k l ▸ h.delta.mul g.left)
    (mul_left_comm k d l ▸ h.right.mul g.delta)

lemma square (h : Twin t d x y k) : Twin t d (x^2) (y^2) (k^2) := by
  simp only [sq]
  exact h.mul h

lemma pd (h : Twin t d x y k) (f : PhysQ →L[𝓒] PhysQ) {c : ℝ}
    (hf : ∀ {z l}, TrackFit .wide t z l → TrackFit .wide t (f z) (c * l)) :
    Twin t d (f x) (f y) (c * k) := by
  refine ⟨h.pos, hf h.left, hf h.right, ?_⟩
  rw [← f.map_sub, mul_left_comm d c]
  exact hf h.delta

lemma dt (h : Twin t d x y k) :
    Twin t d (TrigonometricField.dt x) (TrigonometricField.dt y) (‖physK‖ * k) :=
  h.pd _ TrackFit.dt

lemma dz (h : Twin t d x y k) :
    Twin t d (TrigonometricField.dz x) (TrigonometricField.dz y) (‖physK‖ * k) :=
  h.pd _ TrackFit.dz

lemma da (h : Twin t d x y k) :
    Twin t d (PhysQ.da x) (PhysQ.da y) (‖physK‖ * k) :=
  h.pd _ TrackFit.da

lemma dq (h : Twin t d x y k) :
    Twin t d (PhysQ.dq x) (PhysQ.dq y) (yBand.radius⁻¹ * k) :=
  h.pd _ TrackFit.dq

lemma inverse (h : Twin t d x y 1) (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    Twin t d (Ring.inverse x) (Ring.inverse y) 1 := by
  have i := h.left.inverse hx
  have j := h.right.inverse hy
  refine ⟨h.pos, i, j, ?_⟩
  rw [Ring.inverse_sub_inverse (iff_of_true (near_unit hx) (near_unit hy)), ← neg_sub x y]
  exact ((i.mul h.delta.neg).mul j).mono (by rw [one_mul, mul_one (d * 1)])

end Twin

/-!
## Strip estimates

Twins: left = actual (provisional); right = released (so below we use
`l` and `y` on the left, `L` and `Y` on the right).
The motions are extremely close. First we can use this for density
and current integrands, and for getting a very small error in
continuity. Once we have geometry quite close (as obtained by the vertical
comparison theorem fed with that density estimate), the acceleration
and hence pressure integrand are close too, including change from
adding the stress. Finally, given also that pressure gradients are
close, get small error in horizontal momentum residuals.
-/

section

open ContinuationToEmission

structure MotionTwin (s : Track) (d : ℝ) (l L : Motion) : Prop where
  u : Twin s d l.u L.u laneRadius
  v : Twin s d l.v L.v laneRadius
  w : Twin s d l.w L.w laneRadius
  m : Twin s d l.m L.m laneRadius

structure GeometryTwin (s : Track) (y Y : PhysQ) : Prop where
  area : Twin s scratchRadius y Y 1
  left : ‖2 * y - 1‖ ≤ Real.exp (-0.20)
  right : ‖2 * Y - 1‖ ≤ Real.exp (-0.20)

/-- We use this `d` on motion/current/continuity, and `scratchRadius` as
`d` for all remaining twin estimates. -/
abbrev motionEps := Real.exp (-1e34)

abbrev layerCost := Real.exp 60e30

/-- Resulting error allowance, pressure derivatives & momentum residuals. -/
abbrev layerError := scratchRadius * layerCost

/-- Accuracy on residuals, with much stronger accuracy on continuity. -/
structure ResidualError (s : Track) (r R : PhysQ × PhysQ × PhysQ) : Prop where
  axial : TrackFit .wide s (r.1 - R.1) layerError
  angular : TrackFit .wide s (r.2.1 - R.2.1) layerError
  mass : TrackFit .wide s (r.2.2 - R.2.2) (motionEps * layerCost)

/-- Work up to `g` now; then the residuals once we have pressure inputs. -/
structure StripEstimates (s : Track) (l L : Motion) (y Y : PhysQ)
    (t : FiberEquations.Thread PhysQ) (w : PhysQ) : Prop where
  g : Twin s scratchRadius (increment l t y w) (L.g Y) (Real.exp 10e30)
  res {pz pa Pz Pa} :
    TrackFit .wide s (pz - Pz) layerError → TrackFit .wide s (pa - Pa) layerError →
    ResidualError s (residual l t y w pz pa) (L.res Y Pz Pa)

variable {s : Track} {l L : Motion} {y Y : PhysQ}

namespace MotionTwin

variable {d : ℝ}

lemma weaken (h : MotionTwin s d l L) {e} (he : d ≤ e) : MotionTwin s e l L :=
  ⟨h.u.weaken he, h.v.weaken he, h.w.weaken he, h.m.weaken he⟩

lemma j (h : MotionTwin s d l L) :
    Twin s d l.j L.j (Real.exp 2e30) :=
  (h.m.mul h.u).mono (by tfast)

lemma D (h : MotionTwin s d l L) {f g k} (hf : Twin s d f g k) :
    Twin s d (l.D f) (L.D g) (Real.exp 2e30 * k) := by
  refine (((hf.dt.add (h.u.mul hf.dz)).add (h.v.mul hf.da)).add (h.w.mul hf.dq)).mono ?_
  simp only [← mul_assoc]
  refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    exact mul_le_mul_of_nonneg_right (by tfast) hf.left.nonneg

end MotionTwin

variable {t : Warp} {b : Block} {i : Strip}

lemma Warp.Good.along (h : t.Good) {f k} (hf : TrackFit .wide (track b i) f k) :
    TrackFit .wide (track b i) (ContinuationToEmission.along (t.thread b i) f)
      (Real.exp 2e36 * k) := by
  refine ((((h.bound b i).wx.mul hf.dz).add ((h.bound b i).wa.mul hf.da)).add
    ((h.bound b i).wq.mul hf.dq)).mono ?_
  simp only [← mul_assoc]
  refine max_le (max_le ?_ ?_) ?_ <;>
    exact mul_le_mul_of_nonneg_right (by tfast) hf.nonneg

/-- Subtract stress force on the left only. -/
lemma Twin.stress {x y f k c l} (h : Twin s scratchRadius x y k)
    (g : TrackFit .wide s f c)
    (e : c ≤ scratchRadius * l) (ek : k ≤ l) :
    Twin s scratchRadius (x - f) y l :=
  .of_delta h.pos (by tfast) (h.right.mono ek) (by
    rw [sub_right_comm]
    exact (h.mono ek).delta.sub_same (g.mono e))

/-- Combine for a horizontal component of the residual; no individual pressure
bounds needed. -/
lemma momentum {x X p P a A f k l c}
    (h : Twin s scratchRadius x X k)
    (hp : TrackFit .wide s (p - P) layerError)
    (ha : Twin s scratchRadius a A l)
    (hf : TrackFit .wide s f c)
    (ec : c ≤ layerError)
    (ek : max k l ≤ layerCost) :
    TrackFit .wide s (x + p + a - f - (X + P + A)) layerError := by
  rw [add_right_comm x, add_right_comm X, add_sub_right_comm, add_sub_add_comm]
  exact ((h.add ha).stress hf ec ek).delta.add_same hp

lemma Warp.Good.stripEstimates (h : t.Good) (m : MotionTwin (track b i) motionEps l L)
    (g : GeometryTwin (track b i) y Y) :
    StripEstimates (track b i) l L y Y (t.thread b i) (t.weight b i) := by
  have a := g.area
  have I := a.double.inverse (g.left.trans_lt (by tfast)) (g.right.trans_lt (by tfast))
  have f := m.weaken (show motionEps ≤ scratchRadius by tfast)
  -- Costs for force
  have v := (h.along a.left).mul I.left
  have k := (h.bound b i).k
  have wa := (h.bound b i).wa
  have w := h.weight b i
  have fr := w.mul (((h.along (k.mul v)).add (k.mul (v.pow 2))).sub (k.mul (wa.pow 2)))
  have fz := w.mul (h.along (k.mul (h.bound b i).wx))
  have fa := w.mul (h.along ((a.double.left.mul k).mul wa))
  -- Net acceleration
  have n : Twin (track b i) scratchRadius (net l (t.thread b i) y (t.weight b i))
      (L.rr Y) (Real.exp 6e30) :=
    let d := f.D a
    ((((f.D d).mul I).sub (d.mul I).square).sub f.v.square).stress fr (by tfast) (by tfast)
  exact {
    g := (f.m.mul n).neg.mono (by tfast)
    res hz ha := {
      axial := momentum (f.D f.u) hz (n.mul a.dz) fz (by tfast) (by tfast)
      angular := momentum (f.D (a.double.mul f.v)) ha (n.mul a.da) fa (by tfast) (by tfast)
      mass :=
        (((m.m.dt.add m.j.dz).add (m.m.mul m.v).da).add (m.m.mul m.w).dq).delta.mono (by tfast)
    }
  }

end

/-!
## Through-layer error

Run the strip estimates, interleaving with the comparison lemma
for vertical integration. This will yield strictness.

### Setup and individual steps
-/

section

open Packet Micro

structure Integrand (x y : physS.FVol) : Prop where
  trim : Trim .wide x layerCost
  error : Trim .wide (x - y) allowance

lemma integrand {x y : physS.FVol} {d k}
    (h : ∀ b i, Twin (track b i) d (x b i) (y b i) k)
    (hk : k ≤ layerCost) (hd : d * k ≤ allowance) :
    Integrand x y :=
  ⟨fun b i => (h b i).left.mono hk, fun b i => (h b i).delta.mono hd⟩

lemma area_sub (x y : Skt) (m : physS.FVol) (b i) :
    ContinuationToEmission.area x m b i -
      ContinuationToEmission.area y m b i = liftF (playS (x - y)) b i := by
  simp only [ContinuationToEmission.area, ContinuousLinearMap.map_sub, Pi.add_apply, Pi.sub_apply,
    add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]

lemma flow_twin {s u r} (hu : TrackFit .wide s u laneRadius)
    (hr : TrackFit .wide s r Repair.radius) :
    Twin s motionEps (u + r) u laneRadius := by
  refine .of_delta (by tfast) (by tfast) hu ?_
  rw [add_sub_cancel_left]
  exact hr.mono (by tfast)

lemma geom_twin {s y Y}
    (h : TrackFit .wide s (2 * Y - 1) (Real.exp (-0.3)))
    (e : TrackFit .wide s (y - Y) scratchRadius) :
    GeometryTwin s y Y := by
  have w : TrackFit .wide s Y 1 := by
    apply TrackFit.undouble
    rw [← sub_add_cancel (2 * Y) 1]
    exact (h.mono (by tfast)).add_same TrackFit.one
  refine ⟨.of_delta (by tfast) (by tfast) w (by rwa [mul_one]), ?_,
    h.norm.trans (by tfast)⟩
  rw [← sub_add_sub_cancel (2 * y) (2 * Y), ← mul_sub]
  exact ((TrackFit.two.mul e).add h).norm.trans (by tfast)

lemma collect {s x y k l} (h : TrackFit .wide s (x - y) k) (hk : ‖emissionTimescale‖ * k ≤ l) :
    TrackFit .wide s (emissionTimescale • (y - x)) l := by
  rw [← neg_sub x y]
  exact (h.neg.smul emissionTimescale).mono hk

/-- Compare pressure derivatives: costing the vertical comparison's
output (`p` = pressure derivative, without scratch, at release;
`m` = prefix derivative for actual), the scratch derivative `s` added at release,
and the bore pressure repair `r` added in actual. -/
lemma pressure_error {b i} (d : Skt →L[𝓒] Skt) {P r m p s}
    (h : TrackFit .wide (track b i)
      (liftF (playS (d P)) b i + m - p) (cost * allowance))
    (hs : TrackFit .wide (track b i) s (‖physK‖ * scratchRadius))
    (hr : Pale .wide (d r) motionEps) :
    TrackFit .wide (track b i)
      (liftF (playS (d (P + r))) b i + m - (p + s)) layerError := by
  simp only [ContinuousLinearMap.map_add, Pi.add_apply]
  rw [add_right_comm _ _ m, add_sub_add_comm]
  exact (h.add ((trim_lift hr b i).sub hs)).mono (by tfast)

/-- Strictness for marks: although the convergence argument only sees image bounds,
we use a difference calculation (from strip estimates) to get them.
Indeed the force marks' update is the difference of residuals. -/
lemma strict_marks [Capacity] [Challenge] [Vacuum] {x : Source}
    {a} {c : ContinuationToEmission.State timeTile}
    (hx : x.Good) (q : c.Exact a {s | Early s}) {b i}
    (h : ResidualError (track b i) (c.res b i) (x.marks .wet b i).force) :
    Scratch.Good .wide (track b i) (emissionTimescale • newMarks x c b i) := by
  have hush {f : PhysQ} (hf : TrigonometricField.Sync {t | Early t} f (0 : PhysQ)) : f.Silent :=
    fun y hy e => hf y hy hy e
  have m := hx.marks .wet b i
  have f : TrackFit .wide (track b i) (emissionTimescale • (0 : PhysQ)) scratchRadius := by
    rw [smul_zero]
    exact .mono .zero (by tfast)
  exact {
    Y := f
    p := f
    fz := collect h.axial (by tfast)
    fa := collect h.angular (by tfast)
    fm := collect h.mass (by tfast)
    sil_Y := TrigonometricField.Silent.zero.smul emissionTimescale
    sil_p := TrigonometricField.Silent.zero.smul emissionTimescale
    sil_z := (m.sil_z.sub (hush (q.axial b i))).smul emissionTimescale
    sil_a := (m.sil_a.sub (hush (q.angular b i))).smul emissionTimescale
    sil_m := (m.sil_m.sub (hush (q.mass b i))).smul emissionTimescale
    dry := by intro e; cases e
  }

lemma wide {f : Skt} {r k : ℝ} (h : Packet.Pale .wide f r) (e : r ≤ k) :
    Gauge.Wide f k := ⟨h.norm.trans e, h.real, h.macro⟩

/-! ### Running the comparison -/

namespace Inputs

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release]
  [Birth] [SceneRule] [ElasticDrive.Playbook]
  [Spool.Law] [Release.Law]
  {x : Source} {a} {h} (p : Inputs x a h)

include p

lemma flow (b i) :
    MotionTwin (track b i) motionEps (motion x h b i) (x.l .wet b i) := by
  have w := p.good.weld .wet b i
  have r := p.repair
  exact {
    u := flow_twin w.u.wide (r.u b i)
    v := flow_twin w.v.wide (r.v b i)
    m := flow_twin w.m.wide (r.m b i)
    w := flow_twin w.w_fit.wide (r := (h.motion b i).w)
      (by rw [r.w]; exact .mono .zero (by tfast))
  }

lemma m (t : Warp) : Integrand (finish x a h t).m (x.m .wet) :=
  integrand (fun b i => (p.flow b i).m) (by tfast) (by tfast)

lemma j (t : Warp) : Integrand (finish x a h t).j (x.j .wet) :=
  integrand (fun b i => (p.flow b i).j) (by tfast) (by tfast)

variable [BedEst] [BedLaw] [SceneLaw] [BedDustLaw]

lemma comparison : x.Comparison .wet allowance :=
  p.good.compare .wet ⟨by tfast, by tfast⟩

variable [WideOnly]

/-- Specifically for the area, use the vertical comparison with sharper
input (density), so the actual geometry error fits with the trial mark. -/
lemma error0 (b i) :
    TrackFit .wide (track b i) (Y x a h b i - x.Y0 .wet b i) scratchRadius := by
  have cmp := p.good.compare .wet (k := Real.exp (-1.5e33)) ⟨by tfast, by tfast⟩
  have hc := (cmp.Y (a := fun b i => (motion x h b i).m) (by
    rw [World.wet_wide]; exact fun b i => (p.flow b i).m.delta.mono (by tfast))) b i
  have hr := trim_lift (outer_area x p.shallow p.repair) b i
  rw [Y, ← sub_add_sub_cancel _
    (ContinuationToEmission.area (x.s .wet).oY (fun b i => (motion x h b i).m) b i), area_sub]
  exact (hr.add hc.wide).mono (by tfast)

lemma geom (b i) :
    GeometryTwin (track b i) (Y x a h b i) (x.Y .wet b i) := by
  refine geom_twin ((p.good.okay b i).fit_Y .wet).wide ?_
  show TrackFit _ _ (_ - (x.Y0 .wet b i + (x.marks .wet b i).Y)) _
  rw [← sub_sub]
  exact (p.error0 b i).sub_same (p.good.marks .wet b i).Y.wide

variable {t : Warp} (ht : t.Good)

include ht

lemma stripEstimates (b i) :
    let c := finish x a h t
    StripEstimates (track b i) (c.motion b i) (x.l .wet b i)
      (c.Y b i) (x.Y .wet b i) (c.thread b i) (c.weight b i) :=
  ht.stripEstimates (p.flow b i) (p.geom b i)

lemma g : Integrand (finish x a h t).g (x.g .wet) :=
  integrand (fun b i => (p.stripEstimates ht b i).g) (by tfast) (by tfast)

lemma netted : Netted x a (finish x a h t) :=
  netted_of_error p.comparison p.shallow p.repair (p.m t).error (p.j t).error (p.g ht).error

lemma res (b i) :
    ResidualError (track b i) ((finish x a h t).res b i) (x.marks .wet b i).force := by
  have c := p.comparison
  have e := (p.g ht).error
  rw [← World.wet_wide] at e
  have f := (p.good.marks .wet b i).p.wide
  have r := p.repair.ip
  have w : (x.l .wet b i).res (x.Y .wet b i) (x.pz .wet b i) (x.pa .wet b i) =
      (x.marks .wet b i).force := (p.good.weld .wet b i).res
  rw [← w]
  -- Last use of vertical comparison: the gradients
  refine (p.stripEstimates ht b i).res ?_ ?_
  · exact pressure_error gz (c.pz e b i).wide f.dz (r.gz.mono (by tfast))
  · exact pressure_error da (c.pa e b i).wide f.da (r.da.mono (by tfast))

variable [SceneRawLaw] [Meters]
  [ExteriorPotential.LowQual] [ExteriorPotential.WSharpAPI] [ExteriorPotential.API] [MetersLaw]

lemma strict
    (exact' : (finish x a h t).Exact a {s | Early s})
    (gap : Silent ((finish x a h t).wall.gap a)) {g} (hg : Minor g) :
    (emissionTimescale • update x a h t g).Good :=
  strict_of_netted p.good (p.netted ht) exact' gap
    (fun b i => strict_marks p.good exact' (p.res ht b i)) hg

/-! ## Coarse estimates on the entire provisional state -/

lemma safe : Safe a (finish x a h t) := by
  have m := (p.m t).trim
  have j := (p.j t).trim
  have g := (p.g ht).trim
  have test := p.good.result.test
  have r := (SceneRawLaw.good test .wet).neg
  rw [World.wet_wide] at r
  have v := (p.netted ht).close p.good
  exact {
    valid := ⟨fun e => (v.y e).norm, fun b i => (p.geom b i).left⟩
    moments := ⟨m.play, j.play, g.play⟩
    N := m.pale.macro
    J := j.pale.macro
    G := wide g.pale (by tfast)
    R := ⟨(norm_neg _).trans_le ((SceneRawLaw.norm test _).trans (by tfast)), r.real, r.macro⟩
    silent_R := r.silent
    layer j b i := by
      have f := p.flow b i
      have e : laneRadius ≤ Real.exp 1e36 := by tfast
      cases j
      · exact f.u.left.mono e
      · exact f.v.left.mono e
      · exact f.w.left.mono e
      · exact f.m.left.mono e
      · exact (p.geom b i).area.left.mono (by tfast)
      · exact (ht.bound b i).wx
      · exact (ht.bound b i).wa
      · exact (ht.bound b i).wq
      · exact (ht.bound b i).k
      · exact (ht.weight b i).mono (by tfast)
  }

end Inputs

end

/-! ## Estimates for onward use -/

section

open ExteriorPotential

lemma ask [AxisymmetricTransport] [Vacuum] [ExteriorPotential.API] [LowQual] [WSharpAPI]
    {s : Scene} {a : ContinuationToEmission.Base timeTile} {c : ContinuationToEmission.State timeTile}
    (cover : Shore.Covers .wide s (c.wall.y a) (c.wall.f a))
    (ha : Shallow a) (hc : Safe a c) : Gauge.WideAsk c.wall a := by
  have p e := (ha.p e).mono (l := 1) (by tfast)
  have w e := (ha.W e).mono (l := 1) (by tfast)
  have u e := all_pale_one (cover.y e) (cover.f e)
  have v e := inc_pale (cover.y e) (p e) (w e)
  exact {
    y e := wide (graph_pale (cover.y e)) (by tfast)
    bern e := wide (fullBern_pale (cover.y e) (cover.f e) (p e) (w e) e) (by tfast)
    pot e := wide (fullPot_pale (cover.y e) (cover.f e) (p e) (w e) e) (by tfast)
    rise e := wide (((u e).intVel _ _).add ((v e).incInt _)) (by tfast)
    flat e := wide ((u e).cvt e) (by tfast)
    out := wide (all_pale (by tfast) (cover.y .outer) ((u .outer).cvt .outer)).flatPotOut (by tfast)
    G := hc.G
    R := hc.R
  }

open ContinuationToEmission

-- Timing and cap at E

lemma time_max {x} (hx : x ∈ physQ.dom) : max ‖emissionTimescale‖ ‖Frame.t x‖ = ‖emissionTimescale‖ :=
  max_eq_left (Time.norm_le (physS_mem.mp hx.1.1).1)

lemma patch_cap {x} (hx : x ∈ physQ.dom) : patch x ⊆ physQ.cap := by
  have w : width (Frame.t x) (Frame.z x) = ‖physK‖⁻¹ := by
    unfold width
    rw [time_max hx]
    split
    · exact max_eq_left (by tfast)
    · rfl
  unfold patch
  rw [w]
  intro v hv
  refine ⟨hv.1, ?_⟩
  have h : ‖v.2‖ ≤ scalePowerNorm (-0.002) := hv.2
  show ‖_‖ ≤ _
  exact h.trans (by tfast)

lemma design_patch [Layout] [LayoutBounds] (b i) {x} (hx : x ∈ physQ.dom) :
    JetBound (patch x) (fun v => (design b i v.2 : 𝓒)) x (Real.exp 1e36) := by
  have h := norm_mono ((cpowN_pos _).le.trans (LayoutBounds.low b i hx.2))
    (LayoutBounds.high b i hx.2)
  have i' := PositiveOrderJetBound.id (x := x) physQ.zero_mem_cap (patch_cap hx)
  refine (((LayoutBounds.cjet b i hx.2).comp (i'.clm (.snd _ _ _) ?_)).mono
    (h.trans (by tfast))).ofReal
  intro v hv
  show ‖v.2‖ ≤ _
  exact le_trans hv.2 (by tfast)

lemma rate [Layout] [LayoutBounds] {a c} (h : Safe a c) : c.LayerRate := by
  have f j b i x (hx : x ∈ physQ.dom) :=
    (((c.field j b i).jet hx).mono_set (patch_cap hx)).mono (h.layer j b i).norm
  constructor
  · exact fun j b i x hx => (f j b i x hx).mono (by tfast)
  · intro b i x hx
    rw [time_max hx]
    exact ⟨((f .u b i x hx).sub (design_patch b i hx)).mono (by tfast),
      (f .v b i x hx).mono (by tfast)⟩

lemma turns {s f k} (h : TrackFit .wide s f k) : Turns (τ := timeTile) f := by
  intro x hx _
  exact h.periodic x hx _ (by simpa using wave_two_pi_mul (one_mem _))

lemma Repair.norm {h : Repair} (hh : h.Good) (b i) :
    ‖h.motion b i‖ ≤ Repair.radius :=
  max_le (max_le (hh.u b i).norm (hh.v b i).norm)
    (max_le (show ‖(h.motion b i).w‖ ≤ _ by rw [hh.w, norm_zero]; tfast) (hh.m b i).norm)

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Birth]
  [SceneRule] [ElasticDrive.Playbook] [Spool] [Release] [Spool.Law] [Release.Law]

lemma far {x : Source} {h : Repair} (hx : x.Good) (hh : h.Good) (b i) :
    ∀ p ∈ physQ.dom, farZ (Frame.z p) → (motion x h b i).w p = 0 := by
  rw [motion_w x hh]
  exact (hx.weld .wet b i).far

lemma brake [BedEst] {x : Source} {a} {h : Repair} {t : Warp}
    (hx : x.Good) (hh : h.Good) : (finish x a h t).Brake := by
  intro b i
  obtain ⟨F, s⟩ := (Spool.Law.service b i).exists_back .wet
  have w := s.complete (x.l .wet b i) ⟨x.sent b i, hx.sent b i, rfl⟩
  refine ⟨_, _, w.toGood, ?_, ?_, ?_⟩
  · exact Prod.ext (funext (fun j => (w.fit_B j).real)) w.fit_d.real
  · exact max_le ((pi_norm_le_iff_of_nonneg (by tfast)).mpr (fun j => (w.fit_B j).norm))
      w.fit_d.norm
  · show ‖_ + h.motion b i - _‖ ≤ _
    rw [add_sub_cancel_left]
    exact (Repair.norm hh b i).trans (by tfast)

end

/-!
## Provisional release state

Finish the coarse estimates, including small slopes on the layer.
-/

section

open Packet

lemma slope {D : PhysQ →L[𝓒] PhysQ} {s y} {g v : Qpkt} {k}
    (e : TrackFit .wide s (D (y - playQ g)) k)
    (c : playQ v = D (playQ g))
    (hk : k < 1) (h : ‖v‖ < 1) : ‖D y‖ < 1 := by
  rw [← sub_add_cancel y (playQ g), D.map_add, ← c]
  exact um_add_lt (e.norm.trans_lt hk) ((deckQ.norm_play_le _).trans_lt h)

variable [AxisymmetricTransport] [BedEst] [Vacuum] [Challenge] [Capacity] [Spool]
  [SceneRule] [ElasticDrive.Playbook] [Release] [Release.Law]
  [Birth] [WideOnly] [BedDustLaw] [Spool.Law] [SceneLaw] [BedLaw]
  {x : Source} {a} {h} (p : Inputs x a h)

include p

/-- Slopes: reduce to the release (without scratch). There we can
use good derivative bounds, not paying physical cutoff rates. -/
lemma Inputs.area (b i) : SheetCirculation.AreaOK b i (Y x a h b i) := by
  have v := ((SceneLaw.bounds p.good.result.test).dY b).clear.pale .wet
  have l := vert_liftQ.pale (v.mono (Scene.yCost_le b))
  have y := BedEst.base_Y b i
  have e := p.error0 b i
  rw [Source.Y0] at e
  refine ⟨(p.geom b i).area.left.mono (by tfast), ?_, ?_, ?_, (p.geom b i).left⟩
  · refine slope e.dz (playQ_dz _) (by tfast) ?_
    rw [Scene.Ybase, ContinuousLinearMap.map_add]
    exact um_add_lt ((BedEst.norm_dz_Y b i).trans_lt (by tfast)) (l.dz.norm.trans_lt (by tfast))
  · refine slope e.da (playQ_da _) (by tfast) ?_
    rw [Scene.Ybase, ContinuousLinearMap.map_add, y.sole.da_eq, zero_add]
    exact l.da.norm.trans_lt (by tfast)
  · refine slope e.dq (Lane.playQ_dq _) (by tfast) ?_
    rw [Scene.Ybase, ContinuousLinearMap.map_add, dq_liftQ, add_zero]
    have unit : dq (1 : Qpkt) = 0 := pd_one _
    have half : BaseQ ((2⁻¹ : 𝓒) • 1) := BaseQ.one.smul_complex (by simp)
    have d := (y.sub half).dq_bound.trans
      (mul_le_mul_of_nonneg_left (BedEst.norm_Y_sub b i) (norm_nonneg _))
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, unit, smul_zero, sub_zero] at d
    exact d.trans_lt (by tfast)

variable [Meters] [SceneRawLaw] [ExteriorPotential.API] [MetersLaw]
  [ExteriorPotential.LowQual] [ExteriorPotential.WSharpAPI]

theorem Inputs.ready [Layout] [LayoutBounds] : Ready x a h where
  area := p.area
  close ht := (p.netted ht).close p.good
  safe ht := p.safe ht
  strict ht := p.strict ht
  solves ht fp := by
    intro c stress
    have s := p.safe ht
    have gauge := ask ((p.netted ht).close p.good) p.shallow s
    have main := VacuumFeedback.solves p.good p.repair s fp stress
    refine ⟨⟨main.1, main.2.1, ?_, rate s, gauge, brake p.good p.repair, s⟩, main.2.2⟩
    exact {
      real j b i := (s.layer j b i).real
      turns j b i := turns (s.layer j b i)
      size j b i := (s.layer j b i).norm.trans (by tfast)
      detuned b i hd := (motion_w x p.repair b i).trans ((p.good.weld .wet b i).detuned hd).1
      positive b i := (ht.bound b i).pos
      far b i z hz hf := ⟨far p.good p.repair b i z hz hf, (ht.bound b i).far z hz hf⟩
    }

end

/-! ## Through-layer construction on discs -/

variable [Challenge] [WideOnly] [Capacity] [AxisymmetricTransport] [Vacuum] [Birth]
  [Release] [Spool] [SceneRule]
  [ElasticDrive.Playbook] [Release.Law] [SceneRigLaw] [SceneRawLaw] [Spool.Law]
  [BedDustLaw] [Meters]
  [SceneLaw] [BedEst] [ExteriorPotential.LowQual]
    [ExteriorPotential.WSharpAPI] [ExteriorPotential.API] [MetersLaw] [BedLaw]

-- Analytic variation through the layers and state is packaged as
-- Cyl.LayerDisc in StateSync. Here supply the inputs.
theorem discs {x : 𝓡 → Source} {a} {h}
    (dx : Disc x) (da : Disc a) (dh : Disc h)
    (hi : ∀ z, ‖z‖ < 1 → Inputs (x z) (a z) (h z)) : MapsDisc x a h := by
  have hx := fun z hz => (hi z hz).good
  have s := Source.rig_scene dx hx
  have test := fun z hz => (hx z hz).result.test
  have dX : Disc (fun z => X (x z) (h z)) := (s.apply .wet).snd.snd.fst.add dh.fst
  have motion' (b i) : Disc (fun z => motion (x z) (h z) b i) :=
    (Source.rig_l .wet b i dx hx).add (dh.snd.snd.apply₂ b i)
  have m : Disc (fun z => show physS.FVol from fun b i => (motion (x z) (h z) b i).m) :=
    .pi₂ fun b i => (motion' b i).snd.snd
  have y : Disc (fun z => Y (x z) (a z) (h z)) :=
    ContinuationToEmission.disc_area ((da.apply .y).add (dX.cmap Packet.red)) m
  have ip : Disc (fun z => iPress (x z) (h z)) :=
    ((Disc.const AxisymmetricTransport.ip).add ((SceneRigLaw.bore s test).apply _)).add dh.snd.fst
  have raw : Disc (fun z => R (x z)) :=
    ((SceneRawLaw.rig s test).apply _).neg
  let c (t : 𝓡 → Warp) z := finish (x z) (a z) (h z) (t z)
  have probing {t} (dt : Disc t) : ContinuationToEmission.LayerDisc (c t) := {
    motion := motion'
    thread b i := dt.fst.apply₂ b i
    weight b i := dt.snd.apply₂ b i
    y b i := y.apply₂ b i
    small b i z hz := ((hi z hz).geom b i).left.trans_lt (by tfast)
  }
  have dc {t} (dt : Disc t) (ht : ∀ z, ‖z‖ < 1 → Warp.Good (t z)) :
      Disc (c t) := by
    have p := probing dt
    exact p.state (by intro z; rfl) dX
      (Micro.total_disc p.m (fun z hz => ((hi z hz).m (t z)).trim))
      (Micro.total_disc p.j (fun z hz => ((hi z hz).j (t z)).trim))
      (Micro.total_disc p.g (fun z hz => ((hi z hz).g (ht z hz)).trim))
      ip raw
  exact ⟨motion', y, dc, fun dt ht dg => update_disc dx hx da dg (dc dt ht)
    (fun z hz => (hi z hz).netted (ht z hz)) ((probing dt).res ip)⟩

end

/-! ## Through construction: release feedback step -/

public theorem chooseChallenge : WStep () (Challenge : WideOnly) := by
  filter_upwards
  intros
  let wide : Challenge := ⟨.wide⟩
  exact ⟨wide, ⟨rfl⟩⟩

public theorem feedbackStep :
    WStep (WideOnly BedEst SceneLaw SceneRigLaw SceneRawLaw Spool.Law Release.Law
      ExteriorPotential.API BedLaw MetersLaw LayoutBounds BedDustLaw
        ExteriorPotential.LowQual ExteriorPotential.WSharpAPI) (: API) := by
  filter_upwards
  intros
  exact {
    ready p := p.ready
    disc := discs
  }

end HarmonicTransfer.VacuumFeedback

end

end OAI.MathematicalPhysics.NavierStokes
