module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Asset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Chart
public import OAI.Analysis.AsymptoticField.VecDescent
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Reading a flat shot

Tools for taking an ultrafilter shadow across all offsets, and
pricing a static test after muting.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Analysis.AsymptoticField Set Filter Inventory

/-- Raw release of the inventory through the nominal time span. -/
class RawSet [Scale] where
  v : RepresentativeSequence VR.Asset

class Inventory.Released [Params] [Scale] [ReelClock] [Inventory] [RawSet] : Prop where
  plays : VR.Plays s ReelClock.span y l RawSet.v
  mute : VR.Mute s I Ω y l

namespace Backstage

open scoped FastCol Matrix Matrix.Norms.Elementwise FastVector
open ReelClock

/-! ## Collars -/

/-- Squeezing raw aperture levels between Col marker tests. -/
structure Collar [Scale] (zone : RepresentativeSequence Nest)
    (marker : AsymptoticVector3 → 𝓡) : Prop where
  inside {X x} (hx : VRep X x) (h : marker x ≤ -0.4)
    (l : ℝ) (hl : l ∈ levels := by constructor <;> norm_num) : Ev i, X i ∈ zone i l
  trap {X x l} (hx : VRep X x) (h : Ev i, X i ∈ zone i l)
    (hl : l ∈ levels := by constructor <;> norm_num) : marker x ≤ 0.4

theorem collar [Scale] {z : RepresentativeSequence VR.Layer} {mark : AsymptoticVector3 → 𝓡}
    (hz : Ev i, (z i).Ok)
    (h : SMRep (fun i => (z i).mark ∘ WithLp.toLp 2) mark) :
    Collar (fun i => (z i).toNest) mark := by
  have low : Represents (fun _ => (0.3 : ℝ)) (0.3 : 𝓡) := Represents.ofScientific ..
  constructor
  · intro X x hx hl l lev
    filter_upwards [hz, (h.repOn trivial hx).lt low.neg (hl.trans_lt (by norm_num))]
      with i hi lt
    exact hi.low lev lt.le
  · intro X x l hx hwork lev
    apply le_trans ((h.repOn trivial hx).le low ?_) (by norm_num)
    filter_upwards [hz, hwork] with i hi hw
    exact hi.high lev hw

/-! ## Clipped times; offset wrapping -/

section

variable [Scale] [ReelClock]

/-- Raw filming time, with corresponding Col time (clipped). -/
def At (T : RepresentativeSequence ℝ) (t : 𝓡) : Prop := Represents (fun i => clip (a i) (b i) (T i)) t

variable {T : RepresentativeSequence ℝ} {t : 𝓡}

lemma At.of_interval (h : Represents T t) (hin : Ev i, T i ∈ Icc (a i) (b i)) : At T t :=
  h.congr (hin.mono fun _ hx => by rw [clip, min_eq_left hx.2, max_eq_right hx.1])

variable [ReelClock.OK]

private lemma shadow_interval (T : RepresentativeSequence ℝ) : ∃ t ∈ ReelClock.span, At T t :=
  OK.represents_a.capture_Icc OK.represents_b (OK.times.mono fun _ hi =>
    ⟨le_max_left .., max_le hi.2.1.le (min_le_right ..)⟩)

lemma At.mem (h : At T t) : t ∈ ReelClock.span := by
  obtain ⟨_, g, k⟩ := shadow_interval T
  exact Represents.eq k h ▸ g

lemma time_shadow (T : RepresentativeSequence ℝ) : ∃ t, At T t :=
  let ⟨_, _, h⟩ := shadow_interval T
  ⟨_, h⟩

lemma entry : At a ent :=
  .of_interval OK.represents_a
    (OK.times.mono fun _ h => ⟨le_rfl, h.2.1.le⟩)

end

section

variable [Scale]

def Wrap (A : RepresentativeSequence Ang) (α : VR.Ang) : Prop :=
  ∃ B : RepresentativeSequence Ang, Represents B α ∧ ∀ i j, ∃ n : ℤ, A i j = B i j + n

lemma Wrap.of_represents {A α} (h : Represents A α) : Wrap A α :=
  ⟨_, h, fun _ _ => ⟨0, by simp⟩⟩

private lemma Wrap.keep {A α} (w : Wrap A α) (g : RepresentativeSequence (World → R3))
    (c : Ev i, Cyclic (g i))
    {f : AsymptoticVector3 → AsymptoticVector3} {S}
    (h : ∀ B, Represents B α → SMVOn (fun i x => g i (x, B i)) f S) :
    SMVOn (fun i x => g i (x, A i)) f S := by
  obtain ⟨B, r, e⟩ := w
  exact (h B r).congr_represents fun _ _ _ _ =>
    c.mono fun i hi => .of_forall fun _ => hi _ _ _ (e i)

lemma wrap (A : RepresentativeSequence Ang) : ∃ α, Wrap A α := by
  have h (j) : PolyGrowth (fun i => Int.fract (A i j)) := by
    refine (PolyGrowth.const (1 : ℝ)).mono (.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (Int.fract_nonneg _), norm_one]
    exact (Int.fract_lt_one _).le
  exact ⟨_, (fun i j => Int.fract (A i j)), (fun j => DCol.represents_lift (h j)),
    fun i j => ⟨_, (Int.fract_add_floor _).symm⟩⟩

end

/-! ## Spatial representatives on the outer region -/

section

variable [Scale] [Inventory]

def aperture (a : 𝓡) := {x | s.C x < a}
abbrev outer := aperture 0.7

variable [Params] [ReelClock] [Inventory.OK]

lemma open_aperture (a) : IsOpen (aperture a) :=
  isOpen_lt (continuousOn_univ.mp OK.ready.patch.screen.c_mark.reg.continuousOn)
    continuous_const

lemma outer_sub : outer ⊆ Ω :=
  fun _ hx => OK.ready.patch.on ((show s.C _ < _ from hx).le.trans (by norm_num))

end

section

open RawSet

variable [p : Params] [Scale] [ReelClock] [Inventory] [RawSet] [Released]

lemma captureMark {X : RepresentativeSequence R3} (h : Ev i, (v i).C.mark (X i) ≤ 0.8) :
    ∃ x, VRep X x := by
  refine VRep.of_poly ⟨p.B 650, Growth.of_le_scalePower ?_⟩
  filter_upwards [Released.plays.ok, h] with i hi hx
  exact hi.window.bound _ hx

lemma collarA : Collar (fun i => (v i).A.toNest) s.A :=
  collar (Released.plays.ok.mono fun _ h => h.window.A) Released.plays.window.A

lemma collarB : Collar (fun i => (v i).B.toNest) s.B :=
  collar (Released.plays.ok.mono fun _ h => h.window.B) Released.plays.window.B

variable {T : RepresentativeSequence ℝ} {t : 𝓡} {B : RepresentativeSequence Ang} {β : VR.Ang}

omit p [RawSet] [Released] in
private lemma pose (ht : Represents T t) (time : t ∈ ReelClock.span) (hb : Wrap B β)
    {z : RepresentativeSequence (ℝ × World → R3)} {j : VR.Pt → AsymptoticVector3}
    (h : SMRepOn (fun i => VR.fromSpaceTime (z i)) j (VR.scope ReelClock.span (VR.lit s)))
    (c : Ev i, Cyclic (fun x => z i (T i, x))) :
    SMVOn (fun i x => z i (T i, x, B i)) (fun x => j (t, x, β)) outer :=
  hb.keep _ c fun _ hb => CEu.ofVc_smooth.comp_univ (h.comp
    ((SMRepOn.const ht).prodMk ((CEu.toVc_smooth.mono (subset_univ outer)).prodMk
      (SMRepOn.const hb))) fun _ hx =>
        ⟨time, (show s.C _ < _ from hx).le, trivial⟩)

/-- Smooth reps are asserted here spatially, at the indicated time and offsets.
No clipping of raw time in the definition. -/
structure Reading (shot : RepresentativeSequence VR.Shot)
    (z : VR.Footage) (η : AsymptoticVector3 × VR.Ang → AsymptoticVector3)
    (T : RepresentativeSequence ℝ) (t : 𝓡) (B : RepresentativeSequence Ang) (β : VR.Ang) : Prop where
  y : SMVOn (fun i x => (shot i).Y (T i, x, B i)) (fun x => z.Y (t, x, β)) outer
  dot : SMVOn (fun i x => (shot i).dot (T i, x, B i)) (fun x => z.dot (t, x, β)) outer
  eta : SMVOn (fun i x => (shot i).η (x, B i)) (fun x => η (x, β)) univ

omit p [RawSet] [Released] in
private lemma read {shot z η} (h : VR.Portrays ReelClock.span (VR.lit s) z η shot)
    (ht : Represents T t) (time : t ∈ ReelClock.span) (hb : Wrap B β)
    (cy : Ev i, Cyclic (fun x => (shot i).Y (T i, x)))
    (cd : Ev i, Cyclic (fun x => (shot i).dot (T i, x)))
    (cη : Ev i, Cyclic (shot i).η) :
    Reading shot z η T t B β :=
  ⟨pose ht time hb h.Y cy,
   pose ht time hb h.dot cd,
   hb.keep _ cη fun _ b => CEu.ofVc_smooth.comp_univ
    (h.η_flat.comp_univ (CEu.toVc_smooth.prodMk (SMRepOn.const b)))⟩

lemma readings (ht : Represents T t) (time : t ∈ ReelClock.span) (hb : Wrap B β) :
    Reading (fun i => (v i).full) y l.η T t B β ∧
    Reading (fun i => (v i).mute) y.mute l.muted T t B β ∧
    SMVOn (fun i x => (v i).u (T i, x, B i)) (fun x => y.u (t, x, β)) outer := by
  refine ⟨read Released.plays.full ht time hb ?_ ?_ ?_,
    read Released.plays.mute ht time hb ?_ ?_ ?_, pose ht time hb Released.plays.u ?_⟩
  all_goals
    -- We can ask for slate (hence section periodicity) even clipping to a singleton.
    filter_upwards [Released.plays.ok] with i h
    have k := h.slate (T i) (T i) 0 0 0 0 0 0 0 0 0 0 0
    try rw [← show clip (T i) (T i) (T i) = T i by simp [clip]]
  · exact k.y.rich.cyclic (T i)
  · exact k.yt.rich.cyclic (T i)
  · exact k.eta.rich.cyclic (T i)
  · exact k.y.thin.cyclic (T i)
  · exact k.yt.thin.cyclic (T i)
  · exact k.eta.thin.cyclic (T i)
  · exact k.u_cyclic (T i)

end

/-! ## Movement also holds exactly (in valuation) after muting

Geometric tests were made on the **true** mappings, including relative
Jacobian changes (after removing an input gauge Jacobian). The static
ticket, though, needs these tests for the **muted** mappings.

Work in Col through the muting step. The relative matrix ("twist") from
a true to a muted footprint at each point is near identity. Comparing
between points through the twists preserves the tests: the size of
the twists themselves fits the variation budget.

We also establish basic lemmas for reading out the tickets: the relation
between raw prices and valuation rates. -/

open VR (bill Footage labJac tol)
open scoped MatRules

variable [Scale]

variable [p : Params]

section

variable [Inventory]

structure StaticTicket (x : VR.Pt) : Prop where
  cost : y.Cost x (R x.1)
  move : y.Movement s x
  depth : R x.1 ∈ Icc 1 (bill 871)
  delta : ‖y.mute.Y x - y.Y x‖ ≤ tol
  deltaF : ‖y.mute.F x - y.F x‖ ≤ tol

def twist (x : VR.Pt) : AsymptoticMatrix3 := y.mute.F x * (y.F x)⁻¹

lemma static_ticket [ReelClock] [RawSet] [Inventory.OK] [Released] {x}
    (hx : x ∈ VR.scope I Ω) : StaticTicket x :=
  have ready := OK.ready
  ⟨ready.look.cost _ hx, ready.look.movement _ hx, ready.look.depth _ hx.1,
    Released.mute.Y _ hx, Released.mute.F _ hx⟩

namespace StaticTicket

variable {x x' : VR.Pt}

lemma positive (h : StaticTicket x) : 0 < R x.1 := one_pos.trans_le h.depth.1

private lemma unit (h : StaticTicket x) : IsUnit (y.F x).det := h.cost.jac ▸ isUnit_one

variable [Separated p]

private lemma tiny (h : StaticTicket x) : tol * ‖(y.F x)⁻¹‖ ≤ (bill 705.1)⁻¹ := by
  unfold tol
  trop [h.cost.inverse, h.depth.1, h.depth.2]

private lemma twist_small (h : StaticTicket x) : ‖twist x - 1‖ ≤ (bill 702)⁻¹ := by
  have e := norm_matMul_le (y.mute.F x - y.F x) ((y.F x)⁻¹)
  rw [sub_mul, Matrix.mul_nonsing_inv _ h.unit] at e
  unfold twist
  trop [e, h.deltaF, h.tiny]

omit [Scale] [Inventory] in
private lemma small702 : (bill 702)⁻¹ < 1 := by
  trop []

private lemma near (h : StaticTicket x) : ‖(twist x).det - 1‖ < 1 :=
  MatRules.det_near (h.twist_small.trans_lt small702)

lemma twisted (h : StaticTicket x) :
    (twist x).det ≠ 0 ∧ ‖twist x‖ ≤ 1 ∧ ‖(twist x)⁻¹‖ ≤ 1 :=
  have q := um_eq_one h.near
  have u := um_eq_one (h.twist_small.trans_lt small702)
  ⟨norm_pos_iff.mp (q.symm ▸ one_pos), u.le, by trop [u, q]⟩

omit [Separated p] in
lemma F (h : StaticTicket x) : y.mute.F x = twist x * y.F x := by
  rw [twist, mul_assoc, Matrix.nonsing_inv_mul _ h.unit, mul_one]

lemma det_near (h : StaticTicket x) : ‖(y.mute.F x).det - 1‖ < 1 := by
  rw [h.F, Matrix.det_mul, h.cost.jac, mul_one]
  exact h.near

lemma detF (h : StaticTicket x) : (y.mute.F x).det ≠ 0 := by
  rw [h.F, Matrix.det_mul, h.cost.jac, mul_one]
  exact h.twisted.1

lemma detH (h : StaticTicket x) : (y.H x).det ≠ 0 := by
  have q := um_eq_one (h.move.determinant.trans_lt small702)
  exact norm_pos_iff.mp (q.symm ▸ one_pos)

private lemma subinv (h : StaticTicket x) : ‖(y.mute.F x)⁻¹‖ ≤ ‖(y.F x)⁻¹‖ := by
  rw [h.F, Matrix.mul_inv_rev]
  trop [h.twisted.2.2]

lemma inverse (h : StaticTicket x) : ‖(y.mute.F x)⁻¹‖ ≤ bill 814 * R x.1 :=
  h.subinv.trans h.cost.inverse

lemma horizontal (h : StaticTicket x) (j : Fin 2) :
    ‖y.mute.F x *ᵥ asymptoticUnitVec j.castSucc‖ ≤ bill 814 / R x.1 := by
  rw [h.F, ← Matrix.mulVec_mulVec]
  trop [h.twisted.2.1, h.cost.horizontal j]

lemma gauge (h : StaticTicket x) : ‖labJac y.u x‖ ≤ bill 814 := by
  have g := h.move.H
  unfold Footage.H at g
  trop [g]

omit [Separated p] in
private lemma delta_bound (h : StaticTicket x) (h' : StaticTicket x') :
    ‖y.mute.Y x' - y.mute.Y x‖ ≤ max tol ‖y.Y x' - y.Y x‖ := by
  rw [← sub_add_sub_cancel _ (y.Y x'), ← sub_add_sub_cancel (y.Y x') (y.Y x) (y.mute.Y x),
    ← neg_sub (y.mute.Y x)]
  trop [h.delta, h'.delta]

lemma angle (h : StaticTicket x) {β} (h' : StaticTicket (x.1, x.2.1, β)) :
    ‖y.mute.Y (x.1, x.2.1, β) - y.mute.Y x‖ ≤ (bill 823.1 * R x.1)⁻¹ := by
  refine (h.delta_bound h').trans (max_le ?_ (h.cost.angle β))
  unfold tol
  trop [h.depth.1, h.depth.2]

variable (h : StaticTicket x) (h' : StaticTicket x') (hc : Footage.Change s x.2.1 (x' - x))

include h h' hc in
lemma small : ‖y.mute.Y x' - y.mute.Y x‖ ≤ (bill 705.1)⁻¹ := by
  have u := h.move.small hc
  rw [add_sub_cancel] at u
  refine (h.delta_bound h').trans (max_le ?_ u)
  unfold tol
  trop []

include h h' hc in
lemma outer (ha : -0.7 ≤ s.C x.2.1) :
    ‖y.mute.Y x' - y.mute.Y x‖ * ‖(y.mute.F x)⁻¹‖ ≤ (bill 705.1)⁻¹ := by
  have u := h.move.outer hc ha
  rw [add_sub_cancel] at u
  trop [u, h.delta_bound h', h.subinv, h.tiny]

include h

omit [Separated p] in
private lemma G : y.mute.G x = twist x * y.G x := by
  rw [Footage.G, h.F, mul_assoc]
  rfl

private lemma det : (y.G x).det ≠ 0 := by
  rw [Footage.G, Matrix.det_mul, h.cost.jac, one_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  exact inv_ne_zero h.detH

lemma detG : (y.mute.G x).det ≠ 0 := by
  rw [h.G, Matrix.det_mul]
  exact mul_ne_zero h.twisted.1 h.det

include h' hc in
lemma relative :
    ‖(y.mute.G x' - y.mute.G x) * (y.mute.G x)⁻¹‖ ≤ (bill 702)⁻¹ := by
  have u := h.move.relative hc
  rw [add_sub_cancel] at u
  have tiny : ‖twist x' - twist x‖ ≤ (bill 702)⁻¹ := by
    rw [← sub_sub_sub_cancel_right _ _ 1]
    trop [h.twist_small, h'.twist_small]
  rw [h'.G, h.G, Matrix.mul_inv_rev, ← mul_assoc,
    ← sub_add_sub_cancel _ (twist x' * y.G x), ← mul_sub, ← sub_mul,
    add_mul, Matrix.mul_nonsing_inv_cancel_right (h := isUnit_iff_ne_zero.mpr h.det), mul_assoc]
  trop [u, tiny, h.twisted.2.2, h'.twisted.2.1]

end StaticTicket

end

/-! ## Translating ticket rates -/

/-- These raw prices correspond exactly to this valuation rate. -/
def Quote (D : RepresentativeSequence ℝ) (d : ℝ) : Prop :=
  ∃ u, D = scalePower u ∧ d = Real.exp u

omit [p : Params]

namespace Quote

variable {D E : RepresentativeSequence ℝ} {d e : ℝ}

lemma pos (h : Quote D d) (i) : 0 < D i := by
  obtain ⟨_, rfl, -⟩ := h
  exact scalePower_pos ..

lemma inv (h : Quote D d) : Quote (fun i => (D i)⁻¹) d⁻¹ := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨-u, by rw [scalePower_neg]; rfl, (Real.exp_neg _).symm⟩

lemma mul (h : Quote D d) (g : Quote E e) : Quote (fun i => D i * E i) (d * e) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := g
  exact ⟨u + v, by rw [scalePower_add]; rfl, (Real.exp_add _ _).symm⟩

lemma div (h : Quote D d) (g : Quote E e) : Quote (fun i => D i / E i) (d / e) := by
  simp only [div_eq_mul_inv]
  exact h.mul g.inv

lemma exists_of_pos (hd : 0 < d) : ∃ D, Quote D d :=
  ⟨_, Real.log d, rfl, (Real.exp_log hd).symm⟩

lemma capture {X : RepresentativeSequence ℝ} (h : Quote D d) (hx : Ev i, |X i| ≤ D i) :
    ∃ x : 𝓡, Represents X x ∧ ‖x‖ ≤ d := by
  obtain ⟨_, rfl, rfl⟩ := h
  have g := Growth.of_le_scalePower (x := X) hx
  have r := DCol.represents_lift g.polyGrowth
  exact ⟨_, r, r.norm_le_exp_iff.mpr g⟩

lemma scalar {X : RepresentativeSequence ℝ} {x : 𝓡} (h : Quote D d) (hx : Represents X x)
    (hxd : ‖x‖ < d) : Ev i, |X i| ≤ D i := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact (hx.eventually_lt hxd).mono fun _ h => h.le

variable {X : RepresentativeSequence R3} {x : AsymptoticVector3}
  {A : RepresentativeSequence (Mat 3 3)} {m : AsymptoticMatrix3}

lemma bound (h : Quote D d) (hx : VRep X x) (hxd : Ev i, ‖X i‖ ≤ D i) : ‖x‖ ≤ d := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact hx.norm_le_exp_iff.mpr (.of_le_scalePower hxd)

lemma vector (h : Quote D d) (hx : VRep X x) (hxd : ‖x‖ < d) :
    Ev i, ‖X i‖ ≤ D i := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact (hx.eventually_lt hxd).mono fun _ h => h.le

lemma matrix (h : Quote D d) (hx : MRep A m) (hxd : ‖m‖ < d) :
    Ev i, ‖A i‖ ≤ D i := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact (hx.eventually_lt hxd).mono fun _ h => h.le

lemma pair (h : Quote D d) (hx : VRep X x) (ha : MRep A m) (hlt : ‖x‖ * ‖m‖ < d) :
    Ev i, ‖X i‖ * ‖A i‖ ≤ D i := by
  exact (h.scalar (hx.rep.cmag.mul ha.rep.cmag) (by simpa using hlt)).mono
    fun _ hi => (le_abs_self _).trans hi

include p

lemma cost (q) : Quote (fun i => (bills i).a q) (bill q) :=
  ⟨p.B q, rfl, rfl⟩

lemma rx : Quote (fun i => (bills i).rx) (VR.κ 0.994)⁻¹ := by
  unfold CostBounds.rx
  apply inv
  refine ⟨_, ?_, rfl⟩
  ext i
  change (Scale.n i ^ p.B 800) ^ _ = Scale.n i ^ _
  rw [mul_comm, Real.rpow_mul (Scale.pos _).le]

set_option backward.isDefEq.respectTransparency false in
lemma ra (j) : Quote (fun i => (bills i).ra j) (VR.sticker j)⁻¹ := by
  simp only [CostBounds.ra, VR.sticker, probe, VR.probe, finalPlane, VR.last]
  by_cases h : j = 18
  · simp only [ite_eq_left h]
    exact (cost _).inv
  simp only [ite_eq_right h]
  by_cases h' : j = 17
  · simp only [ite_eq_left h']
    exact (cost _).inv
  simp only [ite_eq_right h']
  exact rx

end Quote

end Backstage

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
