module

public import OAI.Analysis.AsymptoticField.MotionOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VacuumFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
public import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Offset

/-!
# The pressure geometry workshop

From the trajectory equation and separate-axis fees through sharp joint fees and movement.
This file has no dependence on the choice of smooth/cleared trajectory or exponents.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open AsymptoticField Set MovingDomain
open PressureLaw hiding dot
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Basic geometry of the pressure trajectories

Symmetric gradient of acceleration gives the matrix Cauchy law needed
in Stream. Tangency comes directly from the level law.
Neither needs determinant exactly one: hence we can relabel, including
to a chart with slightly different density.
-/

section

abbrev Path := FieldOn AsymptoticVector3

def scan (Y : Path) : Stream :=
  ⟨Y, frame Y, strainY Y⟩

abbrev curl (Y : Path) := curlY Y (MovingDomain.dot Y)
abbrev skew (Y : Path) := (scan Y).B

/-- Vorticity is tangent to the images of horizontal leaves. -/
def Level (Y : Path) (p : Event) :=
  ∃ w : AsymptoticVector3, w 2 = 0 ∧ frame Y p *ᵥ w = curl Y p

/-- The basic trajectory hypotheses for pressure. No pricing yet. -/
structure Regular (Y : Path) (S : Set Event) : Prop extends Travel S Y where
  density : ∀ p ∈ S, ‖(frame Y p).det‖ = 1
  pos : ∀ p ∈ S, 0 < (frame Y p).det
  level : ∀ p ∈ S, Level Y p
  trace : ∀ p ∈ S, (strainY Y p).trace = 0
  accel : ∀ p ∈ S, (jacY Y (MovingDomain.dot (MovingDomain.dot Y)) p).IsSymm

variable {Y : Path} {S D : Set Event} {p : Event}

lemma skew_eq_zero : skew Y p = 0 ↔ curl Y p = 0 :=
  sub_eq_zero.trans curlY_eq_zero.symm

lemma shear (v w : AsymptoticVector3) :
    v ⬝ᵥ skew Y p *ᵥ w = crossProduct v w ⬝ᵥ curl Y p := by
  change v ⬝ᵥ ((strainY Y p)ᵀ - strainY Y p) *ᵥ w = _ ⬝ᵥ axial (strainY Y p)
  rw [dot_cross_axial, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec w, dotProduct_comm v]

lemma flat (h : Level Y p) :
    (scan Y).left p ⬝ᵥ skew Y p *ᵥ (scan Y).right p = 0 := by
  obtain ⟨w, hw, e⟩ := h
  have ec : (frame Y p).adjugate 2 = crossProduct ((scan Y).left p) ((scan Y).right p) :=
    adjugate_eq_cross _ 2
  rw [shear, ← ec, ← e]
  change ((frame Y p).adjugate *ᵥ (frame Y p *ᵥ w)) 2 = 0
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, hw, smul_zero]

namespace Regular

lemma mono (h : Regular Y S) (ho : OpenRep D) (hs : D ⊆ S) : Regular Y D :=
  ⟨h.toTravel.mono ho hs, fun _ hp => h.density _ (hs hp), fun _ hp => h.pos _ (hs hp),
    fun _ hp => h.level _ (hs hp), fun _ hp => h.trace _ (hs hp), fun _ hp => h.accel _ (hs hp)⟩

lemma of_euler {K : Set Event} {v : Path} (e : Euler S K Y v 0)
    (ho : OpenRep D) (hs : D ⊆ S) (hl : ∀ p ∈ D, Level Y p) : Regular Y D where
  toTravel := e.move.toTravel.mono ho hs
  density _ hp := by rw [e.move.vol _ (hs hp), norm_one]
  pos _ hp := by rw [e.move.vol _ (hs hp)]; exact one_pos
  level := hl
  trace _ hp := e.div _ (hs hp)
  accel _ hp := curlY_eq_zero.mp ((e.eqn _ (hs hp)).trans (curlY_const 0))

variable (h : Regular Y S)
include h

lemma cauchy (hp : p ∈ S) :
    MovingDomain.dot (skew Y) p = -((strainY Y p)ᵀ * skew Y p + skew Y p * strainY Y p) := by
  let A := strainY Y
  let H := jacY Y (MovingDomain.dot (MovingDomain.dot Y)) p
  have ha : RegularAt A p := h.reg_strainY.regAt (h.nhds hp)
  have e : dirDerivWithin univ (1, 0) A p = H - A p * A p :=
    h.dot_jacY (h.reg_dot.regAt (h.nhds hp)) hp
  have sym : Hᵀ = H := h.accel _ hp
  change dirDerivWithin univ (1, 0) (fun q => (A q)ᵀ - A q) p =
    -((A p)ᵀ * ((A p)ᵀ - A p) + ((A p)ᵀ - A p) * A p)
  rw [ha.cdr.transpose.dirDerivWithin_sub ha.cdr, ha.cdr.dirDerivWithin_transpose, e,
    Matrix.transpose_sub, Matrix.transpose_mul, sym, mul_sub, sub_mul]
  abel

lemma ok {b : Board} (hs : b.dom ⊆ S) : (scan Y).OK b where
  regY := h.reg.mono hs
  regF := h.reg_frame.mono hs
  regA := h.reg_strainY.mono hs
  det _ hp := h.pos _ (hs hp)
  inj t ht := fun _ hx _ hz e => h.inj t (hs ⟨ht, hx⟩) (hs ⟨ht, hz⟩) e
  jac _ _ := rfl
  slope _ hp := h.dot_frame (hs hp)
  trace _ hp := h.trace _ (hs hp)
  cauchy _ hp := h.cauchy (hs hp)
  flat _ hp := flat (h.level _ (hs hp))

end Regular

/-! ### Static relabel, preserving planes -/

abbrev Map := AsymptoticVector3 → AsymptoticVector3
abbrev jac (R : Map) := jacobianWithin univ R

abbrev stat (R : Map) : Path := R ∘ Prod.snd
abbrev shift (R : Map) := along (stat R)
abbrev relabel (Y : Path) (R : Map) := Y ∘ shift R

/-- Static relabeling preserving planes, orientation and valuative density. -/
structure Retag (S : Set Event) (Y : Path) (D : Set Event) (R : Map) : Prop where
  path : Regular Y S
  travel : Travel D (stat R)
  send : MapsTo (shift R) D S
  density : ∀ p ∈ D, ‖(jac R p.2).det‖ = 1
  pos : ∀ p ∈ D, 0 < (jac R p.2).det
  axial : ∀ p ∈ D, R p.2 2 = p.2 2

variable {R : Map}

lemma vertical {U : Set AsymptoticVector3} {x} (tag : IsChange U R) (axis : ∀ x ∈ U, R x 2 = x 2)
    (hx : x ∈ U) (w : AsymptoticVector3) : (jac R x *ᵥ w) 2 = w 2 :=
  (tag.regAt hx).jacobianWithin_fixed (Filter.mem_of_superset (tag.nhds hx) axis) w

namespace Retag
variable (h : Retag S Y D R)
include h

lemma vertical (hp : p ∈ D) (w : AsymptoticVector3) : (jac R p.2 *ᵥ w) 2 = w 2 :=
  PressureColumns.vertical (R := R) (h.travel.slice p.1) (fun _ hx => h.axial _ hx) hp w

lemma reframe (hp : p ∈ D) :
    frame (relabel Y R) p = frame Y (shift R p) * jac R p.2 :=
  frame_comp (h.path.regAt (h.send hp)) (h.travel.regAt hp)

lemma velocity_of {v : Path} (hv : RegularOn v S) :
    EqOn (MovingDomain.dot (relabel v R)) (relabel (MovingDomain.dot v) R) D := by
  rintro ⟨t, x⟩ hp
  have a : RegularAt v (t, R x) := hv.regAt (h.path.nhds (h.send hp))
  have b : RegularAt (relabel v R) (t, x) := a.comp (f := shift R) (h.travel.regAt hp).along
  exact (b.dirDerivWithin_left 1).symm.trans (a.dirDerivWithin_left 1)

lemma velocity : EqOn (MovingDomain.dot (relabel Y R)) (relabel (MovingDomain.dot Y) R) D :=
  h.velocity_of h.path.reg

lemma accel : EqOn (MovingDomain.dot (MovingDomain.dot (relabel Y R)))
    (relabel (MovingDomain.dot (MovingDomain.dot Y)) R) D :=
  fun _ hp => (dot_congr (h.velocity.eventuallyEq_of_mem (h.travel.nhds hp))).trans
    (h.velocity_of h.path.reg_dot hp)

lemma grad {v w : Path} (hv : RegularOn v S) (e : EqOn w (relabel v R) D) (hp : p ∈ D) :
    jacY (relabel Y R) w p = jacY Y v (shift R p) :=
  (jacY_congr .rfl (e.eventuallyEq_of_mem (h.travel.nhds hp))).trans
    (jacY_comp (h.travel.regAt hp) (h.travel.det _ hp)
      (h.path.regAt (h.send hp)) (hv.regAt (h.path.nhds (h.send hp))))

lemma strain (hp : p ∈ D) :
    strainY (relabel Y R) p = strainY Y (shift R p) :=
  h.grad h.path.reg_dot h.velocity hp

lemma spin (hp : p ∈ D) : curl (relabel Y R) p = curl Y (shift R p) :=
  congrArg AsymptoticField.axial (h.strain hp)

lemma nonsing (hp : p ∈ D) : IsUnit (jac R p.2).det := (h.travel.det _ hp).isUnit

lemma regular : Regular (relabel Y R) D where
  toTravel := h.path.toTravel.comp h.travel h.send
  density p hp := by
    rw [h.reframe hp, Matrix.det_mul, norm_mul, h.path.density _ (h.send hp),
      h.density _ hp, one_mul]
  pos p hp := by
    rw [h.reframe hp, Matrix.det_mul]
    exact mul_pos (h.path.pos _ (h.send hp)) (h.pos _ hp)
  level p hp := by
    obtain ⟨v, hv, e⟩ := h.path.level _ (h.send hp)
    let w := (jac R p.2)⁻¹ *ᵥ v
    have hw : jac R p.2 *ᵥ w = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.nonsing hp), Matrix.one_mulVec]
    refine ⟨w, ?_, ?_⟩
    · rw [← h.vertical hp w, hw, hv]
    · rw [h.reframe hp, ← Matrix.mulVec_mulVec, hw, h.spin hp, e]
  trace p hp := by rw [h.strain hp, h.path.trace _ (h.send hp)]
  accel p hp := by
    rw [h.grad (h.path.reg_dot.timeDot h.path.isOpen) h.accel hp]
    exact h.path.accel _ (h.send hp)

lemma ratio {t s : 𝓡} {x : AsymptoticVector3} (ht : (t, x) ∈ D) (hs : (s, x) ∈ D) :
    frame (relabel Y R) (t, x) * (frame (relabel Y R) (s, x))⁻¹ =
      frame Y (t, R x) * (frame Y (s, R x))⁻¹ := by
  rw [h.reframe ht, h.reframe hs, Matrix.mul_inv_rev, mul_assoc, ← mul_assoc (jac _ _),
    Matrix.mul_nonsing_inv _ (h.nonsing hs), one_mul]
  rfl

end Retag

lemma travel_stat {T : Set 𝓡} {W : Set AsymptoticVector3} (ho : OpenRep T) (tag : IsChange W R) :
    Travel (T ×ˢ W) (stat R) where
  op := ho.prod tag.op
  reg := tag.reg.comp (by fun_prop) fun _ hp => hp.2
  inj _ := fun _ hx _ hy => tag.inj hx.2 hy.2
  det _ hp := tag.det _ hp.2

end

/-!
## Temporal fees for a motion

Also for the low temporal rate regime (large time widths). These are the
sharp fees on *purely temporal* jets; they come from the Catch
bounds when the rate × width is at most one. Thus the pair
velocity fee already affords measuring pair movement at the exact
position-difference scale, and likewise for positions themselves.
Static relabelings don't change this part of the charge.
-/

section

abbrev arc {E : Type} (f : FieldOn E) (x : AsymptoticVector3) (t : 𝓡) := f (t, x)
abbrev taps (r : ℝ) : Set 𝓡 := {w | ‖w‖ ≤ r}

/-- Sharp fees in purely temporal directions: positions, velocity,
strain size, pair differences, and relative frame changes. -/
structure Chrono (Y : Path) (U : Set AsymptoticVector3) (t : 𝓡) (r P : ℝ) : Prop where
  position : ∀ x ∈ U, JetBound (taps r) (arc Y x) t 1
  velocity : ∀ x ∈ U, JetBound (taps r) (dirDerivWithin univ 1 (arc Y x)) t P
  grad : ∀ x ∈ U, ‖strainY Y (t, x)‖ ≤ P
  distance : ∀ x ∈ U, ∀ y ∈ U,
    JetBound (taps r) (arc Y x - arc Y y) t ‖Y (t, x) - Y (t, y)‖
  relative : ∀ x ∈ U,
    JetBound (taps r) (fun s => frame Y (s, x) * (frame Y (t, x))⁻¹) t 1

variable {Y : Path} {U V : Set AsymptoticVector3} {t : 𝓡} {r r' P P' : ℝ}

namespace Chrono

lemma restrict (c : Chrono Y V t r P) (h : U ⊆ V) : Chrono Y U t r P :=
  ⟨fun _ hx => c.position _ (h hx), fun _ hx => c.velocity _ (h hx),
    fun _ hx => c.grad _ (h hx), fun _ hx _ hy => c.distance _ (h hx) _ (h hy),
    fun _ hx => c.relative _ (h hx)⟩

lemma cjet_of_dot {f : 𝓡 → AsymptoticVector3} (hf : RegularAt f t)
    (h : JetBound (taps r) (dirDerivWithin univ 1 f) t P)
    (hs : ‖f t‖ ≤ P') (hr : r * P ≤ P') : JetBound (taps r) f t P' := by
  refine .of_dirDerivWithin hf hs fun w hw => .mono ?_
    ((mul_le_mul_of_nonneg_right hw h.nonneg).trans hr)
  refine ((JetBound.const w).smul h).congr (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

end Chrono

lemma near_line (x : AsymptoticVector3) : Filter.Tendsto (fun s => (s, x)) (nhds t) (nhds (t, x)) :=
  continuousAt_id.prodMk_nhds continuousAt_const

lemma Chrono.caught (g : Geo.Catch Y V t r' P') (hr : r ≤ r') (hp : P' ≤ P) (sub : U ⊆ V)
    (rate : r * P ≤ 1) (small : ∀ x ∈ U, ‖Y (t, x)‖ ≤ 1)
    (reg : ∀ x ∈ U, RegularAt Y (t, x)) : Chrono Y U t r P := by
  have j := g.mono hr hp
  have rg {x} (hx : x ∈ U) : RegularAt (arc Y x) t := (j.position _ (sub hx)).reg
  have eq {x} (hx : x ∈ U) : dirDerivWithin univ 1 (arc Y x) =ᶠ[nhds t] arc (MovingDomain.dot Y) x :=
    ((near_line x).eventually (reg _ hx).eventually).mono fun _ h => h.dirDerivWithin_left _
  have vel {x} (hx : x ∈ U) := (j.velocity _ (sub hx)).congr (eq hx)
  refine {
    position _ hx := cjet_of_dot (rg hx) (vel hx) (small _ hx) rate
    velocity _ hx := vel hx
    grad _ hx := (j.grad _ (sub hx)).norm
    relative _ hx := j.relative _ (sub hx)
    distance _ hx _ hy := cjet_of_dot ((rg hx).sub (rg hy))
      ((j.pair _ (sub hx) _ (sub hy)).congr ?_) le_rfl ?_ }
  · filter_upwards [(rg hx).eventually, (rg hy).eventually, eq hx, eq hy] with s a b e f
    exact (a.cdr.dirDerivWithin_sub b.cdr _).trans (congrArg₂ (· - ·) e f)
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) rate

lemma Retag.chrono {S D : Set Event} {R : Map} (h : Retag S Y D R)
    (c : Chrono Y V t r P) (hm : MapsTo R U V) (hd : ∀ x ∈ U, (t, x) ∈ D) :
    Chrono (relabel Y R) U t r P := by
  have pad {x} (hx : x ∈ U) : ∀ᶠ s in nhds t, (s, x) ∈ D :=
    (near_line x).eventually (h.travel.nhds (hd x hx))
  exact {
    position _ hx := c.position _ (hm hx)
    velocity _ hx := c.velocity _ (hm hx)
    grad _ hx := by rw [h.strain (hd _ hx)]; exact c.grad _ (hm hx)
    distance _ hx _ hy := c.distance _ (hm hx) _ (hm hy)
    relative _ hx := (c.relative _ (hm hx)).congr
      ((pad hx).mono fun _ hs => h.ratio hs (hd _ hx)) }

end

/-!
## One fee calculation room

The input fixes a time and a spatial footprint; it gives spatial and
temporal bills separately on a stable time cylinder. The spatial bill
can have any price. We ask separately for a modest uniform cost for
the undifferentiated frame.
-/

section

/-- A time anchor, time width and cost; a footprint and directions; an overall price. -/
structure Room where
  t : 𝓡
  r : ℝ
  h : ℝ
  U : Set AsymptoticVector3
  X : Set AsymptoticVector3
  P : ℝ

namespace Room

variable (q : Room)

abbrev clock : Set 𝓡 := Metric.ball q.t q.r
abbrev slab : Set Event := q.clock ×ˢ q.U
abbrev time := taps q.r
abbrev large : Set Event := q.time ×ˢ q.X

def paid : Set AsymptoticVector3 := {v | ∀ c : 𝓡, ‖c‖ ≤ q.P ^ 4 → c • v ∈ q.X}

/-- Directions with sharp fees; only charge temporal and (narrow)
spatial directions, not needing their sums here. -/
abbrev dirs : Set Event := ({0} ×ˢ q.paid) ∪ (q.time ×ˢ {0})

end Room

/-- Enough to pay the joint fees on a room. -/
structure Workshop (Y : Path) (q : Room) : Prop where
  radius : 0 < q.r
  price : 1 ≤ q.P
  cost : q.h ≤ q.P
  axes : DiscRegion 𝓡 q.U q.X
  regular : Regular Y q.slab
  temporal : ∀ s ∈ q.clock, Chrono Y q.U s q.r q.h
  size : ∀ p ∈ q.slab, ‖frame Y p‖ ≤ q.P
  spatial : ∀ s ∈ q.clock, ∃ B, ∀ x ∈ q.U, JetBound q.X (slice Y s) x B

namespace Workshop

variable {Y : Path} {q : Room} {p : Event} {s : 𝓡} {x : AsymptoticVector3}
variable (w : Workshop Y q)
include w

lemma pos : 0 < q.P := one_pos.trans_le w.price

lemma anchor : q.t ∈ q.clock := Metric.mem_ball_self w.radius

lemma chrono : Chrono Y q.U q.t q.r q.h := w.temporal _ w.anchor

lemma point (hx : x ∈ q.U) : (q.t, x) ∈ q.slab := ⟨w.anchor, hx⟩

lemma place (hs : s ∈ q.clock) : IsChange q.U (slice Y s) := by
  rw [← fibre_prod_of_mem hs q.U]
  exact w.regular.slice _

lemma range : DiscRegion 𝓡 q.clock q.time := discRegion_ball w.radius le_rfl

lemma region : DiscRegion 𝓡 q.slab q.large := w.range.prod w.axes

lemma sub : q.dirs ⊆ q.large := by
  rintro ⟨s, x⟩ (⟨rfl, hx⟩ | ⟨hs, rfl⟩)
  · refine ⟨w.range.zero_mem, ?_⟩
    simpa only [one_smul] using hx 1 (norm_one.trans_le (one_le_pow₀ w.price))
  · exact ⟨hs, w.axes.zero_mem⟩

/-!
### Joint fee

Uniform spatial jets and inexpensive temporal jets separately.
Combine on the product by diagonal discs.
This pays all the joint fees, using interpolation and the
undifferentiated bounds for the frame and velocity gradient.
-/

lemma joint : DiscMap 𝓡 q.slab q.large Y 1 := by
  refine .of_separate w.range w.axes (fun x hx => ?_) (fun s hs => ?_)
  · exact .of_cjet w.range
      (w.regular.reg.comp (RegularOn.id.prod (.const _)) fun _ hs => ⟨hs, hx⟩)
      fun _ hs => (w.temporal _ hs).position _ hx
  · obtain ⟨_, h⟩ := w.spatial _ hs
    exact (DiscMap.of_cjet w.axes (w.place hs).reg h).rebind w.axes
      fun _ hx => ((w.temporal _ hs).position _ hx).norm

lemma position (hp : p ∈ q.slab) : JetBound q.large Y p 1 :=
  w.joint.cjet w.region w.regular.reg.ni hp

/-- Interpolation here also by disc bounds. -/
lemma rebind {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : Event → E} {A B : ℝ} (reg : RegularOn f q.slab)
    (bound : ∀ x ∈ q.slab, ‖f x‖ ≤ A) (hp : p ∈ q.slab)
    (jet : ∀ x ∈ q.slab, JetBound q.large f x B) :
    JetBound q.large f p A :=
  ((DiscMap.of_cjet w.region reg jet).rebind w.region bound).cjet w.region reg.ni hp

lemma speed (hp : p ∈ q.slab) :
    JetBound q.large (MovingDomain.dot Y) p q.h := by
  refine w.rebind w.regular.reg_dot ?_ hp
    fun _ h => Geo.jet_dirDerivWithin (w.position h) w.radius ?_
  · rintro ⟨t, x⟩ h
    exact (congrArg norm ((w.regular.regAt h).dirDerivWithin_left _)).symm.trans_le
      ((w.temporal _ h.1).velocity _ h.2).norm
  · simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact ⟨(Geo.norm_rod w.radius).le, w.axes.zero_mem⟩

lemma test : ∃ r > 0, ∀ i, Geo.rod r • ((0 : 𝓡), asymptoticUnitVec i) ∈ q.large := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp w.region.nhds
  refine ⟨r, hr, fun i => sub ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Prod.norm_def, norm_asymptoticUnitVec, norm_zero,
    max_eq_right zero_le_one, mul_one, Geo.norm_rod hr]

lemma fee (hp : p ∈ q.slab) :
    JetBound q.large (frame Y) p q.P := by
  obtain ⟨_, hr, axes⟩ := w.test
  exact w.rebind w.regular.reg_frame w.size hp fun _ h =>
    Geo.jet_frame (w.position h) hr axes

lemma density (hp : p ∈ q.slab) :
    JetBound q.large (fun z => (frame Y z).det) p 1 :=
  w.rebind w.regular.reg_frame.det (fun _ h => (w.regular.density _ h).le)
    hp fun _ h => (w.fee h).det

lemma inverse (hp : p ∈ q.slab) :
    JetBound q.large (fun z => (frame Y z)⁻¹) p (q.P ^ 2) := by
  simpa only [inv_one, one_mul] using
    (w.fee hp).matInv_of_det (w.density hp) (w.regular.det _ hp) (w.regular.density _ hp).ge

lemma grad_size (hp : p ∈ q.slab) : ‖strainY Y p‖ ≤ q.h :=
  (w.temporal _ hp.1).grad _ hp.2

lemma grad_fee (hp : p ∈ q.slab) :
    JetBound q.large (strainY Y) p q.h := by
  obtain ⟨_, hr, axes⟩ := w.test
  exact w.rebind w.regular.reg_strainY (fun _ => w.grad_size) hp fun _ h =>
    (Geo.jet_frame (w.speed h) hr axes).matMul (w.inverse h)

/-!
### Sharp relative jets

If only temporal directions, rely on the temporal fee.
If there's also a spatial direction, the scaling slack
to the large fee pays back the power losses.
-/

lemma sharpen {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : FieldOn E} {A : ℝ}
    (big : JetBound q.large f (s, x) (q.P ^ 4 * A))
    (time : JetBound q.time (arc f x) s A) :
    JetBound q.dirs f (s, x) A := by
  have sub : q.time ×ˢ {(0 : AsymptoticVector3)} ⊆ q.large :=
    subset_union_right.trans w.sub
  have h := pow_pos w.pos 4
  refine ((big.reg.ofJetLeft time).enlarge big sub (a := (Geo.rod (q.P ^ 4))⁻¹) ?_ ?_).mono_set ?_
  · rw [norm_inv, Geo.norm_rod h]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ w.price)
  · rw [norm_inv, Geo.norm_rod h, inv_mul_cancel_left₀ h.ne']
  · refine union_subset ?_ subset_union_left
    rintro ⟨_, v⟩ ⟨rfl, hv⟩
    refine Or.inr ⟨_, ?_, inv_smul_smul₀ (Geo.rod_ne _) _⟩
    rw [Prod.smul_mk, smul_zero]
    exact ⟨w.range.zero_mem, hv _ (Geo.norm_rod h).le⟩

lemma atPoint (hx : x ∈ q.U) : RegularAt Y (q.t, x) := w.regular.regAt (w.point hx)

lemma cheapInv (hx : x ∈ q.U) :
    ‖(frame Y (q.t, x))⁻¹‖ ≤ q.P ^ 2 := (w.inverse (w.point hx)).norm

/-- Frame motion relative to a frozen point, sharp at the anchor point. -/
lemma relative (hx : x ∈ q.U) :
    JetBound q.dirs (fun p => frame Y p * (frame Y (q.t, x))⁻¹) (q.t, x) 1 :=
  w.sharpen
    (((w.fee (w.point hx)).matMul ((JetBound.const _).mono (w.cheapInv hx))).mono
      (by rw [← pow_succ', mul_one]; exact pow_le_pow_right₀ w.price (by decide)))
    (w.chrono.relative _ hx)

/-!
### Pairs

The joint pair jet is first obtained at cost `q.P^4` using label
footprint margin and the cutoff estimate for physical pairs
(label cutoff, then physical mean value). Then sharpen as above.
-/

end Workshop

variable {Y : Path} {p : Event}

lemma cds_frame (h : RegularAt Y p) (vs : List Event) :
    cds univ vs (frame Y) p = frame (cds univ vs Y) p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    exact (dirDerivWithin_congr (h.eventually.mono fun _ => ih) v).trans
      (dirDerivWithin_frame (h.cds vs) _)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : X} {f : X → AsymptoticVector3}

lemma reg_add [ModelVectorSpace X X₀] (h : RegularAt f (a + b)) : RegularAt (fun y => f (a + y)) b :=
  h.comp (f := fun y => a + y) ((RegularAt.const a).add .id)

lemma jet_add [ModelVectorSpace X X₀] {D : Set X} {A : ℝ} (h : JetBound D f (a + b) A) :
    JetBound D (fun y => f (a + y)) b A :=
  ⟨reg_add h.reg, fun vs hv => by
    rw [h.reg.cdr.cds_after_const_add]
    exact h.bound vs hv⟩

end

abbrev Room.Border (q : Room) := Geo.Margin q.U q.P⁻¹

namespace Workshop

variable [Geo.CollarTheory] {q : Room} {x y : AsymptoticVector3}
variable (w : Workshop Y q) (m : q.Border)
include w m

lemma pairBound {f : Map} (reg : RegularOn f q.U)
    (size : ∀ z ∈ q.U, ‖f z‖ ≤ q.P)
    (fee : ∀ z ∈ q.U, ‖jac f z‖ ≤ q.P) :
    Geo.PairBound q.U (slice Y q.t) f (q.P ^ 4) := by
  refine Geo.CollarTheory.cutoff (inv_pos.mpr w.pos) (pow_nonneg w.pos.le _)
    (A := 1) (by rw [Matrix.det_one]; exact one_ne_zero)
    (w.place w.anchor) ?_ reg ?_ ?_
  · exact fun _ ha _ h => m _ ha (by
      rw [Metric.mem_ball, dist_eq_norm]
      rwa [Matrix.one_mulVec] at h)
  · exact fun _ hz => (norm_matMul_le ..).trans
      ((mul_le_mul (fee _ hz) (w.cheapInv hz) (norm_nonneg _) w.pos.le).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ w.price (by decide)))
  · intro z hz
    rw [one_mul]
    apply (mul_le_mul (size _ hz) (w.cheapInv hz) (norm_nonneg _) w.pos.le).trans
    rw [← pow_succ', ← div_eq_mul_inv, le_div_iff₀ w.pos, ← pow_succ]

lemma separation (size : ∀ z ∈ q.U, ‖z‖ ≤ q.P)
    (hx : x ∈ q.U) (hy : y ∈ q.U) :
    ‖x - y‖ ≤ q.P ^ 4 * ‖Y (q.t, x) - Y (q.t, y)‖ :=
  w.pairBound m (f := id) .id size
    (by intro z _; rw [jac, jacobianWithin_id, norm_one]; exact w.price) _ hx _ hy

lemma diffBound (vs) (hv : ∀ v ∈ vs, v ∈ q.large) :
    Geo.PairBound q.U (slice Y q.t) (slice (cds univ vs Y) q.t) (q.P ^ 4) :=
  w.pairBound m
    (((w.regular.reg.cds_univ w.regular.isOpen vs).freeze _).mono fun _ hx => w.point hx)
    (fun _ hx => ((w.position (w.point hx)).bound vs hv).trans w.price)
    (fun x hx => by
      have h := (w.fee (w.point hx)).bound vs hv
      rw [cds_frame (w.atPoint hx)] at h
      exact h)

lemma crude (hx : x ∈ q.U) (hy : y ∈ q.U) :
    ShiftPair Y (q.t, x) (q.t, y) q.large
      (q.P ^ 4 * ‖Y (q.t, x) - Y (q.t, y)‖) := by
  have a : RegularAt Y ((q.t, x) + 0) := by rw [add_zero]; exact w.atPoint hx
  have b : RegularAt Y ((q.t, y) + 0) := by rw [add_zero]; exact w.atPoint hy
  refine ⟨(reg_add a).sub (reg_add b), fun vs hv => ?_⟩
  rw [(reg_add a).cdr.cds_sub (reg_add b).cdr,
    a.cdr.cds_after_const_add, b.cdr.cds_after_const_add, add_zero, add_zero]
  exact w.diffBound m vs hv _ hx _ hy

/-- Sharp pair movement. `ShiftPair` charges at zero shift the jet
of shifting two events together and measuring their position difference. -/
lemma move (hx : x ∈ q.U) (hy : y ∈ q.U) :
    ShiftPair Y (q.t, x) (q.t, y) q.dirs ‖Y (q.t, x) - Y (q.t, y)‖ := by
  refine w.sharpen (s := 0) (x := 0) (w.crude m hx hy) ?_
  have h : JetBound q.time (arc Y x - arc Y y) (q.t + 0) ‖Y (q.t, x) - Y (q.t, y)‖ := by
    rw [add_zero]
    exact w.chrono.distance _ hx _ hy
  refine (jet_add h).congr (Filter.Eventually.of_forall fun z => ?_)
  change Y (q.t + z, x + 0) - Y (q.t + z, y + 0) = _
  rw [add_zero, add_zero]
  rfl

end Workshop

end

/-!
## Rectangle inclusions

Numeric checks for spatial directions fitting paid widths, including
through chart changes. Always use a full norm and a separate (usually
stronger) vertical norm.
-/

structure Axes where
  x : ℝ
  z : ℝ

namespace Axes

def cap (A : Axes) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ A.x ∧ ‖v 2‖ ≤ A.z}

/-- Fit with slack: after scaling directions by c of norm at most K. -/
def Seats (A : Axes) (K : ℝ) (X : Set AsymptoticVector3) :=
  ∀ v ∈ X, ∀ c : 𝓡, ‖c‖ ≤ K → c • v ∈ A.cap

variable {A B : Axes} {K r : ℝ} {X X' : Set AsymptoticVector3}

lemma small_mem {v : AsymptoticVector3} (hx : ‖v‖ ≤ A.x) (hz : ‖v‖ ≤ A.z) :
    v ∈ A.cap := ⟨hx, (norm_le_pi_norm ..).trans hz⟩

lemma mono (hx : A.x ≤ B.x) (hz : A.z ≤ B.z) :
    A.cap ⊆ B.cap :=
  fun _ hv => ⟨hv.1.trans hx, hv.2.trans hz⟩

lemma Seats.mono (h : A.Seats K X) (s : X' ⊆ X) : A.Seats K X' :=
  fun _ hv => h _ (s hv)

lemma Seats.sub (h : A.Seats K X) (hk : 1 ≤ K) : X ⊆ A.cap :=
  fun _ hv => by simpa only [one_smul] using h _ hv 1 (norm_one.trans_le hk)

lemma seats_empty : A.Seats K ∅ := fun _ hv => hv.elim

lemma Seats.union (h : A.Seats K X) (h' : A.Seats K X') : A.Seats K (X ∪ X') :=
  fun _ hv => hv.elim (h _) (h' _)

lemma seats_cap (hx : K * B.x ≤ A.x) (hz : K * B.z ≤ A.z) :
    A.Seats K B.cap := by
  intro v hv c hc
  rw [cap, mem_ofPred, Pi.smul_apply, norm_smul, norm_smul]
  exact ⟨(mul_le_mul hc hv.1 (norm_nonneg _) ((norm_nonneg _).trans hc)).trans hx,
    (mul_le_mul hc hv.2 (norm_nonneg _) ((norm_nonneg _).trans hc)).trans hz⟩

lemma seats_ball (hx : K * r⁻¹ ≤ A.x) (hz : K * r⁻¹ ≤ A.z) :
    A.Seats K (ball r) :=
  (seats_cap (B := ⟨r⁻¹, r⁻¹⟩) hx hz).mono fun _ hv => small_mem hv hv

lemma seats_hor (hx : K * r⁻¹ ≤ A.x) (hz : 0 ≤ A.z) :
    A.Seats K (hor r) :=
  (seats_cap (B := ⟨r⁻¹, 0⟩) hx (show K * 0 ≤ _ by rwa [mul_zero])).mono
    fun _ hv => ⟨hv.2, by rw [hv.1, norm_zero]⟩

lemma seats_one : A.Seats 1 A.cap :=
  seats_cap (one_mul _).le (one_mul _).le

lemma zero (hx : 0 ≤ A.x) (hz : 0 ≤ A.z) : (0 : AsymptoticVector3) ∈ A.cap :=
  small_mem (norm_zero.trans_le hx) (norm_zero.trans_le hz)

lemma nhds_cap (hx : 0 < A.x) (hz : 0 < A.z) : A.cap ∈ nhds (0 : AsymptoticVector3) := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ (lt_min hx hz)) fun v hv => ?_
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hv
  exact small_mem hv.1.le hv.2.le

lemma region {U : Set AsymptoticVector3} (hx : 0 < A.x) (hz : 0 < A.z)
    (stable : ∀ x ∈ U, ∀ v ∈ A.cap, x + v ∈ U) :
    DiscRegion 𝓡 U A.cap :=
  ⟨nhds_cap hx hz, fun _ _ hx hv _ hc => stable _ hx _ (seats_one _ hv _ hc.le)⟩

/-! ### Small horizontal charts preserve rectangles -/

structure Chart (A : Axes) (R : Map) (u : AsymptoticVector3) (r : ℝ) : Prop where
  reg : RegularAt R u
  axis : ∀ᶠ y in nhds u, R y 2 = y 2
  jets : JetBound A.cap (R - id) u r

variable {R : Map} {u : AsymptoticVector3}

/-- The horizontal chart preserves boxes fitting with slack, provided
horizontal radius there still suffices to cover the error divided by
that slack. Indeed spatial shifts starting in the box charge only
the increment, and the vertical coordinate is unchanged. -/
lemma Chart.preserves (h : A.Chart R u r) (hk : 1 ≤ K) (fit : A.Seats K B.cap)
    (err : r / K ≤ B.x) : PositiveOrderJetBound B.cap R u B.cap := by
  have e := Geo.norm_rod (one_pos.trans_le hk)
  have j := h.jets.toOffset.shrink (Geo.rod_ne _) (fit.sub hk) fun v hv => fit v hv _ e.le
  rw [e] at j
  refine ⟨h.reg, fun vs hv hn => ?_⟩
  have first := hv _ (List.head_mem hn)
  have hz : 0 ∈ B.cap := zero ((norm_nonneg _).trans first.1) ((norm_nonneg _).trans first.2)
  have i := (PositiveOrderJetBound.id (x := u) hz Subset.rfl).maps vs hv hn
  refine ⟨um_pass ?_ i.1, by rw [h.reg.cds_fixed h.axis]; exact i.2⟩
  rw [← h.reg.cdr.cds_sub RegularAt.id.cdr]
  exact le_trans (j.toMap.maps vs hv hn) err

lemma Chart.same (h : A.Chart R u r) (small : r ≤ A.x) :
    PositiveOrderJetBound A.cap R u A.cap :=
  h.preserves le_rfl seats_one ((div_one _).trans_le small)

lemma Chart.column (h : A.Chart R u r) {v : AsymptoticVector3}
    (hx : 0 < A.x) (hz : 0 ≤ A.z) (hv : ‖v‖ ≤ 1) (hor : Horizontal v) :
    JetBound A.cap (fun y => jac R y *ᵥ v - v) u (r / A.x) := by
  have s : Geo.rod A.x • v ∈ A.cap :=
    ⟨by rw [norm_smul, Geo.norm_rod hx]; exact mul_le_of_le_one_right hx.le hv,
     by rw [Pi.smul_apply, hor, smul_zero, norm_zero]; exact hz⟩
  have j := h.jets.dirDerivWithin_of_smul_mem (Geo.rod_ne _) s
  rw [Geo.norm_rod hx] at j
  refine j.congr ?_
  filter_upwards [h.reg.eventually] with y hy
  change jac R y *ᵥ v - v = dirDerivWithin univ v (fun z => R z - z) y
  rw [hy.cdr.dirDerivWithin_sub RegularAt.id.cdr, dirDerivWithin_id_univ, jac, jacobianWithin_mulVec]

end Axes

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
