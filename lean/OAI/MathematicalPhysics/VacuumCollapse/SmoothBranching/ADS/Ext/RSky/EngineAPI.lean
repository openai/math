module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Strings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Frozen normalization engine

Given right-inverses for the linear triangular system and sufficiently
accurate initial normal form, we can get exact normalization of the value
and normal jet here, modulo the allowed freedom. We also have a rigidity
theorem for splicing, assuming shear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

namespace Engine

variable [Zoom]

/-- Tube over a baseline source graph. -/
def tube (b : ℝ) (C : Gauge) (D : Set (Label K)) : Set (Cylinder K) :=
  {z | ∃ x ∈ D, z ∈ disc b (C.source (x,0))}

/-- Baseline angular map and its inverse respect the schedule. -/
structure Foot (P : ScheduleZ (Label K)) (A : Gauge) : Prop where
  forward : P.Map P A.face
  back : ∃ s, P.Map P s ∧ InvOn s A.face P.dom P.dom

/-- Engine input. -/
structure Setup (P : ScheduleZ (Label K)) (b : ℝ) (A : Gauge)
    (f : Note) (k : Patch) (g : Graph) : Prop where
  fee : 0 < b
  width : P.Open b
  fiber {x y : Label K} : x ∈ P.dom → x.c = y.c → y ∈ P.dom
  small : ∀ x ∈ P.dom, Price 0 x.c
  pair {x y} : P.Pair x y → x.c = y.c
  strings : ∃ a ≤ b, Strings P a f k
  gauge : Wage P A
  price : ∀ x ∈ P.dom, Price 0 (A x)
  scale : ∀ x ∈ P.dom, ExactPrice 0 (A.scale (x,0))
  foot : Foot P A
  fresh : k = none → A = 0
  note : Wage P f
  toric : ∀ x ∈ P.dom, f.toric x
  graph : LiftsOn g (tube b A P.dom)
  onTube : ∀ z ∈ tube b A P.dom, Price (-b) (g z)
  probe {x : K → Label K} {z : K → Cylinder K} :
    P.Trial x → Arc z → (∀ t ∈ delta, z t ∈ disc b (A.source (x t,0))) →
    Arc (fun t => g (z t))
  shift {x y} (h : P.Pair x y) :
    ∀ z ∈ disc b (A.source (x,0)), g (z.1+(y-x),z.2) = g z
  hess : ∀ x ∈ P.dom, Cart.size ((A.push g).hess x - NM.diag) ≤ 1e-12
  jet : ∀ x ∈ P.dom, Price (1e10*b) ((A.push g).jet x - (f x,0))

/-- Engine result: exact jets, with loss priced even slice by slice. -/
def Output (P : ScheduleZ (Label K)) (b : ℝ) (A : Gauge)
    (f : Note) (k : Patch) (g : Graph) : Prop :=
  ∃ (C : Gauge) (l : Note), Wage P C ∧ Wage P l ∧
    (∀ x ∈ P.dom, (C.push g).jet x = (f x + l (A.face x),0) ∧
      Allowed k l x ∧ (k = none → C.anchored x)) ∧
    (∀ p c, Slice P p (fun x => (A.push g).jet x - (f x,0)) c →
      Slice P (p-1e9*b) (fun x => (C x-A x,l x)) c)

/-- Rigidity setting: baseline zero gauge and frequency shear lower bound. -/
structure Rig (b : ℝ) (D : Set K) (f : Note) (g : Graph) : Prop where
  fee : 0 < b
  width : Buffered b (slab D)
  small : ∀ x ∈ slab D, Price 0 x.c
  note : Paid b (slab D) f
  toric : ∀ x ∈ slab D, f.toric x
  speed : ∀ x ∈ slab D, Price 0 (f.ω x,f.Ω x)
  twist : ∀ x ∈ slab D, Low b (difZ f.Ω x Label.dc)
  graph : Paid b {z | ∃ x ∈ slab D, z ∈ disc b (x,0)} g
  price : ∀ x ∈ slab D, ∀ z ∈ disc b (x,0), Price (-b) (g z)
  hess : ∀ x ∈ slab D, Cart.size (g.hess x - NM.diag) ≤ 1e-12
  jet : ∀ x ∈ slab D, Price (1e10*b) (g.jet x - (f x,0))

structure Plays (b e : ℝ) (D : Set K) (f : Note) (g : Graph)
    (C : Gauge) (r : Note) : Prop where
  paid : Paid b (slab D) C
  small : ∀ x ∈ slab D, Price (1e10*b) (C x)
  anchor : ∀ x ∈ slab D, Price e (C.a x.anchor)
  deck : ∀ x ∈ slab D, ∀ θ ψ : K, IntK (θ / (2*K.pi)) → IntK (ψ / (2*K.pi)) →
    C (x.atAng (x.θ+θ) (x.ψ+ψ)) = C x
  toric : ∀ x ∈ slab D, r.toric x
  jet : ∀ x ∈ slab D, Price e ((C.push g).jet x - (f x + r x,0))

/-- Local stability hypotheses on gauges. -/
structure Alike (b p : ℝ) (x : Label K) (A C : Gauge) : Prop where
  fee : 0 < b
  bound : 1e6*b ≤ p
  small : Price 0 x.c
  hol : Hol A (disc b x)
  hol' : Hol C (disc b x)
  price : ∀ y ∈ disc b x, Price 0 (A y)
  scale : ExactPrice 0 (A.scale (x,0))
  diff : ∀ y ∈ disc b x, Price p (C y - A y)

end Engine

/-! ## Elementary map properties for a small gauge -/

section
variable [Zoom]

def Gauge.out (C : Gauge) (z : Cylinder K) : Cylinder K := (C.dest z,z.2)

/-- Backtracking target angles only. -/
def Gauge.back (C : Gauge) (z : Cylinder K) : Cylinder K :=
  let p : NK := Classical.epsilon fun p =>
    C.out (z.1.atAng p.1 p.2,z.2) = z
  (z.1.atAng p.1 p.2,z.2)

namespace Engine

/-- Using `disc 0` here for automatic buffering at any positive fee. -/
def bench (D : Set K) : Set (Cylinder K) :=
  slab D ×ˢ {n : NK | ∃ m : NK, Cart.size m ≤ 2 ∧ n ∈ disc 0 m}

structure Light (b : ℝ) (d : K) (D : Set K) (C : Gauge) : Prop where
  fee : 0 < b
  pos : 0 < d
  cap : d ≤ 1e-9
  small : ∀ x ∈ slab D, |x.c| ≤ 1
  width : Buffered b (slab D)
  paid : Paid b (slab D) C
  low : ∀ x ∈ slab D, ∀ j ≤ 2, ∀ v, Cart.size v ≤ 1 → Cart.size (iterZ j C x v) ≤ d

structure Gear (b : ℝ) (d : K) (D : Set K) (C : Gauge) : Prop where
  width : Buffered b (bench D)
  scale : Paid b (bench D) C.scale
  source : Paid b (bench D) C.source
  out : Paid b (bench D) C.out
  back : Paid b (bench D) C.back
  scale_near : ∀ z ∈ bench D, |C.scale z - 1| ≤ 1e3*d
  source_near : ∀ z ∈ bench D, Cart.size (C.source z - z) ≤ 1e4*d
  out_near : ∀ z ∈ bench D, Cart.size (C.out z - z) ≤ 1e4*d
  back_near : ∀ z ∈ bench D, Cart.size (C.back z - z) ≤ 1e4*d
  dscale : ∀ z ∈ bench D, ∀ v, |difZ C.scale z v| ≤ 1e6*d*Cart.size v
  dsource : ∀ z ∈ bench D, ∀ v, Cart.size (difZ C.source z v - v) ≤ 1e6*d*Cart.size v
  dout : ∀ z ∈ bench D, ∀ v, Cart.size (difZ C.out z v - v) ≤ 1e6*d*Cart.size v
  dback : ∀ z ∈ bench D, ∀ v, Cart.size (difZ C.back z v - v) ≤ 1e6*d*Cart.size v
  back_out : ∀ z ∈ bench D, C.back (C.out z) = z
  out_back : ∀ z ∈ bench D, C.out (C.back z) = z
  contact : ∀ z ∈ bench D, ∀ v,
    let s := C.source z
    let s' := difZ C.source z v
    let q' := difZ C.dest z v
    C.scale z * (s'.1.θ - s.1.c * s'.1.ψ + s.2.2 * s'.2.1) =
    q'.θ - z.1.c * q'.ψ + z.2.2 * v.2.1 -
      C.diff z Label.dt * v.1.t - C.diff z Label.dv * v.1.v

end Engine
end

open Engine

class EngineTheory : Prop where
  source_face [Zoom] {b p x A C} : Alike b p x A C →
    Price (p-1e6*b) (C.source (x,0) - A.source (x,0), C.face x - A.face x)

  stability [Zoom] {b p x A C} {g g' : Graph} :
    Alike b p x A C →
    Hol g (disc b (A.source (x,0))) → Hol g' (disc b (A.source (x,0))) →
    (∀ z ∈ disc b (A.source (x,0)), Price (-b) (g z)) →
    (∀ z ∈ disc b (A.source (x,0)), Price p (g' z - g z)) →
    Price (p-1e6*b) ((C.push g').jet x - (A.push g).jet x,
      (C.push g').hess x - (A.push g).hess x)

  gear [Zoom] {b d D C} : Light b d D C → Gear b d D C

  solve [Zoom] {P b A f k g} :
    Setup P b A f k g → Output P b A f k g

  rigidity [Zoom] {b e D f g C r C' r'} :
    Rig b D f g → Plays b e D f g C r → Plays b e D f g C' r' →
    ∀ x ∈ slab D, Price (e-1e9*b) (C' x - C x)

/-! ## Shift and zero rules -/

namespace Gauge
variable [Zoom]

theorem shift' {b : ℝ} (C C' : Gauge) (z : Cylinder K) (h : Label K) (hc : h.c = 0)
    (he : ∀ y ∈ disc b z.1, C' (y+h) = C y) :
    C'.scale (z.1+h,z.2) = C.scale z ∧
    C'.source (z.1+h,z.2) = ((C.source z).1+h,(C.source z).2) ∧
    C'.dest (z.1+h,z.2) = C.dest z + h ∧
    C'.diff (z.1+h,z.2) = C.diff z := by
  have hc₀ := he _ mem_disc_self
  have hu : C'.u (z.1+h,z.2) = C.u z := by simp only [u,d,hc₀]
  have dd : C'.diff (z.1+h,z.2) = C.diff z := by
    funext v
    have : difZ C' (z.1+h) v = difZ C z.1 v := by
      apply difZ_congr_line
      filter_upwards [(limZ_line z.1 v).tendsto.eventually_mem (disc_mem_nhdsZ b)]
        with t ht
      rw [add_right_comm]
      exact he _ ht
    simp only [diff, hu, this]
  have sc : C'.scale (z.1+h,z.2) = C.scale z := by rw [scale,dd,scale]
  refine ⟨sc,?_,?_,dd⟩
  · simp only [source, hu, dd, sc, Gauge.b, hc₀]
    simp [Label.c, Label.atC, show h.1 = 0 from hc, Prod.ext_iff]
  · simp only [dest, value, aff, d, hu, dd, hc₀]
    simp [Label.c, Label.θ, Label.ψ, Label.ang, Label.atAng,
      Label.t, Label.v, show h.1 = 0 from hc, Prod.ext_iff]
    constructor <;> abel

theorem shift {b : ℝ} (C : Gauge) (z : Cylinder K) (h : Label K) (hc : h.c = 0)
    (hinv : ∀ y ∈ disc b z.1, C (y+h) = C y) :
    C.scale (z.1+h,z.2) = C.scale z ∧
    C.source (z.1+h,z.2) = ((C.source z).1+h,(C.source z).2) ∧
    C.dest (z.1+h,z.2) = C.dest z + h ∧
    C.diff (z.1+h,z.2) = C.diff z :=
  shift' C C z h hc hinv

variable (z : Cylinder K) (x : Label K)

theorem zero_diff (v : Label K) : (0 : Gauge).diff z v = 0 := by
  simp [diff, show (0 : Gauge) = fun _ => 0 from rfl, eval]

theorem zero_scale : (0 : Gauge).scale z = 1 := by simp [scale, zero_diff]

theorem zero_source : (0 : Gauge).source z = z := by
  simp [source, zero_diff, zero_scale, u, d, b]

theorem zero_dest : (0 : Gauge).dest z = z.1 := by
  simp [dest, zero_diff, value, aff, eval, d]

theorem zero_face : (0 : Gauge).face x = x := zero_dest _

theorem zero_push (g : Graph) : (0 : Gauge).push g = g := by
  funext z
  simp [push, zero_diff, zero_scale, zero_source]

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
