module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Spool
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.PrimitiveFormOfEquations

/-!
# Slow lane dynamics: spool algebra

Drive equations and expansion; reconstruction and uniqueness; jump updates.

## The drive

The drive equations are equivalent locally to the exact Euler layer
system and the height equation for the inner rim (`Reel.drive_iff`).
Globally the drive expands into small terms, in particular the
meridian momentum drive exhibits the arclength cancellation. We
compute the individual components.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

variable [Scale] {T B L E : Type}
  [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L]
  [NormedCommRing E]
  {g : Reel B L} {p : Page T B L E} {s : Set T}

namespace Page.SpoolEq

variable {x y z : Spool B L}

lemma refl : p.SpoolEq s x x :=
  ⟨.refl, .refl, .refl, .refl, .refl, .refl⟩

lemma of_eq (h : x = y) : p.SpoolEq s x y := h ▸ refl

lemma symm (h : p.SpoolEq s x y) : p.SpoolEq s y x :=
  ⟨h.H.symm, h.w.symm, h.ell.symm, h.m.symm, h.X.symm, h.A.symm⟩

lemma trans (h : p.SpoolEq s x y) (k : p.SpoolEq s y z) : p.SpoolEq s x z :=
  ⟨h.H.trans k.H, h.w.trans k.w, h.ell.trans k.ell, h.m.trans k.m,
    h.X.trans k.X, h.A.trans k.A⟩

lemma mono {t} (h : p.SpoolEq s x y) (i : t ⊆ s) : p.SpoolEq t x y :=
  ⟨h.H.mono i, h.w.mono i, h.ell.mono i, h.m.mono i, h.X.mono i, h.A.mono i⟩

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

lemma flow (h : p.SpoolEq s x y) (hs : p.Patch s) :
    p.SpoolEq s (g.flow p x) (g.flow p y) := by
  have H {u v} (hu : p.Layer s u v) : p.Layer s (g.along p u) (g.along p v) :=
    (hu.dt hs).add (Layer.refl.mul (hu.dx hs))
  exact ⟨h.H.dt hs, H h.w, H h.ell, H h.m, H h.X, H h.A⟩

lemma ext (h : p.SpoolEq p.dom x y) : x = y :=
  Spool.ext (p.extB h.H) (p.extL h.w) (p.extL h.ell) (p.extL h.m)
    (p.extL h.X) (p.extL h.A)

end Page.SpoolEq

namespace Reel
open Page

variable {a : L} {F : B} {S : Story B L}

section Laws

lemma ready (law : p.Laws s g.wall a S) (w : p.Layer s S.film.w 0)
    (wq : p.Layer s S.thread.wq 0) : g.Ready p a s S :=
  ⟨w, wq, law.mech.height, law.mech.pressure, law.mech.vol, law.mech.momentum.strip,
    law.strung.norm⟩

lemma Ready.mono (h : g.Ready p a s S) {t} (ht : t ⊆ s) : g.Ready p a t S :=
  ⟨h.w.mono ht, h.wq.mono ht, h.height.mono ht, h.pressure.mono ht, h.vol.mono ht,
    h.strip.mono ht, h.norm.mono ht⟩

lemma Branch.mono (h : g.Branch p s S) {t} (ht : t ⊆ s) : g.Branch p t S :=
  ⟨h.base, h.layer, fun x hx => h.k x (ht hx)⟩

lemma drive_H : (g.drive p a S F).H = g.ri * F := rfl

private lemma test0 {f r : L} : p.Layer s f (f - r) ↔ p.Layer s r 0 := by
  simp only [Layer, map_sub, map_zero, eq_sub_iff_add_eq, add_eq_left]

private lemma test {f u v : L} : p.Layer s f (f - (u - v)) ↔ p.Layer s u v := by
  rw [test0]
  simp only [Layer, map_sub, map_zero, sub_eq_zero]

private lemma cancel_base_left {i j u v : B} (h : i * j = 1) :
    p.Base s (j * u) (j * v) ↔ p.Base s u v := by
  refine ⟨fun H => ?_, Base.refl.mul⟩
  have h' := (Base.refl (f := i)).mul H
  rwa [← mul_assoc, ← mul_assoc, h, one_mul, one_mul] at h'

lemma read_H (hg : g.Level p) (S : Story B L) :
    g.wall.R * (g.read p S).H = g.wall.area p.dx S.inner.h := by
  change _ * (g.ri * _) = _
  rw [← mul_assoc, hg.ri, one_mul]

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

private lemma testH (hg : g.Level p) : p.Base s (p.dt (g.read p S).H) (g.ri * F) ↔
    p.Base s (p.dt (g.wall.area p.dx S.inner.h)) F := by
  rw [← read_H hg, p.dt_mul, p.extB hg.static.R, zero_mul, zero_add,
    ← cancel_base_left ((mul_comm _ _).trans hg.ri),
    ← mul_assoc, hg.ri, one_mul]

private lemma testW (hg : g.Level p) {f r : L} :
    p.Layer s f (f - g.invsq • r) ↔ p.Layer s r 0 := by
  rw [test0]
  simp only [Layer, p.lev_smul, map_zero, smul_eq_zero, hg.invsq, false_or]

private lemma thread_last (hs : p.Patch s) (h : g.Ready p a s S) :
    p.Layer s (p.D S.film S.thread.wq) (p.along S.thread S.film.w) :=
  Layer.trans
    ((D_congr (l' := S.film) hs .refl .refl .refl h.wq).right (show _ = 0 by simp [Page.D]))
    (((along_congr (u' := S.thread) hs .refl .refl .refl h.w).right
      (by simp [Page.along])).symm)

/-- Interpretation of the drive system. -/
theorem drive_iff (hg : g.Level p) (hs : p.Patch s) (h : g.Ready p a s S) :
    p.SpoolEq s (g.flow p (g.read p S)) (g.drive p a S F) ↔
      p.Laws s g.wall a S ∧ p.Base s (p.dt (g.wall.area p.dx S.inner.h)) F := by
  constructor
  · rintro ⟨base, axial, ang, mass, wx, wa⟩
    exact ⟨⟨⟨hg.round.mono hs.sub, h.height, h.pressure, h.vol, test0.mp mass,
      ⟨(testW hg).mp axial, test0.mp ang, h.strip⟩⟩,
      test.mp wx, test.mp wa, thread_last hs h, h.norm⟩, (testH hg).mp base⟩
  · rintro ⟨⟨m, t⟩, base⟩
    exact ⟨(testH hg).mpr base, (testW hg).mpr m.momentum.axial,
      test0.mpr m.momentum.angular, test0.mpr m.mass, test.mpr t.wx, test.mpr t.wa⟩

end Laws

section Expansion
variable {l : Film L}

private lemma D_add (f k : L) : p.D l (f + k) = p.D l f + p.D l k := by
  simp only [Page.D, map_add, mul_add]
  abel

variable (w : S.film.w = 0)
include w

lemma D_eq (f : L) : p.D S.film f = g.along p f + g.conv p S f := by
  rw [Page.D, w, zero_mul, add_zero, conv, along]
  change _ = _ + ((S.film.u - _) * _ + _)
  rw [sub_mul, ← add_assoc, add_assoc _ (g.free * _) (_ - _), add_sub_cancel]

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

lemma drive_m (hg : g.Level p) : (g.drive p a S F).m =
    -(p.dxL (S.film.m * (g.read p S).w) + p.daL (S.film.m * S.film.v)) := by
  have h : p.dxL g.free = 0 := hg.free .space
  change g.along p S.film.m - p.continuity S.film =
    -(p.dxL (_ * (S.film.u - g.free)) + _)
  rw [along, continuity, w, mul_zero, map_zero, add_zero, mul_sub, map_sub,
    p.dxL_mul _ g.free, h, mul_zero, add_zero, mul_comm g.free]
  abel

lemma drive_A (wq : S.thread.wq = 0) : (g.drive p a S F).A =
    S.thread.wx * p.dxL S.film.v + S.thread.wa * p.daL S.film.v -
    g.conv p S (g.read p S).A := by
  have d : p.D S.film S.thread.wa = p.D S.film (g.read p S).A := by
    have e : (g.read p S).A + 1 = S.thread.wa := sub_add_cancel _ _
    nth_rw 1 [← e, D_add]
    have h : p.D S.film 1 = 0 := by simp [Page.D, dtL_one, dxL_one, daL_one, dq_one]
    rw [h, add_zero]
  change g.along p (g.read p S).A - (p.D _ _ - p.along _ _) = _
  rw [d, D_eq (g := g) w, Page.along, wq, zero_mul, add_zero]
  abel

omit [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound] in
lemma drive_X (hg : g.Level p) (wq : S.thread.wq = 0) : (g.drive p a S F).X =
    S.thread.wx * p.dxL (g.read p S).w + S.thread.wa * p.daL (g.read p S).w -
    g.conv p S (g.read p S).X := by
  change g.along p S.thread.wx - (p.D _ _ - p.along _ _) =
    _ * p.dxL (_ - g.free) + _ * p.daL (_ - g.free) - g.conv p S S.thread.wx
  have hx : p.dxL g.free = 0 := hg.free .space
  have ha : p.daL g.free = 0 := hg.free .angle
  rw [D_eq (g := g) w, Page.along, wq, zero_mul, add_zero, map_sub, hx,
    sub_zero, map_sub, ha, sub_zero]
  abel

omit w

private lemma accel_angle : g.r p S * (p.accel g.wall S.film).a =
    p.D S.film (g.read p S).ell + p.D S.film ((g.r p S + g.R p) * g.dr p S * S.film.v) := by
  have e : (g.read p S).ell + (g.r p S + g.R p) * g.dr p S * S.film.v =
      g.r p S * (g.r p S * S.film.v) := by
    change g.R p ^ 2 * S.film.v + _ = _
    rw [show g.r p S = g.R p + g.dr p S from rfl]
    ring
  rw [← D_add, e, D_mul]
  change g.r p S * (p.D _ (g.r p S * _) + p.D _ (g.r p S) * S.film.v) = _
  rw [mul_add, mul_left_comm (g.r p S), add_comm]

variable (hg : g.Level p)
include w hg

lemma drive_ell : (g.drive p a S F).ell =
    g.turn p a S - g.conv p S (g.read p S).ell := by
  have hr : p.daL (p.r g.wall S.film.h) = p.daL (g.dr p S) := by
    change p.daL (p.lift _ + _) = _
    rw [map_add, p.daL_lift, p.extB hg.round.R, map_zero, zero_add]
    rfl
  have hz : p.daL (p.z g.wall S.film.h) = p.daL (g.dz p S) := by
    change p.daL (p.lift _ + _) = _
    rw [map_add, p.daL_lift, p.extB hg.round.Z, map_zero, zero_add]
    rfl
  change g.along p (g.read p S).ell - (g.push p a S p.daL +
    g.r p S * ((p.accel _ _).a - (g.force p a S).a)) = _
  rw [push, hr, hz, mul_sub, accel_angle, D_eq (g := g) w, turn]
  abel

omit w hg in
private lemma D_lift {f : B} (ht : p.dt f = 0) (ha : p.da f = 0) :
    p.D l (p.lift f) = p.lift (p.dx f) * l.u := by
  rw [Page.D, p.dtL_lift, p.dxL_lift, p.daL_lift, p.dq_lift, ht, ha, map_zero,
    zero_add, mul_zero, mul_zero, add_zero, add_zero, mul_comm]

omit [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound] in
private lemma D_u : p.D S.film S.film.u = p.D S.film (g.read p S).w := by
  have h : p.D S.film g.free = 0 := by
    have h1 : p.dtL g.free = 0 := hg.free .time
    have h2 : p.dxL g.free = 0 := hg.free .space
    have h3 : p.daL g.free = 0 := hg.free .angle
    simp [Page.D, h1, h2, h3, w]
  have e : (g.read p S).w + g.free = S.film.u := sub_add_cancel _ _
  rw [← e, D_add, h, add_zero]

private lemma DD_lift {f : B} (ht : p.Base p.dom (p.dt f) 0) (ha : p.Base p.dom (p.da f) 0) :
    p.D S.film (p.D S.film (p.lift f)) =
      p.lift (p.dx (p.dx f)) * S.film.u ^ 2 + p.lift (p.dx f) * p.D S.film (g.read p S).w := by
  rw [D_lift (p.extB ht) (p.extB ha), D_mul, D_lift, D_u w hg, pow_two, mul_assoc]
  · rw [p.dt_dx, p.extB ht, map_zero]
  · rw [← p.dx_da, p.extB ha, map_zero]

lemma inert_r : (g.inert p a S).r =
    p.lift (p.dx (p.dx g.wall.R)) * S.film.u ^ 2 +
    p.lift (p.dx g.wall.R) * p.D S.film (g.read p S).w +
    (g.ar p S - (g.force p a S).r) := by
  change p.D _ (p.D _ (p.lift g.wall.R + g.dr p S)) -
    g.r p S * S.film.v * S.film.v - (g.force p a S).r = _
  rw [D_add, D_add, DD_lift w hg hg.static.R hg.round.R, ar, sq S.film.v, mul_assoc]
  abel

lemma inert_z : (g.inert p a S).z =
    p.lift (p.dx (p.dx g.wall.Z)) * S.film.u ^ 2 +
    p.lift (p.dx g.wall.Z) * p.D S.film (g.read p S).w +
    (g.az p S - (g.force p a S).z) := by
  change p.D _ (p.D _ (p.lift g.wall.Z + g.dz p S)) - (g.force p a S).z = _
  rw [D_add, D_add, DD_lift w hg hg.static.Z hg.round.Z, az, add_sub_assoc]

omit w in
private lemma orthogonal :
    p.lift (p.dx g.wall.R) * p.lift (p.dx (p.dx g.wall.R)) +
      p.lift (p.dx g.wall.Z) * p.lift (p.dx (p.dx g.wall.Z)) = 0 := by
  have h := congrArg p.dx hg.metric
  rw [map_smul, p.dx_one, smul_eq_zero, or_iff_right hg.invsq,
    map_add, p.dx_pow, p.dx_pow] at h
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one] at h
  rw [mul_assoc, mul_assoc _ (p.dx g.wall.Z), ← mul_add,
    ← map_ofNat (algebraMap 𝓒 B) 2, ← Algebra.smul_def, smul_eq_zero,
    or_iff_right (by norm_num)] at h
  rw [← p.lift_mul, ← p.lift_mul, ← map_add, h, map_zero]

private lemma tangent :
    g.invsq • (p.lift (p.dx g.wall.R) * (g.inert p a S).r +
      p.lift (p.dx g.wall.Z) * (g.inert p a S).z) =
    p.D S.film (g.read p S).w +
    g.invsq • (p.lift (p.dx g.wall.R) * (g.ar p S - (g.force p a S).r) +
      p.lift (p.dx g.wall.Z) * (g.az p S - (g.force p a S).z)) := by
  have metric := congrArg p.lift hg.metric
  rw [map_smul, map_add, lift_pow, lift_pow, lift_one] at metric
  have id (x y b c u v r z : L) :
      x * (b * u + x * v + r) + y * (c * u + y * v + z) =
      (x * b + y * c) * u + (x ^ 2 + y ^ 2) * v + (x * r + y * z) := by ring
  rw [inert_r w hg, inert_z w hg, id, orthogonal hg, zero_mul, zero_add,
    smul_add, ← smul_mul_assoc, metric, one_mul]

lemma drive_w : (g.drive p a S F).w =
    g.kick p a S - g.conv p S (g.read p S).w := by
  have hr : p.dxL (p.r g.wall S.film.h) =
      p.lift (p.dx g.wall.R) + p.dxL (g.dr p S) :=
    (map_add p.dxL (p.lift _) _).trans (congrArg (· + _) (p.dxL_lift _))
  have hz : p.dxL (p.z g.wall S.film.h) =
      p.lift (p.dx g.wall.Z) + p.dxL (g.dz p S) :=
    (map_add p.dxL (p.lift _) _).trans (congrArg (· + _) (p.dxL_lift _))
  have id (d x y u v : L) : d + (x + u) + (y + v) = (x + y) + (d + u + v) := by abel
  change g.along p _ - g.invsq • g.push p a S p.dxL = _
  rw [push, hr, hz, add_mul, add_mul, id, smul_add, tangent w hg,
    D_eq (g := g) w, kick]
  simp only [smul_add]
  abel

end Expansion
end Reel

/-!
## Reconstruction

The state determines all layer variables, given the inner pressure. We
define explicit reconstruction by small-root formulas and q primitives.
These formulas serve as witnesses for the iteration estimates (`Built`);
they give exact vertical laws (`Ready`) provided the volume cubic targets
and thread tilt are small.

We also show local uniqueness in terms of just the vertical laws, spool,
and branches, which helps match the solver to an existing solution.
-/

namespace Reel
open Page

section Formulas

variable (g p)

/-- Inverse volume element at zero. -/
def b := g.ri * g.gi

/-- Quadratic and cubic coefficients of normalized volume. -/
def Q := g.b * g.wall.q p.dx
def C := g.b * g.wall.c p.dx

structure Shape : Prop extends g.Level p where
  Q : ‖g.Q p‖ ≤ 1
  C : ‖g.C p‖ ≤ 1
  lQ : ‖p.lift (g.Q p)‖ ≤ 1
  lC : ‖p.lift (g.C p)‖ ≤ 1

def lower (f : B) := Cub.root f (-g.Q p) (-g.C p)

def lowerL (f : L) := Cub.root f (-p.lift (g.Q p)) (-p.lift (g.C p))

/-- Normalized Jacobian minus one. -/
def delta (h : L) := 2 * p.lift (g.Q p) * h + 3 * p.lift (g.C p) * h ^ 2

/-- Inverse Jacobian. -/
def jacInv (h : L) := p.lift g.b * Ring.inverse (1 + g.delta p h)

/-- Source in the pressure primitive. -/
def source (a : L) (S : Story B L) :=
  -S.film.m * (p.wall g.wall).normal (g.inert p a S) * g.jacInv p S.film.h

/-- Normalized thread length squared. -/
def tilt (S : Story B L) :=
  p.lift g.ri ^ 2 * (p.tangent g.wall S.film.h S.thread).square

variable (a : L) (pressure : B → B) (x : Spool B L)

/-- Height arguments. -/
def baseIn := g.gi * x.H
def baseOut := g.baseIn x + g.b * p.total x.m
def baseLayer := p.lift (g.baseIn x) + p.lift g.b * p.mount x.m

structure Small : Prop where
  inner : ‖g.baseIn x‖ < 1
  outer : ‖g.baseOut p x‖ < 1
  layer : ‖g.baseLayer p x‖ < 1

/-- Prescription of all story variables, in evaluation order. -/
structure Built (S : Story B L) : Prop where
  u : S.film.u = x.w + g.free
  v : S.film.v = p.lift g.ri ^ 2 * x.ell
  w : S.film.w = 0
  m : S.film.m = x.m
  wx : S.thread.wx = x.X
  wa : S.thread.wa = x.A + 1
  wq : S.thread.wq = 0
  inner : S.inner.h = g.lower p (g.baseIn x)
  outer : S.outer.h = g.lower p (g.baseOut p x)
  h : S.film.h = g.lowerL p (g.baseLayer p x)
  k : S.thread.k = p.lift g.ri * Cub.sqrt (Ring.inverse (g.tilt p S))
  pi : S.inner.p = pressure S.inner.h
  po : S.outer.p = S.inner.p + p.total (g.source p a S)
  press : S.film.p = p.lift S.inner.p + p.mount (g.source p a S)

private lemma exists_built : ∃ S, g.Built p a pressure x S := by
  let hi := g.lower p (g.baseIn x)
  let ho := g.lower p (g.baseOut p x)
  let h := g.lowerL p (g.baseLayer p x)
  let pi := pressure hi
  let S (k q : L) (po : B) : Story B L :=
    .mk (.mk (x.w + g.free) (p.lift g.ri ^ 2 * x.ell) 0 x.m h q)
      (.mk x.X (x.A + 1) 0 k) (.mk hi pi) (.mk ho po)
  let k := p.lift g.ri * Cub.sqrt (Ring.inverse (g.tilt p (S 0 0 0)))
  let source := g.source p a (S k 0 0)
  exact ⟨S k (p.lift pi + p.mount source) (pi + p.total source),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reconstruct a story. -/
@[no_expose] def recover : Story B L := (exists_built g p a pressure x).choose

lemma built : g.Built p a pressure x (g.recover p a pressure x) :=
  (exists_built g p a pressure x).choose_spec

end Formulas

section Geometry

lemma b_mul_R (hg : g.Level p) : g.b * g.wall.R = g.gi := by
  rw [mul_comm, b, ← mul_assoc, hg.ri, one_mul]

lemma b_mul_jac (hg : g.Level p) : g.b * g.wall.jac p.dx 0 = 1 := by
  rw [Wall.jac, Wall.r, zero_mul, add_zero, ← mul_assoc, b_mul_R hg, mul_comm, hg.gi]

lemma lower_ok [CompleteSpace B] [IsUltrametricDist B]
    (hg : g.Shape p) {f : B} (hf : ‖g.b * f‖ < 1) :
    ‖g.lower p (g.b * f)‖ < 1 ∧
      g.wall.area p.dx (g.lower p (g.b * f)) = f :=
  ⟨(Wall.norm_lower (w := g.wall) (dx := p.dx) hg.Q hg.C hf).trans_lt hf,
    Wall.area_lower hg.Q hg.C hf (b_mul_jac hg.toLevel)⟩

lemma delta_small [IsUltrametricDist L] (hg : g.Shape p) {h : L}
    (hh : ‖h‖ < 1) : ‖g.delta p h‖ < 1 := by
  exact Page.delta_small hg.lQ hg.lC hh

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

lemma R_mul (hg : g.Level p) : g.R p * p.lift g.ri = 1 := by
  rw [R, ← lift_mul, hg.ri, lift_one]

/-- Tilt deviation expansion: not estimating the whole angular component
as small but estimating its deviation from the rail radius. -/
lemma tilt_sub (hg : g.Level p) (S : Story B L) :
    let v := p.tangent g.wall S.film.h S.thread
    g.tilt p S - 1 =
      p.lift g.ri ^ 2 * (v.r ^ 2 + v.z ^ 2 + (v.a + g.R p) * (v.a - g.R p)) := by
  intro v
  rw [← sq_sub_sq, ← add_sub_assoc, mul_sub, ← mul_pow, mul_comm _ (g.R p), R_mul hg, one_pow]
  rfl

lemma b_mul_jacL (hg : g.Level p) : p.lift g.b * (p.wall g.wall).jac p.dxL 0 = 1 := by
  rw [← lift_jac_zero, ← lift_mul, b_mul_jac hg, lift_one]

lemma Shape.localize (hg : g.Shape p) : p.Shape s g.wall g.b :=
  shape_of_norm (.of_eq (b_mul_jac hg.toLevel)) hg.Q hg.C

lemma delta_eq (hg : g.Level p) (h : L) :
    (p.wall g.wall).jac p.dxL h * p.lift g.b = 1 + g.delta p h := by
  rw [mul_comm, Wall.jac_quad, mul_add, mul_add, b_mul_jacL hg, delta, Q, C,
    lift_mul, lift_mul, lift_q, lift_c]
  ring

variable [CompleteSpace L] [IsUltrametricDist L]

lemma jac_mul_jacInv (hg : g.Shape p) {h : L} (hh : ‖h‖ < 1) :
    (p.wall g.wall).jac p.dxL h * g.jacInv p h = 1 := by
  rw [jacInv, ← mul_assoc, delta_eq hg.toLevel]
  refine Ring.mul_inverse_cancel _ (near_unit ?_)
  rw [add_sub_cancel_left]
  exact delta_small hg hh

lemma lowerL_ok (hg : g.Shape p) {f : L} (hf : ‖p.lift g.b * f‖ < 1) :
    ‖g.lowerL p (p.lift g.b * f)‖ < 1 ∧
      (p.wall g.wall).area p.dxL (g.lowerL p (p.lift g.b * f)) = f := by
  have q := hg.lQ
  have c := hg.lC
  unfold lowerL
  simp only [Q, C, lift_mul, lift_q, lift_c] at q c ⊢
  exact ⟨(Wall.norm_lower q c hf).trans_lt hf, Wall.area_lower q c hf (b_mul_jacL hg.toLevel)⟩

end Geometry

variable {a a' : L} {S S' : Story B L} {pressure : B → B} {x : Spool B L}
variable [TopologicalSpace T] [NormedAlgebra 𝓒 E]

section Primitive

lemma Branch.short [p.Sound] (h : g.Branch p s S) :
    p.Short s S.inner.h S.film.h S.outer.h :=
  short_of_norm (h.base .inner) h.layer (h.base .outer)

variable [p.Stack]

lemma Ready.rises (h : g.Ready p a s S) (hs : s ⊆ p.dom) :
    p.Rises s (g.wall.area p.dx S.inner.h) ((p.wall g.wall).area p.dxL S.film.h)
      (g.wall.area p.dx S.outer.h) S.film.m :=
  h.height.volume hs h.vol

variable [IsUltrametricDist E] [IsUltrametricDist L] [CompleteSpace L]

private lemma pressure_iff (hg : g.Shape p) (hs : s ⊆ p.dom) (hb : ‖S.film.h‖ < 1)
    (hv : p.Layer s ((p.wall g.wall).jac p.dxL S.film.h * p.dq S.film.h)
      (p.pitch * S.film.m)) :
    (p.Joins s S.inner.p S.film.p S.outer.p ∧ p.Layer s (g.push p a S p.dq) 0) ↔
    p.Rises s S.inner.p S.film.p S.outer.p (g.source p a S) :=
  Page.pressure hs hg.localize (fun _ _ _ _ _ _ _ _ => (p.norm_lev_le ..).trans_lt hb) hv
    (.of_eq (by rw [source, mul_left_comm, jac_mul_jacInv hg hb, mul_one]))

lemma Ready.rises_pressure (h : g.Ready p a s S) (hg : g.Shape p)
    (hs : s ⊆ p.dom) (hb : ‖S.film.h‖ < 1) :
    p.Rises s S.inner.p S.film.p S.outer.p (g.source p a S) :=
  (pressure_iff hg hs hb h.vol).mp ⟨h.pressure, h.strip⟩

end Primitive

section Built

variable (h : g.Built p a pressure x S) (hg : g.Shape p)

include h

section
variable [p.Sound]

lemma Built.Rk (hg : g.Level p) :
    g.R p * S.thread.k = Cub.sqrt (Ring.inverse (g.tilt p S)) := by
  rw [h.k, ← mul_assoc, R_mul hg, one_mul]

private lemma thread_ok [NormOneClass L] [CompleteSpace L] [IsUltrametricDist L]
    (hg : g.Level p) (hk : ‖g.tilt p S - 1‖ < 1) :
    ‖g.R p * S.thread.k - 1‖ < 1 ∧
      (p.tangent g.wall S.film.h S.thread).square * S.thread.k ^ 2 = 1 := by
  have hi := (norm_inverse_sub_one_le hk).trans_lt hk
  refine ⟨by rw [h.Rk hg]; exact (Cub.norm_sqrt_sub_one hi).trans_lt hi, ?_⟩
  rw [h.k, mul_pow, Cub.sq_sqrt hi, ← mul_assoc, mul_comm _ (p.lift g.ri ^ 2)]
  exact Ring.mul_inverse_cancel _ (near_unit hk)

private lemma read_ok (hg : g.Level p) (hi : g.wall.area p.dx S.inner.h = g.wall.R * x.H) :
    g.read p S = x := by
  unfold read
  rw [hi, h.u, h.v, h.m, h.wx, h.wa, add_sub_cancel_right, add_sub_cancel_right,
    ← mul_assoc, mul_comm g.ri, hg.ri, one_mul, ← mul_assoc,
    ← mul_pow, R_mul hg, one_pow, one_mul]

end

variable [IsUltrametricDist B] [CompleteSpace B]
  [IsUltrametricDist L] [CompleteSpace L] [NormOneClass L]
  [p.Stack] [IsUltrametricDist E]

include hg

/-- Correctness of reconstruction. -/
theorem Built.valid (hx : g.Small p x) (hk : ‖g.tilt p S - 1‖ < 1) :
    g.Ready p a p.dom S ∧ g.Branch p p.dom S ∧ g.read p S = x := by
  let z := g.wall.R * x.H
  have ei : g.baseIn x = g.b * z := by rw [baseIn, ← b_mul_R hg.toLevel, mul_assoc]
  have eo : g.baseOut p x = g.b * (z + p.total x.m) := by rw [baseOut, ei, mul_add]
  have el : g.baseLayer p x = p.lift g.b * (p.lift z + p.mount x.m) := by
    rw [baseLayer, ei, mul_add, lift_mul]
  have hi : ‖S.inner.h‖ < 1 ∧ g.wall.area p.dx S.inner.h = z := by
    rw [h.inner, ei]
    exact lower_ok hg (ei ▸ hx.inner)
  have ho : ‖S.outer.h‖ < 1 ∧ g.wall.area p.dx S.outer.h = z + p.total x.m := by
    rw [h.outer, eo]
    exact lower_ok hg (eo ▸ hx.outer)
  have hl : ‖S.film.h‖ < 1 ∧ (p.wall g.wall).area p.dxL S.film.h =
      p.lift z + p.mount x.m := by
    rw [h.h, el]
    exact lowerL_ok hg (el ▸ hx.layer)
  obtain ⟨tk, tn⟩ := thread_ok h hg.toLevel hk
  have hb : g.Branch p p.dom S :=
    ⟨fun | .inner => hi.1 | .outer => ho.1, hl.1,
      fun _ _ _ _ _ _ _ _ => (p.norm_lev_le ..).trans_lt tk⟩
  obtain ⟨height, vol⟩ := (volume (m := S.film.m) Set.Subset.rfl hg.localize hb.short).mpr (by
    rw [hi.2, ho.2, hl.2, h.m]
    exact ⟨.refl, .refl⟩)
  obtain ⟨press, strip⟩ := (pressure_iff hg Set.Subset.rfl hb.layer vol).mpr
    ⟨.of_eq h.press, .of_eq h.po⟩
  exact ⟨⟨.of_eq h.w, .of_eq h.wq, height, press, vol, strip, .of_eq tn⟩,
    hb, read_ok h hg.toLevel hi.2⟩

end Built

section Uniqueness

lemma read_ell [p.Sound] (hg : g.Level p) (S : Story B L) :
    p.lift g.ri ^ 2 * (g.read p S).ell = S.film.v := by
  change _ * (g.R p ^ 2 * _) = _
  rw [← mul_assoc, ← mul_pow, mul_comm (p.lift g.ri), R_mul hg, one_pow, one_mul]

variable [IsUltrametricDist E] [CompleteSpace E] [NormOneClass E]

private lemma k_unique {k k' r t : E} (h : t * k ^ 2 = 1) (h' : t * k' ^ 2 = 1)
    (hr : ‖r * k - 1‖ < 1) (hr' : ‖r * k' - 1‖ < 1) : k = k' := by
  have eq : k ^ 2 = k' ^ 2 :=
    left_inv_eq_right_inv ((mul_comm ..).trans h) h'
  have u : IsUnit r := (IsUnit.mul_iff.mp (near_unit hr)).1
  apply u.mul_left_cancel
  refine sub_left_inj.mp (Cub.sq_inj hr hr' ?_)
  rw [add_sub_cancel, add_sub_cancel, mul_pow, mul_pow, eq]

omit [TopologicalSpace T] in
private lemma k_layer {k k' r t : L} (h : p.Layer s (t * k ^ 2) 1)
    (h' : p.Layer s (t * k' ^ 2) 1)
    (hr : ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      ‖p.lev x b i y q (r * k - 1)‖ < 1)
    (hr' : ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      ‖p.lev x b i y q (r * k' - 1)‖ < 1) :
    p.Layer s k k' := by
  simp only [Layer, map_sub, map_mul, map_pow, map_one] at *
  intro x hx b i y hy q hq
  exact k_unique (h x hx b i y hy q hq) (h' x hx b i y hy q hq)
    (hr x hx b i y hy q hq) (hr' x hx b i y hy q hq)

variable [p.Stack]

/-- Local uniqueness given the same spool and vertical laws. Inner
pressure agreement may use the fact that the heights coincide. -/
theorem unique (hg : g.Shape p) (hs : p.Patch s)
    (h : g.Ready p a s S) (h' : g.Ready p a' s S')
    (hb : g.Branch p s S) (hb' : g.Branch p s S')
    (ha : p.Layer s a a')
    (hx : p.SpoolEq s (g.read p S) (g.read p S'))
    (hp : p.Base s S.inner.h S'.inner.h → p.Base s S.inner.p S'.inner.p) :
    p.StoryEq s S S' := by
  have hm : p.Layer s S.film.m S'.film.m := hx.m
  obtain ⟨y, o⟩ := h.rises hs.sub
  obtain ⟨y', o'⟩ := h'.rises hs.sub
  have a0 : p.Base s (g.wall.area p.dx S.inner.h) (g.wall.area p.dx S'.inner.h) :=
    (cancel_base_left hg.ri).mp hx.H
  have shi : p.Shape s g.wall g.b := hg.localize
  have hi := shi.area_inj hb.short.inner hb'.short.inner a0
  have hl := shi.area_layer_inj hs.sub hb.short.layer hb'.short.layer
    ((y.trans ((a0.lift hs.sub).add (hm.mount hs.sub))).trans y'.symm)
  have ho := shi.area_inj hb.short.outer hb'.short.outer
    ((o.trans (a0.add (hm.total hs.sub))).trans o'.symm)

  have hu : p.Layer s S.film.u S'.film.u :=
    (((hx.w.add (Layer.refl (f := g.free))).left (sub_add_cancel ..)).right (sub_add_cancel ..))
  have hv : p.Layer s S.film.v S'.film.v := by
    rw [← read_ell hg.toLevel, ← read_ell hg.toLevel]
    exact Layer.refl.mul hx.ell
  have hw := h.w.trans h'.w.symm

  have t : p.ThreadEq s S.thread S'.thread := by
    have ang : p.Layer s S.thread.wa S'.thread.wa :=
      ((hx.A.add (Layer.refl (f := 1))).left (sub_add_cancel ..)).right (sub_add_cancel ..)
    have wq := h.wq.trans h'.wq.symm
    have tt : p.Layer s (p.tangent g.wall S.film.h S.thread).square
        (p.tangent g.wall S'.film.h S'.thread).square :=
      (tangent_congr hs .refl hl hx.X ang wq).square
    exact ⟨hx.X, ang, wq, k_layer h.norm ((tt.mul .refl).trans h'.norm) hb.k hb'.k⟩

  have force : p.TripLEq s (g.inert p a S) (g.inert p a' S') :=
    (accel_congr hs .refl hu hv hw hl).sub (tension_congr hs .refl ha hl t)
  have strip : p.Layer s (p.dq S.film.p) (p.dq S'.film.p) := by
    refine ((p.pressure_strip g.wall S.film.h _ _).mp h.strip).trans (Layer.trans ?_
      ((p.pressure_strip g.wall S'.film.h _ _).mp h'.strip).symm)
    exact (hl.dq hs.sub).mul ((Layer.refl.mul force.r).add (Layer.refl.mul force.z)).neg
  obtain ⟨pl, po⟩ := (h.pressure.congr (hp hi) .refl .refl).unique hs.sub h'.pressure strip
  exact ⟨⟨hu, hv, hw, hm, hl, pl⟩, t, ⟨hi, hp hi⟩, ho, po⟩

end Uniqueness
end Reel

/-!
## Jump updates

As in Paper II A14.4 we describe jumps on the stationary reference
column. For slow lanes we compute:

* prescribed inner pressure (used directly in reconstruction);
* prescribed rate of the inner rim volume;
* required potential jump rate and reference flux jump — the condition
  needed to satisfy the laws at the outer rim.

All algebra over patches of the page; no indivisible assumption about
which parts of the vacuum computation are local.
-/

namespace Reel
open Page

variable {Y : Type} [NormedCommRing Y] [NormedAlgebra 𝓒 Y]
    {c : Column T B Y E}

section
variable (g p c)

/-- Pressure on graph, for harmonic potential. -/
def pressure (v : Air Y) (h : B) := c.b g.wall h v.v - p.dt (c.tr v.φ)

/-- Flux through graph. -/
def flux (v : Air Y) (h : B) :=
  c.N g.wall v.v - p.dx (c.K g.wall h v.v) - p.da (c.G g.wall h v.v)

/-- Rim laws phrased using reference quantities ("anchored"). -/
structure Anchor (s : Set T) (r : Rim B) (v : Air Y) : Prop where
  pressure : p.Base s r.p (g.pressure p c v r.h)
  flux : p.Base s (p.dt (g.wall.area p.dx r.h)) (g.flux p c v r.h)

variable (S : Story B L) (w : Side → Air Y)

/-- Jump rate for potential. -/
def jRate :=
  c.b g.wall S.outer.h (w .outer).v - c.b g.wall S.inner.h (w .inner).v -
    (S.outer.p - S.inner.p)

/-- The two components for the flux jump. -/
def d0 :=
  p.dt (p.total S.film.m) +
    p.da (c.G g.wall S.outer.h (w .outer).v - c.G g.wall S.inner.h (w .inner).v)

def d1 :=
  g.ri * (c.K g.wall S.outer.h (w .outer).v - c.K g.wall S.inner.h (w .inner).v)

def d :=
  g.d0 p c S w + p.dx (g.wall.R * g.d1 c S w)

end

variable {S : Story B L} {w : Side → Air Y}

omit [Scale] in
private lemma shift {A : Type} [AddCommGroup A] {b b' f f' j j' : A} (h : f = b - j) :
    f' = b' - j' ↔ j' - j = b' - b - (f' - f) := by
  subst f
  constructor
  · rintro rfl
    abel
  · intro h
    rw [sub_eq_iff_eq_add.mp h]
    abel

lemma pressure_outer_iff (hi : p.Base s S.inner.p (g.pressure p c (w .inner) S.inner.h)) :
    p.Base s S.outer.p (g.pressure p c (w .outer) S.outer.h) ↔
      p.Base s (p.dt (c.tr (w .outer).φ - c.tr (w .inner).φ)) (g.jRate c S w) := by
  simp only [Base, pressure, map_sub, jRate] at hi ⊢
  exact forall_congr' fun x => forall_congr' fun hx => shift (hi x hx)

omit [Scale] in
private lemma shift_flux {A : Type} [AddCommGroup A] {n n' x x' y y' f f' t : A}
    (h : f = n - x - y) (e : f' = f + t) :
    f' = n' - x' - y' ↔ n' - n = t + (y' - y) + (x' - x) := by
  rw [e, h, eq_sub_iff_add_eq, eq_sub_iff_add_eq, sub_eq_iff_eq_add]
  have id : n - x - y + t + y' + x' = t + (y' - y) + (x' - x) + n := by abel
  rw [id, eq_comm]

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

lemma flux_outer_iff (hg : g.Level p) (hs : p.Patch s)
    (hv : p.Base s (g.wall.area p.dx S.outer.h)
      (g.wall.area p.dx S.inner.h + p.total S.film.m))
    (hi : p.Base s (p.dt (g.wall.area p.dx S.inner.h)) (g.flux p c (w .inner) S.inner.h)) :
    p.Base s (p.dt (g.wall.area p.dx S.outer.h)) (g.flux p c (w .outer) S.outer.h) ↔
      p.Base s (c.N g.wall (w .outer).v - c.N g.wall (w .inner).v) (g.d p c S w) := by
  have e := hv.dt hs
  rw [d, d1, ← mul_assoc, hg.ri, one_mul]
  simp only [Base, flux, d0, map_sub, map_add] at hi e ⊢
  exact forall_congr' fun x => forall_congr' fun hx => shift_flux (hi x hx) (e x hx)

/-- Outer rim law as a jump condition.
Volume hypothesis follows e.g. from `Ready.rises`. -/
lemma outer_iff (hg : g.Level p) (hs : p.Patch s)
    (hv : p.Base s (g.wall.area p.dx S.outer.h)
      (g.wall.area p.dx S.inner.h + p.total S.film.m))
    (hi : g.Anchor p c s S.inner (w .inner)) :
    g.Anchor p c s S.outer (w .outer) ↔
      p.Base s (p.dt (c.tr (w .outer).φ - c.tr (w .inner).φ)) (g.jRate c S w) ∧
      p.Base s (c.N g.wall (w .outer).v - c.N g.wall (w .inner).v) (g.d p c S w) := by
  rw [← pressure_outer_iff hi.pressure, ← flux_outer_iff hg hs hv hi.flux]
  exact ⟨fun h => ⟨h.pressure, h.flux⟩, fun h => ⟨h.1, h.2⟩⟩

variable [CompleteSpace B] [c.toTube.Sound] [c.Sound] [c.Works p]

/-- Anchored equations give the rim laws. -/
theorem anchor_iff (hg : g.Level p) (hs : p.Patch s)
    {r : Rim B} (hr : ‖r.h‖ < Column.reach)
    {v : Air Y} (hv : c.Vacuum s g.wall v) :
    g.Anchor p c s r v ↔ c.Traces p s g.wall r v := by
  have hw := hg.static.mono hs.sub
  have k : p.Base s (p.kin g.wall r.h (v.v.via (c.eval r.h)))
      (g.flux p c v r.h - p.dt (g.wall.area p.dx r.h)) :=
    (hw.kin hs _ _).trans ((hv.flux hs.sub hr).sub .refl)
  have b : p.Base s (p.bern g.wall r.h (c.eval r.h v.φ) (v.v.via (c.eval r.h)))
      (g.pressure p c v r.h) := by
    have e := (hv.potential hs.sub hr).dt hs
    have en : c.eval r.h ((c.wall g.wall).normal v.v) = g.wall.normal (v.v.via (c.eval r.h)) :=
      (c.graph p hr).normal g.wall v.v
    rw [map_add, (c.pair_dt p).prim hr, en] at e
    refine (((e.neg.add (Base.refl.mul (hw.dt_r _))).add
      (Base.refl.mul (hw.dt_z _))).sub .refl).right ?_
    unfold pressure Column.b Wall.normal
    ring
  exact ⟨fun h => ⟨h.pressure.trans b.symm, k.trans (Base.sub_zero.mpr h.flux.symm)⟩,
    fun h => ⟨h.pressure.trans b, (Base.sub_zero.mp (k.symm.trans h.kin)).symm⟩⟩

end Reel
end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
