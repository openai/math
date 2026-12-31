module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.ExactPressureAndJumpEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum

/-! # Vacuum identities -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField FiberEquations
-- Consistent hypotheses on the setup simplify the chain of formulas.

/-!
## Vacuum potential terms

On a stationary rail, time derivatives at fixed height respect
gradient formulas. Project through the tube calculus to pressures
on a graph.
-/

section

variable [Scale] (s : Setup) [s.Rail]
  [tubeSound : s.c.toTube.Sound] [columnSound : s.c.Sound] [s.c.Works s.p]

namespace Setup

omit tubeSound in
lemma sky_right : s.sky.Right :=
  s.base_right.via s.c.lift s.c.lift_one s.c.lift_mul
    (s.c.D_lift (p := s.p) .time) (s.c.D_lift (p := s.p) .space)
    (s.c.D_lift (p := s.p) .angle) (s.c.D_mul .time) (s.c.D_mul .space)
    (s.c.D_mul .angle) (s.c.D_comm .time .space)

omit [s.Rail]  [s.c.Works s.p] tubeSound in
private lemma dt_H : s.sky.dt s.c.H = 0 := s.c.D_H .time

omit tubeSound in
lemma dt_er : s.sky.dt (s.sky.w.er s.sky.dx s.c.H) = 0 := by
  rw [Wall.er, map_add, s.sky_right.dt_mul, s.dt_H, s.sky_right.dt_dx, s.sky_right.dt_dx,
    s.sky_right.dt_R, s.sky_right.dt_nr]
  simp

omit tubeSound in
lemma dt_ez : s.sky.dt (s.sky.w.ez s.sky.dx s.c.H) = 0 := by
  rw [Wall.ez, map_add, s.sky_right.dt_mul, s.dt_H, s.sky_right.dt_dx, s.sky_right.dt_dx,
    s.sky_right.dt_Z, s.sky_right.dt_nz]
  simp

def Sees : Prop := ∀ {f g}, s.c.Over s.p.dom f g → f = g
abbrev Clear := s.c.Vacuum s.p.dom s.w

variable {s}

namespace Clear
variable {a : Air s.C} (h : s.Clear a) (e : s.Sees)
include h e

omit [s.Rail]   [s.c.Works s.p] tubeSound columnSound in
lemma dh : s.c.dh a.φ = s.sky.w.normal a.v := e h.gh

section

omit tubeSound

lemma dt_dh :
    s.c.dh (s.c.dt a.φ) = s.sky.w.normal (a.v.via s.c.dt) := by
  refine (s.c.D_dh .time _).symm.trans ?_
  change s.sky.dt _ = _
  rw [h.dh e, Wall.normal, map_add, s.sky_right.dt_mul, s.sky_right.dt_mul,
    s.sky_right.dt_nr, s.sky_right.dt_nz, zero_mul, zero_mul, zero_add, zero_add]
  rfl

lemma dt_dx :
    s.c.dx (s.c.dt a.φ) =
      (s.c.wall s.w).er s.c.dx s.c.H * s.c.dt a.v.r +
      (s.c.wall s.w).ez s.c.dx s.c.H * s.c.dt a.v.z := by
  refine (s.c.D_comm .space .time _).trans ?_
  have g : s.sky.dx a.φ = s.sky.w.er s.sky.dx s.c.H * a.v.r
    + s.sky.w.ez s.sky.dx s.c.H * a.v.z := e h.gx
  change s.sky.dt (s.sky.dx _) = _
  rw [g, map_add, s.sky_right.dt_mul, s.sky_right.dt_mul, s.dt_er, s.dt_ez, zero_mul, zero_mul,
    zero_add, zero_add]

lemma dt_da : s.c.da (s.c.dt a.φ) = (s.c.wall s.w).r s.c.H * s.c.dt a.v.a := by
  refine (s.c.D_comm .angle .time _).trans ?_
  have g : s.sky.da a.φ = s.sky.w.r s.c.H * a.v.a := e h.ga
  change s.sky.dt (s.sky.da _) = _
  rw [g, s.sky_right.dt_mul, s.sky_right.dt_r, s.dt_H, zero_mul, zero_mul, zero_add]

end

lemma dt_pressure {x : s.L} (hx : ‖x‖ < Column.reach) :
    s.p.Pressure s.p.dom s.w x
      ((a.v.via s.c.dt).via (s.c.evalL s.p x))
      (-(s.c.evalL s.p x (s.c.dt a.φ))) := by
  let d := s.c.layer s.p
  let y := d.eval x (s.c.dt a.φ)
  let v := (a.v.via s.c.dt).via (d.eval x)
  let nr := s.layer.w.normal v
  have g := s.c.graphL s.p hx
  have n : d.eval x (d.dh (s.c.dt a.φ)) = nr :=
    (congrArg (d.eval x) (h.dt_dh e)).trans (g.normal ..)
  constructor
  · apply Page.Layer.of_eq
    have dy : s.layer.dx y = (s.layer.w.er s.layer.dx x * v.r +
        s.layer.w.ez s.layer.dx x * v.z) + s.layer.dx x * nr := by
      refine (g.x.eval hx _).trans (congrArg₂ (· + ·) ?_ (congrArg (_ * ·) n))
      rw [h.dt_dx e, map_add, (s.c.layer _).eval_mul hx, (s.c.layer _).eval_mul hx, g.er, g.ez]
      rfl
    change s.layer.dx (-y) + s.layer.dx (s.layer.w.r x) * v.r +
      s.layer.dx (s.layer.w.z x) * v.z = _
    rw [map_neg, dy, s.layer_right.dx_r, s.layer_right.dx_z]
    simp only [nr, Wall.normal]; ring
  · apply Page.Layer.of_eq
    have dy : s.layer.da y = s.layer.w.r x * v.a + s.layer.da x * nr := by
      refine (g.a.eval hx _).trans (congrArg₂ (· + ·) ?_ (congrArg (_ * ·) n))
      rw [h.dt_da e, (s.c.layer _).eval_mul hx, g.radius]
      rfl
    change s.layer.da (-y) + s.layer.da (s.layer.w.r x) * v.r +
      s.layer.da (s.layer.w.z x) * v.z + s.layer.w.r x * v.a = _
    rw [map_neg, dy, s.layer_right.da_r, s.layer_right.da_z]
    simp only [nr, Wall.normal]; ring
  · apply Page.Layer.of_eq
    have dy : s.p.dq y = s.p.dq x * nr := by
      refine ((s.c.pairQ s.p).eval hx _).trans ?_
      change d.eval x 0 + s.p.dq x * d.eval x (d.dh _) = _
      rw [map_zero, n, zero_add]
    change s.p.dq (-y) + s.p.dq (s.p.r s.w x) * v.r + s.p.dq (s.p.z s.w x) * v.z = _
    rw [map_neg, dy, Page.dq_r, Page.dq_z]
    change -(s.p.dq x * nr) + (s.p.dq x * s.layer.w.nr) * v.r +
      (s.p.dq x * s.layer.w.nz) * v.z = _
    simp only [nr, Wall.normal]; ring

omit h e [s.Rail] tubeSound columnSound in
private lemma ref_t (a : Air s.C) : s.p.dt (s.c.tr a.φ) = s.c.tr (s.c.dt a.φ) :=
  (s.c.tr_D (p := s.p) .time _).symm

lemma leadX :
    s.p.dx (s.p.dt (s.c.tr a.φ)) = s.base.tan ((a.v.via s.c.dt).via s.c.tr) := by
  rw [ref_t]; refine (s.c.tr_D (p := s.p) .space _).symm.trans ?_
  change s.c.tr (s.c.dx _) = _
  rw [h.dt_dx e, map_add, s.c.tr_mul, s.c.tr_mul]
  rw [s.c.tr_er s.p, s.c.tr_ez s.p]
  rfl

lemma leadA :
    s.base.da' (s.p.dt (s.c.tr a.φ)) = s.c.tr (s.c.dt a.v.a) := by
  rw [ref_t, Sheet.da']
  have u : s.base.da (s.c.tr (s.c.dt a.φ)) = s.c.tr (s.c.da (s.c.dt a.φ)) :=
    (s.c.tr_D (p := s.p) .angle _).symm
  rw [u, h.dt_da e, s.c.tr_mul, s.c.tr_radius]
  exact s.base_right.ri_R _

lemma slip {x : s.B} (hx : ‖x‖ < Column.reach) :
    s.c.eval x (s.c.dt a.φ) =
      s.p.dt (s.c.tr a.φ) + s.c.prim x (s.sky.w.normal (a.v.via s.c.dt)) := by
  rw [s.c.eval_eq hx, h.dt_dh e, ref_t]

end Clear
end Setup

namespace Scene
variable {s} (z : Scene s)

omit [s.Rail]   [s.c.Works s.p] tubeSound columnSound in
lemma Small.height {z : Scene s} (hz : z.Small) (i) : ‖z.height i‖ < Column.reach :=
  match i with
  | .inner => hz.hi
  | .outer => hz.ho

lemma bern (hz : z.Small) (e : s.Sees) (ha : ∀ i, s.Clear (z.air i))
    (hv : s.Clear z.inc) (i) :
    z.pEdge i = s.p.bern s.w (z.height i) (s.c.eval (z.height i) (z.full i).φ) (z.edge i) := by
  let x := z.height i
  let f := (z.full i).φ
  have hx : ‖x‖ < Column.reach := hz.height _

  have c : s.Clear (z.full i) := Column.Vacuum.add (ha i) hv
  have n : s.c.eval x (s.c.dh f) = s.base.w.normal (z.edge i) :=
    (congrArg (s.c.eval x) (c.dh e)).trans ((s.c.graph s.p hx).normal ..)
  have eq : f = (z.air i).φ + z.inc.φ := rfl
  rw [Page.bern, (s.c.pair_dt s.p).eval (hz.height i)]
  change z.slip i - s.p.dt (s.c.tr (z.air i).φ) - s.c.eval x (s.c.dt z.inc.φ) =
    -(s.c.eval x (s.c.dt f) + s.base.dt x * s.c.eval x (s.c.dh f)) +
    (z.edge i).r * s.base.dt (s.base.w.r x) +
    (z.edge i).z * s.base.dt (s.base.w.z x) - _
  rw [n, Wall.normal, s.base_right.dt_r, s.base_right.dt_z,
    eq, map_add, map_add, (ha i).slip e hx]
  unfold slip x
  ring

end Scene

end

/-!
## Cancelling incident from flux

For each vacuum field, flux at any interface equals flux on the
reference sheet minus current divergence. Here written in normalized
form (densities divided by R). For incident apply this formula along
the full stack; differences of current coincide with mounts.
-/

section

variable [Scale]

namespace Sheet
variable {A : Space} (s : Sheet A)

lemma add_div (x y z t) : s.div (x + y) (z + t) = s.div x z + s.div y t := by
  simp only [div, da', map_add, mul_add]
  abel

lemma sub_div (x y z t) : s.div (x - y) (z - t) = s.div x z - s.div y t := by
  simp only [div, da', map_sub, mul_sub]
  abel

variable {s}

lemma Right.fx (h : s.Right) (x v) :
    s.fx x v = s.ri * s.w.fluxX x v := by rw [Sheet.fx, h.c_eq, mul_assoc, Wall.fluxX]

end Sheet

variable (s : Setup) [s.Rail] [tubeSound : s.c.toTube.Sound] [columnSound : s.c.Sound] [s.c.Works s.p]

namespace Setup

omit [s.c.Works s.p] tubeSound columnSound in
lemma lift_div (x a) :
    s.layer.div (s.p.lift x) (s.p.lift a) = s.p.lift (s.base.div x a) := by
  rw [s.layer_right.div_eq, s.base_right.div_eq]
  simp only [Page.lift_mul, map_add, ← Page.dxL_lift, ← Page.daL_lift]
  rfl

def fx (a : Air s.C) := s.sky.fx s.c.H a.v
def fa (a : Air s.C) := s.sky.fa s.c.H a.v
def n (a : Air s.C) := s.ri * s.c.N s.w a.v

lemma evalL_fx {x} (hx : ‖x‖ < Column.reach) (a) :
    s.c.evalL s.p x (s.fx a) = s.layer.fx x (a.v.via (s.c.evalL s.p x)) := by
  rw [fx, s.sky_right.fx, s.layer_right.fx]
  change (s.c.layer s.p).eval x (s.c.lift s.ri * s.c.fluxX s.w a.v) = _
  rw [(s.c.layer s.p).eval_mul hx, (s.c.graphL s.p hx).lift, (s.c.graphL s.p hx).fluxX]
  rfl

lemma evalL_fa {x} (hx : ‖x‖ < Column.reach) (a) :
    s.c.evalL s.p x (s.fa a) = s.layer.fa x (a.v.via (s.c.evalL s.p x)) :=
  (s.c.graphL s.p hx).fluxA ..

omit tubeSound in
private lemma raw_x (a) : s.c.fluxX s.w (Air.v a) = s.c.lift s.w.R * s.fx a := by
  rw [fx, s.sky_right.fx]
  exact (s.sky_right.R_ri _).symm

def remB (x : s.B) (a : Air s.C) :=
  s.base.flux x (a.v.via (s.c.eval x))

def remL (x : s.L) (a : Air s.C) :=
  s.layer.flux x (a.v.via (s.c.evalL s.p x))

namespace Clear
variable {s} {a : Air s.C} (h : s.Clear a)
include h

lemma fluxB {x} (hx : ‖x‖ < Column.reach) :
    s.remB x a = s.n a - s.base.div (s.c.prim x (s.fx a)) (s.c.prim x (s.fa a)) := by
  have g := s.p.extB (Column.Vacuum.flux h Set.Subset.rfl hx)
  rw [Column.K, s.raw_x, s.c.prim_const_mul hx (s.c.dh_lift _), s.c.tr_lift] at g
  rw [remB, s.base_right.flux_eq, s.base_right.div_eq]
  refine (congrArg (s.base.ri * ·) g).trans ?_
  rw [← sub_add_eq_sub_sub, mul_sub]
  rfl

lemma fluxL {x} (hx : ‖x‖ < Column.reach) :
    s.remL x a = s.p.lift (s.n a) -
      s.layer.div (s.c.primL s.p x (s.fx a)) (s.c.primL s.p x (s.fa a)) := by
  have g := s.p.extL (Column.Vacuum.fluxL h Set.Subset.rfl hx)
  rw [s.raw_x, Column.primL, (s.c.layer _).prim_const_mul hx (s.c.dh_lift _),
    Column.layer_tr, s.c.tr_lift] at g
  rw [remL, s.layer_right.flux_eq, s.layer_right.div_eq, n, Page.lift_mul]
  refine (congrArg (s.layer.ri * ·) g).trans ?_
  rw [← sub_add_eq_sub_sub, mul_sub]
  rfl

end Clear
end Setup

namespace Scene

variable {s} (z : Scene s)

omit columnSound in
lemma rise (hs : z.Small) (hv : z.Vol) (f) :
    s.c.primL s.p z.h f =
      s.p.lift (s.c.prim z.hi f) + s.p.mount (z.m * (s.layer.inv z.h * s.c.evalL s.p z.h f)) ∧
    s.c.prim z.ho f =
      s.c.prim z.hi f + s.p.total (z.m * (s.layer.inv z.h * s.c.evalL s.p z.h f)) := by
  have e : s.p.dq z.h = s.p.pitch * z.m * s.layer.inv z.h := by
    rw [← z.vol_scaled hv, mul_right_comm, hs.uh.sig_inv, one_mul]
  have d : s.p.dq (s.c.primL s.p z.h f) =
      s.p.pitch * (z.m * (s.layer.inv z.h * s.c.evalL s.p z.h f)) := by
    rw [Column.primL, (s.c.pairQ s.p).prim hs.h, zero_apply,
      map_zero, zero_add, e, mul_assoc, mul_assoc]
  have k := (s.c.joins_prim Set.Subset.rfl hv.height hs.hi hs.h hs.ho f).rises
    Set.Subset.rfl (Page.Layer.of_eq d)
  exact ⟨s.p.extL k.1, s.p.extB k.2⟩

def fluxX := z.m * s.layer.vx z.h (z.inc.v.via (s.c.evalL s.p z.h))
def fluxA := z.m * s.layer.va z.h (z.inc.v.via (s.c.evalL s.p z.h))

lemma pass (hs : z.Small) (hv : z.Vol) (hi : s.Clear z.inc) :
    s.remL z.h z.inc = s.p.lift (s.remB z.hi z.inc) -
      s.layer.div (s.p.mount z.fluxX) (s.p.mount z.fluxA) ∧
    s.remB z.ho z.inc = s.remB z.hi z.inc -
      s.base.div (s.p.total z.fluxX) (s.p.total z.fluxA) := by
  have x := z.rise hs hv (s.fx z.inc)
  have a := z.rise hs hv (s.fa z.inc)
  rw [s.evalL_fx hs.h] at x
  rw [s.evalL_fa hs.h] at a
  rw [hi.fluxL hs.h, hi.fluxB hs.hi, hi.fluxB hs.ho, x.1, x.2, a.1, a.2]
  rw [Sheet.add_div, s.lift_div, map_sub, sub_add_eq_sub_sub]
  refine ⟨rfl, ?_⟩
  rw [Sheet.add_div, sub_add_eq_sub_sub]
  rfl

section

omit [s.Rail]   [s.c.Works s.p] tubeSound columnSound

lemma rim_flux (i) :
    s.base.flux (z.height i) (z.edge i) =
      s.remB (z.height i) (z.air i) + s.remB (z.height i) z.inc := by
  let v (a : Air s.C) := a.v.via (s.c.eval (z.height i))
  have e : z.edge i = v (z.air i) + v z.inc :=
    Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
  rw [e, Sheet.flux_add]
  rfl

lemma center_flux :
    s.layer.flux z.h z.u = s.layer.flux z.h z.b + s.remL z.h z.inc :=
  s.layer.flux_add ..

lemma mx_add : z.m * z.vx = z.mx + z.fluxX := by
  rw [vx, u, Sheet.vx_add, mul_add]; rfl

lemma ma_add : z.m * z.va = z.ma + z.fluxA := by
  rw [va, u, Sheet.va_add, mul_add]; rfl

end

omit [s.Rail] [s.c.Works s.p] tubeSound columnSound in
lemma source_flux :
    z.source = s.remB z.hi (z.air .inner) + s.remB z.hi z.inc := z.rim_flux _

omit [Scale] in
private lemma cancel {A : Type} [AddCommGroup A] (x y z u v : A) :
    (x + (y - z) = u + y - (v + z)) ↔ x = u - v := by
  rw [show u + y - (v + z) = u - v + (y - z) by abel]
  exact add_left_inj _

variable (hs : z.Small) (hv : z.Vol) (hi : s.Clear z.inc)
include hs hv hi

lemma center_iff :
    (s.layer.flux z.h z.u =
      s.p.lift z.source - s.layer.div (s.p.mount (z.m * z.vx)) (s.p.mount (z.m * z.va))) ↔
    s.layer.perp z.b = z.aim := by
  rw [z.center_flux, z.source_flux, z.mx_add, z.ma_add, map_add, map_add, map_add, Sheet.add_div,
    (z.pass hs hv hi).1, cancel, Sheet.flux, ← eq_sub_iff_add_eq]
  rfl

omit [Scale] hs hv hi in
private lemma jump {A : Type} [AddCommGroup A] (x y z u v : A) :
    (x - u = y - v - z) ↔ x - y = u - v - z := by
  rw [sub_sub, sub_sub u]
  exact sub_eq_sub_iff_sub_eq_sub

lemma outer_iff (ha : ∀ i, s.Clear (z.air i)) :
    (s.base.flux z.ho (z.edge .outer) =
      z.source - s.base.div (s.p.total (z.m * z.vx)) (s.p.total (z.m * z.va))) ↔
    z.N .outer - z.N .inner = s.base.div z.lx z.la := by
  have e : s.base.flux z.ho (z.edge .outer) =
      s.remB z.ho (z.air .outer) + s.remB z.ho z.inc := z.rim_flux _
  rw [e, z.source_flux, z.mx_add, z.ma_add, map_add, map_add, Sheet.add_div,
    (z.pass hs hv hi).2, cancel, (ha .outer).fluxB hs.ho, (ha .inner).fluxB hs.hi,
    jump, lx, la, Sheet.sub_div, Sheet.sub_div]
  rfl

lemma flux_iff (ha : ∀ i, s.Clear (z.air i)) : z.Balanced ↔ z.Flux :=
  ⟨fun h => ⟨(z.center_iff hs hv hi).mp h.layer, (z.outer_iff hs hv hi ha).mp h.outer⟩,
    fun h => ⟨(z.center_iff hs hv hi).mpr h.layer, (z.outer_iff hs hv hi ha).mpr h.jump⟩⟩

omit hv

lemma desk (e : s.Sees) (ha : ∀ i, s.Clear (z.air i)) : z.Desk where
  dt_inc _ := (s.c.pair_dtL s.p).eval hs.h _
  chi_join vol := s.c.joins_eval Set.Subset.rfl vol.height hs.hi hs.h hs.ho _
  chi_pressure := hi.dt_pressure e hs.h
  bern := z.bern hs e ha hi
  leadX := (ha .inner).leadX e
  leadA := (ha .inner).leadA e
  flux vol := z.flux_iff hs vol hi ha

end Scene

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
