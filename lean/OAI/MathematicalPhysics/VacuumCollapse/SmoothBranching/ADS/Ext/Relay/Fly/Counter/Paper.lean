module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Rendering the glider table

The raw table depends on an extra resolution, to render
the differential of the glide chart. No measurability of
the raw data is assumed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [RenderIntegrationTheory]

structure Ink where
  τ : ℝ
  h : Hall ℝ
  m : Model

namespace Ink

abbrev Vec := Fin 4 → ℝ

def hinge : Leg → ℝ
  | .right => 0
  | .north => Real.pi / 2
  | .left => Real.pi
  | .south => 3 * Real.pi / 2

abbrev basis (i : Fin 4) : Vec := Pi.single i 1

variable (d : Ink)

abbrev b := d.h.ann.toSpine
abbrev p := d.h.ann.pdag

def pivot (e : Bool) := hinge (d.m.leg e)

def stamp := d.h.d ^ (s 612 : ℕ)

def jac (q : Vec) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Render.difZ d.τ d.b.chart q (basis j) i

def g (q : Vec) :=
  (d.b.len ^ 2)⁻¹ •
    ((d.jac q)ᵀ * d.b.gCart (d.b.chart q) * d.jac q)

def vel (q : Vec) := d.b.k (q 2) (q 3)

def dirU (p : ℝ) := ![0,d.b.cu p,0,0]
def dirY (p : ℝ) := ![d.b.ct p,d.b.cz p,0,0]

def lower (v q : Vec) := d.vel q ⬝ᵥ (d.g q *ᵥ v)

def prim (f : ℝ → ℝ) (x : ℝ) := Render.intervalIntegral 0 x f

def pair (g : Matrix (Fin 4) (Fin 4) ℝ) (x y : Vec) := x ⬝ᵥ (g *ᵥ y)

def gate (x : ℝ) : ℝ :=
  let z := d.stamp⁻¹ * x
  Real.smoothTransition (32 - z) * Real.smoothTransition (32 + z)

def clip := prim d.gate

def pitch (x : ℝ) := d.h.ann.atDepth (d.clip x)

def hub (p : ℝ) : Vec := ![0, 0, p, d.pivot false]

def u0 (p : ℝ) : Vec :=
  -basis 2 + d.lower (basis 2) (d.hub p) • d.dirU p

def shiftMark : ℝ := if d.m = .long then -2/5 else 0

def wheel : ℝ :=
  d.shiftMark - pair (d.g (d.hub d.p)) (d.u0 d.p) (d.dirY d.p) *
    (d.b.A d.p (d.pivot false) ^ 2)⁻¹

def u (p : ℝ) : Vec :=
  d.u0 p + d.wheel • d.dirY p

def tread (i : Fin 4) (x : ℝ) : ℝ :=
  d.gate x * (-d.b.a⁻¹ * d.u (d.pitch x) i)

def shift (i : Fin 4) := prim (d.tread i)

def start (e : Bool) (l : Launch ℝ) : Vec :=
  let x := level d.h.ann l
  ![Wing.sign e * (l 1 + d.shift 0 x),
    Wing.sign e * (l 0 + d.shift 1 x), d.pitch x, d.pivot e]

def table : Table ℝ where
  q e l := d.b.chart (d.start e l)
  lead e l := (Wing.sign e : ℝ) • Render.difZ d.τ d.b.chart (d.start e l) (d.vel (d.start e l))
  shiftT := d.shift 0
  shiftZ := d.shift 1
  axial x := -(d.b.len ^ 2 * d.lower (basis 1) (d.hub (d.pitch x)))
  knob := d.b.ct d.p * d.b.ξ d.p (d.pivot false)

end Ink

namespace Tower

structure Imprint (c : Tower) (r : Hy Ink) : Prop where
  d : Reads c.h.d r.h.d
  fine : Geod.Fine (fare c.dw) r.τ
  ann : c.h.ann.Link r.h.ann
  pivot (e) : Reads (c.d.pivot e) (r.pivot e)
  mark : Reads c.d.shiftMark r.shiftMark

private theorem prim_reads {f : K → K} {g : Hy (ℝ → ℝ)}
    (h : Models f g) : Models (primitive f) (Ink.prim g) := by
  intro _ _ _ hx
  exact render_boxZ_k .zero hx (fun _ _ _ hz => h trivial hz)

variable {c : Tower} {r : Hy Ink}

namespace Imprint
variable (h : c.Imprint r)
include h

theorem tip : Reads (Fly.tip c.h) r.stamp :=
  h.d.pow _

theorem gate : Models c.d.gate r.gate := by
  intro x _ y hx
  have z := (h.tip.inv c.tip_pos.ne').mul hx
  exact ((Reads.ofNat 32).sub z).smoothTransition.mul
    ((Reads.ofNat 32).add z).smoothTransition

theorem clip : Models c.d.clip r.clip := prim_reads h.gate

theorem pitch : Models c.d.pitch r.pitch :=
  fun _ _ _ hx => h.ann.pdag.add ((h.clip trivial hx).div h.ann.a c.a.pos.ne')

variable {q : K4} {u : Hy Ink.Vec}

theorem vel (hq : c.Local (q 2)) (p : Reads q u) :
    Reads (c.b.vel q) (r.vel u) :=
  h.ann.k (show (q 2,q 3) ∈ c.b.cyl from hq.wide) ((p.apply 2).pair (p.apply 3))

theorem chart (hq : c.Local (q 2)) (p : Reads q u) :
    Reads (c.b.chart q) (r.b.chart u) :=
  h.ann.chart hq.band p

theorem chart_der (hq : c.Local (q 2)) (p : Reads q u)
    {v : K4} {w : Hy Ink.Vec} (a : Reads v w) :
    Reads (difZ c.b.chart q v) (Render.difZ r.τ r.b.chart u w) := by
  rcases h.fine with ⟨d,σ,s,e,pos,g⟩
  have b : disc (c.fee 602) q ⊆ c.b.band :=
    fun _ y => c.road_band (bank_disc hq.aisle ((mem_disc.mp y).apply 2))
  have z := c.reg.chart_reg.hol q hq.band
  have gd : c.fee 602 ≤ d := le_trans (by unfold fare; price [c.weight]) g
  exact (h.ann.chart.mono b).render_difZ (z.mono
    (fun _ y => mem_disc.mpr ((mem_disc.mp y).mono c.wle))) s e pos gd p a

omit h in
theorem basis (i) : Reads (axis i) (Ink.basis i) := by
  intro j
  unfold axis Ink.basis
  by_cases e : j = i
  · subst j; simp only [Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne e]; exact .zero

theorem jac_chart (hq : c.Local (q 2)) (p : Reads q u) :
    Reads (jac c.b.chart q) (r.jac u) := by
  intro i j
  change Reads (difZ (fun y => c.b.chart y i) q (axis j)) _
  rw [(c.reg.pilot_chart hq.band).difZ_apply]
  exact (h.chart_der hq p (basis j)).apply i

theorem g (hq : c.Local (q 2)) (p : Reads q u) :
    Reads (c.b.g q) (r.g u) := by
  have j := h.jac_chart hq p
  have t : Reads (jac c.b.chart q)ᵀ (r.jac u)ᵀ := fun i k => j k i
  exact ((h.ann.len.pow 2).inv (pow_ne_zero _ c.len.pos.ne')).smul
    ((t.mul (h.ann.gCart hq.tube (h.chart hq p))).mul j)

theorem pair_g (hq : c.Local (q 2)) (p : Reads q u)
    {x y : K4} {v w : Hy Ink.Vec} (a : Reads x v) (b : Reads y w) :
    Reads (pair (c.b.g q) x y) (Ink.pair (r.g u) v w) :=
  Reads.sum (s := Finset.univ) (fun i _ => (a.apply i).mul (((h.g hq p).mulVec b).apply i))

theorem low (hq : c.Local (q 2)) (p : Reads q u) (i) :
    Reads (lower c.b (axis i) q) (r.lower (Ink.basis i) u) :=
  h.pair_g hq p (h.vel hq p) (basis i)

variable {x : K} {v : Hy ℝ}

theorem hub (p : Reads x v) : Reads (c.d.hub x) (r.hub v) := by
  intro i; fin_cases i
  · exact Reads.zero (A := K)
  · exact Reads.zero (A := K)
  · exact p
  · exact h.pivot false

theorem ct (hx : c.Local x) (p : Reads x v) :
    Reads (c.b.ct x) (r.b.ct v) :=
  (h.ann.orient.neg.div (h.ann.ℓ hx.wide p) hx.ell.pos.ne').mul h.ann.ut

theorem dirY (hx : c.Local x) (p : Reads x v) :
    Reads (c.b.dirY x) (r.dirY v) := by
  intro i; fin_cases i
  · exact h.ct hx p
  · exact (h.ann.orient.neg.div (h.ann.ℓ hx.wide p) hx.ell.pos.ne').mul
      (h.ann.uz.add ((h.ann.orient.neg.mul p).mul h.ann.vz))
  · exact Reads.zero (A := K)
  · exact Reads.zero (A := K)

theorem dirU (hx : c.Local x) (p : Reads x v) :
    Reads (c.b.dirU x) (r.dirU v) := by
  intro i; fin_cases i
  · exact Reads.zero (A := K)
  · exact h.ann.vz.div (h.ann.ℓ hx.wide p) hx.ell.pos.ne'
  · exact Reads.zero (A := K)
  · exact Reads.zero (A := K)

theorem u0 (hx : c.Local x) (p : Reads x v) :
    Reads (c.d.u0 x) (r.u0 v) :=
  (basis 2).neg.add ((h.low hx.hub (h.hub p) 2).smul (h.dirU hx p))

theorem pole_mem : (c.d.p,c.d.pivot false) ∈ c.b.cyl :=
  c.pole.wide

theorem wheel : Reads c.d.wheel r.wheel := by
  have y := h.pair_g c.pole.hub (h.hub h.ann.pdag)
    (h.u0 c.pole h.ann.pdag) (h.dirY c.pole h.ann.pdag)
  have a := h.ann.A h.pole_mem (h.ann.pdag.pair (h.pivot false))
  exact h.mark.sub (y.mul ((a.pow 2).inv (pow_ne_zero _ (c.planeA _).pos.ne')))

theorem free (hx : c.Local x) (p : Reads x v) :
    Reads (c.d.u x) (r.u v) :=
  (h.u0 hx p).add (h.wheel.smul (h.dirY hx p))

theorem tread (i) : Models (c.d.tread i) (r.tread i) := by
  intro x _ y p
  exact (h.gate trivial p).mul ((h.ann.a.inv c.a.pos.ne').neg.mul
    ((h.free (c.pitch_local x) (h.pitch trivial p)).apply i))

theorem shift (i) : Models (c.d.shift i) (r.shift i) :=
  prim_reads (h.tread i)

theorem axial : Models c.tab.axial r.table.axial := by
  intro x _ y p
  exact ((h.ann.len.pow 2).mul
    (h.low (c.pitch_local x).hub (h.hub (h.pitch trivial p)) 1)).neg

omit h in
theorem sign (e) : Reads (Wing.sign e : K) (Wing.sign e) := by
  cases e
  · exact Reads.one (A := K)
  · exact (Reads.one (A := K)).neg

theorem start (e) : Models (c.d.start e) (r.start e) := by
  intro l _ w p
  have g : Reads (level c.h.ann l) (level r.h.ann w) :=
    h.ann.a.mul ((p.apply 2).neg.sub h.ann.pdag)
  intro i; fin_cases i
  · exact (sign e).mul ((p.apply 1).add (h.shift 0 trivial g))
  · exact (sign e).mul ((p.apply 0).add (h.shift 1 trivial g))
  · exact h.pitch trivial g
  · exact h.pivot e

theorem fiber : Table.FiberLink c.tab r.table where
  q e := by
    intro l _ w p
    have s : c.Local (c.d.start e l 2) := c.pitch_local _
    exact h.chart s (h.start e trivial p)
  lead e := by
    intro l _ w p
    have s : c.Local (c.d.start e l 2) := c.pitch_local _
    have m := h.start e trivial p
    exact (sign e).smul (h.chart_der s m (h.vel s m))

theorem row : Table.Link c.h c.tab r.table where
  q e := (h.fiber.q e).mono (subset_univ _)
  lead e := (h.fiber.lead e).mono (subset_univ _)
  shiftT := h.shift _
  shiftZ := h.shift _
  axial := h.axial
  knob := (h.ct c.pole h.ann.pdag).mul
    (h.ann.ξ h.pole_mem (h.ann.pdag.pair (h.pivot false)))

end Imprint

private theorem hinge_reads (l : Leg) : Reads l.hinge (Ink.hinge l) := by
  have d : (2 : K) ≠ 0 := by norm_num
  have p : Reads K.pi Real.pi := .real _
  cases l <;> rw [Leg.hinge]
  all_goals first
    | exact (Reads.zero (A := K))
    | exact p
    | exact p.div (Reads.ofNat 2) d
    | exact ((Reads.ofNat 3).mul p).div (Reads.ofNat 2) d

theorem imprint (c : Tower) {y : Hy (Hall ℝ)} (hd : Reads c.h.d y.d)
    (hy : c.h.ann.Link y.ann)
    {τ : Hy ℝ} (ht : Geod.Fine (fare c.dw) τ) :
    c.Imprint ⟨τ,y,c.m⟩ where
  d := hd
  ann := hy
  fine := ht
  pivot _ := hinge_reads _
  mark := by
    change Reads (if c.m = .long then (-2/5 : K) else 0)
      (if c.m = .long then -2/5 else 0)
    split
    · exact (Reads.ofNat 2).neg.div (Reads.ofNat 5) (by norm_num)
    · exact Reads.zero (A := K)

end Tower

def printer : Printer where
  tables h m := Kit.table ⟨h,m⟩
  raw τ h m := Ink.table ⟨τ,h,m⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
