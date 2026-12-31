module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Carrier

/-!
# Inner iteration

The internal formulas use paraxial and edge steps. The unknowns consist of:

* A carrier tensor `h`, periodic mean-free in the angle,
  split into TT and gauge parts solving the corresponding
  rows of the reduced wave system, and a defect part
  recovered via the gauge constraint.
* A mean part `p` of the metric and a low-frequency correction `η`
  to the acceleration.
* An oscillatory constraint field `c`. We impose its wave equation,
  which through the divergence identity will recover the missing rows
  of the metric equations.
* A hidden edge right hand side `y` for the mean wave equation.

All operators in the iteration are explicit formulas, *prior* to any
asymptotic estimates. Estimates will use `Test` (scales, prices and
region under consideration); the formulas themselves do not depend
on it, only on the span, tube data, and incoming profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open ER

namespace Inner

structure State extends Fields where
  /-- Oscillatory part of the tension, ambient components. -/
  c : X 4 × ℝ → X 4
  /-- Edge right hand side. -/
  y : X 4 → Ten ℝ

end Inner
open Ribbon.Inner

/-! ## Operator residuals

Write these on the ambient chart at a shifted phase, then evaluate as
circle fields in the tube. Work with unnormalized (i.e. not divided
by the clock coefficient) equations. Use one extra factor of depth
`d` in the residuals on the tube.
-/

namespace Ambient

variable (B : Ambient)

/-- Unnormalized reduced operator. -/
def E (G : TenF) (x : X 4) : Ten ℝ :=
  let j := B.frozen.input G x
  j.reduced j.u

/-- Unnormalized constraint wave. -/
def P (G : TenF) (c : VecF) (x : X 4) : X 4 :=
  let j := B.frozen.input G x
  j.cF j.u 1 (c x) (grad4 c x) (hes4 c x)

/-- Divergence of trace reversal. -/
def divergence (G H : TenF) : VecF :=
  B.frozen.div G fun x => Raw.rev (G x) (invTen (G x)) (H x)

/-- Right hand side of the reduced equation. -/
def rhs (G η : TenF) (x : X 4) : Ten ℝ :=
  B.normFactor G x • (B.F B.G x + η x)

/-- Reduced residual. -/
def left (G η : TenF) : TenF :=
  B.E G - B.rhs G η

end Ambient

namespace Tube

variable (g : Tube) (s : Span)

/-- Metric on a shifted phase. -/
def wavemetric (Q : Fields) (ψ : ℝ) : TenF :=
  g.base.G + g.wave s Q ψ

/-- Constraint correction on a trial. -/
def cAdd (q : State) (z : X 4 × ℝ) : X 4 :=
  Cyc.mean (g.tension s q.toFields) z.1 + q.c z

/-- Ambient trial constraint. -/
def cTrial (q : State) (ψ : ℝ) : VecF :=
  g.base.frozen.C g.base.G + g.putC s (g.cAdd s q) ψ

/-- Metric residual on the tube. -/
def met (Q : Fields) (z : X 4 × ℝ) : Ten ℝ :=
  let G := g.wavemetric s Q (s.shift z)
  s.d (z.1 3) • g.pull (g.base.left G (g.push Q.η)) z.1

/-- Constraint residual: actual tension minus trial tension, tested in
the frame. Multiplied by depth. -/
def con (q : State) (z : X 4 × ℝ) : X 4 :=
  s.d (z.1 3) • (g.frm z.1).tp.mv
    (g.tension s q.toFields z - g.cAdd s q z)

/-- Trial constraint wave residual. -/
def cw (q : State) (z : X 4 × ℝ) : X 4 :=
  let ψ := s.shift z
  let G := g.wavemetric s q.toFields ψ
  s.d (z.1 3) • (g.base.P G (g.cTrial s q ψ) (g.emb z.1)
    - g.base.divergence G (g.base.rhs G (g.push q.η)) (g.emb z.1))

/-! ## Linear part -/

/-- Zeroth-order contribution to the metric residual.

Insert the frame perturbation `d • v`, *constant* as a function of tube
coordinates. Divide by d here; thus `potential` is defined with no d
prefactor. The scaling makes derivative estimates near zero nonsingular
even on deep sections. -/
def potential (x : X 4) (v : Ten ℝ) : Ten ℝ :=
  g.pull (g.base.left (g.base.G + g.push (fun _ => s.d (x 3) • v)) 0) x

/-- Linearization of the metric residual in the metric field. -/
def linM : Lin (Ten ℝ) where
  a := g.A s
  b x i := asCLM (g.bm s x i)
  c x := asCLM (g.potential s x)

end Tube

namespace Inner

/-! ## Edge grading -/

def cut (i : Fin 3) : Ten ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun a k := if i.val = band k then a k else 0
    map_add' a b := funext fun k => by rw [Pi.add_apply, Pi.add_apply]; split <;> simp
    map_smul' r a := funext fun k => by rw [Pi.smul_apply, Pi.smul_apply]; split <;> simp
  }

theorem cut_apply (i : Fin 3) (a : Ten ℝ) (k : IdS) :
    cut i a k = if i.val = band k then a k else 0 := rfl

def gr : Grades (Ten ℝ) where
  cut := cut
  sum_eq := by
    apply ContinuousLinearMap.ext
    intro a
    funext k
    simp only [add_apply, Fin.sum_univ_three, Pi.add_apply, cut_apply,
      ContinuousLinearMap.id_apply]
    have hb : band k = 0 ∨ band k = 1 ∨ band k = 2 := by unfold band; split_ifs <;> decide
    rcases hb with h|h|h <;> simp [h]
  comp_zero i j hij := by
    apply ContinuousLinearMap.ext
    intro a
    funext k
    simp only [ContinuousLinearMap.comp_apply, cut_apply]
    split
    · split
      · exact (hij (Fin.ext (by omega))).elim
      · rfl
    · rfl

/-! ## Step of the iteration -/

variable (s : Span) (g : Tube) (b : Incoming)

def chiefWave (z : X 4 × ℝ) : ℂ :=
  ph z.2 * (g.ttLead s).chief s s.lo (fun y => s.dt s.lo • b.b y) z.1

/-- Center of the iteration: just the chief TT wave. -/
def initial : State where
  h z := onlyTT (chiefWave s g b z)
  p := 0
  η := 0
  c := 0
  y := 0

variable (q : State)

-- Sources to the diagonal linear operators, for the step. The pattern:
-- operator applied to current field minus residual. Project angularly.
-- The defect diagonal is `-(k/λ) ∂ψ` (k the (u,e) entry of djFrame),
-- so for it normalize source by dividing out the prefactor here.

def ttSrc : X 4 × ℝ → ℂ :=
  Cyc.osc fun z =>
    (g.ttLead s).apply s (fun v => tt (q.h v)) z - tt (g.met s q.toFields z)

def gaugeSrc : X 4 × ℝ → X 4 :=
  Cyc.osc fun z =>
    (g.gaugeLead s).apply s (fun v => gauge (q.h v)) z - gauge (g.met s q.toFields z)

def cSrc : X 4 × ℝ → X 4 :=
  Cyc.osc fun z =>
    (g.linC s).lead.apply s q.c z - g.cw s q z

def defectSrc : X 4 × ℝ → X 4 :=
  Cyc.osc fun z =>
    pd (.inr ()) (fun v => defect (q.h v)) z +
    (s.lam / g.djFrame s z.1 0 0) • g.con s q z

def ySrc (x : X 4) : Ten ℝ :=
  (g.linM s).apply q.p x - (s.d (x 3) * g.ν x) • q.η x - Cyc.mean (g.met s q.toFields) x

-- Incoming harmonics (undo the normalization by the initial depth).

def plusIn (z : X 3 × ℝ) := ph z.2 * (s.dt s.lo • b.b z.1)

def minusIn (z : X 3 × ℝ) := ph (-z.2) * (s.dt s.lo • b.minus z.1)

def gaugeIn (z : X 3 × ℝ) := s.dt s.lo • b.gauge z.1 z.2

def minusWave : X 4 × ℝ → ℂ :=
  (g.ttLead s).solve s (minusIn s b) (ttSrc s g q)

def ttStep : X 4 × ℝ → ℂ :=
  chiefWave s g b + minusWave s g b q

def gaugeStep : X 4 × ℝ → X 4 :=
  (g.gaugeLead s).solve s (gaugeIn s b) (gaugeSrc s g q)

-- Re-project in this channel to also have zero mean globally,
-- even away from the estimated region (where no continuity is assumed).

def defectStep : X 4 × ℝ → X 4 :=
  Cyc.osc (Cyc.prim (defectSrc s g q))

def edgeStep := (g.linM s).step s gr q.y

/-- Solve all channels in parallel:
* TT correction around a positive fundamental;
* gauge row;
* defect from the constraint (by one angular primitive);
* oscillatory constraint via its wave equation;
* mean via one edge Neumann step with input y.
-/
def step : State where
  h z :=
    onlyTT (ttStep s g b q z) + onlyGauge (gaugeStep s g b q z) +
    onlyDefect (defectStep s g q z)
  p := (edgeStep s g q).1
  η x := (s.d (x 3) * g.ν x)⁻¹ • (edgeStep s g q).2.1 x
  c := (g.linC s).lead.solve s 0 (cSrc s g q)
  y := ySrc s g q - (edgeStep s g q).2.2

def iterate (n : ℕ) : State :=
  (step s g b)^[n] (initial s g b)

end Inner

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
