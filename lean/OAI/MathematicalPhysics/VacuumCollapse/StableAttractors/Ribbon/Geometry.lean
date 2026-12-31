module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInput

/-!
# Wave geometry in tube coordinates

Definitions of the scalar wave operator coefficients multiplying by depth,
and the first-order terms / paraxial transport needed in the inner solver.
The latter use ER.Raw decompositions of the reduced metric and constraint
wave operators. We keep metric variations in moving frame components and
constraint variations covectors in *ambient* coordinates.

The input conditions `Geo`, `Geometry` are designed to isolate the builder of
the tubes from the solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open ER

/-! ## Injections (for the projections `tt`, `gauge`, `defect`) -/

def onlyTT (b : ℂ) : Ten ℝ :=
  pack fun i j =>
    if i = 1 then (if j = 1 then b.re else if j = 2 then b.im else 0)
    else if i = 2 then (if j = 1 then b.im else if j = 2 then -b.re else 0)
    else 0

def onlyGauge (a : X 4) : Ten ℝ :=
  pack fun i j => if i = 0 then a j else if j = 0 then a i else 0

def onlyDefect (v : X 4) : Ten ℝ :=
  pack fun i j =>
    if i = 0 ∨ j = 0 then 0
    else if i = 3 then v j
    else if j = 3 then v i
    else if i = j then v 0 else 0

/-- Package coefficient formulas linear in the last argument.

Proofs of linearity (and resulting `apply` lemmas) are separate; here we just
take the derivative at zero.
-/
def asCLM {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : E →L[ℝ] F :=
  fderiv ℝ f 0

/-! ## Pulled-back coefficients -/

/-- Settings; no cosmological or prescribed stress term here. -/
def Ambient.frozen (B : Ambient) : Frozen := ⟨B.a, 0, 0⟩

namespace Tube

variable (g : Tube)

/-- Host at the embedded point. -/
def host (x : X 4) : Ten ℝ := g.base.G (g.emb x)
def inv (x : X 4) : Ten ℝ := invTen (g.host x)
def dh (x : X 4) : Four (Ten ℝ) := grad4 g.base.G (g.emb x)

/-- The ambient coframe matrix of the tubular chart. -/
def jacBack (x : X 4) : Mat 4 := jac g.back (g.emb x)

variable (s : Span)

/-- Principal matrix in tube coordinates, equation multiplied by `d`. -/
def A (x : X 4) : Mat 4 :=
  fun i j => s.d (x 3) * Mat.bil (unpack (g.inv x)) (g.jacBack x i) (g.jacBack x j)

/-- First-order coefficient in the same normalization:
ambient coordinate wave operator applied to the tube coordinates. -/
def wb (x : X 4) : X 4 :=
  s.d (x 3) • Raw.wave (g.inv x) (hes4 g.back (g.emb x))

/-- d-scaled coordinate coframe. -/
def dj (x : X 4) : Mat 4 := s.d (x 3) • g.jacBack x

/-- d-scaled coordinate coframe evaluated on moving frame. -/
def djFrame (x : X 4) : Mat 4 := (g.dj s x).mm (g.frm x)

/-- Metric frame action: puts frame components in ambient coordinates. -/
def put (x : X 4) : Ten ℝ →L[ℝ] Ten ℝ := asCLM (inBase (g.frm x))

/-- First-order coefficient for the metric wave linearization. -/
def bm (x : X 4) (i : Fin 4) (v : Ten ℝ) : Ten ℝ :=
  g.wb s x i • v + inFrame (g.frm x)
    (((2 : ℝ) • ∑ j, g.A s x i j • pd j g.put x v)
      + Raw.eFirst (g.host x) (g.inv x) (g.dh x) (g.base.a (g.emb x))
        (fun k => g.dj s x i k • g.put x v))

/-- First-order coefficient for the constraint wave. -/
def bc (x : X 4) (i : Fin 4) (c : X 4) : X 4 :=
  g.wb s x i • c +
    Raw.cFirst (g.host x) (g.inv x) (g.base.a (g.emb x))
      (g.base.frozen.C g.base.G (g.emb x))
      (fun k => g.dj s x i k • c)

/-- Zeroth-order coefficient for the constraint wave. -/
def cc (x : X 4) (c : X 4) : X 4 :=
  s.d (x 3) • Raw.cPot (g.host x) (g.inv x) (g.dh x) (g.base.a (g.emb x))
    (grad4 g.base.a (g.emb x)) c

/-- Paraxial operator: depends only on principal and first-order coefficients. -/
def metricLead : Lead (Ten ℝ) :=
  (Lin.mk (g.A s) (fun x i => asCLM (g.bm s x i)) 0).lead

def ttLead : Lead ℂ :=
  (g.metricLead s).block (asCLM tt) (asCLM onlyTT)

def gaugeLead : Lead (X 4) :=
  (g.metricLead s).block (asCLM gauge) (asCLM onlyGauge)

/-- Constraint wave (times depth) at host. -/
def linC : Lin (X 4) where
  a := g.A s
  b x i := asCLM (g.bc s x i)
  c x := asCLM (g.cc s x)

end Tube

/-! ## Tube estimates required for the inner lemma -/

open Filter
open scoped Topology

def nullGram : Mat 4 := ![![0, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0]]

namespace Tube

/-- Tube embedding identities and regularity needed at (indeed near) each point. -/
structure PointOK (s : Span) (g : Tube) (x : X 4) : Prop where
  metric : (g.base.metric (g.emb x)).det ≠ 0
  accel : g.base.normFactor g.base.G (g.emb x) ≠ 0
  frame : Mat.pull (g.base.metric (g.emb x)) (g.frm x) = nullGram
  frame_det : (g.frm x).det ≠ 0
  n_tangent (i) : g.djFrame s x (tx i) 3 = 0
  e_transv : g.djFrame s x 0 0 ≠ 0
  back : g.back (g.emb x) = x
  integrable : ∃ l : ScalF, CAt 4 l (g.emb x) ∧
    (fun y => Raw.z (g.base.a y)) =ᶠ[𝓝 (g.emb x)] grad4 l

/-- Additional vanishings of the phase derivative on axis. -/
structure CenterOK (s : Span) (g : Tube) (z : ℝ × ℝ) : Prop where
  null : g.djFrame s (axisPt z) 0 3 = 0
  d_null (i) : pd (tx i) (fun x => g.djFrame s x 0 3) (axisPt z) = 0
  screen (i) : g.djFrame s (axisPt z) 0 (tx i) = 0

end Tube

namespace Test
variable {P F ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (T : Test ι)

/-- Slow derivative reserve. Like `Tame` at order 3 but smaller loss. -/
def Fine (p : ℋ P) (f : ℋ (P → X 4 → F)) (a : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ w : List (Fin 4), w.length ≤ 3 →
    T.cheap.J p (fun v => pds w (f v)) x (x 3) (T.s.slow T.R x)
      (T.s.R0 ^ (0.000001 : ℝ) * a x)

/-- Smoothness in the ambient chart and jet bounds on the tube for
a fixed number of ambient derivatives. -/
structure Background (p : ℋ P) (g : ℋ (P → Tube)) (k : ℕ)
    (f : ℋ (P → X 4 → F)) : Prop where
  smooth (x : ℋ (X 4)) (hx : T.In x) :
    UCAt ⊤ (fun z : P × X 4 => f z.1 z.2) (p, (g p).emb x)
  fine (w : List (Fin 4)) (hw : w.length ≤ k) :
    T.Fine p (fun v x => pds w (f v) ((g v).emb x)) (fun _ => 1)

/-- Negligible with derivatives on initial section. -/
def Fades (p : ℋ P) (f : ℋ (P → X 4 → F)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → Ev (x 3 = T.s.lo) → ∀ n : ℕ,
    T.J p f x (x 3) (T.s.slow T.R x) (T.K.val ^ (-(n : ℤ)))

/-- Local geometry estimates and ray bound.

* Exact identities are on genuine neighborhoods, including nearby parameters.
* For ambient fields we require a few ambient derivatives as well as tube derivatives.
* The depth powers in `A,wb`, `dj`, `hes` compensate for the singular change of
  variables near the deep end. For `A,wb` it's a single depth despite entering
  the second-order operator. Parabolic weights `par` reflect additional smallness
  for transverse coordinate terms.
* `Principal` includes the exact phase alignments, symplectic ray bound,
  and `Tame` (we keep this last for compatibility with linear equations;
  the following `Fine` bound on `A` is stronger).
-/
structure Geo (p : ℋ P) (g : ℋ (P → Tube)) : Prop where
  point (x : ℋ (X 4)) (hx : T.In x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), Tube.PointOK T.s (g z.1) z.2)
  rightInv (x : ℋ (X 4)) (hx : T.In x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, (g p).emb x), (g z.1).emb ((g z.1).back z.2) = z.2)
  center (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    Ev (∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, z), Tube.CenterOK T.s (g y.1) y.2)
  metric : T.Background p g 3 (fun v => (g v).base.G)
  coeff : T.Background p g 2 (fun v => (g v).base.a)
  clock : T.Background p g 1 (fun v => (g v).base.clock)
  emb (x : ℋ (X 4)) (hx : T.In x) :
    UCAt ⊤ (fun z : P × X 4 => (g z.1).emb z.2) (p, x)
  back (x : ℋ (X 4)) (hx : T.In x) :
    UCAt ⊤ (fun z : P × X 4 => (g z.1).back z.2) (p, (g p).emb x)
  principal : T.Principal p (fun v => (g v).A T.s)
  A (i j) : T.Fine p (fun v x => (g v).A T.s x i j)
    (fun x => T.s.par x i * T.s.par x j)
  wb (i) : T.Fine p (fun v x => (g v).wb T.s x i) (fun x => T.s.par x i)
  dj (i) : T.Fine p (fun v x => (g v).dj T.s x i) (fun x => T.s.par x i)
  djFrame_inv : T.Fine p (fun v x => ((g v).djFrame T.s x 0 0)⁻¹) (fun _ => 1)
  hes : T.Fine p (fun v x =>
    (T.s.d (x 3)) ^ 2 • hes4 (g v).back ((g v).emb x)) (fun _ => 1)
  inv : T.Fine p (fun v => (g v).inv) (fun _ => 1)
  norm_inv : T.Fine p (fun v x =>
    ((g v).base.normFactor (g v).base.G ((g v).emb x))⁻¹) (fun _ => 1)
  frm : T.Fine p (fun v => (g v).frm) (fun _ => 1)
  frm_inv : T.Fine p (fun v x => ((g v).frm x).inv) (fun _ => 1)
  fades_dj (i j) (h : ¬ (i = 0 ∧ j = 0)) :
    T.Fades p (fun v x => (g v).djFrame T.s x i j)
  fades_frm : T.Fades p (fun v => pd 0 (g v).frm)

/-- Geometry estimates. Transport channels are the gauge and TT blocks
in the metric wave, and the constraint wave. -/
structure Geometry (p : ℋ P) (g : ℋ (P → Tube)) : Prop extends Geo T p g where
  tt : T.BothWays ((g p).ttLead T.s) (fun x => T.s.dt (x 3))
  gauge : T.Forward ((g p).gaugeLead T.s) (fun x => T.s.dt (x 3))
  c : T.Forward ((g p).linC T.s).lead (fun x => T.s.dt (x 3) ^ (0.8 : ℝ))

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
