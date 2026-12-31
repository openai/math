module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PassWired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Ruler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Rain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned

/-!
# Passage kernel

Ci2–4. Collapse of the short-step chain on a bridge. This is for the
actual wave, but has as input a *clean* ray estimate. At general workings
there may already be masks on the chain. At focused wire workings we
have a specified grid of interior times, and need a high accuracy
prediction by the ink recipe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Code Cal Stab Geo Ch

local notation "yc" => Budget.level YY

/-- Impulse at source? -/
def impulse (p : Span) : Bool :=
  match p.src with
  | .arm _ => true
  | .link .. => false

def StrictCuts (g : Ch.Grid) : Prop :=
  ∀ i ∈ g.steps, g.time i < g.time (i+1)

/-- Parameters certifying a bridge crossing. `τ` is the ticket,
`n` the actual perturbation. -/
structure PassPlan where
  o : ℝ
  l : ℝ
  r : ℝ
  τ : Trial
  n : Fld
  node : Node
  h : ℝ
  e : ℝ
  bow : Bow
  deriving Inhabited

/-- Mark specification. `u,v` are read cutoffs. -/
structure MarkPlan where
  p : Span
  i : ℤ
  j : ℤ
  u : ℝ
  v : ℝ
  deriving Inhabited

def MarkPlan.target [Ink] [UIdx] (m : MarkPlan) (P : PassPlan) : Multiset Arg → Proc :=
  Ink.jet P.τ m.p m.i (wireRead P.h m.u m.v P.n)

variable [Device] [Cal.Program] [Built] [Bench] [Scope] [Stock]
  [Clock] [Annual] [Gait] [Graphite]

structure Exposed [Scale] (P : Hy PassPlan) (S : Hy Scan) : Prop where
  alive : Alive P.o
  near : NearTime P.o P.l
  ticket : Ev (P.τ = actual (cal.label (cal.cycle P.o)))
  stage : Ev (S.C = Ch.stage P.l P.r)
  kernel : ∃ r1 r2 : Hy ℝ, Sketch P.n P.l P.r r1 r2 S.F
  pos : Ev (0 < P.h)
  h : P.h ≐[yc] hh
  band : Studio.Range S.C S.K P.e
  hi : Ev (P.e ≤ 1)
  price : Ev (S.D = Pass.price S.imp P.h S.K P.node)
  bright : Bright P.node (Ch.metric (linT (factory P.τ.req))) S.δ P.bow
  src : SoftFace S.src
  dst : SoftFace S.dst
  near_src : NearFace S.src P.bow.src (3*A)
  near_dst : NearFace S.dst P.bow.dst (3*A)
  allows : AllowsAt 0 S.C S.M S.G
  cuts {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 →
    Grid.Good (S.grid s t) S.C ∧ Ev (StrictCuts (S.grid s t))

variable [Rain] [Ruler]

structure Marked [Scale] (P : Hy PassPlan) (S : Hy Scan) (m : Hy MarkPlan) : Prop where
  slot : InkSlot P.τ m.p
  schedule : Ev ((m.i:ℝ) + P.τ.N m.p.island = m.j)
  node : Ev (P.node = m.p.node circuit)
  h : Ev (P.h = P.τ.wave m.p.island)
  freq : Ev (S.K = P.h⁻¹)
  imp : Ev (S.imp = impulse m.p)
  bow : Ev (P.bow = Rain.bow P.τ m.p m.i)
  delta : Ev (S.δ = 0)
  masks : Ev (S.M = 1)
  sketch : Sketch P.n P.l P.r 0.129 0.130 S.F
  ruler : Ev (Ruler.Fits S.G (Ruler.index m.p.src m.i) (Ruler.index m.p.dst m.j))
  order : Ev (m.u ≤ m.v)
  u : NearTime P.o m.u
  v : NearTime P.o m.v
  left : max 0 (m.u - S.src.center 0) ≲[yc] 1
  right : max 0 (S.dst.center 0 - m.v) ≲[yc] 1

class PassTheory [Ink] : Prop where
  image [Scale] {P : Hy PassPlan} {S : Hy Scan} :
    Exposed P S → Imprints S
  marked [Scale] {P : Hy PassPlan} {S : Hy Scan} :
    Exposed P S → ∀ {m : Hy MarkPlan}, Marked P S m →
      Imprints S (TrueColor (m.target P))

namespace Exposed
export PassTheory (image marked)
end Exposed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
