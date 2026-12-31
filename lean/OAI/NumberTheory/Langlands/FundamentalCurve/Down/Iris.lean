module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Factory
public import OAI.NumberTheory.Langlands.Meter.Proj

/-! A Table on marked rows, rooted in a Clear corner. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {g : AF G (Clear U R)} {X₀ : G} {x₀ : S.M X₀} {o : Lens g X₀ (i.w.eval X)}
    {ink : Pigment G} {ink' : Pigment (Raw U R)}
    {d : Display r S D X g}


open Track

/-- Iris data. -/
structure Iris (i : Atlas.Index N) (S : Atelier G (Ticket M i.w))
    (g : AF G (Clear U R)) (B : Clear U R)
    (Λ : Type) [MeasurableSpace Λ] (J : Type) [Fintype J] where
  Y : Diagram J G
  table : S.Table Y
  center : Lens g (Y 0) B
  n (W) : Meter (Sb (Y W)) (Ward M Λ N)

def plainLens {C D : Ac} (g : AF C D) (Y) : Lens g Y (g Y) := ⟨.refl _⟩

namespace Iris
variable (z : Iris i S g B Λ J) {A : Diagram J T.B}

abbrev Spots (r : Track l) (A : Diagram J T.B) :=
  ∀ W, r.Spot (A W) (g (z.Y W))

def base (u : z.Spots r A) : r.Spot (A 0) B :=
  (u 0).trans ((amber U R).iso z.center.i)

def Honors (u : z.Spots r A) : Prop :=
  ∀ {W V} (f : Division.Arrow W V),
    (cam (u W)).send (cam (u V)) (A.map f) =
      (amber U R).map (g.map (z.Y.map f))

/-- Rendered Diagram. -/
structure Render (d : Display r S D X g) (t : Preset D X M i.w)
    (u : z.Spots r A) : Prop where
  reads (W) : d.reads t (z.table.m W) (plainLens g _) (cam (u W))
  arr : z.Honors u

/-- A section (in one direction) acts invertibly on Y. -/
def Masked (W : Width J) : Prop :=
  (∃ f : Division.Arrow W 0, (z.Y.map f).IsIso) ∨
  (∃ f : Division.Arrow 0 W, (z.Y.map f).IsIso)

/-- Root splitting as models. -/
def Solo (x₀ : S.M X₀) (o : Lens g X₀ (i.w.eval X))
    (j : Mor B (i.w.eval X)) : Prop :=
  ∃ f b, f ≫ₐ b = aid _ ∧ S.Sound (z.table.m 0) x₀ f ∧
    S.Sound x₀ (z.table.m 0) b ∧ z.center.send o f = j

end Iris

/-- Iris sufficient for rendering and pricing. -/
structure Lucid (r : Track l) (s : Scalar T) (c : Compass (amber U R X))
    (oc : On j (a.atIndex i) e) (μ : J ↪ N)
    (x₀ : S.M X₀) (o : Lens g X₀ (i.w.eval X))
    (ink : Pigment G) (z : Iris i S g B Λ J) : Prop where
  solo : z.Solo x₀ o j
  sketch : Sketches (gallery ink) z.Y
  signal {A : Diagram J T.B} (hA : s.Horizontal A) {u}
      (honors : z.Honors (A := A) (r := r) u) :
    Beacon (A.post (fiber r.g)) (r.anchor j (z.base u)) (c.amp i.w ∘ markAxis i μ)
  cell (E) : z.center.cut ((z.n 0).cell E) = oc.sub.cell E
  good (W E) : S.Sound (z.table.m W) (z.table.m W) ((z.n W).proj E)
  nat (E) : z.Y.Natural z.Y Set.univ (fun W => (z.n W).proj E)
  mask (x : J → ℤ) (hx : x ≠ 0) (q : ℚ) (hq : q = -2 ∨ q = 2) :
    z.Masked (Spec.theta q x)
  due (u) (x : J → ℤ) (q : ℚ) {E} (hE : MeasurableSet E) :
    let W := Spec.theta q x
    S.d (aim (u ∘ i.e.symm)) (z.table.m W) ((z.n W).cell E) =
      len _ B * ∫ w in E, q * Ward.read u (Gram.pad μ x) w ∂cond (a.law N) e
  cap (u) (x : J → ℤ) (q : ℚ) (t : ℝ) (K : Sb (z.Y (Spec.theta q x))) :
    S.d (aim (u ∘ i.e.symm)) (z.table.m (Spec.theta q x)) K - t * rk K ≤
      len _ B * ∫ w, max (q * Ward.read u (Gram.pad μ x) w - t) 0 ∂cond (a.law N) e

/-- Rendering context with Iris. -/
structure Concert (p : House l D v) (s : Scalar T) (c : Compass (amber U R X))
    (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat)
    (oc : On j (a.atIndex i) e) (μ : J ↪ N)
    (d : Display r S D X g)
    (x₀ : S.M X₀) (o : Lens g X₀ (i.w.eval X))
    (ink : Pigment G) (ink' : Pigment (Raw U R)) (z : Iris i S g B Λ J) : Prop
    extends Lucid r s c oc μ x₀ o ink z, d.Working p x₀ o k ρ where
  tight : TightAF g
  transfer (a Z) : (amber U R).map (g.map (ink a Z)) = ink' a _
  harmony : Harmonious r.g ink' s
  valid : s.Valid
  pos : 0 < len _ B
  crossings : Crossings s r.g
  venue : r.Venue p

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
