module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.VistaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crossing

/-!
# Single-word photo contract for Vistas

An exposure identifies a camera as a corner of a root display.
A View also has the proper compass beacon; by Crossing this suffices
to identify it with a realization of the modeled diagram, and hence
produce labels, pricing and visibility.

Seats for all compact moves at once, from a base View.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I} [U.CI]
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

namespace Track

variable (r)
abbrev trace : Spec.Trace T.G (Raw U R) := ⟨r.g,r.tight⟩

/-- Placement on a Clear object. -/
abbrev Spot (Q : T.B) (B : Clear U R) := r.trace.Place Q (amber U R B)

variable {r} {A B : Clear U R} {Q : T.B}

/-- Camera of a placement. -/
abbrev cam (x : r.Spot Q B) : r.Visit B := ⟨_,⟨x⟩⟩

variable (r p)

/-- Identification as an integral direct summand in some root camera. -/
def Exposed (q : Port D A) (j : Mor B A) (x : r.Spot Q B) : Prop :=
  ∃ z : r.Visit A, r.Fit p q z ∧ ∃ f g,
    (cam x).send z f = (amber U R).map j ∧ f ≫ₐ g = aid _

/-- Assigned cells after placement agree with cuts of Clear. -/
def Projects {Y : Type} [MeasurableSpace Y] (m : Meter (Sb B) Y)
    (x : r.Spot Q B) (n : Spec.Label Q Y) : Prop :=
  ∀ E, r.trace.point x (n.cell E) = (amber U R).sub (m.cell E)

end Track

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


def Preset.root {w : Tree} (t : Preset D X M w) := wordPort w t.a

/-- Anchor to ambient word, in Raw. -/
def Track.anchor {w : Tree} (r : Track l) (j : Mor B (w.eval X))
    {Q} (x : r.Spot Q B) :=
  x.hom ≫ₐ (amber U R).map j ≫ₐ (amberLens X w).i.hom

/-- Axis of a mark. -/
def markAxis (i : Atlas.Index N) (μ : J ↪ N) (u : J) : i.w.channel :=
  (i.e (μ u), 0)

/-- Arithmetic diagram with exposure and beacon. -/
structure View (r : Track l) (p : House l D v) (s : Scalar T)
    (c : Compass (amber U R X))
    (i : Atlas.Index N) (t : Preset D X M i.w) (j : Mor B (i.w.eval X)) (μ : J ↪ N)
    (A : Diagram J T.B) (x : r.Spot (A 0) B) : Prop where
  horiz : s.Horizontal A
  exposed : r.Exposed p t.root j x
  beacon : Beacon (A.post (fiber r.g)) (r.anchor j x)
    (c.amp i.w ∘ markAxis i μ)

/-- Selection of labels after event. -/
def extract {Y : Type} [MeasurableSpace Y]
    (onCorner : On j (a.atIndex i) e)
    {y : Ward M Λ N → Y} (hy : Measurable y) : Meter (Sb B) Y :=
  onCorner.sub.map y hy

/-- A hit at a knob setting. -/
def Hit (i : Atlas.Index N) (t : Preset D X M i.w) (u : N → Knob M) : Prop :=
  t.hit = aim (u ∘ i.e.symm)

/-- Price formula after reading y on event e. -/
def Priced (a : Atlas M Λ X) (i : Atlas.Index N)
    (t : Preset D X M i.w) (μ : J ↪ N) (e : Set (Ward M Λ N))
    {Y : Type} [MeasurableSpace Y] (y : Ward M Λ N → Y)
    (A : Diagram J T.B) (n : Spec.Label (A 0) Y) : Prop :=
  ∀ u, Hit i t u → ∀ (x : J → ℤ) E, MeasurableSet E →
    (A.price n (fun j => (x j : ℂ)) (fun j => (x j : ℂ)) E).re =
      ∫ z in y ⁻¹' E, Ward.read u (Gram.pad μ x) z ∂cond (a.law N) e

/-- Visibility test on double exposures. -/
def Glint (r : Track l) (a : Atlas M Λ X) (i : Atlas.Index N)
    (t : Preset D X M i.w) (μ : J ↪ N) (e : Set (Ward M Λ N))
    (A A' : Diagram J T.B) (x : r.Spot (A 0) B) (x' : r.Spot (A' 0) B) : Prop :=
  ∀ u, Hit i t u → ∀ z, z ≠ 0 → ∀ q, q = -2 ∨ q = 2 →
    let W := Spec.theta q z
    ∃ (h : Spec.Mask A W) (h' : Spec.Mask A' W),
      Dense {v |
        let K := r.trace.point x (h.gt v)
        K = r.trace.point x' (h'.gt v) →
        Plain D K ∧
        (ClearCut K → Bundle.dPlus (A W) v ≤ brank (A 0) *
          ∫ w, max (q * Ward.read u (Gram.pad μ z) w - v) 0 ∂cond (a.law N) e)}

/-- A fixed Clear diagram and Seat assignments for realizing it. -/
structure Seats (D : R.wires.SubRightAct (TimeGroup H)) (cost : I → ℝ)
    (J : Type) [Fintype J] (B : Spindle.Clear U R) where
  Y : Diagram J (Spindle.Clear U R)
  center : IsoA (Y 0) B
  seat (W) : Track.Seat D cost (Y W)

namespace Seats
variable {cost : I → ℝ} (S : Seats D cost J B)

abbrev Spots (r : Track l) (A : Diagram J T.B) :=
  ∀ W, r.Spot (A W) (S.Y W)

variable {A : Diagram J T.B}

def base (z : S.Spots r A) : r.Spot (A 0) B :=
  (z 0).trans ((amber U R).iso S.center)

/-- Realized after a move. -/
structure Seated (p : House l D v) (ζ) (z : S.Spots r A) : Prop where
  fit (W) : r.Fit p ((S.seat W).a.run ζ) (Track.cam (z W))
  arr {W V} (f : Division.Arrow W V) :
    (Track.cam (z W)).send (Track.cam (z V)) (A.map f) =
      (amber U R).map (S.Y.map f)

end Seats

/-- What we get at a word. -/
structure Factory (r : Track l) (p : House l D v) (s : Scalar T)
    (c : Compass (amber U R X))
    (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat) (a : Atlas M Λ X)
    (i : Atlas.Index N)
    {e : Set (Ward M Λ N)} {j : Mor B (i.w.eval X)}
    (onCorner : On j (a.atIndex i) e)
    (t : Preset D X M i.w) : Prop where
  neutral {Q} {x : r.Spot Q B} : r.Exposed p t.root j x → Bundle.Neutral Q
  idle {z : r.Visit B} : t.Idle → r.Fit p (.idle D B) z → r.Exposed p t.root j z.lens.i
  unique {Q Q'} {x : r.Spot Q B} {x' : r.Spot Q' B} :
    r.Exposed p t.root j x → r.Exposed p t.root j x' →
      ∃ h : IsoA Q Q', x = r.trace.pre x' h
  label {Q} {x : r.Spot Q B}
      {Y : Type} [MeasurableSpace Y] {y : Ward M Λ N → Y}
      (hy : Measurable y) :
    r.Exposed p t.root j x →
      ∃ n, r.Projects (extract onCorner hy) x n ∧ Spec.Clear n
  seats {J : Type} [Fintype J] (μ : J ↪ N) :
    ∃ S : Seats D t.fee J B,
      ∀ ζ, Paced U ζ → ∀ t', t.Slide t' ζ → t'.Offer k ρ →
        ∃ A z, S.Seated p ζ z ∧ View r p s c i t' j μ A (S.base z)
  price {J : Type} [Fintype J] {μ : J ↪ N}
      {A} {x} (h : View r p s c i t j μ A x)
      {Y : Type} [MeasurableSpace Y] {y : Ward M Λ N → Y} (hy : Measurable y) :
    ∃ n, r.Projects (extract onCorner hy) x n ∧ A.Paints n ∧ Priced a i t μ e y A n
  glint {J : Type} [Fintype J] {μ : J ↪ N}
      {A} {x} (h : View r p s c i t j μ A x)
      {t'} {A'} {x'} (h' : View r p s c i t' j μ A' x') :
    t'.Offer k ρ → t.Duo k t' → Glint r a i t μ e A A' x x'

/-- All-word input to manufacturing a Packet. -/
structure Panorama (r : Track l) (p : House l D v) (s : Scalar T)
    (c : Compass (amber U R X))
    (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat) (a : Atlas M Λ X) : Prop where
  woven : a.Woven
  steady : c.Steady
  venue : r.Venue p
  idle (Y : Spindle.Clear U R) : (Port.idle D Y).Valid
  valid : s.Valid
  crossings : Crossings s r.g
  factory {N : Type} [Fintype N] [Nonempty N]
    {i : Atlas.Index N} {B} {j : Mor B (i.w.eval X)} {e}
    (h : On j (a.atIndex i) e) (pos : 0 < len _ B)
    {t : Preset D X M i.w} (ht : t.Offer k ρ) : Factory r p s c k ρ a i h t

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
