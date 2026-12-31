module

public import OAI.Geometry.Langlands.EF.Assembly.API
public import OAI.Geometry.Langlands.EF.Shrink.API

/-!
# Ports for the diagonal identity
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable (s : Scale) (k : ℕ)

-- query, label (from tag removal), dial (shell setting), universal code
abbrev QLane := Bool × s.Cost
abbrev SLane := BitVec (s.tiny 12 / s.H)
abbrev ALane := Assembly.Setting s
abbrev DLane := BitVec (s.tiny 4 / s.H - (1 + s.h^2))

abbrev Query := s.Lane → QLane s
abbrev Label := s.Lane → SLane s
abbrev Dial := s.Lane → ALane s
abbrev Code := s.Lane → DLane s

-- state p=(q,a,τ); its per-lane type
abbrev State := Query s × Dial s × Label s
abbrev PLane := QLane s × ALane s × SLane s

-- Payload per lane; exterior of page tensors per lane
abbrev Payload := DLane s × PLane s
abbrev Exterior := Assembly.Rail s k × Payload s

abbrev AxWord := s.Lane → BitVec (s.e / s.H)
abbrev Frame := (Fin k × Bool) → AxWord s

abbrev Shell (β : Type) [Bits β] := Assembly.Kit s k (Payload s) β
abbrev Layout := Page.Layout s (Exterior s k)

abbrev Coeff := Query s × Dial s × s.Cost → ℤ
abbrev Fee := Label s × s.Cost → ℤ

-- interface of universal tensor, per lane
abbrev ULane := QLane s × PLane s

-- the universal tensor, including code as open pins
abbrev Board := (s.Lane → ULane s × DLane s) → ℤ

variable {s k}

def lanes : State s ≃ (s.Lane → PLane s) where
  toFun p l := (p.1 l, p.2.1 l, p.2.2 l)
  invFun x := (fun l => (x l).1, fun l => (x l).2.1, fun l => (x l).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def payload (d : Code s) (p : State s) (l : s.Lane) : Payload s :=
  (d l, lanes p l)

def port (r : Frame s k) (d : Code s) (p : State s) (l : s.Lane) : Exterior s k :=
  (fun i => r i l, payload d p l)

def queryId : Query s := fun _ => (false, 0)
def regular (j : s.Cost) : Query s := fun _ => (true, j)

def wt (j : s.Cost) : ℚ := 2 ^ s.exp j

def C (f : Coeff s) (q : Query s) (a : Dial s) : ℚ :=
  ∑ᶠ j, wt j * f (q, a, j)

def B (b : Fee s) (τ : Label s) : ℚ :=
  ∑ᶠ j, wt j * b (τ, j)

def U (u : Board s) (d : Code s) (q : Query s) (p : State s) : ℚ :=
  u (fun l => ((q l, lanes p l), d l))

def frameTarget (r : Frame s k) : ℚ :=
  iv (∀ i l, r (i,false) l = r (i,true) l)

def G (l : Layout s k) (o : Shrink.Output s)
    (r : Frame s k) (d : Code s) (j : s.Cost) (p : State s) : ℚ :=
  o.eval j (l.pins (port r d p))

/-- Diagonal code chosen. -/
structure Aligned (u : Board s) (d : Code s) (f : Coeff s) (b : Fee s) : Prop where
  unit : ∑ᶠ p, U u d queryId p = 1
  regulars (q : Query s) (a : Dial s) (τ : Label s) :
    ∑ᶠ j, wt j * U u d (regular j) (q, a, τ) = C f q a * B b τ
  small (q p) : Tame s.e (U u d q p)

variable {β : Type} [Bits β]

def H (w : Shell s k β) (r : Frame s k) (d : Code s) (a : Dial s) (p : State s) : ℚ :=
  w.eval a (port r d p)

/-- Coefficient for assembled expansion, with exponent. -/
structure Assembled (l : Layout s k) (w : Shell s k β) (o : Shrink.Output s)
    (m cap : ℕ) (f : Coeff s) : Prop where
  tv : TV (s.tiny 7) f
  support (q a j) : f (q, a, j) ≠ 0 → w.Legal m a ∧ (s.exp j).natAbs ≤ cap
  decomp (r d p) (κ : Query s → ℚ) :
    (∑ᶠ q, ∑ᶠ a, H w r d a p * (C f q a * κ q)) =
      frameTarget r * κ queryId + ∑ᶠ j, G l o r d j p * κ (regular j)

end OAI.Geometry.Langlands.EF.Glue
