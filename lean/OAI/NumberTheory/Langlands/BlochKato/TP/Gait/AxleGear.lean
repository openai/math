module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Yard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# The Gear equation

A gear is a single step of the edge equation: frequency p=2^k,
modulus mg p; amplify tangent inputs by gain p and round,
feed mesh with both tolerances adjusted by a knob.
The knob enables tuning the requested precision
(idiosyncratically, an existing knob on height:
raising the height bound leaves the label valid).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.High

open Scale Studio

def gain (p : ℕ) : ℕ := 2^(4*p)

def play (p : ℕ) : ℝ := 2^(3*p)

def drawbar (p : ℕ) : ℝ := Echo.factor p * play p

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} (dye : D.Pigment)
  (P : ∀ u, ProLattice D.E (D.tower u).Full) (T : TanShift D.E)
  (r : Echo.Radar K J)

def Signal.gear (s : Signal K) (knob : ℝ) :
    Set ((J → (P s.a).Fiber T) × (J → (P s.b).Fiber T)) :=
  -- Dye parameter vestigial (used to construct P in practice).
  let _ := dye
  (rim P T).Mesh s (mg s.p) (Echo.factor s.p) (r.comb s.p s.e) (r.sample s.p s.e)
    (gain s.p) (play s.p * knob) (drawbar s.p * knob)

variable (x y : ℕ) (l : Label K) (k : ℕ)

def Desk.signal : Signal K :=
  let a := r.span (dy k) l.e
  ⟨x, y, dy k, l.e, d.page x k, d.page y (l.next k),
    Wing.bank d x y k a, Wing.wharf d x y l k, Wing.yard d x y l k a⟩

/-- Slack factor for tests of exponential decay rates. -/
def Label.knob (p : ℕ) := Real.exp ((p : ℝ) / 100 / max 1 l.h)

def Desk.Gear :
    Set ((J → (P (d.page x k)).Fiber T) × (J → (P (d.page y (l.next k))).Fiber T)) :=
  (d.signal r x y l k).gear dye P T r (l.knob (dy k))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
