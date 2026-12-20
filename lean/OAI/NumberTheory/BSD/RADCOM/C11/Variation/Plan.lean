module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

abbrev Position (D : Type) := QCol D × ℝ

structure Plan (L : Type*) [RankLat L] (D : Type) where
  c : Cell L D
  β : Beta
  e : QEuler D
  Y : HMat D
  T : F L
  P : F L
  t : Levels
  g : Levels
  k : Levels
  x : QCol D
  u : QCol D
  v : Fin g.n → QCol D
  J : Position D → ℝ
  /-- Bound on the interior boundaries -/
  R : ℝ
  /-- Allowing twists; then we require F=T and lowest knot 0 -/
  twisting : Prop

def secant (k : Levels) (a b : ℝ) (j : Fin k.n) :=
  a * (k j.succ + k j.castSucc) + b

namespace Plan
variable (s : Plan L D)

abbrev Bin := Fin s.g.n
abbrev Knot := Fin (s.k.n + 1)
abbrev Edge := Fin s.k.n
abbrev Stage := (Fin (s.g.n + 1))ᵒᵈ

def node (n : s.Stage) : L := cut s.P (s.g n.ofDual)
abbrev lo (i : s.Bin) : s.Stage := OrderDual.toDual i.succ
abbrev hi (i : s.Bin) : s.Stage := OrderDual.toDual i.castSucc
abbrev A (i : s.Bin) := s.node (s.lo i)
abbrev B (i : s.Bin) := s.node (s.hi i)

def mass (i : s.Bin) := len (s.B i) - len (s.A i)
def inc (i : s.Bin) := s.c.d.deg (s.B i) - s.c.d.deg (s.A i)
def score (i : s.Bin) := s.g i.castSucc

def a : ℝ := s.β.val⁻¹
def curve := s.a * s.Y.quad s.u
def offset (i : s.Bin) := s.Y.mat * s.v i
def fee (i : s.Bin) := s.a * s.Y.quad (s.v i)
def drift (i : s.Bin) := 2 * s.a * ⟪s.u, s.offset i⟫
def z (i : s.Bin) := secant s.k s.curve (s.drift i)
def mix (i : s.Bin) := 2 * ⟪(s.inc i).mat * s.x, s.offset i⟫

abbrev vertical := (s.c.test s.Y).charge s.T 1

structure Bid (p : Position D) (f : F L) : Prop where
  reg : (s.c.h p.1).FinReg f
  le : s.J p ≤ (s.c.h p.1).fd f + p.2 * len f - s.curve * dist s.T f ^ 2
  knots : ∀ᵐ r ∂(displ s.T f), r ∈ Set.range s.k ∧ r ≤ s.k.hi - 1
  eq : s.twisting → f = s.T

structure Valid : Prop where
  base : s.c.Base
  fit : s.c.Fit s.β
  dual : s.c.Dual s.β s.e
  y : 0 ≤ s.Y
  direction : s.Y.mat * s.u = (2:ℝ)⁻¹ • s.x
  pos : 0 < s.curve
  support : s.t.Supports s.T
  charge : s.c.d.FinReg s.T
  winner (r : ℝ) : s.c.d.Reg (cut s.P r)
  best (r : ℝ) {U : L} : s.c.d.Reg U →
    s.vertical.score r U ≤ s.vertical.score r (cut s.P r)
  bins : 0 < s.g.n
  bot : cut s.P s.g.hi = ⊥
  top : cut s.P s.g.lo = ⊤
  mesh : s.g.mesh ≤ 1
  edges : 0 < s.k.n
  twists (i) : ¬ s.twisting → s.v i = 0
  low : s.twisting → s.k.lo = 0
  bound (i j) : |s.z i j| ≤ s.R
  nonneg : 0 ≤ s.R
  cont : Continuous s.J
  bid (p) : ∃ f, s.Bid p f

def err : ℝ := s.R * s.g.mesh * total L

def Estimate : Prop :=
  s.e s.x.cov s.Y + s.J (s.x,0) +
      (∑ i, (s.mix i - s.fee i * s.mass i)) - s.err ≤
    (s.c.probe s.x).fd (s.g.round s.P)

end Plan

def KnotTheorem : Prop :=
  ∀ {L : Type*} [RankLat L] {D : Type} [Finite D] (s : Plan L D), s.Valid → s.Estimate

/-- Charge penalties from flag levels. -/
def charges (t : Levels) (T : F L) : Pens (Fin t.n) L :=
  ⟨t.jump, fun i => cut T (t i.succ)⟩

def lower (N : ℝ) {n : ℕ} (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (-N) z
def higher (N : ℝ) {n : ℕ} (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc z N

def width (N : ℝ) {n : ℕ} (z : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  higher N z j - lower N z j

def translate (N : ℝ) (p : Position D) : Position D :=
  (p.1, N + p.2)

namespace Plan
variable (s : Plan L D)

abbrev first : s.Knot := Fin.last _

/-- Use the high strike only in the first step of the bin. -/
def strike (i : s.Bin) (j : s.Knot) :=
  if j = s.first then s.g i.succ else s.score i

def move (N : ℝ) (i : s.Bin) (j : s.Knot) : Move s.Stage where
  lo := s.lo i
  hi := s.hi i
  mass := width N (s.z i) j
  rest := Pi.single (s.lo i) (N + lower N (s.z i) j) +
    Pi.single (s.hi i) (N - higher N (s.z i) j)

def offer (i : s.Bin) (j : s.Knot) : Offer D L (Fin s.t.n) where
  rate := s.t.hi - s.strike i j
  pen := charges s.t s.T
  twist := s.v i + s.k j • s.u

abbrev Step := s.Bin × s.Knot

abbrev changeAt (N : ℝ) (i : s.Bin) (j : s.Knot) :=
  delta s.c.h s.node (s.move N i j)

def centered (N : ℝ) (p : Position D) (i : s.Bin) (j : s.Knot) :=
  s.changeAt N i j (translate N p) - if j = 0 then N * s.mass i else 0

def flow (i : s.Bin) (j : s.Knot) := dir s.a s.Y (s.offer i j).twist

def rent (i : s.Bin) (j : s.Knot) := s.k j + s.score i

def due (p : Position D) :=
  s.e p.1.cov s.Y + s.J p + s.curve * s.k.lo^2 * total L - s.err

def Balance (Ω : Set (Position D)) (d : Position D → s.Bin → s.Knot → ℝ) :=
  DivBound Ω
    (fun p => ∑ i, ∑ j, d p i j • s.flow i j)
    (fun p => (∑ i, ∑ j, d p i j * s.rent i j) - s.due p)

def Zone (N : ℝ) : Set (Position D) := translate N ⁻¹' region s.a (2*N)

end Plan

/-- Core path inequality at finite width. -/
def FiniteBalance : Prop :=
  ∀ {L : Type*} [RankLat L] {D : Type} [Finite D] (s : Plan L D),
  s.Valid → ∀ N > s.R, s.Balance (s.Zone N) (s.centered N)

end OAI.NumberTheory.BSD.RADCOM.Variation
