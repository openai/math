module

public import OAI.NumberTheory.BSD.C11.D.Random.Core
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

variable {T ι : Type}

/-- Horizontal twist degree. -/
def horDeg (n : ℤ) (ι : Type) [Fintype ι] : ℤ :=
  n + Fintype.card ι

/-- Vertical twist degree. -/
def verDeg [Fintype ι] (n : ℤ) (r : ι → ℤ) : ℤ :=
  n + ∑ i, (r i)^2

/-- Crossings count. -/
def crosses [Fintype ι] (r : ι → ℤ) (i : ι) : ℤ :=
  ∑ j, (r i - r j)^2

/-- Base twist degree on a graph, before adding graph matrices. -/
def graphBase (n r : ℤ) : ℤ :=
  n * (1 + r ^ 2)

/-- Twist degree on a graph. -/
def graphDeg [Fintype ι] (n : ℤ) (r : ι → ℤ) (i : ι) : ℤ :=
  graphBase n (r i) + crosses r i

variable [AddCommGroup T] {C : Stage} {V : C.Obj}

/-- Restriction to a curve. Evaluations agree at the level of cuts. -/
structure Face (sheet : Row (T × T) V) (path : T → T × T)
    (wing : Wing T V) (d : ℤ) where
  twist : ℤ × T
  fst : twist.1 = d
  restr : sheet.W ⟶ₒ (wing.row twist).W
  eval (A : sheet.W.Cut) (t : T) :
    ((wing.row twist).eval t).map (restr.map A) = (sheet.eval (path t)).map A

namespace Face

variable {sheet : Row (T × T) V} {path : T → T × T} {wing : Wing T V} {d : ℤ}

abbrev row (f : Face sheet path wing d) : Row T V :=
  wing.row f.twist

end Face

/-- Sheet and its faces. -/
structure Mesh [Fintype ι] (n : ℤ) (r : ι → ℤ)
    (h v : Wing T V) (g : ι → Wing T V) where
  sheet : Row (T × T) V
  detect (a : sheet.W) : (∀ p, sheet.eval p a = 0) → a = 0
  hor (z : T) : Face sheet (fun s => (s, z)) h (horDeg n ι)
  ver (s : T) : Face sheet (fun z => (s, z)) v (verDeg n r)
  graph (i : ι) (b : T) :
    Face sheet (fun z => (b + r i • z, z)) (g i) (graphDeg n r i)

variable {L : Type*} [RankLat L]

/-- Unordered crossing potential. -/
def pairBonus [Fintype ι] (r : ι → ℤ) (F : ι → L) : ℝ :=
  (∑ i, ∑ j, ((r i : ℝ) - r j)^2 * len (F i ⊓ F j)) / 2

/-- Potential for graph constraints. -/
def bonus [Fintype ι] (r : ι → ℤ) (pay : ι → L → ℝ) (F : ι → L) : ℝ :=
  (∑ i, pay i (F i)) + pairBonus r F

/-- Covering order. -/
def N (m : ℕ+) : ℕ := (m : ℕ)^2

/-- Width scaled by covering order. -/
def span (m : ℕ+) (B : ℕ) : ℤ := (N m : ℤ) * B

variable {X : Type} [AddCommGroup X]

def base (d : X → Degree L) (e : X → X → ℝ) (x y : X) (B : ℕ) : ℝ :=
  (B : ℝ)^2 * total L + B * ((d x).d ⊤ + (d y).d ⊤) + e x y

/-- Value on one graph, before adding graph matrices. -/
def single (d : X → Degree L) (x y : X) (B : ℕ) (r : ℤ) (F : L) : ℝ :=
  (d (y + r • x)).d F + B * (1 + (r : ℝ)^2) * len F

/-- Payment for each graph. -/
def pay (d : X → Degree L) (x y : X) (m : ℕ+) (B : ℕ) (r : ι → ℤ) (i : ι) (F : L) : ℝ :=
  N m * single d x y B (r i) F

variable [Sites T] [C.Full]

/-- The wing at enlarged probe. -/
def scaled (A : Atlas T X V) (m : ℕ+) (x : X) : Wing T V :=
  A.wing ((m : ℕ) • x)

abbrev Frame [Fintype ι] (A : Atlas T X V) (x y : X) (m : ℕ+) (B : ℕ) (r : ι → ℤ) :=
  Mesh (span m B) r (scaled A m x) (scaled A m y)
    (fun i => scaled A m (y + r i • x))

/-- Surface input. For sufficiently large width `B`,
the sheet rank follows the positive definite determinant formula. -/
def RR (A : Atlas T X V) (d : X → Degree V.Cut) (e : X → X → ℝ) : Prop :=
  ∀ x y, ∀ᶠ B : ℕ in Filter.atTop, ∀ m : ℕ+, ∀ (ι : Type) [Fintype ι] (r : ι → ℤ),
    ∃ M : Frame A x y m B r, M.sheet.W.vol =
      (N m : ℝ)^2 * base d e x y B + bonus r (pay d x y m B r) (fun _ => ⊤)

end OAI.NumberTheory.BSD.C11.D.Surface
