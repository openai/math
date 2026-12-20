module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Input
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainAPI

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge
open OAI.NumberTheory.HeckeWeil.AR Energy Frames Filter Topology

universe u

namespace Data
variable (A : Data) (c : FChain A.L)

/-- Valid grading. -/
structure Graded : Prop where
  strict : c.Strict
  reg : A.d.ChainReg c
  good : (A.d.grade c).EIGood A.e

def gradedTest (i : Bool) (z : Param A.r) : Deg c.Gr ℝ :=
  (A.d.grade c).test (A.test i z)

def g (i : Bool) (z : Param A.r) (a : c.ι) : ℝ :=
  (A.test i z).dot (A.d.means c a)

def center (i : Bool) (z : Param A.r) : OAI.NumberTheory.ShaFiniteness.F c.Gr :=
  c.center (A.g c i z)

def gram (i j : Bool) (z u : Param A.r) : ℝ :=
  ∑ a, c.mass a * (A.g c i z a * A.g c j u a)

def cgram (z u : Param A.r) : ℝ :=
  A.lane.dot (A.lane.c z) (A.lane.c u)

def moment (j : ℕ) (z : Param A.r) : ℝ :=
  ∑ a, A.lane.w a * (A.lane.c z a) ^ (2 * j + 2)

def residual (i : Bool) (z : Param A.r) : ℝ :=
  dist (A.gradedTest c i z).opt (A.center c i z)

def centeredEnergy (i : Bool) (z : Param A.r) : ℝ :=
  2 * (A.gradedTest c i z).s - A.gram c i i z z

end Data

/-- Asymptotic output.

Parameters and column count are held fixed in each of these limits.
Only the coordinate moment bounds and covariance coefficient are
required uniform in column count.
-/
structure Output (l : Filter ℕ) (κ : Bool → ℝ) (A : ℕ → Data)
    (α : ℝ) (M : ℕ → ℝ)
    (c : ∀ n, FChain (A n).L)
    {m : ℕ} (W : ∀ n, Col (A n).r m) : Prop where
  graded (n) : (A n).Graded (c n)
  c_bound (s : Param m) :
    ∃ B, ∀ᶠ n in l, (A n).cgram (eval (W n) s) (eval (W n) s) ≤ B
  g_bound (i) (s : Param m) :
    ∃ B, ∀ᶠ n in l,
      (A n).gram (c n) i i (eval (W n) s) (eval (W n) s) ≤ B
  moment (j : ℕ) (k k' : Fin m) :
    ∀ᶠ n in l, (A n).moment j ((W n).1 k, (W n).2 k') ≤ M j
  err (i j) (s t : Param m) :
    Tendsto (fun n ↦
      (A n).eError i j (eval (W n) s) (eval (W n) t)) l (𝓝 0)
  covariance (i j) (s t : Param m) :
    Tendsto (fun n ↦
      (A n).gram (c n) i j (eval (W n) s) (eval (W n) t) -
        (A n).cgram (eval (W n) s) (eval (W n) t))
      l (𝓝 (α * (J s t ^ 2 + kij κ i j / 2 * J s s * J t t)))
  residual (i) (s : Param m) :
    Tendsto (fun n ↦ (A n).residual (c n) i (eval (W n) s)) l (𝓝 0)
  energy (i) (s : Param m) :
    Tendsto (fun n ↦ (A n).centeredEnergy (c n) i (eval (W n) s)) l (𝓝 0)

/-- Simultaneous Gaussian frames (applied form). -/
class Extraction : Prop where
  extract {l : Ultrafilter ℕ} {κ : Bool → ℝ} {A : ℕ → Data.{u}} :
    (l : Filter ℕ) ≤ atTop → Input l κ A →
    ∃ (α : ℝ) (M : ℕ → ℝ), 0 < α ∧
      ∀ m : ℕ, 2 ≤ m →
      ∀ S : (n : ℕ) → Set (Col (A n).r m), (∀ n, Dense (S n)) →
        ∃ c W, (∀ n, W n ∈ S n) ∧ Output l κ A α M c W

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
