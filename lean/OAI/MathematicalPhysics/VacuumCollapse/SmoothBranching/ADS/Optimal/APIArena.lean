module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean

/-!
# Dirac energy estimate: periodic cancellation

Cut for the exponent-optimality proof (ADa2). Here is a key energy
estimate for a Dirac system on the cylinder, for the doubled evolution.
Like the high energy estimate of ADP exploiting parity by normal form;
the version here works directly over a period instead of constructing a
global conjugation of the unknown.

Each field has two sides, represented by a boolean argument followed by
the evaluation point in the **north** for both: `false` at the point,
`true` at its antipode. The round-cylinder frame is antipode invariant.
Thus derivatives and costs on each side are identical in form. Smoothness
on a side via global extension. `Seam` says they agree at the equator;
`Stitched` that the same holds for derivative words through a given
length.

`ArenaAPI` is the energy-estimate cut. It concerns a trajectory with
small coefficients and temporal derivatives through order `d`. High
temporal derivatives are treated by exploiting spacetime parity;
coefficient parity in turn requires weak parity control on the
solution (`Gate`). This turns out not to be circular: an unaveraged
linear estimate on bounded intervals can already provide enough
solution parity to trigger the gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-- State space after packaging electric and magnetic components. -/
abbrev Fiber := EuclideanSpace ℂ (Fin 4 × Fin 3)

abbrev Endo := Fiber →L[ℂ] Fiber

abbrev Side (E : Type) := Bool → ESU → E

def anti (p : ESU) : ESU := (p.1, -p.2)

variable {E : Type}

/-- Read at an actual point. -/
def whole (u : Side E) (p : ESU) : E :=
  if 0 ≤ ESU.z p then u false p else u true (anti p)

def Seam (I : Set ℝ) (u : Side E) : Prop :=
  ∀ s p, p.1 ∈ I → ESU.z p = 0 → u s p = u (!s) (anti p)

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def dw (w : List (Fin 4)) (u : Side E) : Side E :=
  fun s => Ederivs w (u s)

def diff (i : Fin 4) (u : Side E) := dw [i] u

def time (j : ℕ) (u : Side E) := dw (List.replicate j 0) u

structure Stitched (k : ℕ) (I : Set ℝ) (u : Side E) : Prop where
  smooth : ∀ s, Cm ESU ∞ (u s)
  seam_dw (w : List (Fin 4)) (hw : w.length ≤ k) : Seam I (dw w u)

def Δ (u : Side E) : Side E :=
  fun s p => u s p + u (!s) (ahead p)

/-- Piecewise box Sobolev control. -/
def Pay (k : ℕ) (t r : Hy ℝ) (u : Hy (Side E)) : Prop :=
  ∀ s : Bool, cost k t (u s) ≲ r

/-- Little-oh through temporal derivatives. -/
def Small (k : ℕ) (t r : Hy ℝ) (u : Hy (Side E)) : Prop :=
  ∀ j ≤ k, ∀ s : Bool, cost 0 t (time j u s) ≺ r

end

/-- Free Dirac matrices (in units with detuned order-zero term -1). -/
structure Clifford where
  γ : Fin 3 → Endo
  symm : ∀ j, IsSelfAdjoint (γ j)
  rule : ∀ i j, γ i * γ j = (if i = j then 1 else 0) -
    Complex.I • ∑ k, eps3 i j k • γ k

/-- Coefficient fields and solution. Stores *deviations* g, s, r, e.
Here `s` is the offset to the symmetrizer; `r` the speed shift; and
`e` the dispersion offset. `f` is an additional lower term. -/
structure Play where
  g : Fin 3 → Side Endo
  s : Side Endo
  r : Fin 3 → Side ℂ
  e : Fin 3 → Fin 3 → Side ℂ
  f : Side Endo
  z : Side Fiber

def Play.G (P : Play) (c : Clifford) (i : Fin 3) : Side Endo :=
  fun h p => c.γ i + P.g i h p

def Play.S (P : Play) : Side Endo :=
  fun h p => 1 + P.s h p

def Play.K (P : Play) (c : Clifford) (i : Fin 3) : Side Endo :=
  fun h p => P.G c i h p - P.r i h p • (1 : Endo)

def freq (i : Fin 3) (u : Side Fiber) : Side Fiber :=
  (-Complex.I) • diff i.succ u

structure Plays (c : Clifford) (I : Set ℝ) (P : Play) : Prop where
  g : ∀ i, Stitched 2 I (P.g i)
  s : Stitched 2 I P.s
  r : ∀ i, Stitched 2 I (P.r i)
  e : ∀ i j, Stitched 2 I (P.e i j)
  f : Stitched 1 I P.f
  z : Stitched 0 I P.z
  herm : ∀ h, ∀ p ∈ iSlab I, IsSelfAdjoint (P.S h p)
  symm : ∀ i h, ∀ p ∈ iSlab I, IsSelfAdjoint (P.S h p * P.G c i h p)
  square : ∀ i j h, ∀ p ∈ iSlab I,
    P.K c i h p * P.K c j h p + P.K c j h p * P.K c i h p =
      (if i = j then 2 else 0) + P.e i j h p • (1 : Endo)
  wave : ∀ h, ∀ p ∈ iSlab I,
    Complex.I • diff 0 P.z h p =
      (∑ i, P.G c i h p (freq i P.z h p)) - P.z h p + P.f h p (P.z h p)

structure Gentle (d : ℕ) (t ε : Hy ℝ) (P : Hy Play) : Prop where
  g (i) : Pay (d+1) t ε ((P : Play).g i)
  s : Pay (d+1) t ε (P : Play).s
  r (i) : Pay (d+1) t ε ((P : Play).r i)
  e (i j) : Pay (d+1) t ε ((P : Play).e i j)
  f : Pay (d+1) t ε (P : Play).f
  z : Pay d t ε (P : Play).z

structure TurnsOver (d : ℕ) (t ε : Hy ℝ) (P : Hy Play) : Prop where
  g (i) : Pay d t (ε^2) (Δ ((P : Play).g i))
  s : Pay d t (ε^2) (Δ (P : Play).s)
  f : Pay d t (ε^2) (Δ (P : Play).f)
  z : Pay (d-1) t (ε^2) (Δ (P : Play).z)

structure Setup (c : Clifford) (d : ℕ) (ε a b : Hy ℝ) (P : Hy Play) : Prop where
  high : 1000 ≤ d
  pos : Ev (0 < (ε : ℝ))
  tiny : ε ≺ 1
  wide : Ev ((a : ℝ) + 20000 ≤ b)
  duration : (b - a) * ε^2 ≺ 1
  plays : Ev (Plays c (Icc a b) P)
  gentle (t : Hy ℝ) : Ev (Fits a b t) → Gentle d t ε P
  gate :
    (∀ t : Hy ℝ, Ev (Fits (a+100) (b-100) t) →
      ∀ j < d, Pay 0 t (ε^2) (time j (Δ (P : Play).z))) →
    ∀ t : Hy ℝ, Ev (Fits (a+1000) (b-1000) t) → TurnsOver d t ε P

/-- Persistence of small temporal energy. -/
class ArenaAPI : Prop where
  keep {c : Clifford} {d : ℕ} {ε a b : Hy ℝ} {P : Hy Play}
      (game : Setup c d ε a b P)
      (left : ∀ t : Hy ℝ, Ev (Fits a (a+5000) t) → Small d t ε (P : Play).z)
      (t : Hy ℝ) (fit : Ev (Fits (a+5000) (b-5000) t)) :
    Small d t ε (P : Play).z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
