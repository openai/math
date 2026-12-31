module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Gust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel

/-!
# Two kinds of flight estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-!
Consider a pair of axes y and z. If a solution is invisible by
all finite readings (STAMP with infinity dropped), it has
regular prefixes (supported only at infinity). Suppose extending
by x preserves invisibility.

View x also as a spectator; vary its width through positive widths
by pole twists `v`. We will need:

* x prefixes compatible even on suffix solutions (a special case
  of changing x twist in raising direction);
* two estimates of transfer, long-delay and bounded-delay, with
  some care for the latter that the cost of shrinking a tiny tail
  can be included in the budget.
-/

variable {E : Point}

/-- One reel per regular prefix depth (unused entry 0) per axis y,z. -/
structure Flight (E : Point) where
  q : Purse
  S : Reel E
  X : Reel E
  Y : Fin 2 → ℕ → Reel E
  y (z k) : S.Readout (Y z k)
  x (v) (k : ℕ) : (S.T v).X →ₗ[E.R] (X.T (q.pay v k)).X

namespace Flight
variable (F : Flight E)

/-- From y(d) on an x-width possibly large, extract the unit x-prefix.
Convention: if width one already, this cut should be identity up to
transport. -/
def read (z d v) : (F.S.T v).X →ₗ[E.R] ((F.Y z d).T (F.q.pay v 1)).X :=
  ((F.Y z d).cut _ _ Pin.H).comp (F.y z d v)

/-- Reading lands in the pulse r-cube. -/
def Lite (z : Fin 2) (d : ℕ) (v) (r : ℝ) : Set (F.S.T v).X :=
  F.read z d v ⁻¹' ((F.Y z d).T _).B r

def Yoke (a : ℝ) (z : Fin 2) (v) : Set (F.S.T v).X :=
  {s | ∀ k, 0 < k → F.y z k v s ∈ ((F.Y z k).T v).B (a * gust k)}

def Xeno (a : ℝ) (v) : Set (F.S.T v).X :=
  {s | ∀ k, 0 < k → F.x v k s ∈ (F.X.T _).B (a * gust k)}

def High (v) (h : ℕ) (r : ℝ) : Set (F.S.T v).X :=
  F.x v h ⁻¹' (F.X.T _).B r

structure Laws : Prop where
  pref (v) (k l : ℕ) : 1 ≤ span v → 0 < k → k ≤ l → ∀ s, F.x v k s =
    F.X.cut _ _ ((k : ℝ) • Pin.H) (F.x v l s)
  suffix (w v) (j k l : ℕ) : 1 ≤ span w → v = w + (j : ℝ) • Pin.H → 0 < k → l = k+j →
    ∀ s, F.x v l (F.S.i _ _ s) = F.X.i _ _ (F.x w k s)
  long (a : ℝ) : 1 ≤ a → ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ℕ), 1 ≤ h → ∀ H : ℝ, 0 ≤ H →
    ∀ v, 1 ≤ span v →
      E.h (F.Yoke a 0 v) (F.High v h (Real.exp (C * (1 + H)^2) / Real.sqrt h)) ≤
        .ofReal (C * h * Real.exp (-H))
  back (z d) (a ε : ℝ) : 0 < d → 1 ≤ a → 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ v, 1 ≤ span v → ∀ r R : ℝ, 0 < r → r ≤ R →
      E.h (F.Xeno (a*r) v ∩ F.Lite z d v R) (F.Lite z d v (C*r)) ≤
        .ofReal (C + ε * Real.log (R/r))

end Flight
