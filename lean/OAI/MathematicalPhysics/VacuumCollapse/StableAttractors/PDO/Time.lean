module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Bridge

/-!
# Time-dependent symbols

We use mixed regularity: `n` time derivatives with symbol bounds (each with required
phase-space derivatives). Estimates are uniform for time in an open set. Closed intervals can
be treated by extensions (no quantitative margin is needed to the open-set boundary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Time domain and derivative scale: one derivative is allowed a cost
`scale * L^cost` in the symbol estimates. -/
structure Clock where
  dom : ℋ (Set ℝ)
  isOpen : Ev (IsOpen dom)
  cost : ℝ := 0
  scale : ℋ ℝ := 1

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise time derivative. -/
def dt (a : ℝ → Symb d E) : ℝ → Symb d E :=
  fun t z => deriv (a · z) t

/-- Iterated time derivative. -/
def dts : ℕ → (ℝ → Symb d E) → ℝ → Symb d E
  | 0, a => a
  | n + 1, a => dt (dts n a)

/-- Time-dependent symbol through `n` time derivatives,
through `k` phase derivatives (default: all). -/
structure Plan.TS (P : Plan d) (T : Clock) (n : ℕ∞) (m : ℝ) (s : ℋ ℝ)
    (a : ℋ (ℝ → Symb d E)) (k : ℕ∞ := ⊤) : Prop where
  time (j : ℕ) : j ≤ n → Ev (∀ z, COn j (a · z) T.dom)
  joint (j : ℕ) (hj : j ≤ n) (w : List (Letter d)) (hw : w.length ≤ k) :
    Ev (∀ t ∈ T.dom, ∀ z,
      ContinuousAt (fun p : ℝ × (X d × X d) => pds w (dts j a p.1) p.2) (t, z))
  symbol (j : ℕ) (hj : j ≤ n) (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    P.S (m + j * T.cost) (s * T.scale ^ j) (dts j a t) k

/-- Time-dependent representation through `n` time derivatives. -/
structure Bridge.TRep (B : Bridge d) (T : Clock) (n : ℕ∞) (r : ℕ) (m : ℝ) (s : ℋ ℝ)
    (a b : ℋ (ℝ → Symb d E)) : Prop where
  rough : B.raw.TS T n m s a r
  smooth : B.TS T n m s b
  rep (j : ℕ) (hj : j ≤ n) (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    B.Rep r (m + j * T.cost) (s * T.scale ^ j) (dts j a t) (dts j b t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
