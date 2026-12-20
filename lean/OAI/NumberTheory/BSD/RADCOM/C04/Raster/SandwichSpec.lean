module

public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Query
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Slot
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields

/-!
# Geometric matrix input for first projection

Specification of ordinary (no tape) row inclusions. Parameterized by
the choice of adapted bases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Jet QMat Filter

variable {g : ℕ}

/-- Initial coordinates. -/
@[instance_reducible]
def sourceSlot (g R N copies : ℕ) : Slot (Fin g) where
  span := fun _ => R
  deg := fun _ => N * R
  aux := copies

/-- Residual coordinates, with degree correction `8*m` (chosen in geometric input). -/
@[instance_reducible]
def targetSlot (r : Frame g) (m N copies : ℕ) : Slot (Fin g) where
  span := r.a
  deg := fun i => ⌊N * r.a i⌋₊ - 8 * m
  aux := r.b * copies

/-- Query match allowing also a negative row. -/
def Query.Attached {P : Type} [AddCommGroup P] (r : Frame g) (q : Query g P) (a : Mask g P) :
    Prop :=
  q.Match r a ∨ (∃ i v p, q = .ray v p ∧ r.row i = -v ∧ a = Mask.single i (-p))

variable {E : Curve}

/-- Shape for adapted bases. -/
abbrev AdjRows (E : Curve) :=
  (n : ℕ) → E.Point KB → Matrix (Fin n) (Fin n) KB

/-- Mask row test. -/
def Mask.rows (a : Mask g (E.Point KB)) (J : AdjRows E) (s : Slot (Fin g)) (t : ℝ) :
    Submodule KB (s.idx → KB) :=
  s.row (fun i => J _ (a.label i)) {y | a.score y < t}

/-- Grid data for testing a ray. -/
structure Spray (E : Curve) (g : ℕ) where
  ray : QRow ℕ → E.Point KB → Finset (Mask g (E.Point KB))

/-- Threshold error allowance, at spread `L`. -/
def slack (L : ℕ) : ℝ := 2 / (L : ℝ) ^ 3

/-- Offset scaling through-weight. -/
def offset (L : ℕ) (b : QRow ℕ × ℤ → E.Point KB) (w : WI) (q : Query g (E.Point KB)) : ℝ :=
  through L b q w / (L : ℝ) ^ 2

namespace Spray

variable (sp : Spray E g)

def emit : Query g (E.Point KB) → Finset (Mask g (E.Point KB))
  | .axis a => {a}
  | .ray v p => sp.ray v p

/-- Source row test. -/
def rows (J : AdjRows E) (s : Slot (Fin g)) (q : Query g (E.Point KB)) (t : ℝ) :
    Submodule KB (s.idx → KB) :=
  ⨆ a ∈ sp.emit q, Mask.rows a J s t

@[simp]
lemma rows_axis (J : AdjRows E) (s : Slot (Fin g)) (a) (t) :
    sp.rows J s (.axis a) t = Mask.rows a J s t := by simp [rows, emit]

/-- Labels of emitted masks stay in subgroups containing dyadic torsion. -/
def Closed : Prop :=
  ∀ H : AddSubgroup (E.Point KB), (∀ k : ℕ, E.grid (2 ^ k) ≤ H) →
    ∀ q : Query g (E.Point KB), q.Valid → q.All (· ∈ H) →
      ∀ a ∈ sp.emit q, a.All (· ∈ H)

/-- Comparing the two-axis test to ray of signed sum. -/
structure Pair (J : AdjRows E) (s : Slot (Fin g)) (L : ℕ) : Prop where
  add_le {i j : Fin g} (h : i < j) (p p' : E.Point KB) (t : ℝ) :
    sp.rows J s (.axis (.pair i j p p')) t ≤
      sp.rows J s (.ray (unitRow i.val + unitRow j.val) (p + p')) (t + slack L)
  sub_le {i j : Fin g} (h : i < j) (p p' : E.Point KB) (t : ℝ) :
    sp.rows J s (.axis (.pair i j p p')) t ≤
      sp.rows J s (.ray (unitRow i.val - unitRow j.val) (p - p')) (t + slack L)

/-- Sandwich (and matrix properties). -/
structure Stable (J : AdjRows E) (s s' : Slot (Fin g)) (L : ℕ)
    (b : QRow ℕ × ℤ → E.Point KB) (w : WI) (r : Frame g)
    (budget : ℝ) (M : Matrix s.idx s'.idx KB) : Prop where
  full : Submodule.span KB (Set.range M.row) = ⊤
  integral (i j) : IsIntegral ℤ (M i j)
  over_field (K : NF) (h : ∀ l, b l ∈ E.rational K) (i j) : M i j ∈ K
  arch (σ : KB →+* ℂ) (i j) : ‖σ (M i j)‖ ≤ Real.exp budget
  kill (q : Query g (E.Point KB)) (hq : q.Valid) (t : ℝ)
      (h : t ≤ offset L b w q - slack L) :
    (sp.rows J s q t).map M.vecMulLinear = ⊥
  lower (q : Query g (E.Point KB)) (hq : q.Valid) (t : ℝ)
      (a : Mask g (E.Point KB)) (h : q.Attached r a) :
    a.rows J s' (t - offset L b w q - slack L) ≤ (sp.rows J s q t).map M.vecMulLinear
  upper (q : Query g (E.Point KB)) (hq : q.Valid) (t : ℝ)
      (a : Mask g (E.Point KB)) (h : q.Attached r a) :
    (sp.rows J s q t).map M.vecMulLinear ≤ a.rows J s' (t - offset L b w q + slack L)

end Spray

/-- Promises for grids, uniformly across wall lists. Spread `2 ^ k`, positive k. -/
structure SprayPlan (J : AdjRows E) (R : ℕ) (sp : ℕ → Spray E g) : Prop where
  closed (k : ℕ) (hk : 0 < k) : (sp k).Closed
  pair (k : ℕ) (hk : 0 < k) : ∀ᶠ i : ℕ in atTop, ∀ copies,
    (sp k).Pair J (sourceSlot g R (i + 1).factorial copies) (2 ^ k)
  matrix (w : WI) (r : Frame g) (hr : Ready R w r) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ k : ℕ, 0 < k → ∀ (b : QRow ℕ × ℤ → E.Point KB), (∀ l, b l ∈ E.grid (2 ^ k)) →
        ∀ᶠ i : ℕ in atTop, ∀ copies,
          ∃ M, (sp k).Stable J (sourceSlot g R (i + 1).factorial copies)
            (targetSlot r m (i + 1).factorial copies) (2 ^ k) b w r
            ((i + 1).factorial * (C / ((2 ^ k : ℕ) : ℝ) ^ 2)) M

/-- Geometric sandwich specification. -/
def SandwichSpec (J : AdjRows E) : Prop :=
  ∀ g R : ℕ, 0 < g → 0 < R → ∃ sp : ℕ → Spray E g, SprayPlan J R sp

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
