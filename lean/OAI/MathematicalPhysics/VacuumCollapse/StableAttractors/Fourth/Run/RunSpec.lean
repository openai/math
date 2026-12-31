module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings

/-!
# ERun specifications

The run theorem (see `API`) for region R, clock c, shape k, coupler C
and frequency cap x gives a book of seam waves and a solution procedure
for any valid input. The essential estimate is a per-term bound involving
**only the propagation time**, the spill count and an incidental loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open Ep (K)

variable [Epoch]

/-- Universal incidental cost for ERun. -/
@[price_unfold] def fee : ℝ := Epoch.big 200000

section Input

variable {R : Region} {k : Shape}

/-- Inputs valid for a propagation test.

* Paths may use **any** durations within the prescribed Sep limits.
* They continue up to the terminal rule (maximum steps, maximum spills,
  or leaving the accepting region).
* Test even the last node for safety and frequency.
* No need to impose that the paths encounter clear seams.
-/
structure Input.Valid (c : Clock) (reach : ℋ Reach) (x : ℝ)
    (I : ℋ (Input R k)) : Prop where
  start : Ev I.start.Start
  away : Ev (Away R.rulings (c.d ^ 8) I.start.pt)
  length : Ev ((I.steps : ℝ) ≤ c.D.val ^ 2)
  safe : Ev (∀ p, I.Reaches c.d reach p → R.safeAt c.δ p.node.pt)
  gap : Ev (∀ p, I.Reaches c.d reach p → I.Can p → PoseGap R.rulings c.η p.node)
  freq (p : ℋ Point) : Ev (I.Reaches c.d reach p) →
    K.Lo (R.base/2) p.node.freq ∧ K.Bd x p.node.freq

end Input

section Internal
variable [Cur]

structure Term (R : Region) (k : Shape) where
  n : ℕ
  l : ℕ
  atom : Atom R k
  weight : ℂ

/-- A wave for a step up to t (before applying weight). -/
structure Piece (R : Region) (k : Shape) extends Term R k where
  t : ℝ
  u : k.Field

/-- Finite lists for each of: body pieces, stops (terminal currents). -/
structure Solution (R : Region) (k : Shape) where
  pieces : ℕ
  piece : ℕ → Piece R k
  stops : ℕ
  stop : ℕ → Term R k

variable {R : Region} {k : Shape}

def Term.point (T : Term R k) : Point := ⟨T.n, T.l, T.atom.node⟩

/-- Provenance and weight of a term (internal facts). -/
structure Term.Paid (d : ℝ) (reach : Reach) (x : ℝ) (I : Input R k) (T : Term R k) :
    Prop where
  reaches : I.Reaches d reach T.point
  away : Away R.rulings (d ^ 8) T.atom.pt
  cost : ‖T.weight‖ ≤ Real.exp (k.rate R * (T.atom.s - I.start.s)) *
      K.val ^ (fee * (Ep.a + x) - spillGain * T.l)

/-- Shape of a body piece. -/
structure Piece.Fits (d : ℝ) (B : Book R k) (F : Piece R k) : Prop where
  sep : Sep d F.atom.s F.t
  support (p : X 4) : F.u p ≠ 0 →
    p 0 ∈ Set.Icc F.atom.s (F.t + R.h) ∧ dist p F.atom.pt ≤ √d
  clear : R = .interior → Away R.rulings (d ^ (0.2 : ℝ)) F.atom.pt →
    F.u = B.leg F.atom F.t

namespace Solution

def body (S : Solution R k) : k.Field :=
  ∑ i ∈ Finset.range S.pieces, (S.piece i).weight • (S.piece i).u

def terminal (C : Coupler k) (B : Book R k) (S : Solution R k) : k.Field :=
  ∑ i ∈ Finset.range S.stops, (S.stop i).weight • B.J C (S.stop i).atom

def residual (C : Coupler k) (B : Book R k) (I : Input R k) (S : Solution R k) :
    k.Field :=
  (C.op R).act S.body - B.J C I.start + S.terminal C B

end Solution
end Internal

variable {R : Region} {k : Shape}

/-- Solution specifications. In particular `equation` controls values of the
residual for any vacuum accuracy on the indicated ball in X (unconditionally in I). -/
structure Solution.Good (c : Clock) (reach : ℋ Reach) (x : ℝ)
    (C : ℋ (Coupler k)) (B : ℋ (Book R k))
    (I : ℋ (Input R k)) (S : ℋ (Solution R k)) : Prop where
  size : Ev ((S.pieces : ℝ) + S.stops ≤ K.val ^ (fee * (Ep.a + x)))
  stop : Ev (∀ i < S.stops, (S.stop i).Paid c.d reach x I ∧ ¬I.Can (S.stop i).point)
  piece : Ev (∀ i < S.pieces, (S.piece i).Paid c.d reach x I ∧
    I.Can (S.piece i).point ∧ (S.piece i).Fits c.d B)
  wave (i : ℋ ℕ) : Ev (i < S.pieces) →
    ∀ m, K.Mag m (S.piece i).atom.M →
      ∀ p : ℋ (X 4), K.Tame p (m + fee * Ep.a) (fee * (Ep.a + x)) (S.piece i).u

  equation (p : ℋ (X 4)) (q : ℝ) :
    Ev (R = .interior ∨ R.Vac R.actual p (K.val ^ (-R.soft)) q) →
    K.g.Dom (S.residual C B I p)
      (Real.exp (max (k.rate R) 0 * (I.steps * (3*c.d/2))) *
        K.val ^ (q + fee * (Ep.a + x)))

/-- Overall assertion, with an internal solution family for all valid inputs. -/
def Runs (c : Clock) (reach : ℋ Reach) (R : Region) (C : ℋ (Coupler k)) (x : ℝ) : Prop :=
  ∃ B : ℋ (Book R k), Book.Works c C x B ∧
    ∃ solve : ℋ (Input R k → Solution R k),
      ∀ I : ℋ (Input R k), Input.Valid c reach x I → Solution.Good c reach x C B I (solve I)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
