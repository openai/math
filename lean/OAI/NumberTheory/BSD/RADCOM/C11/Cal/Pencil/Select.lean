module

public import OAI.NumberTheory.BSD.RADCOM.C11.Match.StageA
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Dummy
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Tensor] (A : StageA C)

namespace StageA

abbrev I := Fin A.r
abbrev Coord := A.I × Bool

def coords := Grid.Selection.inl (α := A.Coord) (β := Unit)

def paper : WordGrid A.W A.Coord A.Λ :=
  A.grid.select A.coords

end StageA

namespace CAL

abbrev DForm (I : Type) [Fintype I] [DecidableEq I] := (1 : Beta).Form I
abbrev PairVec (I : Type) := (I → ℝ) × (I → ℝ)

/-- Section atlas and probes. -/
structure Scheme (I Λ : Type) [Fintype I] where
  atlas : Atlas (I × Bool) Λ
  vector : PairVec I →ₗ[ℝ] (I × Bool → ℝ)

namespace Scheme

variable {I Λ : Type} [Fintype I] [DecidableEq I] (p : Scheme I Λ)

def test (z : PairVec I) : DForm (I × Bool) := (1 : Beta).sq (p.vector z)

/-- Test of all axes. -/
def tr : DForm (I × Bool) :=
  (∑ i, p.test (Pi.single i 1, 0)) + ∑ i, p.test (0, Pi.single i 1)

structure Hits (π : Λ → Equiv.Perm I) : Prop where
  value (l z) : (p.test z).dot (p.atlas.cost l) = PermCharge.slope (π l) z.1 z.2
  rational : Dense {x | ∀ i, ∃ q : ℚ, (q : ℝ) = p.vector (x,0) i}

lemma test_nonneg (z) : 0 ≤ p.test z := Beta.sq_nonneg _ _

lemma tr_nonneg : 0 ≤ p.tr :=
  add_nonneg (Finset.sum_nonneg fun _ _ => p.test_nonneg _)
    (Finset.sum_nonneg fun _ _ => p.test_nonneg _)

lemma tr_dot (v) : p.tr.dot v =
    (∑ i, (p.test (Pi.single i 1, 0)).dot v) +
      ∑ i, (p.test (0, Pi.single i 1)).dot v := by
  simp [tr, map_sum]

lemma Hits.tr_zero {p : Scheme I Λ} {π} (h : p.Hits π) (l) :
    p.tr.dot (p.atlas.cost l) = 0 := by
  simp [tr_dot, h.value, PermCharge.slope]

end Scheme

/-- The pencil output. -/
structure Mixed where
  p : Scheme A.I A.Λ
  X : A.W.Flag

namespace Mixed

variable {A} (m : Mixed A)

abbrev d := A.paper.letter.dLat m.p.atlas

structure Valid : Prop where
  hits : m.p.Hits A.P.π
  h : A.h.FinReg m.X
  sectionReg : m.d.FinReg m.X

structure Bounds (K γ ε : ℝ) : Prop where
  width : PermObj.GoodWidth { A.P with F := m.X } K γ A.n
  trace : -(ε * Real.sqrt A.n) ≤ A.tr m.X + (m.d.test m.p.tr).fd m.X

end Mixed

namespace Pencil

class Selection : Prop where
  choose (K γ : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ (K' : ℝ) (N : ℕ), 1 ≤ K' ∧
      ∀ {C : Sheet} [C.Ab] [C.Linear KB] [C.Length] [C.Complete]
        [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]
        {A : StageA C} {β : Beta} {ε}, 0 ≤ ε → A.Valid β K γ ε →
        ∃ m : Mixed A, m.Valid ∧
          (N ≤ A.n → m.Bounds K' (γ/2) (K' * (ε + 1 / Real.sqrt A.n)))

end Pencil
end CAL
end OAI.NumberTheory.BSD.RADCOM.C11
