module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-! # Zoom versus strength after scaling -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open scoped NNReal
open MeasureTheory

variable {R S : Arith} {r : {x : ℝ // 0 < x}}

def tune (r : {x : ℝ // 0 < x}) (m : TMap R S)
    (hr : ∀ X, S.rank (m.g X) = R.rank X)
    (hd : ∀ Y, S.deg (m.c Y) = r * R.deg Y) : Map (R.scale r) S where
  c := m.c
  g := m.g
  fiber := m.fiber
  exactC := m.exactC
  exactG := m.exactG
  isBundle := fun {X} h => @AddMap.isBundle _ _ m.toAddMap X ⟨h.detectInto⟩
  tc := m.tc
  tg := m.tg
  fiber_mul := m.fiber_mul
  fiber_unit := m.fiber_unit
  rank_eq := hr
  deg_eq := hd

def untune (m : Map (R.scale r) S) : TMap R S where
  c := m.c
  g := m.g
  fiber := m.fiber
  exactC := m.exactC
  exactG := m.exactG
  isBundle := fun {X} h => @AddMap.isBundle _ _ m.toAddMap X ⟨h.detectInto⟩
  tc := m.tc
  tg := m.tg
  fiber_mul := m.fiber_mul
  fiber_unit := m.fiber_unit

theorem posNN : (r : ℝ).toNNReal = scaleNN r :=
  Real.toNNReal_of_nonneg r.property.le

theorem zoom [R.Coherent] [S.Coherent]
    (m : Map (R.scale r) S) (h : m.Strong) : Zoom (untune m) r where
  pos := r.property
  faithful := m.faithfulC
  rank := m.rank_eq
  deg := m.deg_eq
  d A Y := (h.d (A.scale r) Y).trans (A.scale_d r Y)
  tilt A J x := by
    have z := h (A.scale r) (scaleTiltList r J) (r * x)
    erw [A.scaleTiltList_tiltSup, scaleTiltList, List.map_map] at z
    rw [posNN]
    exact z
  slope A := (h.slope (A.scale r)).trans (A.scale_slope r)

theorem Zoom.tuned {m : TMap R S} (h : Zoom m r) :
    (tune r m h.rank h.deg).Strong := by
  intro B K y
  let A := B.unscale
  obtain ⟨J, rfl⟩ := scaleTiltList_surjective r K
  obtain ⟨x, rfl⟩ : ∃ x, y = r * x :=
    ⟨_, (mul_div_cancel₀ y r.property.ne').symm⟩
  have z := h.tilt A J x
  rw [posNN] at z
  refine Eq.trans ?_ (A.scaleTiltList_tiltSup r J x).symm
  rw [scaleTiltList, List.map_map]
  exact z

theorem zoom_of_strong [R.Coherent] [S.Coherent]
    (m : Map R S) (h : m.Strong) : Zoom m.toTMap 1 where
  pos := zero_lt_one
  faithful := m.faithfulC
  rank := m.rank_eq
  deg X := (m.deg_eq X).trans (one_mul _).symm
  d A Y := by rw [EReal.coe_one, one_mul]; exact h.d A Y
  tilt A J x := by
    simp only [one_mul, Real.toNNReal_one, EReal.coe_one]
    exact h A J x
  slope A := by
    simpa [Measure.map_id'] using h.slope A

theorem zoom_of_equiv [R.Coherent] [S.Coherent]
    (m : TMap R S) (hr : ∀ X, S.rank (m.g X) = R.rank X)
    (hd : ∀ Y, S.deg (m.c Y) = r * R.deg Y)
    (e : m.c.IsEquiv) : Zoom m r :=
  zoom (tune r m hr hd) (((tune r m hr hd).rationalSurj e).strong)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
