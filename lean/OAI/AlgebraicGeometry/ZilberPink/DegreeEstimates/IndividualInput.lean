module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LocalEstimates
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TilePowers
public import OAI.AlgebraicGeometry.ZilberPink.Period.Size
import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties

/-!
# An individual question

Work with one optimum in one power. We ask for:
* limited cost of this optimum
* local detection
* the gap if zero-dimensional

These are the inputs to Goal.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Set

structure Stage where
  T : Tile
  r : ℕ
  X : AffineSystem (T.ipow r)
  e : TensorExpr
  J : FI
  n : ℕ

abbrev Stage.Space (s : Stage) := s.T.Ext s.r s.J

structure Stage.Proper (s : Stage) (c : ℕ) : Prop where
  spec : s.T.Spec
  good : s.X.Good
  tate : s.X.HasTate
  tuned : Tuned s.T s.X
  safe : Safe s.X c
  sweep : MumfordTate.HasDetector s.X s.e

/-- An individual query. -/
structure OptimizationInput extends Stage where
  Y : Set toStage.Space
  Z : Set toStage.Space
  j : X.patch
  z : toStage.Space
  O : Set toStage.Space

namespace OptimizationInput

variable (v : OptimizationInput)

def sector : Set v.Space := v.T.fst ⁻¹' v.X.U v.j

def mark (z : v.Space) : v.X.H.Mark := v.X.lift v.j (v.T.fst z)

structure Meets : Prop where
  input : v.T.IntInput v.n v.Y
  opt : v.T.Opt v.Y v.Z
  point : v.z ∈ v.Z ∩ v.sector
  mem : v.z ∈ v.O
  isOpen : IsOpen v.O

abbrev fiber (s : v.X.H.Mark) := (pan v.X.V v.e).fiber s

abbrev Witness (m : ℕ) (s : v.X.H.Mark) :=
  ∃ (w : v.e.idx v.X.n → ℤ), ‖w‖ ≤ m ∧
    (v.fiber s).IsHodge (Int.cast ∘ w) ∧
    ∃ (G : Subgroup (GL v.X.n ℂ)), MumfordTate.Cuts G v.e w ∧
      orbitRank (tangent G) (v.X.V.fiber s).F ≤ v.T.amp v.Z

abbrev Away (m : ℕ) (s : v.X.H.Mark) :=
  ∀ (w : v.e.idx v.X.n → ℤ), ‖w‖ ≤ v.n →
    Int.cast ∘ w ∈ (v.fiber s).W 0 →
    (∃ y ∈ (v.fiber s).F 0, dist (Int.cast ∘ w) y < 1 / (m+1 : ℝ)) →
    Int.cast ∘ w ∈ (v.fiber s).F 0

structure Answer (m : ℕ) : Prop where
  output : v.T.IntOutput m v.Z
  detects : ∃ z ∈ v.O, z ∈ v.Z ∩ v.sector ∧ v.Witness m (v.mark z)
  away : v.Z.Finite → v.Away m (v.mark v.z)

end OptimizationInput

def Stage.Wins (s : Stage) (m : ℕ) : Prop :=
  ∀ v : OptimizationInput, v.toStage = s → v.Meets → v.Answer m

def Output (T : Tile) (r : ℕ) (J : FI) (n m : ℕ) : Prop :=
  ∀ Y Z : Set (T.Ext r J), T.IntInput n Y → T.Opt Y Z → T.IntOutput m Z

theorem Stage.Wins.output {s : Stage} {m} (h : s.Wins m)
    (hg : s.X.Good) (ht : Tuned s.T s.X) :
    Output s.T s.r s.J s.n m := by
  intro Y Z hi ho
  obtain ⟨z,hz⟩ := ho.irr.nonempty
  have ha : s.T.fst z ∈ s.X.base := by
    rw [ht.base]
    exact hi.subset (ho.subset hz)
  obtain ⟨j,hj⟩ := hg.cover _ ha
  exact (h ⟨s,Y,Z,j,z,univ⟩ rfl ⟨hi,ho,⟨hz,hj⟩,mem_univ _,isOpen_univ⟩).output

theorem goal_of_wins {T X e n m}
    (hw : (Stage.mk T 1 X e Line n).Wins m)
    (ho : ∀ r (J : FI), r ≤ n → Fintype.card J ≤ n → Output T (r+1) J n m) :
    Goal T X e n m where
  bound := by
    intro r J hr hle hj
    cases r with
    | zero => omega
    | succ r => exact ho r J (by omega) hj
  detects Y Z hi hc j := by
    intro z hz
    apply mem_closure_iff.mpr
    intro U huv hzu
    exact (hw ⟨⟨T,1,X,e,Line,n⟩,Y,Z,j,z,U⟩ rfl
      ⟨hi,hc.optimalFor _,hz,hzu,huv⟩).detects
  gap Y hi hf z hz j hj := by
    obtain ⟨Z,hc,hz'⟩ := AG.exists_mem_comp hz
    exact (hw ⟨⟨T,1,X,e,Line,n⟩,Y,Z,j,z,univ⟩ rfl
      ⟨hi,hc.optimalFor _,⟨hz',hj⟩,mem_univ _,isOpen_univ⟩).away
        (hf.subset hc.subset)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
