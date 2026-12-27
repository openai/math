module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Tune

/-!
# Reading scalar rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}
variable (m : Msg) (v : Page S) (t : STw ℓ I) (i : I) (c : ℝ)

abbrev Row (m : Msg) (A : Type) := Matrix Unit m.shape A

def row (u : m.Row (Z S)) : v.sec t (m.word i c) ⟶ v.sec t 1 :=
  m.tap v t i _ _ u

omit [Finite I] [LinearOrder I] in
lemma axial : (m.word i c).axes ⊆ {i} := by simp [word]

namespace Ear

variable {m v i} (e : m.Ear v i)
include e

@[reassoc]
lemma turn_row {w} (e' : m.Ear w i) (u : m.Row (Z S))
    {s} (h : v.Turn t w s) :
    h.hom _ ≫ m.row w s i c u = m.row v t i c u ≫ h.hom 1 :=
  e.turn_tap t (axial ..) (by simp) e' _ h


@[reassoc]
lemma cut_row {b} (l : c ≤ b) (u : m.Row (Z S)) :
    v.read t (readCoeff S v.ps (m.word i c) (m.word i b) m.cutMatrix)
      ≫ m.row v t i b u = m.row v t i c u := by
  rw [e.tap_coeff t (axial ..) (axial ..) _ (m.cutAvail i l)]
  refine (e.tap_tap t (axial ..) (axial ..) (y := m.word i b) (z := 1) (by simp) _ u).trans ?_
  rw [cutMatrix, Matrix.castInt_one, Matrix.mul_one]
  rfl

lemma row_π_zero (a : m.ToUnit) {X} (f : X ⟶ v.sec t (m.word i c))
    (h : f ≫ v.read t (readCoeff S v.ps (m.word i c) (lamp i c) a.πMatrix) = 0) :
    f ≫ m.row v t i c (a.πMatrix.castInt _) = 0 := by
  have hl : (lamp i c).axes ⊆ {i} := by simp [lamp]
  rw [e.tap_coeff t (axial ..) hl _ (a.πAvail i c)] at h
  have := e.tap_tap t (axial m i c) hl (z := 1) (by simp) (a.πMatrix.castInt _) 1
  rw [Matrix.one_mul] at this
  rw [row, ← this, ← Category.assoc, h, Limits.zero_comp]

abbrev vector {X} (f : X ⟶ v.sec t (m.word i c)) : m.Row (Z S) →+ (X ⟶ v.sec t 1) :=
  e.trace t (y := 1) (axial ..) (by simp) f

lemma row_zero {X} (f : X ⟶ v.sec t (m.word i c)) (h : ∀ u, f ≫ m.row v t i c u = 0) :
    f = 0 := by
  have a := axial m i c
  suffices e.trace t a a f 1 = 0 by
    change f ≫ m.tap v t i _ _ 1 = 0 at this
    rwa [e.tap_id t a, Category.comp_id] at this
  rw [← Matrix.sum_single_one, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have s := e.tap_tap t a (y := 1) (by simp) a (Matrix.single () j 1) (Matrix.single j () 1)
  rw [Matrix.single_mul_single_same, one_mul] at s
  change f ≫ m.tap v t i _ _ _ = 0
  unfold row at h
  rw [← s, ← Category.assoc,h,Limits.zero_comp]

end Ear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
