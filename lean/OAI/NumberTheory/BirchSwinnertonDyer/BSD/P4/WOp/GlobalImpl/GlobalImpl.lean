module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro

/-!
# Availability for global macros

Both here and in `MacroAPI` these are purely sensor-level results.
Later we have arithmetic liftability for selected families (a quite
different question).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.GlobalImpl
open _root_.CategoryTheory CategoryTheory
variable {L M I : Type} {x y : Wrd I}

/-- Integral matrices intertwining all letter actions. Includes permutations. -/
lemma uniform_avail {F : Matrix y.ι x.ι ℤ} (h : WW.Uniform x y F) :
    (WAtom.coeff x y F).op.Avail :=
  fun p => (Keeps.uniform p h).coeff_availAt

/-- A geometric coefficient map, at common cutoff. -/
lemma geo_avail (x : WW L) (y : WW M) (i : I) (c : ℝ) (f : Coeff.GeoMap x.coeff y.coeff) :
    (WAtom.coeff (x.focus i c) (y.focus i c) f.matrix).op.Avail :=
  fun p => (Keeps.geo p x y i c f).coeff_availAt

/-- Arbitrary matrices when weights are separated. -/
lemma weights_avail (x : WW L) (y : WW M) (i : I) (c : ℝ)
    {r s t : ℤ} (hx : x.coeff.DRWeights r s) (hy : y.coeff.DRWeights s t)
    (F : Matrix y.ι x.ι ℤ) :
    (WAtom.coeff (x.focus i c) (y.focus i c) F).op.Avail :=
  fun p => (Keeps.weights p x y i c hx hy F).coeff_availAt

lemma focus_avail (x : WW L) (i : I) {c d : ℝ}
    (h : (∃ t, c ≤ d ∧ x.coeff.DRWeights 0 t) ∨ (∃ t, d ≤ c ∧ x.coeff.DRWeights t 0)) :
    (WAtom.coeff (x.focus i c) (x.focus i d) 1).op.Avail := by
  intro p
  rcases h with ⟨_,h,e⟩ | ⟨_,h,e⟩
  · exact (Keeps.focus_inc p x i h e).coeff_availAt
  · exact (Keeps.focus_dec p x i h e).coeff_availAt

lemma cutoff_avail {a : Letter} (i : I) {c d : ℝ} (h : a.Before c d) :
    (cutoff a i c d).Avail :=
  fun p => (Keeps.cutoff p i h).coeff_availAt

lemma reverse_avail {a : Letter} (i : I) {c d : ℝ} (h : a.Before c d) :
    (reverse a i c d).Avail :=
  fun p => (Keeps.reverse p i h).coeff_availAt

/-- For a short exact sequence of words pure-extremal on one side
(e.g. a designated sequence in either sign), the matrices of any
splitting over ℤ are available as sensor operations. -/
lemma splitting_general_avail {N : Type} (X : WW L) (Y : WW M) (Z : WW N)
    (f : X.coeff ⟶ Y.coeff) (g : Y.coeff ⟶ Z.coeff)
    (b : Matrix.Splitting f.matrix g.matrix)
    {lo hi : ℤ} (hy : Y.coeff.DRWeights lo hi)
    (h : Z.coeff.DRWeights lo lo ∨ X.coeff.DRWeights hi hi) (i : I) (c : ℝ) :
    (WAtom.coeff (Y.focus i c) (X.focus i c) b.r).op.Avail ∧
    (WAtom.coeff (Z.focus i c) (Y.focus i c) b.s).op.Avail := by
  have h (p) := Keeps.splitting p X Y Z f g b hy h i c
  exact ⟨fun p => (h p).1.coeff_availAt, fun p => (h p).2.coeff_availAt⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.GlobalImpl
