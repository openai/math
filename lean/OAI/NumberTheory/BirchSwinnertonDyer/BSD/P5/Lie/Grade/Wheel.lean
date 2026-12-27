module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Choir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rotate

/-!
# Coordinates on the circle

Transport the actual arithmetic tuning by the turn, with the phase
operator. (Sample Tate convention: negative of dlog at n=0. Thus
multiply by −i here, i.e. by i starting from dlog.)

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Lambda P6 P6.SampleFrames Cut Rotation P6.SampleSeed
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P : Pool C)

def phase : (Raw.unit C.R.A).rational ≅ (Raw.unit C.R.A).rational where
  hom := P.alphaHom (-iQbar)
  inv := P.alphaHom iQbar
  hom_inv_id := by
    rw [← Pool.alphaHom_mul, mul_neg, ← sq, iQbar_sq, neg_neg, Pool.alphaHom_one]
  inv_hom_id := by
    rw [← Pool.alphaHom_mul, neg_mul, ← sq, iQbar_sq, neg_neg, Pool.alphaHom_one]

variable [HighOn] (n : ℕ)

abbrev across := (Raw.baseChange C.R.W.aAQ).mapIso (asIso (arrow n P))

lemma square (v : Side) :
    (BC v).map (phase P).hom ≫ (fixture (panel P tate n).frame v).col () =
    (fixture (panel P rose n).frame v).col () ≫ (BC v).map (across P n).hom := by
  cases v with
  | none => exact (arrow_arch n P).symm
  | some p => exact (arrow_fin n P p).symm

def wheel (t : Voice (panel P tate n).frame) : Voice (panel P rose n).frame where
  tuning := (t.tuning.pre (phase P)).post (across P n).symm
  col := by
    rintro v ⟨⟩
    change (BC v).map (((phase P).hom ≫ t.tuning.col ()) ≫ (across P n).inv) = _
    rw [Functor.map_comp, Functor.map_comp, t.col, square, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

theorem rose_tuned : Tuned (panel P rose n).frame := by
  obtain ⟨t⟩ := tate_tuned P n
  exact ⟨wheel P n t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
