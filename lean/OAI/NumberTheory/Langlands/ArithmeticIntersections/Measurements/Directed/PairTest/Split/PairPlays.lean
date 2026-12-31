module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.Split.PairStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Plays

Diagrammatic identities around packed duel plans.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace PairTest.Split

open CategoryTheory.Langlands

open Real Dress Pricing Pricing.Duel

variable {k : Kit C} {s : Scroll C} {c e : ℝ≥0}

def gather (X Y L R : C) :
    IsoA (((X ⊗ₒ Y) ⊗ₒ L) ⊗ₒ R) ((X ⊗ₒ L) ⊗ₒ R ⊗ₒ Y) :=
  (tAssoc ..).trans ((tBraid ..).trans (slide L R X Y))

section
variable {A B L M R N : C} (T : PairTest A B) (f : Mor A B)

theorem boundary (a : Mor L M) (b : Mor R N) :
    (T.eval f ⊗ₐ a) ⊗ₐ b ≫ₐ (gather T.U T.V M N).hom =
      (gather T.X T.Y L R).hom ≫ₐ pass T f (a ▷ₐ A) (b ▷ₐ B) := by
  rw [eval, pass, eval, sum_tMap, sum_tMap, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [term, gather, slide, joined, left, reply]
  strings

end

variable {I : Type} {t : Timer I} {o : Observation I C} {A B : I → C} {U V : Duo I C}
  {D : Label I}


/-- Use the canonical noncomputable finite enumerations of slack labels. -/
scoped instance labels (D : Label I) (i : I) : Fintype (D i) := Fintype.ofFinite _

abbrev run (x : XStep D A B U V) (i : I) : PairTest (A i) (B i) where
  X := U.a.obj i
  Y := U.b.obj i
  U := V.a.obj i
  V := V.b.obj i
  L := D i
  enter := x.emit i
  exit l := (tBraid ..).hom ≫ₐ x.take i l

def test (bin : Bin D A B U V) (i : I) : PairTest (A i) (B i) :=
  match bin with
  | .xy _ x _ => run x i
  | .yx _ x _ => run x i

variable (i : I) (T : PairTest (A i) (B i)) (f : Mor (A i) (B i))

abbrev bg (U : Duo I C) := face T.X T.Y (U.a.obj i) (U.b.obj i)
abbrev fg (V : Duo I C) := face T.U T.V (V.a.obj i) (V.b.obj i)

def play (bin : Bin D A B U V) :
    Mor ((T.X ⊗ₒ U.a.obj i) ⊗ₒ U.b.obj i ⊗ₒ T.Y)
      ((T.U ⊗ₒ V.a.obj i) ⊗ₒ V.b.obj i ⊗ₒ T.V) :=
  ∑ j, ∑ l, pass T f (bin.chanA i j l) (bin.chanB i j l)

theorem play_xy (M : Duo I C) (x : XStep D A B U M) (y : YStep D A B M V) :
    play i T f (.xy M x y) =
      ((run x i).pad T.X T.Y).eval f ≫ₐ close T (y.take i) (y.emit i) := by
  rw [play, eval, Mor.sum_seq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [close, Mor.seq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pass, eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Bin.chanA, Bin.chanB, across, term, pad, run, joined, left, reply, closeTerm]
  strings

theorem play_yx (M : Duo I C) (x : XStep D A B M V) (y : YStep D A B U M) :
    play i T f (.yx M x y) =
      close T (y.take i) (y.emit i) ≫ₐ ((run x i).pad T.U T.V).eval f := by
  rw [play, eval, Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [close, Mor.sum_seq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pass, eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Bin.chanA, Bin.chanB, across, term, pad, run, joined, left, reply, closeTerm]
  strings

end PairTest.Split
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
