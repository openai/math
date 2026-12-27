module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Hdr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Supported horizontal identification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {V : Primary} {P : Pool C} {X X' Y Y' : Raw C.R.W.AQ} {s : Set ℝ}

/-- Data off pool: projectors and native rows are supported away. -/
structure Native.Over (j : Native C V X Y) (s : Set ℝ) : Prop where
  src : X.over (C.R.paletteAQ.live s)
  tgt : Y.over (C.R.paletteAQ.live s)
  row p u : (j p u).over ((C.R.paletteFPlus p).live s)

/-- Horizontal knot with all support conditions. -/
structure HdrLaw (P : Pool C) (j : Native C V X Y) (s : Set ℝ) : Prop
    extends P.Reads j (P.hdr j), Native.Over j s where
  disjoint : Disjoint s P.supp
  over : (P.hdr j).Over (C.R.paletteAQ.live (s ∪ P.supp))

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support.crossUnion {R α : Type*} [Ring R] (M : Support α R)
    {s t} (h : Disjoint s t) : Cross (M s) (M t) (M (s ∪ t)) :=
  ⟨M.mono Set.subset_union_left, M.mono Set.subset_union_right, M.commute h⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.over.toFinitePlus {R : P2.Realization} [R.World]
    {X : Raw R.W.AQ} (hx : X.over (R.paletteAQ.live s)) (p : Nat.Primes) :
    (X.toFinite p).over ((R.paletteFPlus p).live s) :=
  fun i j => R.le_paletteFPlus_live p _ ((R.af_mem_paletteF p _).mpr (hx i j))

theorem simple_unit_finite (C : Context) (p : Nat.Primes) :
    Knot.Simple ((Raw.unit C.R.A).finite p) :=
  (Knot.simple_unit.push _).push _

variable {j : Native C V X Y} {K : Knot X (P.D V).rational Y}

theorem Horizontal.eq_of_read (h : P.Horizontal j) (d : Disjoint s P.supp)
    (hx : X.over (C.R.paletteAQ.live s))
    (ht : K.Tight) (p : Nat.Primes)
    (hr : ∀ u, (K.push (C.R.af p)).map (Knot.waist _ _) (𝟙 _) ((P.jetD V p).row u) = j p u) :
    P.hdr j = K := by
  have E := (h.tight.push _).ext_row ((simple_unit_finite C p).tight _)
    ((C.R.paletteFPlus p).live.crossUnion d)
    (hx.toFinitePlus p) (P.jetD_over V p) (ht.push _)
    (fun u => (h.read p u).trans (hr u).symm)
  exact h.tight.ext ht (Proj.Hom.ext_matrix (Matrix.ext fun i k => C.R.af_injective p
    (congrArg (·.hom.matrix i k) E)))

theorem Reads.hdr_eq (h : P.Reads j K) (d : Disjoint s P.supp)
    (hx : X.over (C.R.paletteAQ.live s)) :
    P.hdr j = K :=
  h.horizontal.eq_of_read d hx h.tight default (h.read _)

namespace HdrLaw

variable (h : P.HdrLaw j s) (p : Nat.Primes)
include h

/-- Horizontal rows reconstruct full column coordinates. -/
def columns : Columns ℚ_[p] (V.dR p) (X.toFinite p) (Y.toFinite p) where
  col v :=
    (Knot.waist _ _).map ((P.hdr j).push _) (𝟙 _) ((P.jetD V p).col v)
  row := j p
  col_row v u := by
    rw [← h.read]
    exact ((h.tight.push _).columns ((simple_unit_finite C p).tight _)
      ((C.R.paletteFPlus p).live.crossUnion h.disjoint) (h.src.toFinitePlus p)
      (P.jetD_over V p)).col_row ..
  span := by
    simp only [← h.read]
    exact ((h.tight.push _).columns ((simple_unit_finite C p).tight _)
      ((C.R.paletteFPlus p).live.crossUnion h.disjoint) (h.src.toFinitePlus p)
      (P.jetD_over V p)).span

theorem columns_col (v) :
    (h.columns p).col v =
      (Knot.waist _ _).map ((P.hdr j).push _) (𝟙 _) ((P.jetD V p).col v) := rfl

theorem columns_row (u) : (h.columns p).row u = j p u := rfl

/-- Criterion for a jet column in terms of native rows. -/
theorem write (v) (f : X.toFinite p ⟶ Y.toFinite p)
    (e : ∀ u, f ≫ j p u = u v • 𝟙 _) :
    (Knot.waist _ _).map ((P.hdr j).push _) (𝟙 _) ((P.jetD V p).col v) = f :=
  (h.columns p).row_ext (fun u => ((h.columns p).col_row v u).trans (e u).symm)

/-- Hom matrix on rows. -/
@[reassoc]
theorem hom_row (u) :
    ((P.hdr j).push (C.R.af p)).hom ≫ j p u =
      Knot.grid (𝟙 (X.toFinite p)) ((P.jetD V p).row u) ≫ (Knot.waist _ _).hom := by
  rw [← h.read]
  exact (h.tight.push _).hom_map _ ((C.R.paletteFPlus p).live.crossUnion h.disjoint)
    (h.src.toFinitePlus p) _ ((P.jetD_over V p).row u)

end HdrLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
