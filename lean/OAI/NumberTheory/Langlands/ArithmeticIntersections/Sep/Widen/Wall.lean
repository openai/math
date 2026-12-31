module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.RowFun.RowFun
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Category of sequences for taking limits *before* successive-scale synchronization

Direct product category, but with grades also sequences. Require ranks constant.
We need the mixability hypothesis to eventually extend systems to mixed rows.
Thus between two rows of different grades, even if the grades happen to coincide
at some coordinates, we require zero morphisms at *all* coordinates. We achieve
this using fabrics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen

open CategoryTheory.Langlands
open scoped Ac

def P (C : Ac.{0}) := Ac.pi fun _ : ℕ => C

variable {C : Ac.{0}}

instance [QLinear C] : QLinear (P C) := by unfold P; infer_instance

variable [Tensor C]

instance : Tensor (P C) where
  tUnit := fun _ => tUnit C
  tObj X Y i := X i ⊗ₒ Y i
  tMap f g := Ac.piMor fun i => f.coord i ⊗ₐ g.coord i
  tAssoc _ _ _ := Ac.piIso fun _ => tAssoc ..
  tBraid _ _ := Ac.piIso fun _ => tBraid ..
  tLUnit _ := Ac.piIso fun _ => tLUnit ..
  tRUnit _ := Ac.piIso fun _ => tRUnit ..
  tMap_aid X Y := Mor.pi_ext fun i =>
    tMap_aid (X i) (Y i)
  tMap_seq f g h j := Mor.pi_ext fun i =>
    tMap_seq (f.coord i) (g.coord i) (h.coord i) (j.coord i)
  add_tMap f g h := Mor.pi_ext fun i =>
    add_tMap (f.coord i) (g.coord i) (h.coord i)
  tMap_add f g h := Mor.pi_ext fun i =>
    tMap_add (f.coord i) (g.coord i) (h.coord i)
  tAssoc_nat f g h := Mor.pi_ext fun i =>
    tAssoc_nat (f.coord i) (g.coord i) (h.coord i)
  tPentagon X Y Z W := Mor.pi_ext fun i =>
    tPentagon (X i) (Y i) (Z i) (W i)
  tBraid_nat f g := Mor.pi_ext fun i =>
    tBraid_nat (f.coord i) (g.coord i)
  tSymmetry X Y := Mor.pi_ext fun i =>
    tSymmetry (X i) (Y i)
  tHexagon X Y Z := Mor.pi_ext fun i =>
    tHexagon (X i) (Y i) (Z i)
  tLUnit_nat f := Mor.pi_ext fun i =>
    tLUnit_nat (f.coord i)
  tRUnit_nat f := Mor.pi_ext fun i =>
    tRUnit_nat (f.coord i)
  tTriangle X Y := Mor.pi_ext fun i =>
    tTriangle (X i) (Y i)

variable [Rows C]

instance : Rows (P C) where
  Grade := ℕ → Rows.Grade C
  Active g X := (∀ i, Rows.Active (g i) (X i)) ∧
    ∀ i, Rows.dim (g i) (X i) = Rows.dim (g 0) (X 0)
  active_one := ⟨fun _ => Rows.active_one, fun _ => rfl⟩
  active_mul h k := ⟨fun i => Rows.active_mul (h.1 i) (k.1 i), fun i =>
    (Rows.dim_mul (h.1 i) (k.1 i)).trans ((congrArg₂ _ (h.2 i) (k.2 i)).trans
      (Rows.dim_mul (h.1 0) (k.1 0)).symm)⟩
  active_sum h k := ⟨fun i => Rows.active_sum (h.1 i) (k.1 i), fun i =>
    (Rows.dim_sum (h.1 i) (k.1 i)).trans ((congrArg₂ _ (h.2 i) (k.2 i)).trans
      (Rows.dim_sum (h.1 0) (k.1 0)).symm)⟩
  dim g X := Rows.dim (g 0) (X 0)
  dim_pos h := Rows.dim_pos (h.1 0)
  dim_one := Rows.dim_one
  dim_mul h k := Rows.dim_mul (h.1 0) (k.1 0)
  dim_sum h k := Rows.dim_sum (h.1 0) (k.1 0)
  dim_iso h k e := Rows.dim_iso (h.1 0) (k.1 0) ((Ac.eval _ 0).iso e)

variable (C)
def ortho : Fabric (P C) where
  State _ := Unit
  unit := ()
  mul _ _ := ()
  sum _ _ _ := ()
  permit {A B} _ f _ := ¬A.Same B → f = 0
  orthog h := h
  zero _ _ _ := rfl
  id _ h := (h .rfl).elim
  negId _ h := (h .rfl).elim
  add hf hg h := by rw [hf h, hg h, add_zero]
  seq {A B _} _ _ _ _ _ hf hg h := by
    by_cases k : A.Same B
    · rw [hg (h ∘ k.trans), Mor.seq_zero]
    · rw [hf k, Mor.zero_seq]
  tensor {A B _ _} _ _ _ _ _ _ hf hg h := by
    by_cases k : A.Same B
    · rw [hg (h ∘ k.mul), tMap_zero]
    · rw [hf k, zero_tMap]
  inl _ _ _ h := (h .rfl).elim
  inr k _ _ h := (h k.right).elim
  fst _ _ _ h := (h .rfl).elim
  snd k _ _ h := (h k.right.symm).elim
  assoc _ _ _ := by simp [Row.Same, mul_assoc]
  braid _ _ := by simp [Row.Same, mul_comm]
  lUnit _ := by simp [Row.Same]
  rUnit _ := by simp [Row.Same]

abbrev W := (ortho C).C

theorem cancel [IsLeftCancelMul (Rows.Grade C)] : IsLeftCancelMul (Rows.Grade (W C)) :=
  inferInstanceAs (IsLeftCancelMul (ℕ → Rows.Grade C))

instance [QLinear C] : (ortho C).Rational where
  exists_div n hn := by
    let X := tUnit (P C)
    let e := (QLinear.isIso_nsmul_aid X n hn).iso
    refine ⟨e.inv, fun h => (h .rfl).elim, ?_⟩
    calc
      n • e.inv = (n • aid X) ≫ₐ e.inv := by
        exact (congrArg (n • ·) (Mor.aid_seq _).symm).trans
          (map_nsmul (Mor.postHom e.inv) n (aid X)).symm
      _ = _ := e.hom_inv

@[implicit_reducible] def ev (i : ℕ) : RowFun (W C) C where
  toAF := (ortho C).forget.seq (Ac.eval _ i)
  grade := ⟨⟨fun g => g i, rfl⟩, fun _ _ => rfl⟩
  mul _ _ := .refl _
  unit := .refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl
  active A := by
    rw [← (ortho C).grade_drop]
    exact ((ortho C).drop A).active.1 i
  dim A := by
    rw [← (ortho C).grade_drop]
    exact ((ortho C).drop A).active.2 i

theorem lift (A : ℕ → Row C) (hc : ∀ i, (A i).dim = (A 0).dim) :
    ∃ B : Row (W C), ∀ i, (ev C i).row B = A i :=
  let B : Row (P C) := ⟨fun i => (A i).obj, fun i => (A i).grade, fun i => (A i).active, hc⟩
  ⟨(ortho C).pack (A := B) (), fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
