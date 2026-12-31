module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.LMS.Hom.HomDesc

/-!
# Formal completion on arithmetic rows

Passage between arithmetic local lattices and the formal-bundle system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central]

theorem evlen_formal_dim (e : Langlands.Eval v.Tors) (A : R.Bundle) :
    evlen e (win 1 (v.formal A)) = A.rank := by
  let d : v.Eval := e
  change d.length (v.tailT 1 A.obj) = _
  rw [eval_tailT, max_eq_left zero_le_one, one_mul]
  exact (Langlands.len R.G).iso A.iso

theorem formalLat_act {A B : R.B} (i : IsoA A B) (x : v.Lat (R.asBundle A)) :
    v.formalLat (R.asBundle B) (Lat.act i x) =
      BF.act ((bd _).iso (v.formalF.iso i)) (v.formalLat (R.asBundle A) x) :=
  (v.formalLat_iso i x (Lat.act i x)
    (x.form.integral_reframe_hom (R.gen.iso i))
    (x.form.integral_reframe_inv (R.gen.iso i))).symm

variable [SlopeTensor R]

@[instance_reducible] def formalRows : RowFun R.B (FB v.Tors) where
  toTFun := v.formalT
  grade := 1
  active A := ⟨_, A.dim_pos, fun e => v.evlen_formal_dim e A.bdl⟩
  dim A := v.mass_formal A.bdl

def formalRaw :
    v.raw.Hom ((FB.raw v.Tors).pull v.formalRows) where
  toFun x := ⟨v.formalLat _ x.val⟩
  map_zero A := Weight.ext (v.formalLat_zero A.bdl)
  map_shift x t := Weight.ext (v.formalLat_shift x.val t)
  map_act i x := Weight.ext (v.formalLat_act i.toIsoA x.val)
  map_sum {A B} _ x y := Weight.ext (by
    let j := (bd _).iso (v.formalBip A.bdl B.bdl)
    exact (BF.act j).eq_symm_apply.mpr (v.formalLat_bip x.val y.val))
  map_mul x y := Weight.ext (v.formalLat_tensor x.val y.val)
  map_sup x y := Weight.ext ((v.formalLat _).map_sup x.val y.val)
  map_inf x y := Weight.ext ((v.formalLat _).map_inf x.val y.val)

variable [LMS.CompletionTheory.{0}]

theorem exists_formalEmbedding :
    ∃ i : v.system.Embedding ((FB.system v.Tors).pull v.formalRows),
      ∀ {A : Row R.B} (x : v.Lat A.bdl),
        i x.pt = (v.formalRows.row A).point (v.formalLat _ x) := by
  let g := v.formalRaw.trans (((FB.rawEmb v.Tors).pull v.formalRows).toHom)
  have eq (A) (x y : v.raw A) :
      gap (v.rawEmb x) (v.rawEmb y) = gap (g x) (g y) := by
    change gap x.val.pt y.val.pt = gap
      ((v.formalRows.row A).point (v.formalLat A.bdl x.val))
      ((v.formalRows.row A).point (v.formalLat A.bdl y.val))
    rw [Lat.gap_pt, Row.gap_point, RowFun.row_dim]
    rw [div_eq_inv_mul]
    exact congrArg _ (v.gap_formalLat x.val y.val).symm
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense v.rawEmb.toHom g v.denseRange_rawEmb (eq _)
  exact ⟨i, fun x => hi ⟨x⟩⟩

def formalEmbedding : v.system.Embedding ((FB.system v.Tors).pull v.formalRows) :=
  v.exists_formalEmbedding.choose

theorem formalEmbedding_pt {A : Row R.B} (x : v.Lat A.bdl) :
    v.formalEmbedding x.pt = (v.formalRows.row A).point (v.formalLat _ x) :=
  v.exists_formalEmbedding.choose_spec x

theorem surjective_formalEmbedding (A : Row R.B) :
    Function.Surjective (v.formalEmbedding.toFun (A := A)) := by
  intro y
  refine closure_minimal ?_
    (v.formalEmbedding.isometry A).isClosedEmbedding.isClosed_range
    ((v.formalRows.row A).dense_point y)
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, rfl⟩ := (v.formalLat A.bdl).surjective u
  exact ⟨_, v.formalEmbedding_pt x⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
