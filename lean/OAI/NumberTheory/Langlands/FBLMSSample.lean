module

public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.NumberTheory.Langlands.LocalExactTensor
public import OAI.NumberTheory.Langlands.LMS.Hom.HomDesc

/-!
# Local passage sampling an evaluation

Suppose local exact tensor passage to a scalar local category samples an
evaluation of the source via ordinary length. It thus preserves constant
dimensions on rows, and respects the structure on bounded lattices.

If the source is already scalar then we get an embedding of whole systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {C D : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Abel D] [TauDepth D] [Measured D] [LocalCore D]
  [SemTensor D] [TailTensor D]

omit [SemTensor C] [TailTensor C] in
theorem len_eq_evlen_single [Subsingleton (Eval C)] (e : Eval C) : len C = evlen e := by
  ext x
  exact FB.eq_of_evlen (fun d => by rw [Subsingleton.elim d e])

namespace STFun.LocalTensor
open FB BF

variable {F : STFun C D} (h : F.LocalTensor)
  (e : Eval C) (k : ∀ X, len D (F X) = evlen e X)

include k in
theorem gap_bl {X : FB C} (x y : BL X) :
    gap (h.bl x) (h.bl y) = (evlen e).bGap x y := by
  have he : (len D).precomp h.exact = evlen e := by
    ext
    exact k _
  rw [BL.gap_eq_bGap, h.toLocalExact.bGap_bl, he]

include k in
theorem len_row (A : Row (FB C)) :
    len D (win 1 (h.fb A.obj)) = A.dim := (k _).trans (A.eval_dim e)

theorem bl_act_bd {X Y : FB C} (i : IsoA X Y) (x : BL X) :
    h.bl (act ((bd C).iso i) x) =
    act ((bd D).iso (h.fb.iso i)) (h.bl x) := by
  have a : h.biso ((bd C).iso i) = (bd D).iso (h.fb.iso i) := IsoA.ext (h.bmap_bd _)
  rw [h.toLocalExact.bl_act, a]

theorem bl_sum_bd {X Y : FB C} (x : BL X) (y : BL Y) :
    h.bl (x.sum y) = act ((h.bipIso X Y).symm) ((h.bl x).sum (h.bl y)) := by
  rw [← h.toLocalExact.bl_sum, act_symm_act]

variable [Subsingleton (Eval D)]

@[instance_reducible] def sampleRows :
    RowFun (FB C) (FB D) where
  toTFun := h.fbT
  grade := 1
  active A := FB.active_of_pos (A.dim_pos.trans_eq (h.len_row e k A).symm)
  dim A := h.len_row e k A

def sampleRaw : (raw C).Hom ((raw D).pull (h.sampleRows e k)) where
  toFun x := ⟨h.bl x.val⟩
  map_zero _ := Weight.ext (h.bl_base _)
  map_shift _ _ := Weight.ext (h.bl_move _ _)
  map_act i _ := Weight.ext (h.bl_act_bd i.toIsoA _)
  map_sum _ _ _ := Weight.ext (h.bl_sum_bd _ _)
  map_mul _ _ := Weight.ext (h.bl_tensor _ _)
  map_sup _ _ := Weight.ext (h.bl_sup _ _)
  map_inf _ _ := Weight.ext (h.bl_inf _ _)

variable [LMS.CompletionTheory.{u}]

def sampleHom : (raw C).Hom ((system D).pull (h.sampleRows e k)) :=
  (h.sampleRaw e k).trans (((rawEmb D).pull _).toHom)

variable {A : Row (FB C)}

theorem sampleHom_apply (x : raw C A) :
    h.sampleHom e k x = ((h.sampleRows e k).row A).point (h.bl x.val) := rfl

theorem gap_sampleHom (x y : raw C A) :
    gap (h.sampleHom e k x) (h.sampleHom e k y) =
    A.dim⁻¹ * (evlen e).bGap x.val y.val := by
  rw [sampleHom_apply, sampleHom_apply, Row.gap_point, RowFun.row_dim]
  exact congrArg _ (h.gap_bl e k x.val y.val)

variable [Subsingleton (Eval C)]

theorem exists_sampleEmbedding :
    ∃ i : (system C).Embedding ((system D).pull (h.sampleRows e k)),
      ∀ {A : Row (FB C)} (x : BL A.obj), i (A.point x) = ((h.sampleRows e k).row A).point (h.bl x) := by
  have eq (A) (x y : raw C A) :
      gap ((rawEmb C) x) ((rawEmb C) y) = gap (h.sampleHom e k x) (h.sampleHom e k y) := by
    rw [gap_sampleHom, ← len_eq_evlen_single, ← BL.gap_eq_bGap]
    exact A.gap_point x.val y.val
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense
    (rawEmb C).toHom (h.sampleHom e k) (completion C).dense (eq _)
  exact ⟨i, fun x => hi ⟨x⟩⟩

def sampleEmbedding : (system C).Embedding ((system D).pull (h.sampleRows e k)) :=
  (h.exists_sampleEmbedding e k).choose

theorem sampleEmbedding_point (x : BL A.obj) :
    h.sampleEmbedding e k (A.point x) = ((h.sampleRows e k).row A).point (h.bl x) :=
  (h.exists_sampleEmbedding e k).choose_spec x

end STFun.LocalTensor
end OAI.NumberTheory.Langlands
