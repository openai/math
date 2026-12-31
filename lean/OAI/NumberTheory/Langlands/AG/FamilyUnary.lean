module

public import OAI.NumberTheory.Langlands.External

/-! Unary external products are base changes. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

section
variable {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C] [BM C] [Biv C]
    {X Y U T V : C} {v : U ⟶ Y} {u : T ⟶ X} {f : Y ⟶ X} {p : U ⟶ T}

lemma Op.base_reframe (α : Op f) (hf : BRep f) (s : IsPullback v p f u)
    (g : V ⟶ U) [IsIso g] (t : IsPullback (g ≫ v) (g ≫ p) f u) :
    α.base t = (α.base s).thenAs (BEquiv.iso g).op rfl := by
  have m : IsPullback (g ≫ v) g (𝟙 Y) v := .of_vert_isIso ⟨Category.comp_id _⟩
  conv_lhs => rw [← Op.thenAs_unit α hf]
  rw [Op.thenAs_base α _ hf (.id _) s m rfl,unit,BEquiv.op_base]

end

open Space

variable {k : Type} [CommRing k]

lemma Space.prod.left_square_of_iso {X Y U V : Space k} (f : X ⟶ Y) (g : U ⟶ V) [IsIso g] :
    IsPullback prod.fst (prod.map f g) f prod.fst := by
  have := prod.map_iso (𝟙 X) g
  have q : IsPullback prod.fst (prod.map (𝟙 X) g) (𝟙 _) prod.fst :=
    .of_vert_isIso ⟨rfl⟩
  have h := q.paste_vert (prod.map_fst_pb f V)
  rw [Category.id_comp] at h
  exact h

lemma Op.outer_iso [BM (Space k)] [Biv (Space k)]
    {X Y U V : Space k} {f : X ⟶ Y} (α : Op f) (hf : BRep f) (g : U ⟶ V) [IsIso g] :
    α.outer (BEquiv.iso g).op = α.base (prod.left_square_of_iso f g) := by
  have := prod.map_iso (𝟙 X) g
  rw [outer,BEquiv.op_base]
  exact (α.base_reframe hf (prod.map_fst_pb f V) (prod.map (𝟙 X) g) _).symm

variable {ι : Type} [Subsingleton ι] {X Y : ι → Space k}

private lemma empty_tail (i : ι) : IsEmpty (wide.Tail i) :=
  ⟨fun j => j.2 (Subsingleton.elim ..)⟩

lemma Space.pi.unary_pb (f : ∀ i, X i ⟶ Y i) (i) :
    IsPullback (pi.π _ i) (pi.map f) (f i) (pi.π _ i) := by
  have := empty_tail i
  have := pi.map_iso (fun j : wide.Tail i => f j) isEmptyElim
  exact (pi.separate_pb i f).paste_horiz (prod.left_square_of_iso ..)

lemma Op.family_unary [BM (Space k)] [Biv (Space k)] {f : ∀ i, X i ⟶ Y i}
    (α : ∀ i, Op (f i)) (i) (h : BRep (f i)) :
    Op.family α = (α i).base (pi.unary_pb f i) := by
  have : Nonempty ι := ⟨i⟩
  have := empty_tail i
  have := pi.map_iso (fun j : wide.Tail i => f j) isEmptyElim
  rw [family_step α i (Subsingleton.elim ..),family_empty,outer_iso _ h,base_base]
  rfl

end OAI.NumberTheory.Langlands.AG
