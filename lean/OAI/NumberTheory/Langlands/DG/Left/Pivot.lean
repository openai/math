module

public import OAI.NumberTheory.Langlands.DG.Left.Criterion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}


open DGCat

theorem Represents.congr {i : K.Obj} {Y Z : Diag K vec} {x : (Y.ob i).H 0}
    {z : (Z.ob i).H 0}
    (r : Represents i Y x) (e : Y = Z) (h : HEq x z) : Represents i Z z := by
  subst Z
  rw [← eq_of_heq h]
  exact r

theorem pivot {C : DGCat.{0}} {F : Enh C (K ⤇ vec)} (q : F.QFF) {c i}
    {x : ((F.ob c).ob i).H 0} (r : Represents i (F.ob c) x) :
    Represents c (((vert vec i).post C.bar).obj F) x := by
  let T := ((vert vec i).post C.bar).obj F
  obtain ⟨p,hp⟩ := (C.y_rep c).desc (Z := T) x
  have : IsIso p := by
    apply isIso_of_atV
    intro d
    apply Vec.isIso
    intro n
    have hq : Function.Bijective (fun f : C.Ext c d n => F.extMap f) := q c d n
    convert! (r.graded (F.ob d) n).comp hq using 1
    funext f
    rw [y_eval p (j := d) f,hp]
    dsimp only [T]
    rw [Obj.post_extMap]
    rfl
  rw [← hp]
  exact (C.y_rep c).iso (asIso p)

variable {L : Shape}

/-- At each vertex the row is a rep for a column with transposed universal element. -/
def Row (F : Diag K (L ⤇ vec)) : Prop :=
  ∀ i, ∃ j x, Represents j (F.ob i) x ∧ Represents i (((vert vec j).post K).obj F) x

theorem row_swap {C : DGCat.{0}} {F : Enh C (K ⤇ vec)} (q : F.QFF)
    (h : ∀ i, ∃ c x, Represents i (F.ob c) x) :
    Row ((swapDiag _ _ vec).obj F) := by
  intro i
  obtain ⟨c,x,r⟩ := h i
  refine ⟨c,x,(pivot q r).congr ?_ .rfl,r.congr ?_ .rfl⟩
  · exact congrArg (fun G => Strict.obj G F) (vert_swap _ _ _ i).symm
  · exact congrArg (fun G => Strict.obj G F) (post_vert_swap _ _ _ c).symm

theorem row_exists (K : Shape) : ∃ L, ∃ F : Diag K (L ⤇ vec), Row F := by
  choose G x r using reps (K := K)
  exact ⟨_, _, row_swap ((K ⤇ vec).reindex_qff G).enh (fun i => ⟨i, x i,r i⟩)⟩

theorem Row.repPull {C : DGCat.{0}} {f : Diag K C} {G : Strict C (L ⤇ vec)}
    (h : Row ((G.post K).obj f)) (q : G.QFF) : RepPull f.barMap := by
  rw [← G.enh_comp] at h
  intro i
  obtain ⟨j,x,r,s⟩ := h i
  exact ⟨_, _, pivot q.enh (c := f.ob i) r,
    s.congr ((vert vec j).post_comp G.enh f) .rfl⟩

end Left
end OAI.NumberTheory.Langlands.DG
