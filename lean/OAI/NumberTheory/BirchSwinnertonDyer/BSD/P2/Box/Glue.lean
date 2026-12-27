module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Horizontal glue

For disjoint boxes the presentation is the Kronecker product up to
permutation of coordinates. At route level this means append.
-/

namespace BSD.P2.Box

variable {I : Type} {P : Type*} {r : P}
variable {D E F D' E' F' : Box I r}

def Glue (D E F : Box I r) : Prop :=
  ∀ i, (F i = D i ∧ E i = r) ∨ (F i = E i ∧ D i = r)

def plus [AddCommGroup P] (D E : Box I r) : Box I r :=
  D.zip E (fun _ x y => x + y - r) (by simp)

@[simp] lemma plus_apply [AddCommGroup P] (D E : Box I r) (i) :
    plus D E i = D i + E i - r := rfl

lemma glue_plus [AddCommGroup P] (h : Disjoint D.live E.live) : Glue D E (plus D E) := by
  intro i
  by_cases e : D i = r
  · right; simp [e]
  have e' : E i = r := by_contradiction fun he => Set.disjoint_left.mp h e he
  left; simp [e']

namespace Glue

variable (h : Glue D E F)
include h

lemma symm : Glue E D F := fun i => (h i).symm

lemma left (i) (e : E i = r) : F i = D i := by
  rcases h i with hl|hr
  · exact hl.1
  · rw [hr.1,e,hr.2]

lemma right (i) (e : D i = r) : F i = E i := h.symm.left _ e

lemma unique (k : Glue D E F') : F = F' := by
  ext i
  rcases h i with hl|hr
  · rw [hl.1,k.left i hl.2]
  · rw [hr.1,k.right i hr.2]

lemma disjoint : Disjoint D.live E.live :=
  Set.disjoint_left.mpr fun i hd he => (h i).elim (fun hl => he hl.2) (fun hr => hd hr.2)

lemma live : F.live = D.live ∪ E.live := by
  ext i
  rcases h i with hl|hr
  · simp [hl]
  · simp [hr]

lemma plus_eq [AddCommGroup P] : plus D E = F := (glue_plus h.disjoint).unique h

lemma mono [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (k : Glue D' E' F') (d : D ≤ D') (e : E ≤ E') : F ≤ F' := by
  rw [← h.plus_eq, ← k.plus_eq]
  exact fun i => sub_le_sub (add_le_add (d i) (e i)) le_rfl

end Glue

lemma glue_base (D : Box I r) : Glue base D D := fun _ => Or.inr ⟨rfl,rfl⟩

variable [AddCommGroup P] [Lattice P] [Mass P ℝ] [Positive r]

namespace Glue

variable (h : Glue D E F)

def pair (d : D.Index) (e : E.Index) : F.Index :=
  ⟨fun i => ⟨(d i).val + (e i).val, by
    rcases h i with hl|hr
    · rw [e.zero_of_ref hl.2,add_zero,hl.1]; exact (d i).isLt
    · rw [d.zero_of_ref hr.2,zero_add,hr.1]; exact (e i).isLt⟩⟩

@[simp] lemma pair_val (d : D.Index) (e : E.Index) (i) :
    (h.pair d e i).val = (d i).val + (e i).val := rfl

lemma pair_comm (d : D.Index) (e : E.Index) : h.pair d e = h.symm.pair e d :=
  Index.ext_val fun _ => add_comm ..

open scoped Classical

def fst (f : F.Index) : D.Index :=
  ⟨fun i => ⟨if D i = r then 0 else (f i).val, by
    split
    · rename_i hi; simp [hi]
    · rename_i hi
      have e := (h i).resolve_right (fun hr => hi hr.2)
      simpa only [e.1] using (f i).isLt⟩⟩

lemma fst_val (f : F.Index) (i) (hi : E i = r) : (h.fst f i).val = (f i).val := by
  by_cases d : D i = r
  · rw [(h.fst f).zero_of_ref d, f.zero_of_ref ((h.left i hi).trans d)]
  · exact _root_.ite_eq_right d

lemma fst_pair (d : D.Index) (e : E.Index) : h.fst (h.pair d e) = d := by
  refine Index.ext_val fun i => ?_
  rcases h i with hl|hr
  · rw [h.fst_val _ i hl.2, pair_val, e.zero_of_ref hl.2, add_zero]
  · rw [Index.zero_of_ref _ hr.2, d.zero_of_ref hr.2]

def equiv : D.Index × E.Index ≃ F.Index where
  toFun x := h.pair x.1 x.2
  invFun f := (h.fst f, h.symm.fst f)
  left_inv x := by dsimp only; rw [h.fst_pair,h.pair_comm,h.symm.fst_pair]
  right_inv f := by
    refine Index.ext_val fun i => ?_
    rcases h i with hl|hr
    · simp [h.fst_val f i hl.2,(h.symm.fst f).zero_of_ref hl.2]
    · simp [h.symm.fst_val f i hr.2,(h.fst f).zero_of_ref hr.2]

lemma pair_assoc {G : Box I r} (h' : Glue F G F')
    (k : Glue E G E') (k' : Glue D E' F')
    (d : D.Index) (e : E.Index) (g : G.Index) :
    h'.pair (h.pair d e) g = k'.pair d (k.pair e g) :=
  Index.ext_val fun _ => add_assoc ..

variable [IsOrderedAddMonoid P] [Fresh P]

lemma cpath_pair (d : D.Index) (e : E.Index) :
    cpath F (h.pair d e) = cpath D d ++ cpath E e := by
  ext1 i
  rw [append_apply,cpath_apply,cpath_apply,cpath_apply]
  rcases h i with hl|hr
  · rw [col_nil hl.2,List.append_nil]
    exact col_congr hl.1 (by simp [e.zero_of_ref hl.2])
  · rw [col_nil hr.2,List.nil_append]
    exact col_congr hr.1 (by simp [d.zero_of_ref hr.2])

lemma dpath_pair (d : D.Index) (e : E.Index) :
    dpath F (h.pair d e) = dpath D d ++ dpath E e := by
  ext1 i
  rw [append_apply,dpath_apply,dpath_apply,dpath_apply]
  rcases h i with hl|hr
  · rw [row_nil hl.2,List.append_nil]
    exact row_congr hl.1 (by simp [e.zero_of_ref hl.2])
  · rw [row_nil hr.2,List.nil_append]
    exact row_congr hr.1 (by simp [d.zero_of_ref hr.2])

end Glue

variable {u t : Route I P}

omit [Positive r] in
lemma Glue.valid (h : Glue D E F) (h' : Glue D' E' F')
    (hu : u.Valid D D') (ht : t.Valid E E')
    (dis : Disjoint (D.live ∪ D'.live ∪ u.live) (E.live ∪ E'.live ∪ t.live)) :
    (u ++ t).Valid F F' := by
  intro i
  by_cases e : i ∈ D.live ∪ D'.live ∪ u.live
  · have hi := Set.disjoint_left.mp dis e
    simp only [Set.mem_union,mem_live,not_or,not_not,ne_eq] at hi
    rw [h.left i hi.1.1,h'.left i hi.1.2,append_apply,hi.2,List.append_nil]
    exact hu i
  · simp only [Set.mem_union,mem_live,not_or,not_not,ne_eq] at e
    rw [h.right i e.1.1,h'.right i e.1.2,append_apply,e.2,List.nil_append]
    exact ht i

variable [IsOrderedAddMonoid P] [Fresh P]
variable {C : Type*} [Category C] [Preadditive C] (V : Box I r ⥤ C) [Binary V]
variable {V} {A : Type*} [Ring A]

namespace Rep
open Log

variable (ρ : Rep V A)

lemma entry_glue (h : Glue D E F) (h' : Glue D' E' F') (hu : u.Valid D D') (ht : t.Valid E E')
    (dis : Disjoint (D.live ∪ D'.live ∪ u.live) (E.live ∪ E'.live ∪ t.live))
    (d' : D'.Index) (e' : E'.Index) (d : D.Index) (e : E.Index) :
    Proj.Hom.matrix ((h.valid h' hu ht dis).eval ρ.rect) (h'.pair d' e') (h.pair d e) =
      Proj.Hom.matrix (hu.eval ρ.rect) d' d * Proj.Hom.matrix (ht.eval ρ.rect) e' e := by
  rw [ρ.entry_eval, ρ.entry_eval, ρ.entry_eval, ρ.loop_append]
  apply ρ.loop_congr
  rw [h.dpath_pair, h'.cpath_pair]
  ext1 i
  by_cases hi : i ∈ D.live ∪ D'.live ∪ u.live
  · have he := Set.disjoint_left.mp dis hi
    simp only [Set.mem_union,mem_live,not_or,not_not,ne_eq] at he
    simp [row_nil he.1.1,col_nil he.1.2,he.2]
  · simp only [Set.mem_union,mem_live,not_or,not_not,ne_eq] at hi
    simp [row_nil hi.1.1,col_nil hi.1.2,hi.2]

lemma entry_glue_inc (h : Glue D E F) (h' : Glue D' E' F') (hd : D ≤ D') (he : E ≤ E')
    (dis : Disjoint (D.live ∪ D'.live) (E.live ∪ E'.live))
    (d' : D'.Index) (e' : E'.Index) (d : D.Index) (e : E.Index) :
    Proj.Hom.matrix (inc ρ.rect (h.mono h' hd he)) (h'.pair d' e') (h.pair d e) =
      Proj.Hom.matrix (inc ρ.rect hd) d' d * Proj.Hom.matrix (inc ρ.rect he) e' e := by
  rw [← Valid.eval_base ρ.rect (valid_base.mpr hd), ← Valid.eval_base ρ.rect (valid_base.mpr he),
      ← Valid.eval_base ρ.rect (valid_base.mpr (h.mono h' hd he))]
  exact ρ.entry_glue h h' (valid_base.mpr hd) (valid_base.mpr he) (by simpa using dis) d' e' d e

lemma entry_glue_obj (h : Glue D E F) (d' : D.Index) (e' : E.Index) (d : D.Index) (e : E.Index) :
    (ρ.rect.obj F).proj (h.pair d' e') (h.pair d e) =
      (ρ.rect.obj D).proj d' d * (ρ.rect.obj E).proj e' e := by
  simpa only [inc_id, Proj.Hom.matrix_id] using
    ρ.entry_glue_inc h h le_rfl le_rfl (by simpa using h.disjoint) d' e' d e

end Rep
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
