module

public import OAI.NumberTheory.Langlands.Covers.Cover
import OAI.NumberTheory.Langlands.Covers.CoverBasic
import OAI.Logic.Langlands.Stage.StageRealize
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Realization of covers by stages
-/

namespace OAI.NumberTheory.Langlands.Covers

open Logic.Langlands

open scoped Ac

universe u
variable {C : Ac.{u}} (S : Covers C) {X Y Z : C}

abbrev stage : Stage C where
  I := C
  obj i := i
  nul i X := AddSubgroup.ofSub {a | S.Null a} ⟨0,S.null_zero i X⟩
    (fun a ha b hb => by rw [← sub_eq_add_neg]; exact Null.sub ha hb)
  nul_seq f h := Null.post h f
  refines _ _ := S.cov
  nul_refines h _ _ := null_pre_iff h

def top (X : C) : S.stage.Pred X where
  sub _ := ⊤
  nul_le _ := le_top
  refines _ _ := Iff.rfl

def bot (X : C) : S.stage.Pred X where
  sub i := S.stage.nul i X
  nul_le _ := le_rfl
  refines h a := S.stage.nul_refines h a

def range (f : Mor X Y) : S.stage.Pred Y where
  sub i := AddSubgroup.ofSub {a | S.Lifts f a} ⟨0,S.lifts_zero f i⟩
    (fun a ha b hb => by rw [← sub_eq_add_neg]; exact Lifts.sub ha hb)
  nul_le _ _ h := Null.lifts h f
  refines h _ := lifts_pre_iff h

def ker (f : Mor X Y) : S.stage.Pred X where
  sub i := AddSubgroup.ofSub {a | S.Null (a ≫ₐ f)}
    ⟨0, show S.Null (0 ≫ₐ f) from Null.post (S.null_zero i _) f⟩
    (fun a ha b hb => by
      change S.Null (_ ≫ₐ f)
      rw [← sub_eq_add_neg, Mor.sub_seq]
      exact Null.sub ha hb)
  nul_le _ _ h := Null.post h f
  refines {j i e} h a := by
    change S.Null ((e ≫ₐ a) ≫ₐ f) ↔ S.Null (a ≫ₐ f)
    rw [Mor.seq_assoc]
    exact null_pre_iff h

variable (M : S.stage.Model)

theorem mem_range (f : Mor X Y) (y) :
    y ∈ M.pred (S.range f) ↔ ∃ x, M.act f x = y := by
  constructor
  · intro hy
    obtain ⟨x,_,h⟩ := M.lifts f (S.top X) (S.range f) (by
      rintro i a ⟨j,e,b,he,hb⟩
      refine ⟨j,e,b,he,trivial,?_⟩
      rw [hb,sub_self]
      exact S.null_zero _ _) y hy
    exact ⟨x,h⟩
  · rintro ⟨x,rfl⟩
    exact (M.map_iff f (S.top X) (S.range f)).mpr
      (fun _ a _ => S.lifts_of_factor a rfl) x
      (M.mem_top (S.top X) (fun _ _ => trivial) x)

theorem mem_ker (f : Mor X Y) (x) :
    x ∈ M.pred (S.ker f) ↔ M.act f x = 0 :=
  (M.mem_pre f (S.ker f) (S.bot Y) (fun _ _ => Iff.rfl) x).trans
    (M.mem_bot (S.bot Y) (fun _ => le_rfl) _)

theorem realizes : S.Realizes M.toModelA := by
  intro X Y Z W f g h
  simp only [← mem_ker, ← mem_range]
  rw [M.map_iff]
  change (∀ T (a : Mor T X), S.Null (a ≫ₐ f) → S.Lifts h (a ≫ₐ g)) ↔ _
  refine ⟨fun hyp T a ha => hyp T a (by rw [ha]; exact S.null_zero ..), ?_⟩
  rintro hyp T a ⟨_,e,he,eq⟩
  exact (lifts_pre_iff he).mp (by
    rw [← Mor.seq_assoc]
    exact hyp _ _ (by rw [Mor.seq_assoc,eq]))

public instance realization : Realization.{u} where
  exists_model S := by
    obtain ⟨M⟩ := Stage.Realization.exists_model S.stage
    exact ⟨_,S.realizes M⟩

end OAI.NumberTheory.Langlands.Covers
