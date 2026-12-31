module

public import OAI.NumberTheory.Langlands.AG.Bend.Twin

/-!
# Coefficient-source maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

lemma cut_mem (p : X A) : s.ideal.zeros.mem p ↔ atForm s.stamp p = 0 :=
  LinearMap.range_eq_bot (f := atForm s.stamp p)

/-- Cut to cut. -/
def drop : (pole s).cut ⟶ s.cut where
  app v := ⟨x _ v.val, (cut_mem s _).mpr (by
    have h : form _ v.val = 0 := (cut_mem (pole s) _).mp v.property
    rw [← law _ v.val, h, smul_zero])⟩
  naturality _ _ := rfl

def dropGD : (pole s).cutGD.Map s.cutGD (drop s) :=
  ((pole s).incGD.trans (action s).map).lift _ rfl

lemma drop_inc : drop s ≫ s.inc = (pole s).inc ≫ root _ := rfl

lemma end_drop : ((pole s).cutBaseGD (atEnd s)).trans (dropGD s) =
    GD.refl s.cutGD := rfl

/-- The initial ambient maps to the cut. -/
def surf : W s ⟶ s.cut where
  app v := ⟨x _ v.val, (cut_mem s _).mpr (by
    rw [← law _ v.val, show t _ v.val = _ from v.property, zero_smul])⟩
  naturality _ _ := rfl

def surfGD : (GDW s).Map s.cutGD (surf s) :=
  ((atStart s).trans (action s).map).lift _ rfl

lemma surf_inc : surf s ≫ s.inc = (start _).ι ≫ root _ := rfl

private lemma eq_map {f : Y ⟶ s.cut} (a b : H.Map s.cutGD f)
    (e : (a.trans s.incGD).arr = (b.trans s.incGD).arr) : a = b := by
  have t : a.arr = b.arr := by
    ext _ x
    exact GD.Restrict.Arrow.ext ((a.src x).trans (b.src x).symm)
      ((a.tgt x).trans (b.tgt x).symm) (congrArg (fun f => f.app x) e)
  cases a; cases b; cases t; rfl

lemma start_drop : ((pole s).cutBaseGD (atStart s)).trans (dropGD s) =
    (initial s).incGD.trans (surfGD s) :=
  eq_map s _ _ rfl

end Bend
end OAI.NumberTheory.Langlands.AG
