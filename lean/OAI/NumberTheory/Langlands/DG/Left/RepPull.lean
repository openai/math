module

public import OAI.NumberTheory.Langlands.DG.Left.Kan
public import OAI.NumberTheory.Langlands.DG.Left.Represents.Rep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat

variable {L : Shape} (r : K.Hom L)

theorem atE_pull {X Y : Diag L vec} {m} (f : (L ⤇ vec).Ext X Y m) (i : K.Obj) :
    ((r.pull vec).extMap f).atE i = f.atE (r.obj i) := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rw [Ext.atE, Ext.atE, Strict.extMap_mk, Strict.extMap_mk, Strict.extMap_mk]
  apply Ext.mk_eq
  change Diag.eval ((r.pull vec).map f.1) (K.point i) = _
  rw [Shape.Hom.eval_pull, r.map_point]
  rfl

/-- Representatives behave well under restriction. -/
def RepPull : Prop :=
  ∀ i : K.Obj, ∃ Y x, Represents (r.obj i) Y x ∧ Represents i ((r.pull vec).obj Y) x

variable {r}

theorem RepPull.iso (p : RepPull r)
    {Y : Diag L vec} {X} {b : (r.pull vec).obj Y ⟶ X}
    (h : (r.pull vec).Coreflects b) : IsIso b := by
  apply isIso_of_atV
  intro i
  obtain ⟨Z,z,h₁,h₂⟩ := p i
  apply Vec.isIso
  intro m
  apply ((h₁.graded Y m).of_comp_iff _).mp
  convert (h₂.graded X m).comp (h.extMap Z m) using 1
  funext f
  have e :
      (((r.pull vec).extMap f).post b).atE i = (f.atE (r.obj i)).post (atV b i) := by
    rw [← atE_pull, Ext.atE, Ext.atE, Strict.extMap_post]
    rfl
  dsimp only [Function.comp_apply]
  rw [e, appH_post]

end Left
end OAI.NumberTheory.Langlands.DG
