module

public import OAI.NumberTheory.Langlands.DG.Left.Generator
public import OAI.NumberTheory.Langlands.DG.Strict.CompReflection
public import OAI.NumberTheory.Langlands.DG.Arity.ReflectionAll

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}


variable {L : Shape}

theorem coreflect (i : K.Obj) (X : vec.Obj) : (vert vec i).HasCoreflection X := by
  choose G h using fun i : K.Obj => reps i
  exact (compactGen G h).brown (vert_sum i) X

theorem reflect_pull (r : K.Hom L) (X : Diag K vec) : (r.pull vec).HasReflection X := by
  choose G h using fun i : K.Obj => reps i
  refine (compactGen G h).reflection ?_ X
  intro i
  obtain ⟨_,a⟩ := h i
  obtain ⟨_,_,s⟩ := a.arrow
  apply s.more
  rw [r.vert_pull]
  exact reflect ..

theorem coreflect_pull (r : K.Hom L) (X : Diag K vec) : (r.pull vec).HasCoreflection X := by
  choose G h using fun i : L.Obj => reps i
  exact (compactGen G h).brown (pull_sum r) X

end Left
end OAI.NumberTheory.Langlands.DG
