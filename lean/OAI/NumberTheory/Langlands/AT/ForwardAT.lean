module

public import OAI.NumberTheory.Langlands.RawPP.Forward
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Forward map induced by a natural transformation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C D : Ac.{u}} {F G : AF C D}

/-- Image along a natural transformation. -/
def AT.ppPush (α : AT F G) (S : PP D) :
    (S.toRawPP.pull F).Forward (S.toRawPP.pull G) where
  app {X} := S.map (α.app X)
  app_bot := S.map_bot _
  app_sup := S.map_sup _
  app_map {X Y} f p := by
    change S.map (α.app Y) (S.map (F.map f) p) = S.map (G.map f) (S.map (α.app X) p)
    rw [← S.map_seq, α.natural, S.map_seq]

/-- Image along a natural transformation. -/
def AT.ppForward [Abel D] (α : AT F G) :
    F.pp.toRawPP.Forward G.pp.toRawPP :=
  α.ppPush (PP.ofCategory D)

theorem AT.ppForward_apply [Abel D] (α : AT F G) {X : C} (p : F.pp.pred X) :
    α.ppForward p = (α.app X).push p :=
  rfl

end OAI.NumberTheory.Langlands
