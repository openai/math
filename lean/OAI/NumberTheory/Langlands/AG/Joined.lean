module

public import OAI.NumberTheory.Langlands.AG.WP.Reindex
public import OAI.NumberTheory.Langlands.AG.GD.Action.Join

/-! # WP joined onto an action -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory
variable {k : Type} [CommRing k] {X Y X' Y' : Space k}
    {G : GD X} {G' : GD X'}

def EQC.pullId {H : GD X} (u : GD.Map G H (𝟙 X)) (M : EQC H) : EQC G :=
  { (pull u).obj M with val := M.val }

def ELine.pullId {H : GD X} (u : GD.Map G H (𝟙 X)) (L : ELine H) : ELine G :=
  ⟨EQC.pullId u L.sheaf,L.isLine⟩

namespace WP

variable {f : Y ⟶ X} {p : G.Action f}
  {f' : Y' ⟶ X'} {p' : G'.Action f'}
  {I : Type} [Finite I] (w : Weights I)

lemma eEquivariant {F : I → EQC G} {F' : I → EQC G'} {s : X ⟶ X'} {u : GD.Map G G' s}
    (e : ∀ i, (EQC.pull u).obj (F' i) ≅ F i) :
    (action w F).Equivariant (action w F') u ((eArrow e).map w) :=
  ⟨fun _ => rfl, fun a y h => ((eMotion w e).act (a:=⟨(a,y),h⟩) ⟨rfl,rfl⟩).symm⟩

variable (E : I → EQC p.gd)

def joinedLine : ELine (p.join (action w E)).gd :=
  ELine.pullId (p.joinMap _) (eLine w E)


variable {E} {E' : I → EQC p'.gd}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {u : GD.Map G G' s}
    (h : p.Equivariant p' u t)
    (e : ∀ i, (EQC.pull h.map).obj (E' i) ≅ E i)

def joinedIso :
    ((joinedLine w E').pull (h.join (eEquivariant w e)).map).sheaf ≅
      (joinedLine w E).sheaf :=
  EQC.forceIso ((eArrow e).lineIso w)
    ⟨(EQC.pull (p.joinMap _)).mapIso (eIso w e), rfl⟩

end WP
end OAI.NumberTheory.Langlands.AG
