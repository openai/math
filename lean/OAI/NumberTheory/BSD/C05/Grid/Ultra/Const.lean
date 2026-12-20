module

public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Pad
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post

/-!
# Canonical link on constant diagrams
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

variable {A B : Env} {ι : Type} {u : Ultrafilter ι}

@[implicit_reducible]
def Rep.constLink {Q : Shape} (X : Rep Q A.C) (e : A.Ext B u) :
    Rep.Link e.P (fun _ => X) (X.post e.F) where
  app j := e.link (X.obj j)
  rel_map _ h := e.rel_map (X.map _ h)

@[implicit_reducible]
def Padding.constLink {Λ : PadShape} (Y : Padding Λ A.C) (e : A.Ext B u) :
    Padding.Link e.P (fun _ => Y) (Y.post e.F) where
  layer l := (Y.layer l).constLink e
  rel_split s := (e.rel_tens _ _).hom.comp (e.rel_map (Y.split s).hom)

end OAI.NumberTheory.BSD.C05
