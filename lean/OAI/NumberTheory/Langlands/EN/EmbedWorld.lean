module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.Geo.Sub

/-!
# Embeddings of worlds

Referring to all operations except possibly temperature.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit}

/-- Restrict a specialization. -/
def Solar.sub {G H : Geo K} (R : Solar G H) (S : G.Sub) (T : H.Sub)
    (h : ∀ A, Set.MapsTo (fun x => R x) (S.set A) (T.set A)) :
    Solar S.geo T.geo where
  app x := ⟨R x.1, h _ x.2⟩
  norm x := R.norm x.1
  dist_le x y := R.dist_le x.1 y.1
  map_push _ x := Subtype.ext (R.map_push _ x.1)
  map_tens x y := Subtype.ext (R.map_tens x.1 y.1)
  map_warm x t := Subtype.ext (R.map_warm x.1 t)

namespace World

variable {V : Type}

structure Embed (W X : World K V) where
  gen : W.gen.Embed X.gen
  loc (v) : (W.loc v).Embed (X.loc v)
  sun (v) {A} (x : State W.gen A) : loc v (W.sun v x) = X.sun v (gen x)
  wt : X.wt = W.wt
  height {A} (x : State W.gen A) : X.height (gen x) = W.height x

variable {W X Y : World K V}

def Embed.trans (e : W.Embed X) (f : X.Embed Y) : W.Embed Y where
  gen := e.gen.trans f.gen
  loc v := (e.loc v).trans (f.loc v)
  sun v {_} x := (congrArg (f.loc v).app (e.sun v x)).trans (f.sun v _)
  wt := f.wt.trans e.wt
  height x := (f.height _).trans (e.height x)

/-- Restriction data, including specialization stability. -/
structure Sub (W : World K V) where
  gen : W.gen.Sub
  loc (v) : (W.loc v).Sub
  sun (v A) : Set.MapsTo (fun x => W.sun v x) (gen.set A) ((loc v).set A)

def Sub.world (S : W.Sub) : World K V where
  gen := S.gen.geo
  loc v := (S.loc v).geo
  sun v := (W.sun v).sub _ _ (S.sun v)
  wt := W.wt
  height x := W.height (S.gen.incl x)

def Sub.embed (S : W.Sub) : S.world.Embed W where
  gen := S.gen.embed
  loc v := (S.loc v).embed
  sun _ {_} _ := rfl
  wt := rfl
  height _ := rfl

end World

end OAI.NumberTheory.Langlands.EN
