module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Affine étale maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

class AffineEtaleAPI : Prop where
  bsmooth {X Y : Space k} {f : X ⟶ Y} (h : Affine f) (e : Etale f) : BSmooth f 0

alias Affine.bsmooth_etale := AffineEtaleAPI.bsmooth

end OAI.NumberTheory.Langlands.AG
