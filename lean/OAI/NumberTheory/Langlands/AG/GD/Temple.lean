module

public import OAI.NumberTheory.Langlands.AG.GD.Refuge
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.VDivReal

/-!
# Temples

Here we record that a transition at some high level has a *temple*:
it factors (in the sense of `Refuge`) through a proper perfect-QP,
with a polarization **from the target**.
The key fact used in construction is that this property ascends
along equivariantly polarized projective morphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}

def Map.Temple (a : Map G H f) : Prop :=
  ∃ (L : ELine H) (s : Refuge a), s.Polar L

variable (k) in
class TempleAPI : Prop where
  pre {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
      {f : X ⟶ Y} {g : Y ⟶ Z} {b : Map H I g}
      (h : b.Temple) (a : Map G H f) : (a.trans b).Temple
  of_transform {X Y : Space k} {G : GD X} {H : GD Y}
      {f g : X ⟶ Y} {a : Map G H f} {b : Map G H g}
      (h : a.Temple) (e : Transform a b) : b.Temple
  projective {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
      {f : X ⟶ Y} {g : Y ⟶ Z} {a : Map G H f} {b : Map H I g}
      (h : (a.trans b).Temple)
      (hy : Charted Y) (hz : Charted Z) (hc : b.Cart)
      (L : ELine H) (ha : RelAmple g L.val) (hp : UniversallyClosed g) : a.Temple
  positive {X Y : Space k} {G : GD X} {H : GD Y}
      {f : X ⟶ Y} {a : Map G H f}
      (h : a.Temple) {L : ELine H} (hp : EPicR.cls L ∈ H.positive) :
      ∃ s : Refuge a, s.Polar L
  post {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
      {f : X ⟶ Y} {g : Y ⟶ Z} {a : Map G H f}
      (h : a.Temple) (b : Map H I g)
      (L : ELine I) (hp : EPicR.cls (L.pull b) ∈ H.positive) :
      (a.trans b).Temple

alias Map.Temple.pre := TempleAPI.pre
alias Map.Temple.of_transform := TempleAPI.of_transform
alias Map.Temple.projective := TempleAPI.projective
alias Map.Temple.positive := TempleAPI.positive
alias Map.Temple.post := TempleAPI.post

end OAI.NumberTheory.Langlands.AG.GD
