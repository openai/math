module

public import OAI.NumberTheory.Langlands.EN.Screen
public import OAI.NumberTheory.Langlands.EN.GeoUL.RepAt.Fixed
public import OAI.NumberTheory.Langlands.BTProb.ProbLimit

/-!
# Ultralimits of screens

Same distance divisor on both sides.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.Screen

open Lab

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K}
variable {Xs : I → BTProb} {X : BTProb} {D : I → PosReal} {σ : ULScale I}

/-- Compatibility of the views with representatives.
Tightness upstairs gives strong representation automatically. -/
structure Limit (L : GeoUL E σ Gs G) (H : BTProb.Limit F.U D Xs X) {A : Lab K}
    (s : ∀ i, Screen (Gs i) (E.seq A i) (Xs i)) (S : Screen G A X) : Prop where
  scale (i) : σ.D i = D i
  view {xs} {x : State G A} : L.Rep xs x → H.Rep (fun i => (s i).view (xs i)) (S.view x)
  strong {xs} {x : State G A} :
    L.Rep xs x → S.Tight x → H.Strong (fun i => (s i).view (xs i)) (S.view x)
  normal {xs} {x : State G A} :
    L.Rep xs x → (∀ i, (s i).Normal (xs i)) → S.Normal x

/-- Fixed labels: keys agree with representatives. -/
structure Keys.Limit {U : UFrame I} (H : BTProb.Limit U D Xs X)
    {A : Lab K} {Gs : I → Geo K} {s : ∀ i, Screen (Gs i) A (Xs i)}
    {S : Screen G A X} (ks : ∀ i, (s i).Keys) (k : S.Keys) : Prop where
  rep (e) {xs x} : H.Rep xs x → H.Rep (fun i => (ks i).act e (xs i)) (k.act e x)
  strong (e) {xs x} : H.Strong xs x → H.Strong (fun i => (ks i).act e (xs i)) (k.act e x)

/-- Existence of limit compatible screens. -/
class LimitTheory : Prop where
  fixed {I : Type} {U : UFrame I} {σ : ULScale I} {D}
      {Gs : I → Geo finiteKit} {G Xs X}
      (L : GeoUL U.fixedLens σ Gs G) (H : BTProb.Limit U D Xs X)
      (scale : ∀ i, σ.D i = D i)
      {A : Lab finiteKit} (s : ∀ i, Screen (Gs i) A (Xs i)) (hs : ∀ i, (s i).Solid) :
    ∃ S : Screen G A X, S.Solid ∧ Limit L H s S ∧
      ∀ ks : ∀ i, (s i).Keys, ∃ k : S.Keys, Keys.Limit H ks k
  replica {I : Type} {F : LabelFamily I} {σ : ULScale I} {D Gs G Xs X}
      (L : GeoUL F.lens σ Gs G) (H : BTProb.Limit F.U D Xs X)
      (scale : ∀ i, σ.D i = D i)
      (R : Replica F) (s : ∀ i, Screen (Gs i) (R.seq i).lab (Xs i))
      (hs : ∀ i, Guard (R.seq i) (s i)) :
    ∃ S : Screen G R.obj.lab X, Guard R.obj S ∧ Limit L H s S

end OAI.NumberTheory.Langlands.EN.Screen
