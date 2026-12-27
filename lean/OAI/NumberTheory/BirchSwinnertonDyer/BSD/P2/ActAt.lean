module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To

/-!
Reads of actions on nominal restriction, given twist equalities.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

universe h

variable {I J K : Type*} [Finite I] [LinearOrder I]
  [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {T₀ : Type*} [AddCommGroup T₀] [Preorder T₀] [IsOrderedAddMonoid T₀]
variable {U₀ : Type*} [AddCommGroup U₀] [Preorder U₀] [IsOrderedAddMonoid U₀]
variable {V₀ : Type*} [AddCommGroup V₀] [Preorder V₀] [IsOrderedAddMonoid V₀]
variable {P : Type*} [Category.{h} P] [Preadditive P]
variable {Q : Type*} [Category.{h} Q] [Preadditive Q]
variable {R : Type*} [Category.{h} R] [Preadditive R]
variable {A : Bimod.{h} P} {B : Bimod.{h} Q} {D : Bimod.{h} R}
variable {X X' : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {a : TMap T₀ T} {b : TMap U₀ U} {c : TMap V₀ V}
variable {x x' : P} {y : Q} {z : R} {t t' : T} {u : U} {v : V}
variable {t₀ t₁ : T₀} {u₀ : U₀} {v₀ : V₀}

namespace Theta

def actAt (θ : Theta A (a.functor ⋙ X))
    (e : a t₀ = t) (r : RepAt X t x) : A.Hom x x :=
  θ.act (t := t₀) (show RepAt X (a t₀) x from e.symm ▸ r)

variable (θ : Theta A (a.functor ⋙ X)) {θ' : Theta A (a.functor ⋙ X')}

@[simp] lemma actAt_rfl (r : RepAt X (a t₀) x) :
    θ.actAt rfl r = θ.act (t := t₀) r := by rfl

lemma actAt_le (e : a t₀ = t) (e' : a t₁ = t')
    (r : RepAt X t x) (s : RepAt X t' x')
    (h : t₀ ≤ t₁) (le : t ≤ t') :
    A.Equivar (r.send s ((Γ _).map (homOfLE le))) (θ.actAt e r) (θ.actAt e' s) := by
  cases e; cases e'
  exact θ.act_le r s h

lemma actAt_cmp (e : a t₀ = t) (r : RepAt X t x) (s : RepAt X t x') :
    A.Equivar (r.cmp s).hom (θ.actAt e r) (θ.actAt e s) := by
  cases e
  exact θ.act_cmp (t := t₀) r s

variable {θ}

lemma Plays.actAt {d : T} {f : Sat X X' d} {d₀}
    (hf : Plays a θ θ' d₀ f)
    (e : a t₀ = t) (e' : a t₁ = t')
    (r : RepAt X t x) (s : RepAt X' t' x')
    (h : t₀ + d₀ ≤ t₁) (le : t + d ≤ t') :
    A.Equivar (r.send s (f.Γ.app t t' le)) (θ.actAt e r) (θ'.actAt e' s) := by
  cases e; cases e'
  exact hf.act r s h

lemma Natural.actAt {f : X ⟶ X'}
    (hf : θ.Natural θ' (Functor.whiskerLeft a.functor f))
    (e : a t₀ = t)
    (r : RepAt X t x) (s : RepAt X' t x') :
    A.Equivar (r.send s ((Γmap f).app t)) (θ.actAt e r) (θ'.actAt e s) := by
  cases e
  exact hf.act (t := t₀) r s

end Theta

variable {θ : Theta A (a.functor ⋙ X)}
variable {φ : Theta B (b.functor ⋙ Y)}
variable {ψ : Theta D (c.functor ⋙ Z)}

namespace Txn

variable {F : P ⥤ Q} [F.Additive] {m : Bimod.Map A B F}
variable {τ : TMap T U} {τ₀ : TMap T₀ U₀} {S : Txn (Obj.change F) τ X Y}

lemma trunc_repIso (sq : ∀ t, τ (a t) = b (τ₀ t))
    (r : RepAt X (a t₀) x) (s : RepAt Y (b (τ₀ t₀)) y) :
    (S.trunc a b τ₀ sq).repIso (t := t₀) r s = S.repIsoTo (sq t₀) r s :=
  Iso.ext (congrArg ((r.change F).send s) (retarget_eq (S.app (a t₀)) (sq t₀)))

lemma Matches.actAt {sq : ∀ t, τ (a t) = b (τ₀ t)}
    (h : (S.trunc a b τ₀ sq).Matches m θ φ)
    (e : a t₀ = t) (e' : b u₀ = u)
    (k : τ₀ t₀ = u₀) (l : τ t = u)
    (r : RepAt X t x) (s : RepAt Y u y) :
    B.Equivar (S.repIsoTo l r s).hom (m.edge (θ.actAt e r)) (φ.actAt e' s) := by
  cases k; cases e; cases e'
  rw [← trunc_repIso sq]
  exact h.act (t := t₀) r s

end Txn

namespace Stack

variable {μ : BiAdd P Q R} {m : μ.Edges A B D}
variable {τ : TMap₂ T U V} {τ₀ : TMap₂ T₀ U₀ V₀} {S : Stack μ.day τ X Y Z}

lemma trunc_repIso (sq : ∀ t u, τ (a t) (b u) = c (τ₀ t u))
    (r : RepAt X (a t₀) x) (s : RepAt Y (b u₀) y)
    (w : RepAt Z (c (τ₀ t₀ u₀)) z) :
    (S.trunc a b c τ₀ sq).repIso (t := t₀) (u := u₀) r s w =
      S.repIsoTo (sq t₀ u₀) r s w :=
  Iso.ext (congrArg ((r.day s μ).send w) (retarget_eq (S.app _ _) (sq t₀ u₀)))

lemma Matches.actAt {sq : ∀ t u, τ (a t) (b u) = c (τ₀ t u)}
    (h : (S.trunc a b c τ₀ sq).Matches m θ φ ψ)
    (e : a t₀ = t) (f : b u₀ = u) (g : c v₀ = v)
    (k : τ₀ t₀ u₀ = v₀) (l : τ t u = v)
    (conc : Concentrated X t ∨ Concentrated Y u)
    (r : RepAt X t x) (s : RepAt Y u y) (w : RepAt Z v z) :
    D.Equivar (S.repIsoTo l r s w).hom
      (m.edge (θ.actAt e r) (φ.actAt f s)) (ψ.actAt g w) := by
  cases k; cases e; cases f; cases g
  rw [← trunc_repIso sq]
  rcases conc with l|r'
  · exact h.matched_left (t := t₀) l u₀ r s w
  · exact h.matched_right t₀ (u := u₀) r' r s w

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
