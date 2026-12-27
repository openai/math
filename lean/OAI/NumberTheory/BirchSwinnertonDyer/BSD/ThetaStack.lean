module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThetaTxn

/-!
# Comparing theta actions with exterior products

Compatibility at high twists on both sides implies compatibility after
freezing an arbitrary represented concentrated twist on either side.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter

universe v
variable {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {A : Bimod.{v} P} {B : Bimod.{v} Q} {E : Bimod.{v} R}
  {μ : BiAdd P Q R}
variable {x : P} {y : Q} {z : R}

namespace SharedCat.BiAdd

/-- Type abbreviation to couple a bimodule pairing to a biadditive functor. -/
abbrev Edges (μ : BiAdd P Q R) (A : Bimod P) (B : Bimod Q) (E : Bimod R) :=
  Bimod.Map₂ A B E μ.obj μ.map

namespace Edges
variable (m : μ.Edges A B E)

def fixL (a : A.Hom x x) : Bimod.Map B E (μ.left x) where
  edge := m.edge a
  add := m.add_right a
  pre f b := by simpa using m.pre (𝟙 x) a f b
  post b f := by simpa using m.post a (𝟙 x) b f

def fixR (b : B.Hom y y) : Bimod.Map A E (μ.right y) where
  edge a := m.edge a b
  add _ _ := m.add_left ..
  pre f a := by simpa using! m.pre f a (𝟙 y) b
  post a f := by simpa using! m.post a f b (𝟙 y)

end Edges
end SharedCat.BiAdd

namespace P2.Stack

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {τ : TMap₂ T U V} {t : T} {u : U}

variable (S : Stack μ.day τ X Y Z) (m : μ.Edges A B E)
variable (θ : Theta A X) (φ : Theta B Y) (ψ : Theta E Z)

/-- Compatibility at one pair of twists. -/
def Matched (t : T) (u : U) : Prop :=
  ∀ ⦃x y z⦄ (r : RepAt X t x) (s : RepAt Y u y) (w : RepAt Z (τ t u) z),
    E.Equivar (S.repIso r s w).hom (m.edge (θ.act r) (φ.act s)) (ψ.act w)

/-- Compatibility after freezing. -/
structure Matches : Prop where
  onL : ∀ ⦃t x⦄ (r : RepAt X t x) (h : Concentrated X t),
    (S.leftRep r h).Matches (m.fixL (θ.act r)) φ ψ
  onR : ∀ ⦃u y⦄ (s : RepAt Y u y) (h : Concentrated Y u),
    (S.rightRep s h).Matches (m.fixR (φ.act s)) θ ψ

variable {S m θ φ ψ}
variable (r : RepAt X t x) (s : RepAt Y u y) (w : RepAt Z (τ t u) z)

lemma Matched.via (h : S.Matched m θ φ ψ t u) :
    ψ.act (r.viaStack S s) = m.edge (θ.act r) (φ.act s) := by
  simpa [Bimod.Equivar, Bimod.Square] using (h r s (r.viaStack S s)).symm

lemma matched_of (h : E.Equivar (S.repIso r s w).hom (m.edge (θ.act r) (φ.act s)) (ψ.act w)) :
    S.Matched m θ φ ψ t u := by
  intro x' y' z' r' s' w'
  apply (ψ.act_cmp w' w).cancel_right.mp
  have e := S.repIso_sq r' s' w' S r s w (f := 𝟙 _) (g := 𝟙 _) (h := 𝟙 _) (by simp)
  change μ.map (r'.cmp r).hom (s'.cmp s).hom ≫ _ = _ ≫ (w'.cmp w).hom at e
  rw [← e]
  exact (m.square (θ.act_cmp ..) (φ.act_cmp ..)).comp h

lemma matched_of_left (hx : Concentrated X t)
    (h : (S.leftRep r hx).Matches (m.fixL (θ.act r)) φ ψ) (u : U) :
    S.Matched m θ φ ψ t u := by
  intro x' y z r' s w
  have m₁ := h.act s w
  rw [leftRep_repIso] at m₁
  exact matched_of (m := m) (θ := θ) r s w m₁ r' s w

lemma matched_of_right (hy : Concentrated Y u)
    (h : (S.rightRep s hy).Matches (m.fixR (φ.act s)) θ ψ) (t : T) :
    S.Matched m θ φ ψ t u := by
  intro x y' z r s' w
  have m₁ := h.act r w
  rw [rightRep_repIso] at m₁
  exact matched_of (m := m) (φ := φ) r s w m₁ r s' w

lemma Matches.matched_left (h : S.Matches m θ φ ψ) (hx : Concentrated X t) (u : U) :
    S.Matched m θ φ ψ t u :=
  fun _ _ _ r => matched_of_left _ _ (h.onL r hx) _ r

lemma Matches.matched_right (h : S.Matches m θ φ ψ) (t : T) (hy : Concentrated Y u) :
    S.Matched m θ φ ψ t u :=
  fun _ _ _ r s => matched_of_right _ _ (h.onR s hy) _ r s

variable {W W' W'' : Type}
  [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  [AddCommGroup W'] [PartialOrder W'] [IsOrderedAddMonoid W'] [IsDirectedOrder W']
  [AddCommGroup W''] [PartialOrder W''] [IsOrderedAddMonoid W''] [IsDirectedOrder W'']
variable {a : RayData I W T} {b : RayData J W' U} {c : RayData K W'' V}

lemma matches_high (hx : IsPMat a X) (hy : IsPMat b Y) (hz : IsPMat c Z)
    (hl : ∀ t, (τ.left t).Rays b c) (hr : ∀ u, (τ.right u).Rays a c)
    (hi : ∀ᶠ t in a.high, ∀ᶠ u in b.high, S.Matched m θ φ ψ t u) :
    S.Matches m θ φ ψ := by
  have left {t x} (hi : ∀ᶠ u in b.high, S.Matched m θ φ ψ t u)
      (r : RepAt X t x) (h : Concentrated X t) :
      (S.leftRep r h).Matches (m.fixL (θ.act r)) φ ψ := by
    apply Txn.matches_high hz (hl t)
    filter_upwards [hy.repr_high, hi] with u hy hi
    obtain ⟨_,⟨s⟩⟩ := RepBy.exists_repBy hy
    refine ⟨_,_,s,r.viaStack S s,?_⟩
    erw [leftRep_repIso]
    exact hi r s _
  have right {u y} (s : RepAt Y u y) (h : Concentrated Y u) :
      (S.rightRep s h).Matches (m.fixR (φ.act s)) θ ψ := by
    apply Txn.matches_high hz (hr u)
    filter_upwards [hx.repr_high, hx.conc_high, hi] with t hx hc hi
    obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy hx
    refine ⟨_,_,r,r.viaStack S s,?_⟩
    erw [rightRep_repIso]
    exact matched_of_left _ _ (left hi r hc) u r s _
  refine ⟨fun {t _} => left ?_, fun _ _ s h => right s h⟩
  filter_upwards [hy.conc_high] with u hc
  intro _ _ _ r s
  exact matched_of_right _ _ (right s hc) t r s

section Rebase
variable {P' Q' R' : Type*} [Category.{v} P'] [Category.{v} Q'] [Category.{v} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']
variable {A' : Bimod.{v} P'} {B' : Bimod.{v} Q'} {E' : Bimod.{v} R'}
  {ν : BiAdd P' Q' R'}
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}
variable {θ' : Theta A' X'} {φ' : Theta B' Y'} {ψ' : Theta E' Z'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {l : Bimod.Map A A' i} {n : Bimod.Map B B' j} {w : Bimod.Map E E' k}
variable {p : Txn (Obj.change i) (TMap.id T) X X'} {q : Txn (Obj.change j) (TMap.id U) Y Y'}
  {f : Txn (Obj.change k) (TMap.id V) Z Z'}
variable {sq : μ.Compare ν i j k} {ht : Transfers τ X' Y' Z'} {m' : ν.Edges A' B' E'}

lemma Matches.rebase
    (hs : S.Matches m θ φ ψ)
    (hp : p.Matches l θ θ') (hq : q.Matches n φ φ') (hf : f.Matches w ψ ψ')
    (co : ∀ {x y} (u : A.Hom x x) (v : B.Hom y y),
      E'.Equivar (sq.app x y).hom (m'.edge (l.edge u) (n.edge v)) (w.edge (m.edge u v)))
    (hx : IsPMat a X) (hy : IsPMat b Y)
    (hx' : IsPMat a X') (hy' : IsPMat b Y') (hz' : IsPMat c Z')
    (hl : ∀ t, (τ.left t).Rays b c) (hr : ∀ u, (τ.right u).Rays a c) :
    (S.rebase p q f sq.day ht).Matches m' θ' φ' ψ' := by
  apply matches_high hx' hy' hz' hl hr
  filter_upwards [hx.repr_high, hx.conc_high] with t hx hc
  filter_upwards [hy.repr_high] with u hy
  obtain ⟨x,⟨r⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨y,⟨s⟩⟩ := RepBy.exists_repBy hy
  let v := r.viaStack S s
  apply matched_of (r.viaTxn p) (s.viaTxn q) (v.viaTxn f)
  rw [hp.via, hq.via, repIso_rebase]
  erw [hf.via v]
  exact (co _ _).comp (w.square (hs.matched_left hc _ r s v))

end Rebase
end P2.Stack

namespace P2.Txn

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {W W' : Type}
  [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  [AddCommGroup W'] [PartialOrder W'] [IsOrderedAddMonoid W'] [IsDirectedOrder W']
variable {a : RayData I W T} {b : RayData J W' U}
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)}
variable {τ : TMap T U} {F : P ⥤ Q} [F.Additive]
variable {S : Txn (Obj.change F) τ X Y} {m : Bimod.Map A B F}
variable {θ : Theta A X} {φ : Theta B Y}
variable {P' Q' : Type*} [Category.{v} P'] [Category.{v} Q'] [Preadditive P'] [Preadditive Q']
variable {A' : Bimod.{v} P'} {B' : Bimod.{v} Q'}
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')}
variable {θ' : Theta A' X'} {φ' : Theta B' Y'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {G : P' ⥤ Q'} [i.Additive] [j.Additive] [G.Additive]
variable {l : Bimod.Map A A' i} {n : Bimod.Map B B' j}
variable {p : Txn (Obj.change i) (TMap.id T) X X'} {q : Txn (Obj.change j) (TMap.id U) Y Y'}
variable {sq : i ⋙ G ≅ F ⋙ j} {ht : Transfers τ X' Y'} {m' : Bimod.Map A' B' G}

lemma Matches.rebase
    (hs : S.Matches m θ φ) (hp : p.Matches l θ θ') (hq : q.Matches n φ φ')
    (co : ∀ {x} (u : A.Hom x x),
      B'.Equivar (sq.app x).hom (m'.edge (l.edge u)) (n.edge (m.edge u)))
    (hx : IsPMat a X) (hy' : IsPMat b Y') (rays : τ.Rays a b) :
    (S.rebase p q (Obj.changeSq sq) ht).Matches m' θ' φ' := by
  apply matches_high hy' rays
  filter_upwards [hx.repr_high] with t hx
  obtain ⟨x,⟨r⟩⟩ := RepBy.exists_repBy hx
  let s := r.viaTxn S
  refine ⟨_,_,r.viaTxn p,s.viaTxn q,?_⟩
  erw [hp.via r, hq.via s, S.repIso_rebase r s]
  exact (co _).comp (n.square (hs.act r s))

end P2.Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
