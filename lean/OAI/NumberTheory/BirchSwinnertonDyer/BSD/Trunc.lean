module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square

/-!
# Restrict to new twists

No cofinality is required for these operations on underlying comparison data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory P2 SharedCat

variable {I J K : Type*}
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {T₀ : Type*} [AddCommGroup T₀] [Preorder T₀] [IsOrderedAddMonoid T₀]
  {U₀ : Type*} [AddCommGroup U₀] [Preorder U₀] [IsOrderedAddMonoid U₀]
  {V₀ : Type*} [AddCommGroup V₀] [Preorder V₀] [IsOrderedAddMonoid V₀]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

namespace SharedCat.Sat

variable {X Y Z : T ⥤ C} {d e : T}
variable (a : TMap T₀ T) {d₀ e₀ : T₀}

/-- Restrict a Sat to new twist parameters, paying the fee. -/
def trunc (f : Sat X Y d) (a : TMap T₀ T) (h : d ≤ a.lin d₀) :
    Sat (a.functor ⋙ X) (a.functor ⋙ Y) d₀ :=
  f.reindex _ (fun _ => Txn.fee_iff.mpr h le_rfl)

@[simp] lemma trunc_app (f : Sat X Y d) (h : d ≤ a.lin d₀) (x y) (k) :
    (f.trunc a h).app x y k = f.app (a x) (a y) (Txn.fee_iff.mpr h k) := rfl

lemma trunc_id :
    ((id X).trunc (d₀ := 0) a (by simp)) = id _ := rfl

lemma trunc_relax (f : Sat X Y d) (h : d ≤ a.lin d₀)
    (hle : d ≤ e) (hle₀ : d₀ ≤ e₀) (k : e ≤ a.lin e₀) :
    (f.relax hle).trunc a k = (f.trunc a h).relax hle₀ := rfl

lemma trunc_comp (f : Sat X Y d) (g : Sat Y Z e)
    (h : d ≤ a.lin d₀) (k : e ≤ a.lin e₀) :
    ((f.comp g).trunc (d₀ := d₀ + e₀) a (by rw [map_add]; exact add_le_add h k)) =
      (f.trunc a h).comp (g.trunc a k) := by
  apply Sat.ext
  intro x y e
  rw [comp_app',trunc_app,trunc_app,trunc_app]
  exact comp_app ..

lemma trunc_prepend (f : X ⟶ Y) (g : Sat Y Z d) (h : d ≤ a.lin d₀) :
    (g.prepend f).trunc a h = (g.trunc a h).prepend (Functor.whiskerLeft a.functor f) := rfl

lemma trunc_append (f : Sat X Y d) (g : Y ⟶ Z) (h : d ≤ a.lin d₀) :
    (f.append g).trunc a h = (f.trunc a h).append (Functor.whiskerLeft a.functor g) := rfl

lemma trunc_ofNat (f : X ⟶ Y) :
    (ofNat f).trunc (d₀ := 0) a (by simp) =
      ofNat (Functor.whiskerLeft a.functor f) := rfl

lemma trunc_add [Preadditive C] (f g : Sat X Y d) (h : d ≤ a.lin d₀) :
    (f + g).trunc a h = f.trunc a h + g.trunc a h := rfl

lemma trunc_zero [Preadditive C] (h : d ≤ a.lin d₀) :
    (0 : Sat X Y d).trunc a h = 0 := rfl

end SharedCat.Sat

namespace P2

variable [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J] [LinearOrder K]
variable [Abelian C] [Abelian D] [Abelian E]
variable {X X₁ : Sh I T C} {Y Y₁ : Sh J U D} {Z Z₁ : Sh K V E}
variable {F : C ⥤ D} {μ : BiAdd C D E}

/-- Change the target of an app along equality of twists. -/
def retarget (X : Sh I T C) {A : C} {x y : T} (i : A ≅ (Γ X).obj x) (h : x = y) :
    A ≅ (Γ X).obj y :=
  h ▸ i

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
@[simp] lemma retarget_rfl {A : C} {x : T} (i : A ≅ (Γ X).obj x) :
    retarget X i rfl = i := rfl

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma retarget_eq {A : C} {x y : T} (i : A ≅ (Γ X).obj x) (h : x = y) :
    (retarget X i h).hom = i.hom ≫ (Γ X).map (homOfLE h.le) := by
  cases h; simp

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma retarget_nat {A B : C} {x y x' y' : T} (f : A ⟶ B)
    (i : A ≅ (Γ X).obj x) (j : B ≅ (Γ X).obj y)
    (hx : x = x') (hy : y = y')
    (h : x ≤ y) (e : f ≫ j.hom = i.hom ≫ (Γ X).map (homOfLE h)) :
    f ≫ (retarget X j hy).hom = (retarget X i hx).hom ≫
      (Γ X).map (homOfLE (show x' ≤ y' by rwa [← hx,← hy])) := by
  cases hx; cases hy; exact e

omit [LinearOrder I] in
lemma retarget_rel {A B : C} {x y x' y' d : T} (f : A ⟶ B)
    (i : A ≅ (Γ X).obj x) (j : B ≅ (Γ X₁).obj y)
    (hx : x = x') (hy : y = y') (g : Sat X X₁ d)
    (h : x + d ≤ y) (e : f ≫ j.hom = i.hom ≫ g.Γ.app x y h) :
    f ≫ (retarget X₁ j hy).hom = (retarget X i hx).hom ≫
      g.Γ.app x' y' (by rwa [← hx,← hy]) := by
  cases hx; cases hy; exact e

lemma retarget_square {Y : Sh I T D} {A : C} {B B' : D} {x x' : T}
    (S : Txn F (TMap.id T) X Y)
    (i : A ≅ (Γ X).obj x) (j : B ≅ (Γ Y).obj x)
    (f : B' ⟶ B) (g : B' ⟶ F.obj A) (hx : x = x')
    (e : f ≫ j.hom = g ≫ F.map i.hom ≫ (S.app x).hom) :
    f ≫ (retarget Y j hx).hom =
      g ≫ F.map (retarget X i hx).hom ≫ (S.app x').hom := by
  cases hx; exact e

namespace Txn

variable {τ σ : TMap T U}

def trunc (S : Txn F τ X Y)
    (a : TMap T₀ T) (b : TMap U₀ U) (τ₀ : TMap T₀ U₀) (e : ∀ x, τ (a x) = b (τ₀ x)) :
    Txn F τ₀ (a.functor ⋙ X) (b.functor ⋙ Y) where
  app x := retarget Y (S.app (a x)) (e x)
  conc {x} hx := show Concentrated Y (b (τ₀ x)) from
    e x ▸ S.conc (x := a x) hx
  naturality h := retarget_nat _ _ _ _ _ _ (S.naturality (a.monotone h))

variable (a : TMap T₀ T) (b : TMap U₀ U) (τ₀ σ₀ : TMap T₀ U₀)
variable (e : ∀ x, τ (a x) = b (τ₀ x)) (e' : ∀ x, σ (a x) = b (σ₀ x))
variable {S : Txn F τ X Y} {R : Txn F σ X₁ Y₁}

lemma trunc_app (x) :
    (S.trunc a b τ₀ e).app x = retarget Y (S.app (a x)) (e x) := rfl

abbrev vtrunc {X' : Sh I T D} (S : Txn F (TMap.id T) X X') (a : TMap T₀ T) :=
  S.trunc a a (TMap.id T₀) (fun _ => rfl)

lemma vtrunc_app {X' : Sh I T D} (S : Txn F (TMap.id T) X X') (x) :
    (S.vtrunc a).app x = S.app (a x) := rfl

lemma Rel.trunc {d : T} {c : U} {d₀ : T₀} {c₀ : U₀}
    {f : Sat X X₁ d} {g : Sat Y Y₁ c} (h : S.Rel R f g)
    (fee : Fee τ₀ σ₀ d₀ c₀) (hd : d ≤ a.lin d₀) (hc : c ≤ b.lin c₀) :
    (S.trunc a b τ₀ e).Rel (R.trunc a b σ₀ e') (f.trunc a hd) (g.trunc b hc) :=
  ⟨fee,fun x y k =>
    retarget_rel _ _ _ (e x) (e' y) g _ (h.comm _ _ (fee_iff.mpr hd k))⟩

lemma NatRel.trunc {R : Txn F τ X₁ Y₁} {f : X ⟶ X₁} {g : Y ⟶ Y₁} (h : S.NatRel R f g) :
    (S.trunc a b τ₀ e).NatRel (R.trunc a b τ₀ e)
      (Functor.whiskerLeft a.functor f) (Functor.whiskerLeft b.functor g) :=
  rel_ofNat.mp (h.ofNat.trunc _ _ _ _ e e (Fee.zero _) (by simp) (by simp))

end Txn

namespace Stack

variable {τ σ : TMap₂ T U V}

def trunc (S : Stack μ τ X Y Z)
    (a : TMap T₀ T) (b : TMap U₀ U) (c : TMap V₀ V) (τ₀ : TMap₂ T₀ U₀ V₀)
    (e : ∀ x y, τ (a x) (b y) = c (τ₀ x y)) :
    Stack μ τ₀ (a.functor ⋙ X) (b.functor ⋙ Y) (c.functor ⋙ Z) where
  app x y := retarget Z (S.app (a x) (b y)) (e x y)
  conc {x y} hx hy := show Concentrated Z (c (τ₀ x y)) from
    e x y ▸ S.conc (x := a x) (y := b y) hx hy
  naturality h k := retarget_nat _ _ _ _ _ _ (S.naturality (a.monotone h) (b.monotone k))

variable (a : TMap T₀ T) (b : TMap U₀ U) (c : TMap V₀ V) (τ₀ σ₀ : TMap₂ T₀ U₀ V₀)
variable (e : ∀ x y, τ (a x) (b y) = c (τ₀ x y)) (e' : ∀ x y, σ (a x) (b y) = c (σ₀ x y))
variable {S : Stack μ τ X Y Z} {R : Stack μ σ X₁ Y₁ Z₁}

lemma trunc_app (x y) :
    (S.trunc a b c τ₀ e).app x y = retarget Z (S.app (a x) (b y)) (e x y) := rfl

lemma Rel.trunc {d : T} {g : U} {k : V} {d₀ : T₀} {g₀ : U₀} {k₀ : V₀}
    {f : Sat X X₁ d} {r : Sat Y Y₁ g} {j : Sat Z Z₁ k} (h : S.Rel R f r j)
    (fee : Fee τ₀ σ₀ d₀ g₀ k₀) (hd : d ≤ a.lin d₀) (hg : g ≤ b.lin g₀) (hk : k ≤ c.lin k₀) :
    (S.trunc a b c τ₀ e).Rel (R.trunc a b c σ₀ e')
      (f.trunc a hd) (r.trunc b hg) (j.trunc c hk) :=
  ⟨fee,fun x x' y y' l m =>
    retarget_rel _ _ _ (e x y) (e' x' y') j _
      (h.comm _ _ _ _ (Txn.fee_iff.mpr hd l) (Txn.fee_iff.mpr hg m))⟩

lemma NatRel.trunc {R : Stack μ τ X₁ Y₁ Z₁} {f : X ⟶ X₁} {g : Y ⟶ Y₁} {k : Z ⟶ Z₁}
    (h : S.NatRel R f g k) :
    (S.trunc a b c τ₀ e).NatRel (R.trunc a b c τ₀ e)
      (Functor.whiskerLeft a.functor f) (Functor.whiskerLeft b.functor g)
      (Functor.whiskerLeft c.functor k) :=
  rel_ofNat.mp (h.ofNat.trunc _ _ _ _ _ e e (Fee.zero _) (by simp) (by simp) (by simp))

end Stack

variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
variable [Abelian C'] [Abelian D'] [Abelian E']
variable {X' : Sh I T C'} {Y' : Sh J U D'} {Z' : Sh K V E'}
variable {f : C ⥤ C'} {g : D ⥤ D'} {k : E ⥤ E'}
variable {p : Txn f (TMap.id T) X X'} {q : Txn g (TMap.id U) Y Y'}
variable {w : Txn k (TMap.id V) Z Z'}

lemma Txn.Square.trunc {G : C' ⥤ D'} {τ : TMap T U}
    {sq : f ⋙ G ≅ F ⋙ g}
    {S : Txn F τ X Y} {R : Txn G τ X' Y'}
    (h : S.Square R p q sq)
    (a : TMap T₀ T) (b : TMap U₀ U) (τ₀ : TMap T₀ U₀)
    (e : ∀ x, τ (a x) = b (τ₀ x)) :
    (S.trunc a b τ₀ e).Square (R.trunc a b τ₀ e) (p.vtrunc a) (q.vtrunc b) sq :=
  ⟨fun x => retarget_square q _ _ _ _ (e x) (h.comm _)⟩

lemma Stack.Square.trunc {ν : BiAdd C' D' E'} {τ : TMap₂ T U V}
    {sq : μ.Compare ν f g k}
    {S : Stack μ τ X Y Z} {R : Stack ν τ X' Y' Z'}
    (h : S.Square R p q w sq)
    (a : TMap T₀ T) (b : TMap U₀ U) (c : TMap V₀ V) (τ₀ : TMap₂ T₀ U₀ V₀)
    (e : ∀ x y, τ (a x) (b y) = c (τ₀ x y)) :
    (S.trunc a b c τ₀ e).Square (R.trunc a b c τ₀ e)
      (p.vtrunc a) (q.vtrunc b) (w.vtrunc c) sq :=
  ⟨fun x y => retarget_square w _ _ _ _ (e x y) (h.comm _ _)⟩

end P2
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
