module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Rendering comparisons after base change

`Txn.render`, `Stack.render`: given a comparison over universal realization
categories and compatible changes of coefficient categories, render the
comparison after pushing. Requires PMat and rays preservation, for transfer
of concentration on the new coefficients.

The same construction also without strict `Sh.push` endpoints (only
comparison with new PMats over the changed coefficients):
`Transfers` helpers for `Txn.rebase`, `Stack.rebase`.
Pointedness from a vector equation on coefficients alone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R P' Q' R' : Type*}
  [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Preadditive P'] [Preadditive Q'] [Preadditive R']
variable {A B C : Type}
  [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C] [IsDirectedOrder C]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K C V}

variable {X X₁ : Sh I T (Obj P)} {Y Y₁ : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {F : P ⥤ Q} {G : P' ⥤ Q'} [F.Additive] [G.Additive]
variable {τ : TMap T U} (S : Txn (Obj.change F) τ X Y)
variable (a : Txn (Obj.change i) (TMap.id T) X X')
  (b : Txn (Obj.change j) (TMap.id U) Y Y')

namespace Txn

include a b S in
lemma transfers_render (sq : i ⋙ G ≅ F ⋙ j) (rays : τ.Rays r s)
    (hx : IsPMat r X) (hx' : IsPMat r X') (hy' : IsPMat s Y') : Transfers τ X' Y' :=
  S.transfers_rebase a b (Obj.changeSq sq) rays hx'.toIsWeak hy'.toIsWeak hx.conc_high

variable (hx : IsPMat r X) (hy : IsPMat s Y) (rays : τ.Rays r s) (sq : i ⋙ G ≅ F ⋙ j)

include S hx hy rays sq in
lemma transfers_push :
    Transfers τ ((Sh.push (Obj.change i)).obj X) ((Sh.push (Obj.change j)).obj Y) :=
  S.transfers_render (push _ _) (push _ _) sq rays hx (hx.change i) (hy.change j)

/-- Comparison rendered on changed coefficients. -/
abbrev render :
    Txn (Obj.change G) τ ((Sh.push (Obj.change i)).obj X) ((Sh.push (Obj.change j)).obj Y) :=
  S.rebase (push _ _) (push _ _) (Obj.changeSq sq) (S.transfers_push hx hy rays sq)

lemma repIso_render {u : T} {x : P} {y : Q}
    (rx : RepAt X u x) (ry : RepAt Y (τ u) y) :
    (S.render hx hy rays sq).repIso (rx.viaPush i) (ry.viaPush j) =
      sq.app x ≪≫ j.mapIso (S.repIso rx ry) :=
  S.repIso_rebase rx ry _ _ sq _

section
variable {S}
variable (hx₁ : IsPMat r X₁) (hy₁ : IsPMat s Y₁)

lemma Rel.render {τ₁ : TMap T U} {S₁ : Txn (Obj.change F) τ₁ X₁ Y₁}
    (rays₁ : τ₁.Rays r s)
    {d : T} {e : U} {f : Sat X X₁ d} {g : Sat Y Y₁ e} (h : S.Rel S₁ f g) :
    (S.render hx hy rays sq).Rel (S₁.render hx₁ hy₁ rays₁ sq)
      (f.push (Obj.change i)) (g.push (Obj.change j)) :=
  h.rebase (Txn.rel_push _ f) (Txn.rel_push _ g)

lemma NatRel.render {S₁ : Txn (Obj.change F) τ X₁ Y₁}
    {f : X ⟶ X₁} {g : Y ⟶ Y₁} (h : S.NatRel S₁ f g) :
    (S.render hx hy rays sq).NatRel (S₁.render hx₁ hy₁ rays sq)
      ((Sh.push (Obj.change i)).map f) ((Sh.push (Obj.change j)).map g) :=
  rel_ofNat.mp (h.ofNat.rebase (Txn.natRel_push _ f).ofNat (Txn.natRel_push _ g).ofNat)
end

variable [HasVectors P] [HasVectors Q] [HasVectors P'] [HasVectors Q']
  [Vec.Push i] [Vec.Push j] [Vec.Push F] [Vec.Push G]

variable (unit : (Vec.push G (Vec.push i Vec.one)).ap (sq.hom.app _) =
  Vec.push j (Vec.push F Vec.one))
include unit

open Obj in
lemma changeSq_one :
    (Vec.push (change G) (Vec.push (change i) Vec.one)).ap
      ((changeSq sq).hom.app _) =
      Vec.push (change j) (Vec.push (change F) Vec.one) := by
  have e : (changeSq sq).hom.app (vunit (Obj P)) =
      (reps Q').map (sq.hom.app (vunit P)) :=
    (Category.id_comp _).trans (Category.comp_id _)
  erw [vec_change_one i, vec_change_reps, vec_change_one F, vec_change_reps, e,
    Vec.push_ap, unit]

lemma rebase_change_pt (h : Transfers τ X' Y') (x : Pt X) :
    (S.rebase a b (Obj.changeSq sq) h).pt (a.pt x) = b.pt (S.pt x) :=
  S.rebase_pt a b _ h (changeSq_one sq unit) x

lemma render_pt (x : Pt X) :
    (S.render hx hy rays sq).pt ((Txn.push _ _).pt x) =
      (Txn.push _ _).pt (S.pt x) :=
  S.rebase_change_pt _ _ sq unit _ x

end Txn

namespace Stack

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'} {φ : TMap₂ T U V}
variable (s₀ : Stack μ.day φ X Y Z)
variable (A₀ : Txn (Obj.change i) (TMap.id T) X X')
  (B₀ : Txn (Obj.change j) (TMap.id U) Y Y')
  (C₀ : Txn (Obj.change k) (TMap.id V) Z Z')

include s₀ A₀ B₀ C₀ in
lemma transfers_render (sq : μ.Compare ν i j k)
    (rl : ∀ x, (φ.left x).Rays s t) (rr : ∀ y, (φ.right y).Rays r t)
    (hx : IsPMat r X) (hy : IsPMat s Y)
    (hx' : IsPMat r X') (hy' : IsPMat s Y') (hz' : IsPMat t Z') :
    Transfers φ X' Y' Z' :=
  s₀.transfers_rebase A₀ B₀ C₀ sq.day rl rr
    hx'.toIsWeak hy'.toIsWeak hz'.toIsWeak hx.conc_high hy.conc_high
    (hx'.repr_high.mono fun _ => day_left_exact ν) (by intro; exact ⟨inferInstance, inferInstance⟩)

variable (hx : IsPMat r X) (hy : IsPMat s Y) (hz : IsPMat t Z)
    (rl : ∀ x, (φ.left x).Rays s t) (rr : ∀ y, (φ.right y).Rays r t)
    (sq : μ.Compare ν i j k)

include s₀ hx hy hz rl rr sq in
lemma transfers_push : Transfers φ ((Sh.push (Obj.change i)).obj X)
    ((Sh.push (Obj.change j)).obj Y) ((Sh.push (Obj.change k)).obj Z) :=
  s₀.transfers_render (Txn.push _ _) (Txn.push _ _) (Txn.push _ _)
    sq rl rr hx hy (hx.change i) (hy.change j) (hz.change k)

/-- Comparison rendered on changed coefficients. -/
abbrev render : Stack ν.day φ ((Sh.push (Obj.change i)).obj X)
    ((Sh.push (Obj.change j)).obj Y) ((Sh.push (Obj.change k)).obj Z) :=
  s₀.rebase (Txn.push _ _) (Txn.push _ _) (Txn.push _ _) sq.day
    (s₀.transfers_push hx hy hz rl rr sq)

lemma repIso_render {u : T} {v : U} {x : P} {y : Q} {z : R}
    (rx : RepAt X u x) (ry : RepAt Y v y) (rz : RepAt Z (φ u v) z) :
    (s₀.render hx hy hz rl rr sq).repIso (rx.viaPush i) (ry.viaPush j) (rz.viaPush k) =
      sq.app x y ≪≫ k.mapIso (s₀.repIso rx ry rz) :=
  s₀.repIso_rebase rx ry rz _ _ _ sq _

variable [HasVectors P] [HasVectors Q] [HasVectors R]
  [HasVectors P'] [HasVectors Q'] [HasVectors R']
  [Vec.Push i] [Vec.Push j] [Vec.Push k] [Vec.Prod μ] [Vec.Prod ν]

variable (unit : (Vec.prod ν (Vec.push i Vec.one) (Vec.push j Vec.one)).ap
    (sq.app _ _).hom = Vec.push k (Vec.prod μ Vec.one Vec.one))
include unit

open Obj in
lemma changeDay_one :
    (Vec.prod ν.day (Vec.push (change i) Vec.one) (Vec.push (change j) Vec.one)).ap
      (sq.day.app _ _).hom =
      Vec.push (change k) (Vec.prod μ.day Vec.one Vec.one) := by
  erw [vec_change_one i, vec_change_one j, vec_day_reps, vec_day_one μ,
    vec_change_reps, ← RepBy.compare_repr sq, Vec.push_ap, unit]

lemma rebase_day_pt (h : Transfers φ X' Y' Z') (x : Pt X) (y : Pt Y) :
    (s₀.rebase A₀ B₀ C₀ sq.day h).pt (A₀.pt x) (B₀.pt y) = C₀.pt (s₀.pt x y) :=
  s₀.rebase_pt A₀ B₀ C₀ _ h (changeDay_one sq unit) x y

lemma render_pt (x : Pt X) (y : Pt Y) :
    (s₀.render hx hy hz rl rr sq).pt ((Txn.push _ _).pt x) ((Txn.push _ _).pt y) =
      (Txn.push _ _).pt (s₀.pt x y) :=
  s₀.rebase_day_pt _ _ _ sq unit _ x y

end Stack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
