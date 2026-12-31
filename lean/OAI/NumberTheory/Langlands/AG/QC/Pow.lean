module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul

/-!
# Tensor powers

`L.pow (n : ℤ)` is the tensor power. Powers zero and one are definitionally
unit and `L`; after that positive powers associate left. Similarly for
negative powers using the dual. The internal construction is designed so
that taking powers commutes definitionally with pullback, even for variable
exponent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X Y : Space k}

/- Internal device: pointwise line operations. We store pointwise data;
for convenience only ask the axioms after specialization to a line. -/

structure PointOp where
  obj {A : Type} [CommRing A] (M : ModuleCat.{0} A) : ModuleCat.{0} A
  map {A B : Type} [CommRing A] [CommRing B]
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} {σ : A →+* B}
    (f : M →ₛₗ[σ] N) (hf : IsBC f) : obj M →ₛₗ[σ] obj N
  map_id {k : Type} [CommRing k] {X : Space k} (L : Line X)
    {A} (x : X A) (m : obj (L.sheaf.obj x)) :
    map _ (L.sheaf.isBC (𝟙 _) (X.map_id x)) m = m
  map_map {k : Type} [CommRing k] {X : Space k} (L : Line X)
    {A B C} {x : X A} {y : X B} {z : X C} (φ : A ⟶ B) (ψ : B ⟶ C)
    (h : X.map φ x = y) (g : X.map ψ y = z) (m : obj (L.sheaf.obj x)) :
    map _ (L.sheaf.isBC ψ g) (map _ (L.sheaf.isBC φ h) m) =
      map _ (L.sheaf.isBC (φ ≫ ψ) (by rw [X.map_comp, h, g])) m
  isBC {k : Type} [CommRing k] {X : Space k} (L : Line X)
    {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    IsBC (map _ (L.sheaf.isBC φ h))
  hasRank {k : Type} [CommRing k] {X : Space k} (L : Line X)
    {A} (x : X A) : Langlands.HasRank A (obj (L.sheaf.obj x)) 1

namespace PointOp

def realize (P : PointOp) (L : Line X) : Line X where
  sheaf := QC.mk' (fun x => P.obj (L.sheaf.obj x))
    (fun φ h => P.map _ (L.sheaf.isBC φ h))
    (P.map_id L) (P.map_map L) (P.isBC L)
  isLine := fun _ x => P.hasRank L x

def pos : PointOp where
  obj M := M
  map f _ := f
  map_id L := L.sheaf.map_id
  map_map L := L.sheaf.map_map
  isBC L := L.sheaf.isBC
  hasRank L _ x := L.isLine x

def neg : PointOp where
  obj {A} _ M := ModuleCat.of A (M →ₗ[A] A)
  map {_ _} _ _ {_ _} {σ} _ hf := hf.mapHom σ.toSemilinearMap
  map_id L := L.dual.sheaf.map_id
  map_map L := L.dual.sheaf.map_map
  isBC L := L.dual.sheaf.isBC
  hasRank L _ x := L.dual.isLine x

def unit : PointOp where
  obj {A} _ _ := ModuleCat.of A A
  map {_ _} _ _ {_ _} {σ} _ _ := σ.toSemilinearMap
  map_id _ _ x m := (one _).sheaf.map_id x m
  map_map _ _ _ _ _ _ _ φ ψ h g m := (one _).sheaf.map_map φ ψ h g m
  isBC _ _ _ _ _ φ h := (one _).sheaf.isBC φ h
  hasRank _ _ x := (one _).isLine x

open scoped TensorProduct in
def mul (P Q : PointOp) : PointOp where
  obj {A} _ M := ModuleCat.of A ((P.obj M) ⊗[A] (Q.obj M))
  map f hf := TensorProduct.map (P.map f hf) (Q.map f hf)
  map_id L := ((P.realize L).mul (Q.realize L)).sheaf.map_id
  map_map L := ((P.realize L).mul (Q.realize L)).sheaf.map_map
  isBC L := ((P.realize L).mul (Q.realize L)).sheaf.isBC
  hasRank L _ x := ((P.realize L).mul (Q.realize L)).isLine x

def iter (P : PointOp) (n : ℕ) : PointOp :=
  Nat.rec P (fun _ Q => Q.mul P) n

def power : ℤ → PointOp
  | .ofNat 0 => unit
  | .ofNat (n+1) => pos.iter n
  | .negSucc n => neg.iter n

end PointOp

/-- Integer tensor power. -/
def pow (L : Line X) (n : ℤ) : Line X :=
  (PointOp.power n).realize L

@[simp] lemma pow_zero (L : Line X) : L.pow 0 = one X := rfl
@[simp] lemma pow_one (L : Line X) : L.pow 1 = L := rfl
@[simp] lemma pow_neg_one (L : Line X) : L.pow (-1) = L.dual := rfl

lemma pow_succ_succ (L : Line X) (n : ℕ) :
    L.pow (n+2) = (L.pow (n+1)).mul L := rfl

lemma pow_neg_succ_succ (L : Line X) (n : ℕ) :
    L.pow (-(n+2)) = (L.pow (-(n+1))).mul L.dual := rfl

lemma pull_pow (f : Y ⟶ X) (L : Line X) (n : ℤ) :
    (L.pow n).pull f = (L.pull f).pow n := rfl

end QC.Line

namespace QC

variable {k : Type} [CommRing k] {X : Space k}

/-- Twist by a line power. -/
@[simp]
abbrev twist (M : QC X) (L : Line X) (n : ℤ) : QC X :=
  M.tensor (L.pow n).sheaf

end QC

end OAI.NumberTheory.Langlands.AG
