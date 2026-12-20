module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.KummerProper
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.LimExact

/-!
# Tate module of Pic
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}}

def toPicTower (X : Scheme.{0}) : (tower ℓ X 1).Hom (Tate.tower X.Pic ℓ) :=
  (Tate.towerMap ℓ (lineEquiv X).symm.toAddMonoidHom).comp (toUTower ℓ X 1)

def toPicZ (X : Scheme.{0}) : HZ ℓ X 1 →ₗ[ℤ_[ℓ]] Tate.T X.Pic ℓ :=
  (toPicTower ℓ X).lim

def toPicQ (X : Scheme.{0}) : HQ ℓ X 1 →ₗ[ℚ_[ℓ]] Tate.V X.Pic ℓ :=
  (toPicTower ℓ X).rat

variable {ℓ}

lemma toPicTower_f (n : ℕ) (x : H (ℓ^n) X 1) :
    ((toPicTower ℓ X).f n x).val = toPic _ X x := rfl

lemma toPicZ_val (x : HZ ℓ X 1) (n) :
    (toPicZ ℓ X x n).val = toPic _ X (x n) := rfl

lemma toPicQ_toQ (x : HZ ℓ X 1) :
    toPicQ ℓ X (toQ ℓ X 1 x) = (Tate.tower X.Pic ℓ).toRat (toPicZ ℓ X x) :=
  (toPicTower ℓ X).rat_toRat x

lemma toPicZ_pull (f : X ⟶ Y) (x : HZ ℓ Y 1) :
    toPicZ ℓ X (pullZ ℓ 1 f x) = (Tate.towerMap ℓ f.picMap).lim (toPicZ ℓ Y x) :=
  ATower.Lim.ext fun n => Subtype.ext (toPic_pull f (x n))

lemma toPicQ_pull (f : X ⟶ Y) (x : HQ ℓ Y 1) :
    toPicQ ℓ X (pullQ ℓ 1 f x) = Tate.map ℓ f.picMap (toPicQ ℓ Y x) := by
  obtain ⟨q,x,rfl⟩ := exists_smul_toQ x
  simp only [map_smul, pullQ_toQ, toPicQ_toQ, Tate.map_toRat, toPicZ_pull]

variable {R : Type} [CommRing R] [StrictHenselian R]
  (s : X ⟶ Sp R) [UniversallyClosed s] (h : Good ℓ X)

include s h

lemma toPicTower_bijective (n) : Bijective ((toPicTower ℓ X).f n) := by
  refine ⟨fun x y e => toPic_injective s (h.pow n) (congrArg Subtype.val e), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (range_toPic (h.pow n) x.val).mp x.2
  exact ⟨y,Subtype.ext hy⟩

lemma toPicZ_bijective : Bijective (toPicZ ℓ X) :=
  (toPicTower ℓ X).lim_bijective (toPicTower_bijective s h)

lemma toPicQ_bijective : Bijective (toPicQ ℓ X) :=
  (toPicTower ℓ X).rat_bijective (toPicTower_bijective s h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
