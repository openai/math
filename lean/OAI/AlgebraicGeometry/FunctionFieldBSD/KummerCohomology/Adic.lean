module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Level
public import OAI.NumberTheory.Transcendence.Deep.ATower.Rat

/-!
# Adic cohomology (twist 1)

Here ℤℓ(1)-cohomology means the ordinary limit of μ_(ℓ^n)-cohomology
(no derived inverse limit). ℚℓ(1)-cohomology by extending scalars.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{0}}

@[implicit_reducible]
def tower (X : Scheme.{0}) (i : ℤ) : ATower ℓ where
  X n := H (ℓ^n) X i
  moduleInst _ := torsionModule kill
  kill _ := kill
  map h := lower (pow_dvd_pow ℓ h) X i
  map_self x := DFunLike.congr_fun (lower_self (pow_pos (Fact.out : ℓ.Prime).pos _) X i) x
  map_map _ _ x := lower_lower _ _ x

/-- H^i_et(X, ℤℓ(1)). -/
abbrev HZ (X : Scheme.{0}) (i : ℤ) := (tower ℓ X i).Lim

/-- H^i_et(X, ℚℓ(1)). -/
abbrev HQ (X : Scheme.{0}) (i : ℤ) := (tower ℓ X i).Rat

variable (i : ℤ)

def pullTower (f : X ⟶ Y) : (tower ℓ Y i).Hom (tower ℓ X i) where
  f n := pull (ℓ^n) i f
  comm _ x := lower_pull _ f x

@[simp] lemma pullTower_id : pullTower ℓ i (𝟙 X) = .id _ :=
  ATower.Hom.ext fun _ x => DFunLike.congr_fun (pull_id _ _) x

lemma pullTower_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullTower ℓ i (f ≫ g) = (pullTower ℓ i f).comp (pullTower ℓ i g) :=
  ATower.Hom.ext fun _ x => pull_comp_apply f g x

def pullZ (f : X ⟶ Y) : HZ ℓ Y i →ₗ[ℤ_[ℓ]] HZ ℓ X i := (pullTower ℓ i f).lim

@[simp] lemma pullZ_id : pullZ ℓ i (𝟙 X) = .id := by
  rw [pullZ, pullTower_id, ATower.Hom.id_lim]

lemma pullZ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullZ ℓ i (f ≫ g) = pullZ ℓ i f ∘ₗ pullZ ℓ i g := by
  unfold pullZ
  rw [pullTower_comp, ATower.Hom.comp_lim]

variable {ℓ i} in
lemma pullZ_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : HZ ℓ Z i) :
    pullZ ℓ i (f ≫ g) x = pullZ ℓ i f (pullZ ℓ i g x) := by rw [pullZ_comp]; rfl

def pullQ (f : X ⟶ Y) : HQ ℓ Y i →ₗ[ℚ_[ℓ]] HQ ℓ X i := (pullTower ℓ i f).rat

@[simp] lemma pullQ_id : pullQ ℓ i (𝟙 X) = .id := by
  rw [pullQ, pullTower_id, ATower.Hom.id_rat]

lemma pullQ_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullQ ℓ i (f ≫ g) = pullQ ℓ i f ∘ₗ pullQ ℓ i g := by
  unfold pullQ
  rw [pullTower_comp, ATower.Hom.comp_rat]

variable {ℓ i} in
lemma pullQ_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : HQ ℓ Z i) :
    pullQ ℓ i (f ≫ g) x = pullQ ℓ i f (pullQ ℓ i g x) := by rw [pullQ_comp]; rfl

variable {ℓ i}

lemma pullZ_val (f : X ⟶ Y) (x : HZ ℓ Y i) (n : ℕ) :
    pullZ ℓ i f x n = pull (ℓ^n) i f (x n) := rfl

lemma lower_val (x : HZ ℓ X i) {m n : ℕ} (h : m ≤ n) :
    lower (pow_dvd_pow ℓ h) X i (x n) = x m := x.compat h

abbrev toQ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (i : ℤ) :
    HZ ℓ X i →ₗ[ℤ_[ℓ]] HQ ℓ X i := (tower ℓ X i).toRat

lemma pullQ_toQ (f : X ⟶ Y) (x : HZ ℓ Y i) :
    pullQ ℓ i f (toQ ℓ Y i x) = toQ ℓ X i (pullZ ℓ i f x) :=
  (pullTower ℓ i f).rat_toRat x

lemma exists_smul_toQ (x : HQ ℓ X i) : ∃ (q : ℚ_[ℓ]) (y : HZ ℓ X i), x = q • toQ ℓ X i y :=
  (tower ℓ X i).exists_smul_toRat x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
