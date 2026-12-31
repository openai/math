module

public import OAI.NumberTheory.Langlands.AG.Units
public import Mathlib.Algebra.Algebra.Hom

/-!
# Operational cohomology ring
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y Z : C}

/-- Operational cohomology. -/
abbrev A (X : C) := Op (𝟙 X)

namespace A

open Op

variable [HasPullbacks C]

abbrev product : A X →ₗ[ℚ] A X →ₗ[ℚ] A X :=
  (thenAsₗ (Category.id_comp (𝟙 X))).flip

instance : CommRing (A X) where
  __ := (inferInstance : AddCommGroup (A X))
  one := unit X
  mul α β := product α β
  one_mul α := thenAs_unit α (.id _)
  mul_one α := unit_thenAs α (.id _)
  mul_assoc α β γ := (assoc γ β α (.id _) (.id _) (.id _)
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).symm
  mul_comm α β := by
    have h := interchange α β (.id _) (.id _) (.id_horiz _)
      (Category.id_comp _) (Category.id_comp _)
    rw [base_id, base_id] at h
    exact h
  left_distrib α β γ := map_add (product α) β γ
  right_distrib α β γ := map_add (product.flip γ) α β
  zero_mul α := map_zero (product.flip α)
  mul_zero α := map_zero (product α)

instance : Algebra ℚ (A X) :=
  Algebra.ofModule
    (fun r α β => map_smul (product.flip β) r α)
    (fun r α β => map_smul (product α) r β)

lemma mul_def (α β : A X) : α * β = β.thenAs α (Category.id_comp _) := rfl

lemma one_def : (1 : A X) = unit X := rfl

/-- Contravariance of operational cohomology. -/
def pull (f : Y ⟶ X) : A X →ₐ[ℚ] A Y :=
  .ofLinearMap (baseₗ (.id_vert f))
    (unit_base f)
    (fun α β => by
      change (α * β).base _ = _
      rw [mul_def, thenAs_base _ _ (.id _) (.id _) (.id_vert f) (.id_vert f)
        (Category.id_comp _)]
      rfl)

lemma pull_apply (f : Y ⟶ X) (α : A X) : pull f α = α.base (.id_vert f) := rfl

@[simp] lemma pull_id (α : A X) : pull (𝟙 X) α = α := base_id α

lemma pull_comp (f : Z ⟶ Y) (g : Y ⟶ X) (α : A X) :
    pull (f ≫ g) α = pull f (pull g α) :=
  (base_base _ _ _).symm

/-- Cap action on a test. -/
def cap [Good Y] (f : Y ⟶ X) : A X →ₐ[ℚ] Module.End ℚ (CH Y) :=
  .ofLinearMap (actₗ (.id_vert f))
    (LinearMap.ext (unit_act f))
    (fun α β => LinearMap.ext fun x =>
      thenAs_act β α (.id _) (.id _) (.id_vert f) (.id_vert f) (Category.id_comp _) _ x)

lemma cap_apply [Good Y] (f : Y ⟶ X) (α : A X) :
    cap f α = α.act (.id_vert f) := rfl

lemma cap_id [Good X] (α : A X) : cap (𝟙 X) α = α.eval := rfl

lemma cap_pull [Good Z] (f : Z ⟶ Y) (g : Y ⟶ X) (α : A X) :
    cap f (pull g α) = cap (f ≫ g) α :=
  base_act _ _ _

lemma ext {α β : A X}
    (h : ∀ (T : C) [Good T] (u : T ⟶ X) (x : CH T), cap u α x = cap u β x) :
    α = β :=
  ext_of_exists fun T _ u => ⟨_, _, _, .id_vert u, h T u⟩

lemma cap_push [Good Y] [Good Z] {f : Z ⟶ Y} (hf : BProper f) (g : Y ⟶ X)
    (α : A X) (x : CH Z) :
    cap g α (push f x) = push f (cap (f ≫ g) α x) :=
  α.natural _ _ hf rfl rfl (by simp) x

lemma act_cap {L T : C} [Good T] [Good Z]
    {f : Y ⟶ L} {u : T ⟶ L} {v : Z ⟶ Y} {p : Z ⟶ T}
    (β : Op f) (s : IsPullback v p f u) (g : T ⟶ X) (α : A X) (x : CH T) :
    β.act s (cap g α x) = cap (p ≫ g) α (β.act s x) := by
  simpa only [Category.id_comp, cap_apply] using
    β.comm α (.id _) s (.id_vert g) (.id_horiz p) x

end A

namespace Op.HasDegree

variable [HasPullbacks C] {α β : A X} {i j : ℤ}

lemma one (X : C) : (1 : A X).HasDegree 0 := Op.unit_degree X

lemma mul (ha : α.HasDegree i) (hb : β.HasDegree j) : (α * β).HasDegree (i + j) := by
  rw [add_comm]
  exact hb.thenAs ha _

lemma pow (ha : α.HasDegree i) (n : ℕ) : (α ^ n).HasDegree (n * i) := by
  induction n with
  | zero => simpa using one X
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

lemma pull (ha : α.HasDegree i) (f : Y ⟶ X) : (A.pull f α).HasDegree i :=
  ha.base _

lemma cap (ha : α.HasDegree i) [Good Y] (f : Y ⟶ X) {x : CH Y} (hx : x ∈ grade Y j) :
    A.cap f α x ∈ grade Y (j - i) := ha _ hx

end Op.HasDegree

end OAI.NumberTheory.Langlands.AG
