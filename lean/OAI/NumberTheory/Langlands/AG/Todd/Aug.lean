module

public import OAI.NumberTheory.Langlands.AG.Todd.Cotangent
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! A little augmentation algebra. -/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

variable {k : Type} [CommRing k]

/-- Augmented algebra. -/
structure Aug (A : CommAlgCat.{0} k) where
  B : CommAlgCat.{0} k
  i : A ⟶ B
  e : B ⟶ A
  ret : i ≫ e = 𝟙 A

namespace Aug

variable {A : CommAlgCat.{0} k} (D : Aug A)

instance : Algebra A D.B := D.i.hom.toRingHom.toAlgebra

lemma smul (a : A) (b : D.B) : a • b = D.i a * b := rfl

@[simp] lemma e_i (a : A) : D.e (D.i a) = a := by
  change (D.i ≫ D.e) a = _
  rw [D.ret]; rfl

def I : Submodule A D.B where
  carrier := {x | D.e x = 0}
  zero_mem' := map_zero _
  add_mem' {x y} (hx : D.e x = 0) (hy : D.e y = 0) := by
    change D.e _ = 0; rw [map_add, hx, hy, zero_add]
  smul_mem' r x (hx : D.e x = 0) := by
    change D.e _ = 0; rw [smul, map_mul, hx, mul_zero]

lemma mem (x : D.B) : x ∈ D.I ↔ D.e x = 0 := Iff.rfl

lemma sub_mem (x : D.B) : x - D.i (D.e x) ∈ D.I := by
  rw [mem, map_sub, e_i, sub_self]

lemma i_mem (a : A) : D.i a ∈ (1 : Submodule A D.B) := Submodule.mem_one.mpr ⟨a, rfl⟩

lemma top_le : ⊤ ≤ D.I ⊔ 1 := by
  intro x _
  exact Submodule.mem_sup.mpr ⟨_, D.sub_mem x, _, D.i_mem _, sub_add_cancel ..⟩

lemma top_mul : ⊤ * D.I ≤ D.I := by
  rw [Submodule.mul_le]
  intro x _ y hy
  rw [mem, map_mul, (D.mem _).mp hy, mul_zero]

lemma sq_le : D.I ^ 2 ≤ D.I := by
  rw [pow_two]
  exact (mul_le_mul' le_top le_rfl).trans D.top_mul

noncomputable section

/-- Conormal I / I². See `surj_I` and `ker`. -/
abbrev Omega := D.B ⧸ (1 ⊔ D.I ^ 2)

def d : D.B →ₗ[A] D.Omega := Submodule.mkQ _

lemma surjective : Function.Surjective D.d := Submodule.mkQ_surjective _

lemma zero (x) : D.d x = 0 ↔ x ∈ 1 ⊔ D.I ^ 2 :=
  Submodule.Quotient.mk_eq_zero _

lemma d_i (a : A) : D.d (D.i a) = 0 :=
  (D.zero _).mpr (Submodule.mem_sup_left <| D.i_mem a)

lemma surj_I : Function.Surjective (D.d ∘ₗ D.I.subtype) := by
  intro y
  obtain ⟨x, rfl⟩ := D.surjective y
  refine ⟨⟨_, D.sub_mem x⟩, ?_⟩
  change D.d (x - _) = _
  rw [map_sub, d_i, sub_zero]

lemma ker {x : D.B} (hx : x ∈ D.I) (h : D.d x = 0) : x ∈ D.I ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((D.zero x).mp h)
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp ha
  change D.i r + _ ∈ _ at hx ⊢
  rw [mem, map_add, e_i, (D.mem _).mp (D.sq_le hb), add_zero] at hx
  rw [hx, map_zero, zero_add]
  exact hb

lemma leibniz (x y : D.B) : D.d (x * y) = D.e x • D.d y + D.e y • D.d x := by
  have h : D.d ((x - D.i (D.e x)) * (y - D.i (D.e y))) = 0 := by
    apply (D.zero _).mpr
    rw [pow_two]
    exact Submodule.mem_sup_right <| Submodule.mul_mem_mul (D.sub_mem x) (D.sub_mem y)
  rw [mul_sub, sub_mul, sub_mul, ← map_mul, mul_comm x (D.i _), ← smul, ← smul,
    map_sub, map_sub, map_sub, map_smul, map_smul, d_i, sub_zero, sub_sub] at h
  exact sub_eq_zero.mp h

open Sq

/-- Map into the square-zero algebra. Universal by `lift`. -/
def jet : D.B ⟶ Sq A D.Omega := ConcreteCategory.ofHom
  { toFun := fun x ↦ pair (D.e x) (D.d x)
    map_zero' := Sq.ext (map_zero _) (map_zero _)
    map_one' := by
      apply Sq.ext (map_one _)
      simpa using D.d_i 1
    map_add' _ _ := Sq.ext (map_add _ _ _) (map_add _ _ _)
    map_mul' x y := Sq.ext (map_mul _ _ _) (D.leibniz x y)
    commutes' r := by
      apply Sq.ext (D.e.hom.commutes _)
      rw [snd_pair, snd_algebraMap]
      have : D.i (algebraMap k A r) = _ := D.i.hom.commutes _
      rw [← this, d_i] }

lemma jet_π : D.jet ≫ π _ _ = D.e := by ext; rfl

lemma i_jet : D.i ≫ D.jet = ι _ _ := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Sq.ext
  · exact D.e_i x
  · exact D.d_i x

lemma lift {C : CommAlgCat.{0} k} (φ : A ⟶ C)
    {N : Type} [AddCommGroup N] [Module C N] (ρ : D.B ⟶ Sq C N)
    (hl : D.i ≫ ρ = φ ≫ ι _ _) (hr : ρ ≫ π _ _ = D.e ≫ φ) :
    ∃! g : D.Omega →ₛₗ[(φ.hom : A →+* C)] N, D.jet ≫ Sq.map φ g = ρ := by
  have left (x) : ρ (D.i x) = pair (φ x) 0 :=
    congrArg (fun (f : A ⟶ _) ↦ f x) hl
  have right (x) : fst (ρ x) = φ (D.e x) :=
    congrArg (fun (f : D.B ⟶ _) ↦ f x) hr
  let f : D.B →ₛₗ[(φ.hom : A →+* C)] N :=
    { toFun := fun x ↦ snd (ρ x)
      map_add' _ _ := by rw [map_add, snd_add]
      map_smul' _ _ := by
        rw [smul, map_mul, snd_mul, left, snd_pair, smul_zero, add_zero]
        rfl }
  have hf : 1 ⊔ D.I ^ 2 ≤ LinearMap.ker f := by
    rw [sup_le_iff, Submodule.one_le, pow_two, Submodule.mul_le]
    refine ⟨?_, fun x hx y hy ↦ ?_⟩
    · change snd (ρ 1) = _
      rw [map_one, snd_one]
    · change snd (ρ _) = _
      rw [map_mul, snd_mul, right, right, (D.mem _).mp hx, (D.mem _).mp hy, map_zero,
        zero_smul, zero_smul, zero_add]
  refine ⟨Submodule.liftQ _ f hf, ConcreteCategory.hom_ext _ _ (fun x ↦ ?_), ?_⟩
  · exact Sq.ext (right x).symm rfl
  · intro g hg
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := D.surjective v
    exact congrArg (fun (r : D.B ⟶ _) ↦ snd (r x)) hg

end
end Aug
end OAI.NumberTheory.Langlands.AG.Todd
