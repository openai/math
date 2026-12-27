module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Coinduced

/-!
# Permutation representations on function spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation TensorProduct

namespace Representation
open _root_.Representation

section Semiring

variable (R G X V : Type*) [Semiring R] [Group G] [MulAction G X]
    [AddCommMonoid V] [Module R V]

/-- The action on functions on a G-set (trivial coefficients). -/
def permFun : Representation R G (X → V) where
  toFun g := LinearMap.pi fun x => LinearMap.proj (g⁻¹ • x)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

variable {V}

@[simp] lemma permFun_apply (g : G) (f : X → V) (x : X) :
    permFun R G X V g f x = f (g⁻¹ • x) := rfl

variable [Finite X]

def permFunEquiv : permFun R G X R ≃ᵣ ofMulAction R G X :=
  (Equiv.ofLinearEquiv
    (MonoidAlgebra.coeffLinearEquiv R ≪≫ₗ Finsupp.linearEquivFunOnFinite R R X)
    (fun g f => funext fun x => coeff_ofMulAction g f x)).symm

@[simp] lemma permFunEquiv_symm_apply (f) (x : X) :
    (permFunEquiv R G X).symm f x = f.coeff x := rfl

@[simp] lemma permFunEquiv_apply (f) (x : X) :
    (permFunEquiv R G X f).coeff x = f x := by
  exact congrFun ((permFunEquiv R G X).symm_apply_apply f) x

end Semiring


section

variable {R G X V : Type*} [CommSemiring R] [Group G] [MulAction G X]
    [AddCommMonoid V] [Module R V] {I : Type*}
    {H : I → Type*} [∀ i, Group (H i)] (φ : ∀ i, H i →* G) (x : I → X)

/-- Orbit representatives with prescribed stabilizers. -/
structure IsPermDecomp : Prop where
  cover (y : X) : ∃ i, ∃ g : G, g • x i = y
  unique (i j : I) (g : G) : g • x i = x j → i = j
  stab (i : I) (g : G) : g • x i = x i ↔ g ∈ (φ i).range

variable {φ x}

/-- Bundle a function into coinductions by restricting along orbits. -/
def IsPermDecomp.map (d : IsPermDecomp φ x) :
    permFun R G X V →ᵣ pi (fun i => coind (φ i) (trivial R _ V)) where
  toFun f i := ⟨fun g => f (g⁻¹ • x i), fun h g => by
    have : (φ i h)⁻¹ • x i = x i :=
      (d.stab _ _).mpr ((φ i).range.inv_mem ⟨_, rfl⟩)
    simp [mul_smul, this]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' g := LinearMap.ext fun f => funext fun i =>
    Subtype.ext (funext fun a => by
      change f (g⁻¹ • a⁻¹ • x i) = f ((a * g)⁻¹ • x i)
      rw [mul_inv_rev, mul_smul])


variable (R V)

def IsPermDecomp.equiv (d : IsPermDecomp φ x) :
    permFun R G X V ≃ᵣ pi (fun i => coind (φ i) (trivial R _ V)) :=
  (d.map (R := R) (V := V)).ofBijective (by
    constructor
    · intro f f' h
      funext y
      obtain ⟨i, g, rfl⟩ := d.cover y
      rw [← inv_inv g]
      exact congrArg (fun v => (v i).1 g⁻¹) h
    · intro F
      choose j t ht using d.cover
      refine ⟨fun y => (F (j y)).1 (t y)⁻¹, funext fun i => Subtype.ext (funext fun g => ?_)⟩
      let y := g⁻¹ • x i
      change (F (j y)).1 (t y)⁻¹ = (F i).1 g
      have he : (g * t y) • x (j y) = x i := by
        rw [mul_smul, ht]
        exact smul_inv_smul _ _
      have hj := d.unique _ _ _ he
      rw [hj] at he ⊢
      obtain ⟨h, hh⟩ := (d.stab _ _).mp he
      simpa [hh] using ((F i).2 h (t y)⁻¹).symm)

@[simp] lemma IsPermDecomp.equiv_apply (d : IsPermDecomp φ x) (f) (i) (g) :
    (d.equiv R V f i).1 g = f (g⁻¹ • x i) := rfl

end


section

variable (R : Type*) {G : Type*} [CommSemiring R] [Group G] (H : Subgroup G)

lemma cosetDecomp :
    IsPermDecomp (fun _ : Unit => H.subtype)
      (fun _ => QuotientGroup.mk (1 : G) : Unit → G ⧸ H) where
  cover y := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨(), g, ?_⟩
    exact congrArg QuotientGroup.mk (mul_one g)
  unique _ _ _ _ := Subsingleton.elim _ _
  stab _ g := by
    change QuotientGroup.mk (g * 1) = _ ↔ _
    simp [QuotientGroup.eq]

variable (V : Type*) [AddCommMonoid V] [Module R V]

def permFunCoind :
    permFun R G (G ⧸ H) V ≃ᵣ coind H.subtype (trivial R H V) :=
  ((cosetDecomp H).equiv R V).trans (.ofLinearEquiv (.funUnique Unit _ _) (by intros; rfl))

@[simp] lemma permFunCoind_apply (f) (g) :
    (permFunCoind R H V f).1 g = f (g⁻¹ : G) :=
  congrArg (fun x : G => f x) (mul_one _)

variable [Finite (G ⧸ H)]

/-- Permutation on left cosets as coinduction of the trivial representation. -/
def permCoind :
    perm R H ≃ᵣ coind H.subtype (trivial R H R) :=
  (permFunEquiv R G (G ⧸ H)).symm.trans (permFunCoind R H R)

@[simp] lemma permCoind_apply (f) (g) :
    (permCoind R H f).1 g = f.coeff (g⁻¹ : G) :=
  permFunCoind_apply ..

end

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
