module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The reduction tower functor

Pass from p-adic modules to their tower mod p-powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Opposite
universe u

variable (p : Nat.Primes)

/-- Functor of prime-power reductions. -/
def modPowTower : ModuleCat.{u} ℤ_[p] ⥤ ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[p] where
  obj M :=
    { obj n := ModuleCat.of _ (ModPow p n.unop M)
      map i := ModuleCat.ofHom (ModPow.desc (leOfHom i.unop))
      map_id _ := ModuleCat.hom_ext ModPow.desc_refl
      map_comp i j := ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (ModPow.desc_desc (leOfHom j.unop) (leOfHom i.unop) x).symm) }
  map f :=
    { app n := ModuleCat.ofHom (ModPow.map p n.unop f.hom.toAddMonoidHom)
      naturality _ _ i := ModuleCat.hom_ext
        (LinearMap.ext fun x ↦ (ModPow.desc_map (leOfHom i.unop) f.hom.toAddMonoidHom x).symm) }
  map_id M := NatTrans.ext (funext fun n ↦ ModuleCat.hom_ext (ModPow.map_id (A := M) p n.unop))
  map_comp f g := NatTrans.ext (funext fun n ↦ ModuleCat.hom_ext
    (ModPow.map_comp p n.unop g.hom.toAddMonoidHom f.hom.toAddMonoidHom))

instance : (modPowTower p).Additive where
  map_add := by
    intro _ _ f g
    exact NatTrans.ext (funext fun n ↦ ModuleCat.hom_ext
      (ModPow.map_add_hom p n.unop f.hom.toAddMonoidHom g.hom.toAddMonoidHom))


namespace modPowTower

variable {p} (M : ModuleCat.{u} ℤ_[p]) (n : ℕ)

/-- Quotient morphism. -/
def π : M ⟶ ((modPowTower p).obj M).obj (op n) :=
  ModuleCat.ofHom (ModPow.mkₗ p n)

instance : Epi (π M n) :=
  (ModuleCat.epi_iff_surjective _).mpr (ModPow.mkₗ_surjective p n (A := M))

variable {M n} {M' : ModuleCat.{u} ℤ_[p]} {m : ℕ}

@[reassoc (attr := simp)]
lemma π_transition (i : op n ⟶ op m) :
    π M n ≫ ((modPowTower p).obj M).map i = π M m :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ ModPow.desc_mk (p := p) (leOfHom i.unop) x)

@[reassoc (attr := simp)]
lemma π_map (f : M ⟶ M') :
    π M n ≫ ((modPowTower p).map f).app (op n) = f ≫ π M' n :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ ModPow.map_mk p n f.hom.toAddMonoidHom x)

lemma π_zero (x : M) : π M n x = 0 ↔ ∃ y, p.val ^ n • y = x :=
  ModPow.mk_eq_zero p n x

lemma annihilated (x : ((modPowTower p).obj M).obj (op n)) :
    p.val ^ n • x = 0 :=
  ModPow.nsmul_eq_zero (p := p) (n := n) (A := M) x

instance {a b : ℕᵒᵖ} (i : a ⟶ b) : Epi (((modPowTower p).obj M).map i) :=
  (ModuleCat.epi_iff_surjective _).mpr
    (ModPow.desc_surjective (p := p) (A := M) (leOfHom i.unop))


/-- Descent over the quotient. -/
def descend (f : M ⟶ M') (h : ∀ x, p.val ^ n • f x = 0) :
    ((modPowTower p).obj M).obj (op n) ⟶ M' :=
  ModuleCat.ofHom (ModPow.liftₗ p n f.hom.toAddMonoidHom h)

@[reassoc (attr := simp)]
lemma π_descend (f : M ⟶ M') (h : ∀ x, p.val ^ n • f x = 0) :
    π M n ≫ descend f h = f :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ ModPow.liftₗ_mk p n f.hom.toAddMonoidHom h x)

lemma isIso_π (h : ∀ x : M, p.val ^ n • x = 0) :
    IsIso (π M n) := by
  let g := descend (𝟙 M) h
  refine ⟨g, π_descend _ _, ?_⟩
  rw [← cancel_epi (π M n), ← Category.assoc, π_descend, Category.id_comp, Category.comp_id]

instance (n) [Module.Finite ℤ_[p] M] : Finite (((modPowTower p).obj M).obj n) :=
  inferInstanceAs (Finite (ModPow p n.unop M))

end modPowTower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
