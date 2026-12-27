module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Cohom
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Étale cohomology with (ordinary) direct image coefficients

Base Spec ℤ[1/p]; coefficients from a discrete Galois module.
Also specifies classes by short exact sequences.

See:

* `Shelf p`, a proposition asserting the sheaf conditions. We require a proof
  of this proposition (`∃ s : Shelf p, ...`) to talk about
* `s.H ρ i`, the i-th étale cohomology group, with coefficients ρ;
* `s.map`, functoriality;
* `s.Records`, identification of a class by a cocycle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open CategoryTheory Limits AlgebraicGeometry
open Nat (Primes)

namespace Shelf

abbrev Base (p : Primes) := Spec (.of (Localization.Away (p.1 : ℤ)))
abbrev Site (p : Primes) := Scheme.AffineEtale (Base p)
abbrev topology (p : Primes) := Scheme.AffineEtale.topology (Base p)

variable {p : Primes}

/-- Generic geometric fiber. (Any ring hom here is automatically a ℤ[1/p]-hom.) -/
abbrev geometric (A : Site p) := A.left.unop →+* AlgebraicClosure ℚ

variable {M : Type} [AddCommGroup M]

def sections (ρ : Γ → M →+ M) (A : Site p) : AddSubgroup (geometric A → M) where
  carrier := {s | ∀ g : Γ, ∀ x, s (g.toRingEquiv.toRingHom.comp x) = ρ g (s x)}
  add_mem' hs ht g x := by rw [Pi.add_apply, Pi.add_apply, hs, ht, map_add]
  neg_mem' hs g x := by rw [Pi.neg_apply, Pi.neg_apply, hs, map_neg]
  zero_mem' g x := (map_zero (ρ g)).symm

def presheaf (p : Primes) (ρ : Γ → M →+ M) : (Site p)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj A := .of (sections ρ A.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨fun x => s.val (x.comp f.unop.left.unop.hom),
        fun g x => s.property g (x.comp f.unop.left.unop.hom)⟩
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Shelf

def Shelf (p : Primes) : Prop :=
  ∀ {M : Type} [AddCommGroup M] (ρ : Γ → M →+ M),
    Presheaf.IsSheaf (Shelf.topology p) (Shelf.presheaf p ρ)

namespace Shelf

variable {p : Primes} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- For ρ a discrete Galois module action, direct image. -/
def sheaf (s : Shelf p) (ρ : Γ → M →+ M) : Sheaf (topology p) AddCommGrpCat.{0} :=
  ⟨presheaf p ρ, s ρ⟩

def H (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : Type :=
  (s.sheaf ρ).H i

instance (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : AddCommGroup (s.H ρ i) :=
  inferInstanceAs (AddCommGroup ((s.sheaf ρ).H i))

def hom (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N} (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.sheaf ρ ⟶ s.sheaf σ where
  hom := {
    app := fun _ => AddCommGrpCat.ofHom
      { toFun := fun t => ⟨fun x => f (t.val x), fun g x =>
          (congrArg f (t.property g x)).trans (hf g _)⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)
        map_zero' := Subtype.ext (funext fun _ => map_zero f) }
    naturality := fun _ _ _ => rfl }

def map (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N}
    (i : ℕ) (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.H ρ i →+ s.H σ i :=
  Sheaf.H.map (s.hom f hf) i

def upper (ρ : Γ → M →+ M) (z : Γ → M) (g : Γ) : M × ℤ →+ M × ℤ where
  toFun v := (ρ g v.1 + v.2 • z g, v.2)
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    exact add_add_add_comm _ _ _ _

def trivialAction : Γ → ℤ →+ ℤ := fun _ => .id _

def row (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) :
    ShortComplex (Sheaf (topology p) AddCommGrpCat.{0}) where
  X₁ := s.sheaf ρ
  X₂ := s.sheaf (upper ρ z)
  X₃ := s.sheaf trivialAction
  f := s.hom (AddMonoidHom.inl M ℤ) (by intros; simp [upper])
  g := s.hom (AddMonoidHom.snd M ℤ) (by intros; rfl)
  zero := rfl

def one (s : Shelf p) {T : Site p} (ht : IsTerminal T) : (s.sheaf trivialAction).H 0 :=
  (Sheaf.H.equiv₀ _ ht).symm ⟨fun _ => 1, fun _ _ => rfl⟩

def Records (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) (x : s.H ρ 1) : Prop :=
  ∃ h : (s.row ρ z).ShortExact, ∃ (T : Site p) (ht : IsTerminal T),
    (s.one ht).comp h.extClass (zero_add 1) = x

end Shelf
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
