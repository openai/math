module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs

/-!
# Sections on saturated arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat

open P2 CategoryTheory Limits

variable {I T C : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C] {X Y Z : Sh I T C} {d e : T}

private lemma add_sections : (sections I C).Additive := by
  unfold sections
  exact Functor.additive_of_preserves_binary_products _

attribute [local instance] add_sections

def Γ (f : Sat X Y d) : Sat (P2.Γ X) (P2.Γ Y) d := f.map (sections I C)

lemma Γ_app (f : Sat X Y d) (x y h) : f.Γ.app x y h = (sections I C).map (f.app x y h) := rfl

@[simp] lemma Γ_id : (Sat.id X).Γ = Sat.id (P2.Γ X) := rfl
@[simp] lemma Γ_relax (f : Sat X Y d) (h : d ≤ e) :
    (f.relax h).Γ = f.Γ.relax h := rfl

@[simp] lemma Γ_comp (f : Sat X Y d) (g : Sat Y Z e) :
    (f.comp g).Γ = f.Γ.comp g.Γ :=
  Sat.ext fun _ _ _ => (sections I C).map_comp _ _

@[simp] lemma Γ_prepend (f : Sat Y Z d) (g : X ⟶ Y) :
    (f.prepend g).Γ = f.Γ.prepend (Γmap g) :=
  Sat.ext fun _ _ _ => (sections I C).map_comp _ _

@[simp] lemma Γ_append (f : Sat X Y d) (g : Y ⟶ Z) :
    (f.append g).Γ = f.Γ.append (Γmap g) :=
  Sat.ext fun _ _ _ => (sections I C).map_comp _ _

@[simp] lemma Γ_ofNat (f : X ⟶ Y) : (Sat.ofNat f).Γ = Sat.ofNat (Γmap f) :=
  Γ_prepend (Sat.id Y) f

@[simp] lemma Γ_zero : (0 : Sat X Y d).Γ = 0 := Sat.ext fun _ _ _ => (sections I C).map_zero _ _

@[simp] lemma Γ_add (f g : Sat X Y d) : (f + g).Γ = f.Γ + g.Γ :=
  Sat.ext fun _ _ _ => (sections I C).map_add

def ΓHom : Sat X Y d →+ Sat (P2.Γ X) (P2.Γ Y) d := AddMonoidHom.mk' _ Γ_add

@[simp] lemma Γ_neg (f : Sat X Y d) : (-f).Γ = -f.Γ := map_neg ΓHom f
@[simp] lemma Γ_sub (f g : Sat X Y d) : (f - g).Γ = f.Γ - g.Γ := map_sub ΓHom f g
@[simp] lemma Γ_nsmul (n : ℕ) (f : Sat X Y d) : (n • f).Γ = n • f.Γ := map_nsmul ΓHom n f
@[simp] lemma Γ_zsmul (n : ℤ) (f : Sat X Y d) : (n • f).Γ = n • f.Γ := map_zsmul ΓHom n f
@[simp] lemma Γ_sum {ι : Type*} (s : Finset ι) (f : ι → Sat X Y d) :
    (∑ i ∈ s, f i).Γ = ∑ i ∈ s, (f i).Γ := map_sum ΓHom f s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
