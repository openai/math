module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HighProof.HighProof

/-!
# High tests for saturated arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter BSD.SharedCat BSD.P2

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

section Full

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]
variable {Y : Sh I T C} {d : T}
variable [HasColimitsOfShape (Cut A) C]


theorem SharedCat.Sat.ext_Γ_high (hX : r.IsSheaf X) (hY : r.IsSheaf Y)
    {f g : Sat X Y d} (h : ∀ᶠ x in r.high, f.Γ.app x _ le_rfl = g.Γ.app x _ le_rfl) :
    f = g := by
  exact HighProof.sat_ext hX hY h

/-- Extend a saturated arrow given on high sections. -/
theorem P2.RayData.IsSheaf.sat_lift_high (hX : r.IsSheaf X) (hY : r.IsSheaf Y)
    {p : T → Prop} (hp : ∀ᶠ x in r.high, p x)
    (a : ∀ x, p x → ((Γ X).obj x ⟶ (Γ Y).obj (x + d)))
    (nat : ∀ {x y} (hx : p x) (hy : p y) (h : x ≤ y),
      (Γ X).map (homOfLE h) ≫ a y hy =
        a x hx ≫ (Γ Y).map (homOfLE (add_le_add_left h _))) :
    ∃ f : Sat X Y d, ∀ x (hx : p x), f.Γ.app x _ le_rfl = a x hx := by
  exact HighProof.sat_lift hX hY hp a nat

theorem P2.RayData.IsSheaf.sat_lift (hX : r.IsSheaf X) (hY : r.IsSheaf Y)
    (f : Sat (Γ X) (Γ Y) d) : ∃ g : Sat X Y d, g.Γ = f := by
  obtain ⟨g,hg⟩ := hX.sat_lift_high hY (p := fun _ => True) (by simp)
    (fun x _ => f.app x _ le_rfl) (by intros; rw [f.pre, f.post])
  exact ⟨g, Sat.ext' (fun x => hg x trivial)⟩

end Full

namespace P2.Txn

variable {F : C ⥤ D} {τ σ : TMap T U} {X' : Sh I T C} {Y' : Sh J U D}
variable {S : Txn F τ X Y} {R : Txn F σ X' Y'}

theorem rel_high (rays : σ.Rays r s) (hY : s.IsWeak Y')
    {d : T} {e : U} {f : Sat X X' d} {g : Sat Y Y' e}
    (fee : Fee τ σ d e)
    (comm : ∀ᶠ x in r.high,
      F.map (f.Γ.app x _ le_rfl) ≫ (R.app (x + d)).hom =
        (S.app x).hom ≫ g.Γ.app (τ x) (σ (x + d)) (fee le_rfl)) :
    S.Rel R f g := by
  exact HighProof.rel rays hY fee comm

theorem natRel_high (rays : τ.Rays r s) (hY : s.IsWeak Y')
    {R : Txn F τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (comm : ∀ᶠ x in r.high, F.map ((Γmap f).app x) ≫ (R.app x).hom =
      (S.app x).hom ≫ (Γmap g).app (τ x)) :
    S.NatRel R f g := by
  rw [← rel_ofNat]
  apply rel_high rays hY (Fee.zero τ)
  filter_upwards [comm] with x hx
  rw [Sat.Γ_ofNat, Sat.Γ_ofNat, Sat.ofNat_app, Sat.ofNat_app,
    F.map_comp_assoc, R.naturality, ← Category.assoc, hx, Category.assoc]

end P2.Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
