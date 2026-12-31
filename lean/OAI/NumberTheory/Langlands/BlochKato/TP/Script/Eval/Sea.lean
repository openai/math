module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Reads
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# A large field of constants and operator rings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open FundamentalCurve

open ED ArithmeticGeometry.Langlands.Script
open scoped Ac Scalar

/-- A larger field for generic pivots, acting by tensor central operators. -/
class Sea (C : Ac.{0}) [Tensor C] [Scalar C] where
  k : Type
  [field : Field k]
  [alg : Algebra K0 k]
  [many : Uncountable k]
  map : k →+* Mor (tUnit C) (tUnit C)
  compat (X : C) (c) : tScalar (map (algebraMap K0 k c)) X = Scalar.op X c

attribute [instance_reducible] Sea.field Sea.alg
attribute [instance] Sea.field Sea.alg Sea.many

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] {D E : C}
namespace Sea

def act (X : C) : k C →+* Mor X X := (tScalarHom X).comp map

lemma natural (f : Mor D E) (c) : act D c ≫ₐ f = f ≫ₐ act E c := tScalar_nat _ _

instance : Algebra (k C) (Mor D D) :=
  (act D).toAlgebra' (fun c f => (natural f c).symm)

instance : IsScalarTower K0 (k C) (Mor D D) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun c => (compat D c).symm))

def right (X Y : C) : Mor X X →ₐ[k C] Mor (X ⊗ₒ Y) (X ⊗ₒ Y) where
  toRingHom := (tRight Y).endHom _
  commutes' _ := (tScalar_tensor_left _ X Y).symm

def left (X Y : C) : Mor Y Y →ₐ[k C] Mor (X ⊗ₒ Y) (X ⊗ₒ Y) where
  toRingHom := (tLeft X).endHom _
  commutes' _ := (tScalar_tensor_right _ X Y).symm

end Sea

open Sea

/-- A commutative subalgebra closed under inversion. -/
structure Tide (D : C) where
  R : Type
  [comm : CommRing R]
  [alg : Algebra (k C) R]
  op : R →ₐ[k C] Mor D D
  inj : Function.Injective op
  [loc : IsLocalHom op]

attribute [instance] Tide.comm Tide.alg Tide.loc

namespace Tide

instance (t : Tide D) : Algebra K0 t.R := Algebra.compHom _ (algebraMap K0 (k C))
instance (t : Tide D) : IsScalarTower K0 (k C) t.R := IsScalarTower.of_algebraMap_eq' rfl

/-- Closure by testing against arbitrary operators, even after whiskering. -/
def closure (S : Set (Mor D D)) : Subalgebra (k C) (Mor D D) where
  carrier := {f | ∀ (X : C) (F : Mor D D →ₐ[k C] Mor X X) t,
    (∀ s ∈ S, Commute t (F s)) → Commute t (F f)}
  mul_mem' hf hg X F t h := by rw [map_mul]; exact (hf X F t h).mul_right (hg X F t h)
  add_mem' hf hg X F t h := by rw [map_add]; exact (hf X F t h).add_right (hg X F t h)
  algebraMap_mem' c X F t h := by rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm

lemma mem_closure {S : Set (Mor D D)} {f} (hf : f ∈ S) : f ∈ closure S :=
  fun _ _ _ h => h f hf

instance (S : Set (Mor D D)) : IsLocalHom (closure S).val where
  map_nonunit a ha := by
    let u := ha.unit
    have h : ((u⁻¹ : (Mor D D)ˣ) : Mor D D) ∈ closure S := by
      intro X F t h
      let v := Units.map F.toMonoidHom u
      exact Commute.units_inv_right (show Commute t (v : Mor X X) from a.prop X F t h)
    exact ⟨⟨a, ⟨_, h⟩, Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, rfl⟩

open scoped IsMulCommutative in
def basin (S : Set (Mor D D)) (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b) : Tide D :=
  have : IsMulCommutative (closure S) := by
    refine isMulCommutative_iff.mpr fun x y => Subtype.ext ?_
    refine y.prop D (AlgHom.id _ _) x ?_
    intro a ha
    exact (x.prop D (AlgHom.id _ _) a (h a ha)).symm
  ⟨closure S, (closure S).val, Subtype.val_injective⟩

variable (x : Tide D) (y : Tide E)

/-- Two tides always sit in one tide on the product, with controlled
commutation against operators on one factor with spectator. -/
def pair : Tide (D ⊗ₒ E) :=
  basin (Set.range ((right D E).comp x.op) ∪ Set.range ((left D E).comp y.op)) (by
    have mix (f : Mor D D) (g : Mor E E) : Commute (f ▷ₐ E) (D ◁ₐ g) := by
      exact show _ ≫ₐ _ = _ ≫ₐ _ by simp [tMap_seq_tMap]
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact (Commute.all a b).map _
    · exact mix (x.op a) (y.op b)
    · exact (mix (x.op b) (y.op a)).symm
    · exact (Commute.all a b).map _)

def inl : x.R →ₐ[k C] (x.pair y).R :=
  ((right D E).comp x.op).codRestrict _ (fun a => mem_closure (.inl ⟨a, rfl⟩))

def inr : y.R →ₐ[k C] (x.pair y).R :=
  ((left D E).comp y.op).codRestrict _ (fun a => mem_closure (.inr ⟨a, rfl⟩))

lemma op_inl (a) : (x.pair y).op (x.inl y a) = x.op a ▷ₐ E := rfl
lemma op_inr (a) : (x.pair y).op (x.inr y a) = D ◁ₐ y.op a := rfl

lemma under {Z : C} (M : Mor (Z ⊗ₒ E) (Z ⊗ₒ E))
    (h : ∀ a, Commute M (Z ◁ₐ y.op a)) (r : (x.pair y).R) :
    Commute (Generic.under D M) (Z ◁ₐ (x.pair y).op r) := by
  let e := (tAssoc Z D E).symm.trans (((tBraid Z D).tensor (.refl E)).trans (tAssoc D Z E))
  have key (a : Mor D D) (b : Mor E E) (h : Commute M (Z ◁ₐ b)) :
      Commute (Generic.under D M) (Z ◁ₐ (a ⊗ₐ b)) := by
    have sq : Z ◁ₐ (a ⊗ₐ b) ≫ₐ e.hom = e.hom ≫ₐ a ⊗ₐ (Z ◁ₐ b) := by
      dsimp [e]
      rw [← Mor.seq_assoc, tAssoc_inv_nat]
      simp only [Mor.seq_assoc]
      rw [← tAssoc_nat]
      simp only [← Mor.seq_assoc _ _ (tAssoc D Z E).hom, tMap_seq_tMap,
        tBraid_nat, Mor.seq_aid, Mor.aid_seq]
    change _ ≫ₐ e.hom ≫ₐ _ ≫ₐ e.inv = (e.hom ≫ₐ _ ≫ₐ _) ≫ₐ _
    rw [← Mor.seq_assoc, sq]
    simp only [Mor.seq_assoc]
    rw [← IsoA.inv_natural sq]
    change _ ≫ₐ _ = _ ≫ₐ _ at h
    simp only [← Mor.seq_assoc _ _ e.inv, tMap_seq_tMap, h, Mor.seq_aid, Mor.aid_seq]
  apply r.prop _ (left Z _)
  rintro _ (⟨a, rfl⟩|⟨a, rfl⟩)
  · exact key (x.op a) (aid _) (by rw [tMap_aid]; exact Commute.one_right _)
  · exact key (aid _) _ (h a)

end Tide

/-- Auxiliary many-units conditions. -/
class OpenSea (C : Ac.{0}) [Tensor C] [Scalar C] [Sea C] : Prop where
  many {D : C} (t : Tide D) : Trop.ManyUnits (k C) t.R
  pivot {D : C} (t : Tide D) {x y : t.R} : IsCoprime x y →
    Set.Countable {c : k C | ¬ IsUnit (x + c • y)}

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
