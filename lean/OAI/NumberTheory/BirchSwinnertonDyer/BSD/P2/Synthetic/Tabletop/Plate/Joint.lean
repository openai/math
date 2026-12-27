module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Cross

/-!
Exterior products on separated axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Plate

open _root_.CategoryTheory.Functor CategoryTheory.Functor

variable [Length.Multiplicative C] {t} (p : t.Plate)

variable [Finite I] [Finite J] [Finite K] (e : (I ⊕ J) ≃ K) (k : K ↪ A)
variable (u : K → Label W)

local notation "L" => left e k
local notation "R'" => right e k
local notation "U" => u ∘ lhs e
local notation "V'" => u ∘ rhs e
local notation "κ" => t.cross e k

abbrev ltPart {d} (h : ApartOn e d) : WideD I := ⟨_,h.left⟩
abbrev rtPart {d} (h : ApartOn e d) : WideD J := ⟨_,h.right⟩

abbrev key (k : K ↪ A) (d : WideD K) := d.val.inflate Pole.H k

omit [Finite I] [Finite J] [Finite K] in
lemma separated {d} (h : ApartOn e d) :
    (key L (ltPart e h)).boxplus Pole.H (key R' (rtPart e h)) = key k d := by
  unfold key left right
  rw [← Twist.inflate_inflate, ← Twist.inflate_inflate _ (rhs e), ← Twist.inflate_boxplus]
  congr 1
  have nl (j) : rhs e j ∉ Set.range (lhs e) := by
    rintro ⟨i,g⟩
    cases e.injective g
  have nr (i) : lhs e i ∉ Set.range (rhs e) := by
    rintro ⟨j,g⟩
    cases e.injective g
  have split (x) : (∃ i, lhs e i = x) ∨ (∃ j, rhs e j = x) := by
    obtain ⟨(_|_),rfl⟩ := e.surjective x
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have z (j i) : d.val.seam (rhs e j) (lhs e i) = 0 := by
    rw [← d.val.seam.symm, h.zero, map_zero]
  ext x y
  · rcases split x with (⟨_,rfl⟩|⟨_,rfl⟩)
    all_goals simp [Twist.boxplus_pole, nl, nr, -Function.Embedding.trans_apply,
      -Function.Embedding.coe_trans]
  · rcases split x with (⟨_,rfl⟩|⟨_,rfl⟩) <;> rcases split y with (⟨_,rfl⟩|⟨_,rfl⟩) <;>
      simp [nl, nr, -Function.Embedding.trans_apply, -Function.Embedding.coe_trans, h.zero, z]

abbrev situated (k : K ↪ A) (d : WideD K) := Twist.Wide.on (.of k) d.property pos_H.le

def glue {d} (h : ApartOn e d) :
    (κ).obj ((p.raw L).obj (ltPart e h)) ((p.raw R').obj (rtPart e h)) ⟶ (p.raw k).obj d :=
  p.X.hereMul (fork e k) (situated _ _) (situated _ _) (situated _ _) (separated e k h).le

instance {d} (h : ApartOn e d) : IsIso (p.glue e k h) := by
  suffices ∀ {D E F} (a b c) (eq : Twist.boxplus Pole.H D E = F),
      IsIso (p.X.hereMul (fork e k) a b c eq.le) from this _ _ _ (separated e k h)
  rintro D E F a b c rfl
  infer_instance

lemma glue_natural {d d'} (h : ApartOn e d) (g : ApartOn e d') (i : d ⟶ d') :
    (κ).map ((p.raw L).map (h.leftMap g i)) ((p.raw R').map (h.rightMap g i)) ≫ p.glue e k g =
      p.glue e k h ≫ (p.raw k).map i :=
  p.X.laws.mul_nat (fork e k)
    (situated _ _) (situated _ _) (situated _ _)
    (situated _ _) (situated _ _) (situated _ _)
    (separated e k h).le (separated e k g).le
    (Twist.inflate_mono _ _ (h.leftMap g i).le) (Twist.inflate_mono _ _ (h.rightMap g i).le)
    (Twist.inflate_mono _ _ i.le)

omit [Finite I] [Finite J] [Finite K] in
lemma glue_fold_aux {d d' d''} (l r s) (h : Twist.boxplus Pole.H d d' ≤ d'')
    (a : Twist.base Pole.H = d) (b : Twist.base Pole.H = d') (c : Twist.base Pole.H = d'') :
    (κ).map (p.X.hereUnit l a.le) (p.X.hereUnit r b.le) ≫
      p.X.hereMul (fork e k) l r s h = t.pin e k ≫ p.X.hereUnit s c.le := by
  subst d d' d''
  have sq := p.X.laws.left (fork e k) l r s h le_rfl le_rfl
  rw [ScalarCore.hereMap_id] at sq
  erw [Category.comp_id] at sq
  have first := (κ).map_comp (𝟙 _) (p.X.hereUnit l le_rfl) (p.X.hereUnit r le_rfl) (𝟙 _)
  erw [Category.id_comp,Category.comp_id] at first
  erw [first,Category.assoc,sq]
  exact (κ).lunit_natural (t.bench.M.enlarge (fork e k).right)
    (p.X.hereUnit r le_rfl)

lemma glue_fold :
    (κ).map (p.fold L) (p.fold R') ≫ p.glue e k (.base e) = t.pin e k ≫ p.fold k :=
  p.glue_fold_aux e k (situated _ _) (situated _ _) (situated _ _) (separated e k (.base e)).le
    (Twist.inflate_base _ _).symm (Twist.inflate_base _ _).symm (Twist.inflate_base _ _).symm

def share {d} (h : ApartOn e d) :
    ((p.V L U).obj (ltPart e h) ⊗ (p.V R' V').obj (rtPart e h)) ≅ (p.V k u).obj d :=
  t.combine e k u ((p.raw L).obj (ltPart e h)) ((p.raw R').obj (rtPart e h)) ≪≫
    (t.run k u).mapIso (asIso (p.glue e k h))

lemma share_natural {d d'} (h : ApartOn e d) (g : ApartOn e d') (i : d ⟶ d') :
    ((p.V L U).map (h.leftMap g i) ⊗ₘ (p.V R' V').map (h.rightMap g i)) ≫
        (p.share e k u g).hom =
      (p.share e k u h).hom ≫ (p.V k u).map i := by
  let a := (p.raw L).map (h.leftMap g i)
  let b := (p.raw R').map (h.rightMap g i)
  change ((t.run L U).map a ⊗ₘ (t.run R' V').map b) ≫
      (t.combine e k u _ _).hom ≫ (t.run k u).map (p.glue e k g) =
    (_ ≫ _) ≫ _
  erw [t.combine_natural_assoc e k u _ _ a b, ← (t.run k u).map_comp,
    p.glue_natural e k h g i, (t.run k u).map_comp, ← Category.assoc]
  rfl

abbrev opening : coeff u ≅ (p.V k u).obj (first K) :=
  (p.brightIso k u).app (refBright K)

lemma open_hom : (p.opening k u).hom = (t.unit k u).hom ≫ (t.run k u).map (p.fold k) :=
  p.at_base k u

lemma share_unit :
    (piece e u).hom ≫ ((p.opening L U).hom ⊗ₘ (p.opening R' V').hom) ≫
      (p.share e k u (.base e)).hom = (p.opening k u).hom := by
  erw [p.open_hom L, p.open_hom R', p.open_hom k, ← tensorHom_comp_tensorHom,
    Category.assoc ((t.unit L U).hom ⊗ₘ (t.unit R' V').hom)]
  change _ ≫ _ ≫ _ ≫ (t.combine e k u _ _).hom ≫ (t.run k u).map (p.glue e k (.base e)) = _
  erw [t.combine_natural_assoc e k u _ _ (p.fold L) (p.fold R'),
    ← (t.run k u).map_comp ((κ).map (p.fold L) (p.fold R')) (p.glue e k (.base e)),
    p.glue_fold, (t.run k u).map_comp, ← t.combine_unit e k u]
  simp only [Category.assoc]

end Plate
end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
