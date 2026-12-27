module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Sane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTower
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# Componentwise maps of tapes
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.Depth
namespace BSD.P4.Sound

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasLimitsOfSize.{0,0} C]

abbrev reel (S : Shape) (A : S.ι → C) : DSeq C := ⟨S,A⟩

variable {S : Shape} {A B D : S.ι → C} (f : ∀ i, A i ⟶ B i)

def combMap (k : ℤ) : comb (reel S A) k ⟶ comb (reel S B) k :=
  combLift _ k (fun i => tooth (reel S A) k i ≫ f i)

@[reassoc (attr := simp)] lemma combMap_tooth (k : ℤ) (i : S.ι) :
    combMap f k ≫ tooth (reel S B) k i = tooth (reel S A) k i ≫ f i := by
  rcases le_or_gt k (S.d i) with h|h
  · exact combLift_tooth _ _ _ h
  · rw [tooth_zero (reel S B) h, tooth_zero (reel S A) h, zero_comp, comp_zero]

@[reassoc] lemma combMap_inc {k l : ℤ} (h : l ≤ k) :
    combMap f k ≫ combInc _ h = combInc _ h ≫ combMap f l := by
  apply comb_ext; simp

variable [HasColimitsOfSize.{0,0} C]

def scale : tape (reel S A) ⟶ tape (reel S B) :=
  tapeDesc _ (fun k => combMap f k ≫ combι _ k) (by
    intro k l h
    rw [← combMap_inc_assoc, combInc_ι])

@[reassoc (attr := simp)] lemma combι_scale (k : ℤ) :
    combι _ k ≫ scale f = combMap f k ≫ combι _ k :=
  combι_desc ..

@[reassoc (attr := simp)] lemma scale_pin (i : S.ι) :
    scale f ≫ outPin (reel S B) i = outPin (reel S A) i ≫ f i := by
  apply tape_ext; simp

variable [AB5OfSize.{0,0} C]

@[reassoc (attr := simp)] lemma pin_scale (i : S.ι) :
    inPin (reel S A) i ≫ scale f = f i ≫ inPin (reel S B) i := by
  apply pin_ext; intro j
  by_cases h : i = j
  · subst j; simp
  · simp [pin_pin_ne_assoc (reel S A) h, pin_pin_ne (reel S B) h]

@[reassoc] lemma above_scale (k : ℤ) :
    above _ k ≫ scale f = scale f ≫ above _ k := by
  apply pin_ext; intro i
  rw [Category.assoc, scale_pin, above_pin_assoc, Category.assoc, above_pin]
  by_cases h : k ≤ S.d i
  · rw [_root_.ite_eq_left h, _root_.ite_eq_left h, scale_pin]
  · rw [_root_.ite_eq_right h, _root_.ite_eq_right h, comp_zero, zero_comp]

lemma sane_scale [BSD.SharedCat.LengthInf C] : Sane (scale f) :=
  sane_of_diagonal (fun k => by
    rw [above_scale_assoc, above_below_zero _ le_rfl, comp_zero])

@[simp] lemma scale_id (A : S.ι → C) : scale (fun i => 𝟙 (A i)) = 𝟙 _ := by
  apply pin_ext; simp

@[reassoc (attr := simp)] lemma scale_comp (g : ∀ i, B i ⟶ D i) :
    scale (fun i => f i ≫ g i) = scale f ≫ scale g := by
  apply pin_ext; simp

@[simp] lemma scale_nsmul (n : ℕ) :
    scale (fun i => n • f i) = n • scale f := by
  apply pin_ext; simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul]

@[expose] def scaleIso (e : ∀ i, A i ≅ B i) : tape (reel S A) ≅ tape (reel S B) where
  hom := scale (fun i => (e i).hom)
  inv := scale (fun i => (e i).inv)
  hom_inv_id := by rw [← scale_comp]; simp
  inv_hom_id := by rw [← scale_comp]; simp

section

omit [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (A)

private abbrev family (k : ℤ) : Discrete {i // k ≤ S.d i} ⥤ C :=
  Discrete.functor (fun i => A i.val)

private def teeth (k : ℤ) : Cone (family A k) where
  pt := comb (reel S A) k
  π := Discrete.natTrans (fun i => tooth (reel S A) k i.as.val)

private def teethLimit (k : ℤ) : IsLimit (teeth A k) where
  lift s := combLift _ k (fun i => if h : k ≤ S.d i then s.π.app ⟨⟨i,h⟩⟩ else 0)
  fac s i := by
    change combLift (reel S A) k (fun i => if h : k ≤ S.d i then s.π.app ⟨⟨i,h⟩⟩ else 0) ≫
      tooth (reel S A) k i.as.val = s.π.app i
    rw [combLift_tooth (reel S A) _ i.as.val i.as.property, _root_.dite_eq_left i.as.property]
  uniq s m hm := by
    apply comb_ext; intro i hi
    rw [combLift_tooth _ _ _ hi, _root_.dite_eq_left hi]
    exact hm ⟨⟨i,hi⟩⟩

end

variable [CountableAB4Star C]

private def teethMap (k : ℤ) : family A k ⟶ family B k :=
  Discrete.natTrans (fun i => f i.as.val)

omit [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma ses_combMap (g : ∀ i, B i ⟶ D i) (h : ∀ i, IsSES (f i) (g i)) (k : ℤ) :
    IsSES (combMap f k) (combMap g k) :=
  IsSES.of_isLimit (teethLimit A k) (teethLimit B k) (teethLimit D k)
    (teethMap f k) (teethMap g k) (fun i => h i.as.val)
    (fun _ => combMap_tooth ..) (fun _ => combMap_tooth ..)

private def combsMap : combSystem (reel S A) ⟶ combSystem (reel S B) where
  app i := combMap f i.unop
  naturality _ _ a := (combMap_inc f (leOfHom a.unop)).symm

lemma ses_scale (g : ∀ i, B i ⟶ D i) (h : ∀ i, IsSES (f i) (g i)) :
    IsSES (scale f) (scale g) :=
  IsSES.of_isColimit (tapeColimit (reel S A)) (tapeColimit (reel S B)) (tapeColimit (reel S D))
    (combsMap f) (combsMap g) (fun _ => ses_combMap f g h _)
    (fun _ => combι_scale ..) (fun _ => combι_scale ..)

variable (S)

@[expose] def tapeFamily {J : Type*} [Category* J] (X : S.ι → J ⥤ C) : J ⥤ C where
  obj j := tape (reel S (fun i => (X i).obj j))
  map u := scale (fun i => (X i).map u)
  map_id _ := by simp
  map_comp _ _ := by simp

open BSD.SharedCat.Adic

lemma flat_tapeFamily {p : ℕ} (X : S.ι → ℕᵒᵖ ⥤ C) (h : ∀ i, FlatTower p (X i)) :
    FlatTower p (tapeFamily S X) := by
  intro m n
  have W := ses_scale (fun i => (h i).ins m n)
    (fun i => (X i).map (homOfLE (Nat.le_add_left n m)).op)
    (fun i => ((h i).shortExact m n).ses)
  refine ⟨_,?_,W.zero,W.shortExact⟩
  dsimp only [tapeFamily]
  rw [← scale_comp]
  simp [FlatTower.map_ins]

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
