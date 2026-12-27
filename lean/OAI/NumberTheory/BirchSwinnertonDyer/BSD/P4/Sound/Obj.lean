module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Shape
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Realization of a depth sequence

Colimit of the products over tails (equivalently, coproduct for negative
and product for nonnegative indices).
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

variable (X : DSeq C)

/-- Tail object starting at depth k. -/
def comb (k : ℤ) : C := ∏ᶜ fun i : {i // k ≤ X.d i} => X.obj i

def tooth (k : ℤ) (i : X.ι) : comb X k ⟶ X.obj i :=
  if h : k ≤ X.d i then Pi.π (fun i : {i // k ≤ X.d i} => X.obj i) ⟨i,h⟩ else 0

lemma tooth_zero {k : ℤ} {i : X.ι} (h : X.d i < k) : tooth X k i = 0 := _root_.dite_eq_right h.not_ge

lemma comb_ext {k : ℤ} {Z : C} {f g : Z ⟶ comb X k}
    (h : ∀ i, k ≤ X.d i → f ≫ tooth X k i = g ≫ tooth X k i) : f = g :=
  Pi.hom_ext f g fun i => by simpa [tooth, i.property] using! h i i.property

def combLift {Z : C} (k : ℤ) (f : ∀ i, Z ⟶ X.obj i) : Z ⟶ comb X k :=
  Pi.lift fun i => f i.val

@[reassoc] lemma combLift_tooth {Z : C} {k : ℤ} (f : ∀ i, Z ⟶ X.obj i)
    (i : X.ι) (hi : k ≤ X.d i) : combLift X k f ≫ tooth X k i = f i := by
  rw [tooth, _root_.dite_eq_left hi]
  exact Pi.lift_comp_π ..

def combInc {k l : ℤ} (_h : l ≤ k) : comb X k ⟶ comb X l :=
  combLift X l (tooth X k)

@[reassoc (attr := simp)] lemma combInc_tooth {k l : ℤ} (h : l ≤ k) (i : X.ι) :
    combInc X h ≫ tooth X l i = tooth X k i := by
  rcases le_or_gt l (X.d i) with hi|hi
  · exact combLift_tooth X _ _ hi
  · rw [tooth_zero X hi, tooth_zero X (hi.trans_le h), comp_zero]

@[expose] def combSystem : ℤᵒᵖ ⥤ C where
  obj k := comb X k.unop
  map f := combInc X (leOfHom f.unop)
  map_id _ := by apply comb_ext; simp
  map_comp _ _ := by apply comb_ext; simp

variable [HasColimitsOfSize.{0,0} C]

def tape : C := colimit (combSystem X)

def combι (k : ℤ) : comb X k ⟶ tape X := colimit.ι (combSystem X) (op k)

@[reassoc (attr := simp)] lemma combInc_ι {k l : ℤ} (h : l ≤ k) :
    combInc X h ≫ combι X l = combι X k :=
  colimit.w (combSystem X) (homOfLE h).op

lemma tape_ext {Z : C} {f g : tape X ⟶ Z}
    (h : ∀ k, combι X k ≫ f = combι X k ≫ g) : f = g :=
  colimit.hom_ext (F := combSystem X) (fun i => h i.unop)

@[expose] def tapeCocone : Cocone (combSystem X) where
  pt := tape X
  ι := {
    app i := combι X i.unop
    naturality _ _ f := (combInc_ι X (leOfHom f.unop)).trans (Category.comp_id _).symm
  }

def tapeColimit : IsColimit (tapeCocone X) := colimit.isColimit _

private def tapeCocone' {Z : C} (f : ∀ k, comb X k ⟶ Z)
    (h : ∀ {k l} (e : l ≤ k), combInc X e ≫ f l = f k) :
    Cocone (combSystem X) where
  pt := Z
  ι := {
    app i := f i.unop
    naturality _ _ g := (h (leOfHom g.unop)).trans (Category.comp_id _).symm
  }

def tapeDesc {Z : C} (f : ∀ k, comb X k ⟶ Z)
    (h : ∀ {k l} (e : l ≤ k), combInc X e ≫ f l = f k) :
    tape X ⟶ Z := (tapeColimit X).desc (tapeCocone' X f h)

@[reassoc (attr := simp)] lemma combι_desc {Z : C} (f : ∀ k, comb X k ⟶ Z)
    (h : ∀ {k l} (e : l ≤ k), combInc X e ≫ f l = f k) (k : ℤ) :
    combι X k ≫ tapeDesc X f (@h) = f k :=
  (tapeColimit X).fac (tapeCocone' X f h) (op k)

def outPin (i : X.ι) : tape X ⟶ X.obj i :=
  tapeDesc X (fun k => tooth X k i) (fun _ => combInc_tooth ..)

@[reassoc (attr := simp)] lemma combι_pin (k : ℤ) (i : X.ι) :
    combι X k ≫ outPin X i = tooth X k i := combι_desc ..

open scoped Classical in
def inPin (i : X.ι) : X.obj i ⟶ tape X :=
  combLift X (X.d i) (Pi.single i (𝟙 _)) ≫ combι X _

@[reassoc (attr := simp)] lemma pin_pin (i : X.ι) :
    inPin X i ≫ outPin X i = 𝟙 _ := by
  classical
  rw [inPin, Category.assoc, combι_pin, combLift_tooth X _ _ le_rfl, Pi.single_eq_same]

@[reassoc] lemma pin_pin_ne {i j : X.ι} (h : i ≠ j) :
    inPin X i ≫ outPin X j = 0 := by
  classical
  rw [inPin, Category.assoc, combι_pin]
  rcases le_or_gt (X.d i) (X.d j) with e|e
  · rw [combLift_tooth X _ _ e, Pi.single_eq_of_ne h.symm]
  · rw [tooth_zero X e, comp_zero]

def combπ (k : ℤ) : tape X ⟶ comb X k := combLift X k (outPin X)

@[reassoc] lemma combπ_tooth {k : ℤ} (i : X.ι) (hi : k ≤ X.d i) :
    combπ X k ≫ tooth X k i = outPin X i := combLift_tooth X _ _ hi

@[reassoc (attr := simp)] lemma combι_π (k : ℤ) :
    combι X k ≫ combπ X k = 𝟙 _ := by
  apply comb_ext; intro i h
  rw [Category.assoc, combπ_tooth _ _ h, combι_pin, Category.id_comp]

@[expose] def above (k : ℤ) : tape X ⟶ tape X :=
  combπ X k ≫ combι X k

@[expose] def below (k : ℤ) : tape X ⟶ tape X := 𝟙 _ - above X k

lemma below_above (k : ℤ) : below X k + above X k = 𝟙 _ := sub_add_cancel ..

@[reassoc] lemma above_pin_ge {k : ℤ} {i : X.ι} (h : k ≤ X.d i) :
    above X k ≫ outPin X i = outPin X i := by
  rw [above, Category.assoc, combι_pin, combπ_tooth _ _ h]

@[reassoc] lemma above_pin_lt {k : ℤ} {i : X.ι} (h : X.d i < k) :
    above X k ≫ outPin X i = 0 := by
  rw [above, Category.assoc, combι_pin, tooth_zero X h, comp_zero]

@[reassoc (attr := simp)] lemma above_pin (k : ℤ) (i : X.ι) :
    above X k ≫ outPin X i = if k ≤ X.d i then outPin X i else 0 := by
  split
  · exact above_pin_ge _ ‹_›
  · exact above_pin_lt _ (not_le.mp ‹_›)

@[reassoc (attr := simp)] lemma below_pin (k : ℤ) (i : X.ι) :
    below X k ≫ outPin X i = if k ≤ X.d i then 0 else outPin X i := by
  rw [below, Preadditive.sub_comp, Category.id_comp, above_pin]
  split <;> simp

@[reassoc (attr := simp)] lemma combι_above (k : ℤ) :
    combι X k ≫ above X k = combι X k := by rw [above, combι_π_assoc]

lemma above_ext {Z : C} {f g : tape X ⟶ Z}
    (h : ∀ k, above X k ≫ f = above X k ≫ g) : f = g :=
  tape_ext X fun k => by rw [← combι_above X k, Category.assoc, Category.assoc, h]

variable [AB5OfSize.{0,0} C]

attribute [local instance] IsFiltered.isConnected in
lemma pin_ext {Z : C} {f g : Z ⟶ tape X}
    (h : ∀ i, f ≫ outPin X i = g ≫ outPin X i) : f = g := by
  let test : tape X ⟶ ∏ᶜ X.obj := Pi.lift (outPin X)
  have π (i : X.ι) : test ≫ Pi.π _ i = outPin X i := Pi.lift_comp_π ..
  have m : Mono test := by
    refine (tapeColimit X).mono_of_mono_comp test (fun k => ?_)
    change Mono (combι X k.unop ≫ test)
    constructor; intro _ _ _ e
    refine comb_ext X (fun i _ => ?_)
    simpa only [Category.assoc, π, combι_pin] using e =≫ Pi.π X.obj i
  rw [← cancel_mono test]
  apply Pi.hom_ext
  simp [π,h]

lemma below_ext {Z : C} {f g : Z ⟶ tape X}
    (h : ∀ k, f ≫ below X k = g ≫ below X k) : f = g := by
  apply pin_ext; intro i
  obtain ⟨k,hk⟩ := exists_gt (X.d i)
  simpa only [Category.assoc, below_pin, _root_.ite_eq_right hk.not_ge] using h k =≫ outPin X i

@[reassoc (attr := simp)] lemma above_above (k l : ℤ) :
    above X k ≫ above X l = above X (k ⊔ l) := by
  apply pin_ext; intro i
  by_cases h : l ≤ X.d i <;> simp [h]

@[reassoc (attr := simp)] lemma below_below (k l : ℤ) :
    below X k ≫ below X l = below X (k ⊓ l) := by
  apply pin_ext; intro i
  by_cases h : l ≤ X.d i <;> simp [h]

@[reassoc] lemma above_below (k l : ℤ) :
    above X k ≫ below X l = below X l ≫ above X k := by
  simp only [below, Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp,
    Category.comp_id, above_above, sup_comm]

@[reassoc] lemma above_below_zero {k l : ℤ} (h : l ≤ k) :
    above X k ≫ below X l = 0 := by
  rw [below, Preadditive.comp_sub, above_above, sup_eq_left.mpr h, Category.comp_id, sub_self]

@[reassoc (attr := simp)] lemma pin_above (k : ℤ) (i : X.ι) :
    inPin X i ≫ above X k = if k ≤ X.d i then inPin X i else 0 := by
  apply pin_ext; intro j
  rw [Category.assoc, above_pin]
  by_cases h : i = j
  · subst j; split <;> simp
  · split_ifs <;> simp [pin_pin_ne X h]

@[reassoc (attr := simp)] lemma pin_below (k : ℤ) (i : X.ι) :
    inPin X i ≫ below X k = if k ≤ X.d i then 0 else inPin X i := by
  rw [below, Preadditive.comp_sub, pin_above, Category.comp_id]; split <;> simp

omit [Category.{v} C] [Abelian C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] in
private lemma finite_window (X : Shape) (k l : ℤ) :
    Set.Finite {i : X.ι | k ≤ X.d i ∧ X.d i < l} :=
  Set.Finite.subset (s := {i | (X.d i).natAbs ≤ k.natAbs+l.natAbs}) (X.finite _) (by
    rintro i ⟨a,b⟩; simp; omega)

def window (X : Shape) (k l : ℤ) : Finset X.ι :=
  (finite_window X k l).toFinset

@[simp] lemma mem_window (X : Shape) (k l : ℤ) (i : X.ι) :
    i ∈ window X k l ↔ k ≤ X.d i ∧ X.d i < l := Set.Finite.mem_toFinset _

lemma above_below_eq (k l : ℤ) :
    above X k ≫ below X l = ∑ i ∈ window X.toShape k l, outPin X i ≫ inPin X i := by
  classical
  apply pin_ext; intro i
  have e (j : X.ι) : (outPin X j ≫ inPin X j) ≫ outPin X i =
      if j = i then outPin X i else 0 := by
    split
    · subst j; simp
    · simp [pin_pin_ne X ‹_›]
  rw [Preadditive.sum_comp]
  simp_rw [e]
  simp only [Finset.sum_ite_eq', mem_window, ← not_le]
  by_cases a : k ≤ X.d i <;> by_cases b : l ≤ X.d i <;> simp [a,b]

omit [AB5OfSize.{0,0} C] in
/-- Assemble by suffix on source. -/
lemma above_desc {Z : C} (f : ℤ → (tape X ⟶ Z))
    (h : ∀ {k l : ℤ}, k ≤ l → above X l ≫ f k = f l) :
    ∃ g : tape X ⟶ Z, ∀ k, above X k ≫ g = f k := by
  refine ⟨tapeDesc X (fun k => combι X k ≫ f k) ?_, ?_⟩
  · intro k l e
    rw [combInc_ι_assoc, ← h e, combι_above_assoc]
  · intro k
    rw [above, Category.assoc, combι_desc, ← Category.assoc]
    exact h le_rfl

/-- Assemble by prefixes on target. -/
lemma below_lift {Z : C} (f : ℤ → (Z ⟶ tape X))
    (h : ∀ {k l : ℤ}, k ≤ l → f l ≫ below X k = f k) :
    ∃ g : Z ⟶ tape X, ∀ k, g ≫ below X k = f k := by
  let a (i : X.ι) := f (X.d i + 1) ≫ outPin X i
  have e (k : ℤ) (i : X.ι) :
      f k ≫ outPin X i = if k ≤ X.d i then 0 else a i := by
    split
    · rw [← h (le_refl k), Category.assoc, below_pin, _root_.ite_eq_left ‹_›, comp_zero]
    · dsimp only [a]
      rw [← h (show X.d i + 1 ≤ k by omega), Category.assoc,
        below_pin, _root_.ite_eq_right (by omega)]
  refine ⟨f 0 + combLift X 0 a ≫ combι X 0, fun k => pin_ext X fun i => ?_⟩
  rw [Category.assoc, below_pin, e]
  split
  · exact comp_zero
  · rw [Preadditive.add_comp, Category.assoc, combι_pin, e]
    split
    · rw [zero_add, combLift_tooth X _ _ ‹_›]
    · rw [tooth_zero X (by omega), comp_zero, add_zero]

lemma rectangle_glue (Y : DSeq C) (f : ℤ → ℤ → (tape X ⟶ tape Y))
    (hu : ∀ {k k' : ℤ}, k ≤ k' → ∀ l, above X k' ≫ f k l = f k' l)
    (hd : ∀ {l' l : ℤ}, l' ≤ l → ∀ k, f k l ≫ below Y l' = f k l') :
    ∃ g : tape X ⟶ tape Y, ∀ k l, above X k ≫ g ≫ below Y l = f k l := by
  choose r hr using fun k => below_lift Y (f k) (fun h => hd h k)
  obtain ⟨g,hg⟩ := above_desc X r (fun h => below_ext Y fun l => by
    rw [Category.assoc, hr, hr, hu h])
  exact ⟨g, fun _ _ => by rw [← Category.assoc, hg, hr]⟩

/-- Tape concentrated at a single index. -/
@[expose] def lonely (i : X.ι) [Subsingleton X.ι] : X.obj i ≅ tape X where
  hom := inPin X i
  inv := outPin X i
  hom_inv_id := pin_pin X i
  inv_hom_id := by
    apply pin_ext; intro j
    obtain rfl : i = j := Subsingleton.elim ..
    simp

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
