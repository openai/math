module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Basic

/-! Splitting the factors of a product one at a time, and codim-1 restrictions.
Used e.g. for Euler characteristic recursion in width RR.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Space
open CategoryTheory

variable {A : Type} [CommRing A] {ι : Type}
variable (X : ι → Space A) (j : ι)
variable {R : LR A}

/-- Product on the axes other than j. -/
abbrev piRest : Space A := pi (fun i : {i // i ≠ j} => X i.val)

/-- Drop axis j. -/
def piDrop : pi X ⟶ piRest X j := Hom.pi fun i => proj X i.val

@[simp] lemma piDrop_apply (x : pi X R) (i : {i // i ≠ j}) :
    piDrop X j x i = x i.val := rfl

/-- Extensionality at j and remaining axes. -/
lemma pi_ext {x y : pi X R} (h : x j = y j)
    (h' : piDrop X j x = piDrop X j y) : x = y := by
  funext i
  by_cases hi : i = j
  · exact hi ▸ h
  · exact congrFun h' ⟨i,hi⟩

variable {Y : Space A}

/-- Lift from one axis and the rest. -/
def piLift (f : Y ⟶ X j) (g : Y ⟶ piRest X j) : Y ⟶ pi X := by
  classical
  exact Hom.pi fun i =>
    if h : i = j then Eq.ndrec (motive := fun i => Y ⟶ X i) f h.symm
    else g ≫ proj (fun k : {i // i ≠ j} => X k.val) ⟨i,h⟩

@[simp] lemma piLift_same (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R) :
    piLift X j f g y j = f y := by simp [piLift]

lemma piLift_ne (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R)
    {i} (hi : i ≠ j) : piLift X j f g y i = g y ⟨i,hi⟩ := by simp [piLift, hi]

@[simp] lemma piDrop_piLift (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R) :
    piDrop X j (piLift X j f g y) = g y :=
  funext fun i => piLift_ne _ _ _ _ _ i.property

/-- Split off one axis of a product. -/
def piSplit : pi X ≅ (X j).prod (piRest X j) where
  hom := (proj X j).pair (piDrop X j)
  inv := piLift X j (fst ..) (snd ..)
  hom_inv_id := Hom.ext _ _ fun _ => pi_ext X j (piLift_same ..) (piDrop_piLift ..)
  inv_hom_id := Hom.ext _ _ fun _ => Prod.ext (piLift_same ..) (piDrop_piLift ..)

@[simp] lemma piSplit_apply (x : pi X R) :
    (piSplit X j).hom x = (x j,piDrop X j x) := rfl

@[simp] lemma piSplit_inv_same (x : (X j).prod (piRest X j) R) :
    (piSplit X j).inv x j = x.1 := piLift_same X j (fst ..) (snd ..) x

lemma piSplit_inv_ne (x : (X j).prod (piRest X j) R) {i} (hi : i ≠ j) :
    (piSplit X j).inv x i = x.2 ⟨i,hi⟩ := piLift_ne X j (fst ..) (snd ..) x hi

@[simp] lemma piDrop_piSplit_inv (x : (X j).prod (piRest X j) R) :
    piDrop X j ((piSplit X j).inv x) = x.2 := piDrop_piLift X j (fst ..) (snd ..) x

variable (f : piRest X j ⟶ X j)

/-- Insert the value of f at coordinate j. -/
def piInsert : piRest X j ⟶ pi X := piLift X j f (𝟙 _)

@[simp] lemma piInsert_same (x : piRest X j R) :
    piInsert X j f x j = f x := piLift_same ..

lemma piInsert_ne (x : piRest X j R) {i} (hi : i ≠ j) :
    piInsert X j f x i = x ⟨i,hi⟩ := piLift_ne X j f (𝟙 _) x hi

@[simp] lemma piDrop_piInsert (x : piRest X j R) :
    piDrop X j (piInsert X j f x) = x := piDrop_piLift ..

lemma injective_piInsert :
    Function.Injective (fun x : piRest X j R => piInsert X j f x) :=
  Function.LeftInverse.injective (piDrop_piInsert X j f)

lemma range_piInsert (x : pi X R) :
    (∃ y, piInsert X j f y = x) ↔ x j = f (piDrop X j x) := by
  constructor
  · rintro ⟨y,rfl⟩; simp
  · intro h; exact ⟨_,pi_ext X j ((piInsert_same ..).trans h.symm) (piDrop_piInsert ..)⟩

variable [Space.Group (X j)]

/-- Difference x_j - f(rest), cutting out the insertion. -/
def piDiff : pi X ⟶ X j := proj X j - piDrop X j ≫ f

@[simp] lemma piDiff_apply (x : pi X R) :
    piDiff X j f x = x j - f (piDrop X j x) := rfl

lemma piDiff_zero_iff (x : pi X R) :
    piDiff X j f x = 0 ↔ ∃ y, piInsert X j f y = x := by
  rw [range_piInsert, piDiff_apply, sub_eq_zero]

/-- Split off x_j - f(rest). -/
def piDiffIso : pi X ≅ (X j).prod (piRest X j) where
  hom := (piDiff X j f).pair (piDrop X j)
  inv := piLift X j (fst .. + snd .. ≫ f) (snd ..)
  hom_inv_id := Hom.ext _ _ fun _ => by apply pi_ext X j <;> simp
  inv_hom_id := Hom.ext _ _ fun _ => by simp

@[simp] lemma piDiffIso_apply (x : pi X R) :
    (piDiffIso X j f).hom x = (piDiff X j f x,piDrop X j x) := rfl

lemma cartier_piDiff {s : (X j).Fn}
    (h : ((X j).prod (piRest X j)).Cartier ((fst ..).comap s)) :
    (pi X).Cartier ((piDiff X j f).comap s) :=
  h.iso (piDiffIso X j f)

lemma piDiff_cuts {s : (X j).Fn}
    (h : ∀ {S} (y : X j S), s y = 0 ↔ y = 0)
    (x : pi X R) :
    (piDiff X j f).comap s x = 0 ↔ ∃ y, piInsert X j f y = x := by
  rw [Hom.comap_apply, h, piDiff_zero_iff]

end OAI.NumberTheory.BSD.RADCOM.AG.Space
