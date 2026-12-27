module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.RawStamp

/-!
# Whiskering of stable arrows

Right whisker on representatives by inserting associators.
Left via braiding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}

/-- Right whisker a representative. -/
def tail (Z) :
    (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ ((X ⊗ Z) ⟦ᵖ p⟧ ⟶ (Y ⊗ Z) ⟦ᵖ q⟧) :=
  (migrate (α_ _ _ _) (α_ _ _ _)).comp
    (AddMonoidHom.mk' (· ▷ Z) (by intros; simp))

lemma tail_def (Z) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    tail Z f = migrate (α_ _ _ _) (α_ _ _ _) (f ▷ Z) := rfl

lemma tail_comp (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ r⟧) (W) :
    tail W (f ≫ g) = tail W f ≫ tail W g := by
  rw [tail_def,tail_def,tail_def,migrate_comp,comp_whiskerRight]

lemma tail_up (a : Fuse r p u) (b : Fuse r q v) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (Z) :
    tail Z (up a b f) = up a b (tail Z f) := by
  simp [tail_def,up_def,migrate_def,gather]

private lemma right_exists (Z : Obj) :
    ∃ m : (X ⟶ˢ Y) →+ (X ⊗ Z ⟶ˢ Y ⊗ Z),
      ∀ {p q} (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧), m (stamp f) = stamp (tail Z f) := by
  refine lift (stamp.comp (tail Z)) ?_
  intros
  rw [AddMonoidHom.comp_apply,tail_up,stamp_up]
  rfl

@[no_expose] def right (Z) : (X ⟶ˢ Y) →+ (X ⊗ Z ⟶ˢ Y ⊗ Z) :=
  (right_exists Z).choose

lemma right_stamp (Z) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    right Z (stamp f) = stamp (tail Z f) :=
  (right_exists Z).choose_spec f

lemma pure_r (Z) {d} {x : X ⟶ˢ Y} (h : Pure d x) : Pure d (right Z x) := by
  obtain ⟨_,_,_,rfl,rfl⟩ := repr h
  rw [right_stamp]
  exact pure _

lemma seq_right (x : X ⟶ˢ Y) (y : Y ⟶ˢ Z) (W) :
    right W (x ≫ˢ y) = right W x ≫ˢ right W y := by
  refine induction₂ x y ?_ ?_ ?_
  · intros; rw [stamp_seq,right_stamp,right_stamp,right_stamp,stamp_seq,tail_comp]
  · intro _ _ _ h k; rw [add_seq,map_add,h,k,map_add,add_seq]
  · intro _ _ _ h k; rw [seq_add,map_add,h,k,map_add,seq_add]

lemma eff_right (f : X ⟶ Y) (Z) : eff (f ▷ Z) = right Z (eff f) := by
  simp [eff_eq _ 0,right_stamp,tail_def,migrate_def]

lemma carry_right {i} (u : X.Hom Y i) (Z) :
    carry (u.tensorRight Z) = right Z (carry u) := by
  rw [carry_eq 0 i (zero_add _), carry_eq 0 i (zero_add _),right_stamp,tail_def,put_box_right]
  rfl

lemma alpha_natural (x : X ⟶ˢ Y) (Z W) :
    right W (right Z x) ≫ˢ eff (α_ Y Z W).hom =
      eff (α_ X Z W).hom ≫ˢ right (Z ⊗ W) x := by
  refine induction x ?_ ?_
  · intro p q f
    rw [right_stamp,right_stamp,right_stamp,eff_eq _ q,eff_eq _ p,stamp_seq,stamp_seq]
    simp [tail_def,migrate_def]
  · intro _ _ h k
    rw [map_add,map_add,add_seq,h,k,map_add,seq_add]

lemma rho_natural (x : X ⟶ˢ Y) :
    right (𝟙_ Obj) x ≫ˢ eff (ρ_ Y).hom = eff (ρ_ X).hom ≫ˢ x := by
  refine induction x ?_ ?_
  · intro p q f
    rw [right_stamp,eff_eq _ q,eff_eq _ p,stamp_seq,stamp_seq]
    simp [tail_def,migrate_def]
  · intro _ _ h k
    rw [map_add,add_seq,h,k,seq_add]

def braid (X Y : Obj) : X ⊗ Y ⟶ˢ Y ⊗ X := eff (β_ X Y).hom

lemma carry_braid (X Y : Obj) : carry (Dia.braiding X Y).hom = braid X Y := carry_eff _

lemma braid_braid (X Y : Obj) : braid X Y ≫ˢ braid Y X = eff (𝟙 _) := by
  simp [braid,← eff_seq]

lemma pure_braid (X Y) : Pure 0 (braid X Y) := by
  rw [← carry_braid]
  exact carry_pure _

def left (Z) : (X ⟶ˢ Y) →+ (Z ⊗ X ⟶ˢ Z ⊗ Y) :=
  AddMonoidHom.mk' (fun x => braid Z X ≫ˢ right Z x ≫ˢ braid Y Z)
    (by intros; rw [map_add,add_seq,seq_add])

lemma left_eq (Z) (x : X ⟶ˢ Y) : left Z x = braid Z X ≫ˢ right Z x ≫ˢ braid Y Z := rfl

lemma pure_l (Z) {d} {x : X ⟶ˢ Y} (h : Pure d x) : Pure d (left Z x) := by
  simpa only [add_zero,zero_add,← left_eq] using
    pure_seq (pure_braid Z X) (pure_seq (pure_r Z h) (pure_braid Y Z))

lemma beta_natural (x : X ⟶ˢ Y) (Z) :
    right Z x ≫ˢ braid Y Z = braid X Z ≫ˢ left Z x := by
  rw [left_eq,← seq_assoc,braid_braid,id_seq]

lemma seq_left (x : X ⟶ˢ Y) (y : Y ⟶ˢ Z) (W) :
    left W (x ≫ˢ y) = left W x ≫ˢ left W y := by
  rw [left_eq,seq_right,seq_assoc,beta_natural,left_eq _ x,seq_assoc,seq_assoc]

lemma carry_rez {i} (u : X.Hom Y i) (j) (e : i = j) : carry (u.rez j e) = carry u := by
  subst j; rfl

lemma carry_post {i} (u : X.Hom Y i) (v : Y ⟶ᵈ Z) :
    carry (u ≫ᵈ v) = carry u ≫ˢ carry v := by
  rw [Dia.Hom.post,carry_rez,carry_seq]

lemma carry_pre {i} (v : Y.Hom Z i) (u : X ⟶ᵈ Y) :
    carry (v.pre u) = carry u ≫ˢ carry v := by
  rw [Dia.Hom.pre,carry_rez,carry_seq]

lemma carry_left {i} (u : X.Hom Y i) (Z) :
    carry (u.tensorLeft Z) = left Z (carry u) := by
  let g : (Z ⊗ X) ⟶ˢ (Z ⊗ Y) := carry (u.tensorLeft Z)
  have h : right Z (carry u) ≫ˢ braid Y Z = braid X Z ≫ˢ g := by
    rw [← carry_right, ← carry_braid Y Z, ← carry_braid X Z]
    exact (carry_post (u.tensorRight Z) _).symm.trans
      ((congrArg carry (Dia.tensorRight_braiding u Z)).trans (carry_pre _ _))
  change g = left Z (carry u)
  rw [left_eq, h, ← seq_assoc, braid_braid, id_seq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
