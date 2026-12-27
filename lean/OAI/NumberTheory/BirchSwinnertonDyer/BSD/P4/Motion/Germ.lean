module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BimodBasic
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty



@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Motion

noncomputable section

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Preadditive D]
  (S : ObjectProperty C) [S.IsSerreClass] (H : C ⥤ D)
  {X X' X'' : C} {Y Y' Y'' : D}

namespace Germ

/-- A domain inclusion. -/
structure Patch (X : C) where
  obj : C
  i : obj ⟶ X
  [mono : Mono i]
  dense : S.epiModSerre i

attribute [instance] Patch.mono

namespace Patch

abbrev full (X : C) : Patch S X where
  obj := X
  i := 𝟙 _
  dense := S.epiModSerre_of_epi _

instance : Nonempty (Patch S X) := ⟨full S X⟩

variable {S}

def pull (a : Patch S X) (f : X' ⟶ X) : Patch S X' where
  obj := pullback f a.i
  i := pullback.fst ..
  dense := MorphismProperty.pullback_fst _ _ a.dense

def π (a : Patch S X) (f : X' ⟶ X) : (a.pull f).obj ⟶ a.obj := pullback.snd ..

@[reassoc]
lemma pull_π (a : Patch S X) (f : X' ⟶ X) :
    (a.pull f).i ≫ f = a.π f ≫ a.i := pullback.condition

lemma cond (a : Patch S X) (f : X' ⟶ X) {Z : C} (i : Z ⟶ X') (k : Z ⟶ a.obj)
    (h : i ≫ f = k ≫ a.i) :
    ∃ u, u ≫ (a.pull f).i = i ∧ u ≫ a.π f = k :=
  ⟨pullback.lift i k h, pullback.lift_fst .., pullback.lift_snd ..⟩

instance : Preorder (Patch S X) where
  le a b := ∃ k, k ≫ a.i = b.i
  le_refl _ := ⟨𝟙 _, Category.id_comp _⟩
  le_trans := by
    rintro a b c ⟨k, hk⟩ ⟨j, hj⟩
    exact ⟨j ≫ k, by rw [Category.assoc, hk, hj]⟩

variable {a b c : Patch S X}

def res (h : a ≤ b) : b.obj ⟶ a.obj :=
  Classical.choose (show ∃ k, k ≫ a.i = b.i from h)

@[reassoc (attr := simp)]
lemma res_i (h : a ≤ b) : res h ≫ a.i = b.i :=
  Classical.choose_spec (show ∃ k, k ≫ a.i = b.i from h)

lemma res_self : res (le_refl a) = 𝟙 _ := (cancel_mono a.i).mp (by simp)

lemma res_trans (h : a ≤ b) (g : b ≤ c) :
    res (h.trans g) = res g ≫ res h := (cancel_mono a.i).mp (by simp)

instance : IsDirectedOrder (Patch S X) where
  directed a b := by
    let c := a.pull b.i
    exact ⟨{ obj := c.obj
             i := c.i ≫ b.i
             dense := S.epiModSerre.comp_mem _ _ c.dense b.dense },
      ⟨_, (a.pull_π b.i).symm⟩, ⟨c.i, rfl⟩⟩

end Patch

abbrev Rep (Y : D) (a : Patch S X) := H.obj a.obj ⟶ Y

def send (Y : D) (a b : Patch S X) (h : a ≤ b) : Rep S H Y a →+ Rep S H Y b :=
  Preadditive.leftComp _ (H.map (Patch.res h))

instance : DirectedSystem (ι := Patch S X) (Rep S H Y) (send S H Y · · ·) where
  map_self _ x := by
    change H.map (Patch.res _) ≫ x = x
    rw [Patch.res_self, H.map_id, Category.id_comp]
  map_map _ _ _ h g x := by
    change H.map (Patch.res g) ≫ H.map (Patch.res h) ≫ x = H.map (Patch.res _) ≫ x
    rw [Patch.res_trans h g, H.map_comp, Category.assoc]

end Germ

open Germ

def Germ (X : C) (Y : D) := DirectLimit (ι := Patch S X) (Rep S H Y) (send S H Y)

namespace Germ

instance : AddCommGroup (Germ S H X Y) := by unfold Germ; infer_instance

variable {S H}

def mk (a : Patch S X) : Rep S H Y a →+ Germ S H X Y where
  toFun x := (⟦⟨a, x⟩⟧ : DirectLimit (Rep S H Y) (send S H Y))
  map_zero' := (DirectLimit.zero_def a).symm
  map_add' x y := (DirectLimit.add_def a x y).symm

lemma exists_rep (x : Germ S H X Y) : ∃ a u, mk a u = x :=
  DirectLimit.induction _ (C := fun x => ∃ a u, mk a u = (x : Germ S H X Y))
    (fun a u => ⟨a, u, rfl⟩) x

lemma restrict (a b : Patch S X) (k : b.obj ⟶ a.obj) (hk : k ≫ a.i = b.i)
    (x : Rep S H Y a) : mk a x = mk b (H.map k ≫ x) := by
  have h : a ≤ b := ⟨k, hk⟩
  have : k = Patch.res h := (cancel_mono a.i).mp (by rw [hk, Patch.res_i])
  subst k
  apply Quotient.sound
  exact ⟨b, h, le_rfl, (DirectedSystem.map_self (f := (send S H Y · · ·)) _).symm⟩

lemma zero_witness (a : Patch S X) (x : Rep S H Y a) (hx : mk a x = 0) :
    ∃ (b : Patch S X) (k : b.obj ⟶ a.obj), k ≫ a.i = b.i ∧ H.map k ≫ x = 0 := by
  obtain ⟨b, h, e⟩ := (DirectLimit.exists_eq_zero (f := send S H Y) ⟨a, x⟩).mp hx
  exact ⟨b, _, Patch.res_i h, e⟩

variable (S H) in
/-- Germ given by a total map. -/
def total : (H.obj X ⟶ Y) →+ Germ S H X Y := mk (Patch.full S X)

lemma total_zero (x : H.obj X ⟶ Y) (hx : total S H x = 0) :
    ∃ a : Patch S X, H.map a.i ≫ x = 0 := by
  obtain ⟨a, k, hk, e⟩ := zero_witness _ _ hx
  change k ≫ 𝟙 _ = a.i at hk
  refine ⟨a, ?_⟩
  rw [← hk, Category.comp_id, e]

/-- The additive map out of germs induced by a coherent family of maps.
Opaque for downstream typechecking cost. -/
opaque lift {G : Type*} [AddCommGroup G] (g : ∀ a : Patch S X, Rep S H Y a →+ G)
    (h : ∀ (a b : Patch S X) (k : b.obj ⟶ a.obj), k ≫ a.i = b.i →
      ∀ x, g a x = g b (H.map k ≫ x)) :
    { f : Germ S H X Y →+ G // ∀ a x, f (mk a x) = g a x } :=
  ⟨{ toFun := DirectLimit.lift (send S H Y) (fun a => (g a : _ → _)) (fun a b e x =>
       h a b _ (Patch.res_i e) x)
     map_zero' := DirectLimit.lift_zero g _
     map_add' := DirectLimit.lift_add g _ }, fun _ _ => rfl⟩

def pre (f : X ⟶ X') : Germ S H X' Y →+ Germ S H X Y :=
  (lift (fun a => (mk (a.pull f)).comp (Preadditive.leftComp Y (H.map (a.π f)))) (by
    intro a b k hk x
    change mk _ (_ ≫ x) = mk _ (_ ≫ _ ≫ x)
    obtain ⟨u, hi, hπ⟩ := a.cond f (b.pull f).i (b.π f ≫ k) (by rw [Category.assoc, hk, b.pull_π])
    rw [restrict _ _ u hi]
    congr 1
    rw [← Category.assoc, ← H.map_comp, hπ, H.map_comp, Category.assoc])).1

lemma pre_mk₀ (f : X ⟶ X') (a : Patch S X') (x : Rep S H Y a) :
    pre f (mk a x) = mk (a.pull f) (H.map (a.π f) ≫ x) := by unfold pre; apply (lift ..).2

lemma pre_mk (f : X ⟶ X') (a : Patch S X') (b : Patch S X) (k : b.obj ⟶ a.obj)
    (e : b.i ≫ f = k ≫ a.i) (x : Rep S H Y a) :
    pre f (mk a x) = mk b (H.map k ≫ x) := by
  obtain ⟨u, hi, hπ⟩ := a.cond f _ _ e
  rw [pre_mk₀, restrict _ _ _ hi, ← Category.assoc, ← H.map_comp, hπ]

lemma pre_total (f : X ⟶ X') (x : H.obj X' ⟶ Y) :
    pre f (total S H x) = total S H (H.map f ≫ x) :=
  pre_mk f (Patch.full S X') (Patch.full S X) f (show 𝟙 _ ≫ f = f ≫ 𝟙 _ by simp) _

@[simp]
lemma pre_id (x : Germ S H X Y) : pre (𝟙 _) x = x := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [pre_mk _ _ a (𝟙 _) (by simp), H.map_id, Category.id_comp]

lemma pre_comp (f : X ⟶ X') (g : X' ⟶ X'') (x : Germ S H X'' Y) :
    pre (f ≫ g) x = pre f (pre g x) := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [pre_mk₀ g, pre_mk₀ f, ← Category.assoc, ← H.map_comp]
  exact pre_mk _ _ _ _ (by
    rw [← Category.assoc, Patch.pull_π, Category.assoc, Category.assoc, Patch.pull_π]) _

lemma pre_patch (a : Patch S X) (x : Rep S H Y a) :
    pre a.i (mk a x) = total S H x := by
  rw [pre_mk a.i a (Patch.full S a.obj) (𝟙 _) rfl, H.map_id, Category.id_comp]
  rfl

lemma pre_add [H.Additive] (f g : X ⟶ X') (x : Germ S H X' Y) :
    pre (f + g) x = pre f x + pre g x := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  obtain ⟨c, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_ge_ge (a.pull f) (a.pull g)
  have e : c.i ≫ f = (i ≫ a.π f) ≫ a.i := by
    rw [Category.assoc, ← a.pull_π, ← Category.assoc, hi]
  have e' : c.i ≫ g = (j ≫ a.π g) ≫ a.i := by
    rw [Category.assoc, ← a.pull_π, ← Category.assoc, hj]
  rw [pre_mk _ _ _ _ e, pre_mk _ _ _ _ e', pre_mk _ _ c (i ≫ a.π f + j ≫ a.π g) (by
    rw [Preadditive.comp_add, Preadditive.add_comp, e, e']), H.map_add, Preadditive.add_comp,
    map_add]

lemma local_total (x : Germ S H X Y) :
    ∃ (a : Patch S X) (u : H.obj a.obj ⟶ Y), pre a.i x = total S H u := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  exact ⟨a, u, pre_patch a u⟩

def post (g : Y ⟶ Y') : Germ S H X Y →+ Germ S H X Y' :=
  (lift (fun a => (mk a).comp (Preadditive.rightComp _ g)) (by
    intro a b k hk x
    change mk a (x ≫ g) = mk b ((H.map k ≫ x) ≫ g)
    rw [restrict _ _ _ hk, Category.assoc])).1

lemma post_mk (g : Y ⟶ Y') (a : Patch S X) (x : Rep S H Y a) :
    post g (mk a x) = mk a (x ≫ g) := by unfold post; apply (lift ..).2

lemma post_total (g : Y ⟶ Y') (x : H.obj X ⟶ Y) :
    post g (total S H x) = total S H (x ≫ g) := post_mk ..

@[simp]
lemma post_id (x : Germ S H X Y) : post (𝟙 _) x = x := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [post_mk, Category.comp_id]

lemma post_comp (g : Y ⟶ Y') (h : Y' ⟶ Y'') (x : Germ S H X Y) :
    post (g ≫ h) x = post h (post g x) := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [post_mk, post_mk, post_mk, Category.assoc]

lemma post_add (g h : Y ⟶ Y') (x : Germ S H X Y) :
    post (g + h) x = post g x + post h x := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [post_mk, post_mk, post_mk, Preadditive.comp_add, map_add]

lemma pre_post (f : X ⟶ X') (g : Y ⟶ Y') (x : Germ S H X' Y) :
    pre f (post g x) = post g (pre f x) := by
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [post_mk, pre_mk₀, pre_mk₀, post_mk, Category.assoc]

lemma post_cancel (g : Y ⟶ Y') [Mono g] :
    Function.Injective (post (S := S) (H := H) (X := X) g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [post_mk] at hx
  obtain ⟨b, k, hk, e⟩ := zero_witness _ _ hx
  have h : H.map k ≫ u = 0 := by rw [← cancel_mono g, Category.assoc, e, zero_comp]
  rw [restrict _ _ _ hk, h, map_zero]

lemma dense_right {f : X ⟶ X'} {g : X' ⟶ X''} (h : S.epiModSerre (f ≫ g)) :
    S.epiModSerre g :=
  S.prop_of_epi (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)) h

lemma pre_cancel [H.PreservesEpimorphisms] {f : X ⟶ X'} (hf : S.epiModSerre f) :
    Function.Injective (pre (S := S) (H := H) (Y := Y) f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, u, rfl⟩ := exists_rep x
  rw [pre_mk₀] at hx
  obtain ⟨b, k, hk, e⟩ := zero_witness _ _ hx
  rw [← Category.assoc, ← H.map_comp] at e
  let j := k ≫ a.π f
  have jj : factorThruImage j ≫ image.ι j ≫ a.i = b.i ≫ f := by
    rw [image.fac_assoc, ← hk]
    dsimp only [j]
    rw [Category.assoc, Category.assoc, Patch.pull_π]
  let c : Patch S X' :=
    { obj := image j
      i := image.ι j ≫ a.i
      dense := dense_right (jj.symm ▸ S.epiModSerre.comp_mem _ _ b.dense hf) }
  have h : H.map (image.ι j) ≫ u = 0 := by
    rw [← cancel_epi (H.map (factorThruImage j)), ← Category.assoc, ← H.map_comp,
      image.fac, comp_zero]
    exact e
  rw [restrict a c (image.ι j) rfl, h, map_zero]

lemma total_eq {x y : H.obj X ⟶ Y} (h : total S H x = total S H y) :
    ∃ a : Patch S X, H.map a.i ≫ x = H.map a.i ≫ y := by
  obtain ⟨a, e⟩ := total_zero (x - y) (by rw [map_sub, h, sub_self])
  rw [Preadditive.comp_sub, sub_eq_zero] at e
  exact ⟨a, e⟩

variable (S H) [H.Additive]
variable {P : Type*} [Category* P] [Preadditive P]

/-- The bimodule of motion germs for a ground category `P` with a source
and target realization. -/
def bimod (L : P ⥤ C) (R : P ⥤ D) [L.Additive] [R.Additive] : Bimod P where
  Hom X Y := Germ S H (L.obj X) (R.obj Y)
  pre f := pre (L.map f)
  post y f := post (R.map f) y
  id_pre x := by rw [L.map_id, pre_id]
  post_id x := by rw [R.map_id, post_id]
  comp_pre f g x := by rw [L.map_comp, pre_comp]
  post_post x f g := by rw [R.map_comp, post_comp]
  add_pre f g x := by rw [L.map_add, pre_add]
  post_add x f g := by rw [R.map_add, post_add]
  pre_add f x y := map_add _ _ _
  add_post x y f := map_add _ _ _
  pre_post f x g := (pre_post _ _ _).symm

end Germ
end

end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
