module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Picard group and section maps -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

namespace Line

def trivials (X : Space A) : AddSubgroup (Line X) where
  carrier := {L | ∃ s ∈ L.sects, IsUnit s}
  zero_mem' := ⟨1, one_mem, isUnit_one⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,us⟩ ⟨t,ht,ut⟩
    exact ⟨_, mul_mem hs ht, us.mul ut⟩
  neg_mem' := by
    rintro _ ⟨_,hs,u⟩
    exact ⟨_, inv_mem (u := u.unit) hs, Units.isUnit _⟩

end Line

/-- Lines modulo isomorphism (an isomorphism is a unit section
of the difference line). -/
def Space.Pic (X : Space A) := Line X ⧸ Line.trivials X

instance : AddCommGroup X.Pic := inferInstanceAs (AddCommGroup (Line X ⧸ Line.trivials X))

namespace Line

/-- Class in the Picard group. -/
def pic : Line X →+ X.Pic := QuotientAddGroup.mk' (trivials X)

lemma pic_surjective : Function.Surjective (pic (X := X)) :=
  QuotientAddGroup.mk'_surjective _

lemma pic_eq_zero {L : Line X} : L.pic = 0 ↔ ∃ s ∈ L.sects, IsUnit s :=
  QuotientAddGroup.eq_zero_iff (N := trivials X) _

lemma pic_eq {L M : Line X} : L.pic = M.pic ↔ ∃ s ∈ (M-L).sects, IsUnit s := by
  rw [← pic_eq_zero, map_sub, sub_eq_zero, eq_comm]

end Line

namespace Space

@[elab_as_elim]
lemma Pic.induction {P : X.Pic → Prop} (x : X.Pic) (step : ∀ L : Line X, P L.pic) : P x := by
  obtain ⟨L,rfl⟩ := Line.pic_surjective x
  exact step L

def Hom.pic (f : Y ⟶ X) : X.Pic →+ Y.Pic :=
  QuotientAddGroup.map (Line.trivials X) (Line.trivials Y) (Line.pullAdd f) (by
    rintro L ⟨s,hs,u⟩
    exact ⟨_, L.comap_mem f hs, u.map f.comap⟩)

def extendPic (X : Space A) (φ : A →+* B) : X.Pic →+ (X.base φ).Pic :=
  QuotientAddGroup.map (Line.trivials X) (Line.trivials _) (Line.baseAdd φ) (by
    rintro L ⟨s,hs,u⟩
    exact ⟨_, L.extend_mem φ hs, u.map (X.extend φ)⟩)

@[simp] lemma id_pic (x : X.Pic) : Hom.pic (𝟙 X) x = x :=
  Pic.induction x (fun _ => rfl)

@[simp] lemma comp_pic (g : Z ⟶ Y) (f : Y ⟶ X) (x : X.Pic) :
    (g ≫ f).pic x = g.pic (f.pic x) :=
  Pic.induction x (fun _ => rfl)

lemma extendPic_comp (φ : A →+* B) (ψ : B →+* C) (x : X.Pic) :
    X.extendPic (ψ.comp φ) x = (X.base φ).extendPic ψ (X.extendPic φ x) :=
  Pic.induction x (fun _ => rfl)

lemma extendPic_pull (φ : A →+* B) (f : Y ⟶ X) (x : X.Pic) :
    Y.extendPic φ (f.pic x) = (f.base φ).pic (X.extendPic φ x) :=
  Pic.induction x (fun _ => rfl)

end Space

namespace Line

variable (L : Line X)

@[simp] lemma pic_pull (f : Y ⟶ X) : (L.pull f).pic = f.pic L.pic := rfl

@[simp] lemma pic_base (φ : A →+* B) :
    (L.base φ).pic = X.extendPic φ L.pic := rfl

/-! ## Section maps -/

def Γpull (f : Y ⟶ X) : L.sects →ₗ[A] (L.pull f).sects where
  toFun s := ⟨f.comap s, L.comap_mem f s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Γbase (φ : A →+* B) : L.sects →ₛₗ[φ] (L.base φ).sects where
  toFun s := ⟨X.extend φ s, L.extend_mem φ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {L} {M : Line X} {s t : X.Fn}

lemma mul_mem_sub (hs : s ∈ (M-L).sects) (ht : t ∈ L.sects) : s*t ∈ M.sects := by
  simpa only [sub_add_cancel] using mul_mem hs ht

lemma mul_mem_iff (hs : s ∈ (M-L).sects) (u : IsUnit s) :
    s*t ∈ M.sects ↔ t ∈ L.sects := by
  refine ⟨fun h => ?_, mul_mem_sub hs⟩
  have hi := inv_mem (u := u.unit) hs
  rw [neg_sub] at hi
  simpa only [← mul_assoc, show (u.unit⁻¹ : X.Fnˣ).val * s = 1 from Units.inv_mul u.unit,
    one_mul] using mul_mem_sub hi h

def Γmap (hs : s ∈ (M-L).sects) : L.sects →ₗ[A] M.sects where
  toFun t := ⟨s * t.val, mul_mem_sub hs t.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

def Γequiv (hs : s ∈ (M-L).sects) (u : IsUnit s) : L.sects ≃ₗ[A] M.sects :=
  LinearEquiv.ofLinearMap (Γmap hs) (Γmap (s := (u.unit⁻¹ : X.Fnˣ).val) (by
    rw [← neg_sub M L]
    exact inv_mem hs))
    (LinearMap.ext fun t => Subtype.ext (Units.mul_inv_cancel_left u.unit t.val))
    (LinearMap.ext fun t => Subtype.ext (Units.inv_mul_cancel_left u.unit t.val))

lemma nonempty_equiv (h : L.pic = M.pic) : Nonempty (L.sects ≃ₗ[A] M.sects) := by
  obtain ⟨_,hs,u⟩ := pic_eq.mp h
  exact ⟨Γequiv hs u⟩

def Γmul (L M : Line X) : L.sects →ₗ[A] M.sects →ₗ[A] (L+M).sects where
  toFun s := Γmap (s := s.val) (by rw [add_sub_cancel_right]; exact s.property)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_mul ..)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (smul_mul_assoc ..)

@[simp] lemma Γpull_val (f : Y ⟶ X) (s : L.sects) :
    (L.Γpull f s).val = f.comap s := rfl

@[simp] lemma Γbase_val (φ : A →+* B) (s : L.sects) :
    (L.Γbase φ s).val = X.extend φ s := rfl

@[simp] lemma Γmap_val (hs : s ∈ (M-L).sects) (t : L.sects) :
    (Γmap hs t).val = s * t.val := rfl

@[simp] lemma Γequiv_val (hs : s ∈ (M-L).sects) (u : IsUnit s) (t : L.sects) :
    (Γequiv hs u t).val = s * t.val := rfl

@[simp] lemma Γequiv_symm_val (hs : s ∈ (M-L).sects) (u : IsUnit s) (t : M.sects) :
    ((Γequiv hs u).symm t).val = (u.unit⁻¹ : X.Fnˣ).val * t.val := rfl

@[simp] lemma Γmul_val (s : L.sects) (t : M.sects) :
    (L.Γmul M s t).val = s.val * t.val := rfl

def zeroEquiv (X : Space A) : (0 : Line X).sects ≃ₗ[A] X.Reg where
  toFun s := ⟨s.val, mem_zero.mp s.property⟩
  invFun s := ⟨s.val, mem_zero.mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L)

def Γeval {R} (x : X R) : L.sects →ₗ[A] R where
  toFun s := s.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma Γeval_apply {R} (x : X R) (s : L.sects) :
    L.Γeval x s = s.val x := rfl

lemma pull_id : L.pull (𝟙 X) = L := rfl

lemma pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    L.pull (g ≫ f) = (L.pull f).pull g := rfl

def Γiso (e : Y ≅ X) : L.sects ≃ₗ[A] (L.pull e.hom).sects where
  __ := L.Γpull e.hom
  invFun s := ⟨e.inv.comap s, by
    have h := (L.pull e.hom).comap_mem e.inv s.property
    rw [← pull_comp, e.inv_hom_id, pull_id] at h
    exact h⟩
  left_inv s := Subtype.ext (Space.Fn.ext _ _ fun x =>
    congrArg _ (Space.hom_inv_apply e x))
  right_inv s := Subtype.ext (Space.Fn.ext _ _ fun x =>
    congrArg _ (Space.inv_hom_apply e x))

@[simp] lemma Γiso_val (e : Y ≅ X) (s : L.sects) :
    (L.Γiso e s).val = e.hom.comap s := rfl

@[simp] lemma Γiso_symm_val (e : Y ≅ X) (s : (L.pull e.hom).sects) :
    ((L.Γiso e).symm s).val = e.inv.comap s := rfl

variable {L}

def Γcongr (h : L = M) : L.sects ≃ₗ[A] M.sects where
  toFun s := ⟨s.val, h ▸ s.property⟩
  invFun s := ⟨s.val, h.symm ▸ s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma Γcongr_val (h : L = M) (s : L.sects) : (Γcongr h s).val = s.val := rfl

@[simp] lemma Γcongr_symm (h : L = M) : (Γcongr h).symm = Γcongr h.symm := rfl

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
