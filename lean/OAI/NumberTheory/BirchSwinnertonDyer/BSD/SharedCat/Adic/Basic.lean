module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Adic reduction and completion in an abelian category

Tools for the *classical* (not derived) completion: limit over the tower
of cokernels of multiplication. No primality hypotheses on the integer.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
open CategoryTheory Category Limits Preadditive Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- No `p`-torsion. -/
def TF (p : ℕ) (A : C) : Prop := Mono (p • 𝟙 A)

lemma TF.mono {p : ℕ} {A : C} (h : TF p A) : Mono (p • 𝟙 A) := h

/-- Reduction modulo `n`. -/
def Red (n : ℕ) (A : C) : C := cokernel (n • 𝟙 A)

def mk (n : ℕ) (A : C) : A ⟶ Red n A := cokernel.π _

instance (n : ℕ) (A : C) : Epi (mk n A) := inferInstanceAs (Epi (cokernel.π _))

@[simp] lemma nsmul_mk (n : ℕ) (A : C) : n • mk n A = 0 := by
  rw [← id_comp (mk n A), ← nsmul_comp]
  exact cokernel.condition _

lemma nsmul_mk_of_dvd {m n : ℕ} (h : m ∣ n) (A : C) : n • mk m A = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, mul_smul, nsmul_mk, smul_zero]

variable {m n k p : ℕ} {A B X : C}

namespace Red

def desc (n : ℕ) (f : A ⟶ B) (h : n • f = 0) : Red n A ⟶ B :=
  cokernel.desc _ f (by rw [nsmul_comp, id_comp]; exact h)

@[reassoc (attr := simp)]
lemma mk_desc (n : ℕ) (f : A ⟶ B) (h : n • f = 0) : mk n A ≫ desc n f h = f :=
  cokernel.π_desc _ _ _

def map (n : ℕ) (f : A ⟶ B) : Red n A ⟶ Red n B :=
  desc _ (f ≫ mk n B) (by rw [← comp_nsmul, nsmul_mk, comp_zero])

@[reassoc (attr := simp)]
lemma mk_map (n : ℕ) (f : A ⟶ B) : mk n A ≫ map n f = f ≫ mk n B :=
  mk_desc _ _ _

@[simp] lemma map_id (n : ℕ) (A : C) : map n (𝟙 A) = 𝟙 (Red n A) := by
  rw [← cancel_epi (mk n A)]; simp

@[reassoc] lemma map_comp (n : ℕ) (f : A ⟶ B) (g : B ⟶ X) :
    map n (f ≫ g) = map n f ≫ map n g := by
  rw [← cancel_epi (mk n A)]; simp

@[simp] lemma map_add (n : ℕ) (f g : A ⟶ B) :
    map n (f + g) = map n f + map n g := by
  rw [← cancel_epi (mk n A), comp_add, mk_map, add_comp, mk_map, mk_map]

@[simps] def functor (n : ℕ) : C ⥤ C where
  obj := Red n
  map := map n
  map_id := map_id n
  map_comp := map_comp n

instance (n : ℕ) : (functor (C := C) n).Additive := ⟨map_add n _ _⟩

instance (n : ℕ) (f : A ⟶ B) [Epi f] : Epi (map n f) :=
  epi_of_epi_fac (mk_map n f)

def restrict (h : m ∣ n) (A : C) : Red n A ⟶ Red m A :=
  desc _ (mk m A) (nsmul_mk_of_dvd h A)

@[reassoc (attr := simp)]
lemma mk_restrict (h : m ∣ n) (A : C) : mk n A ≫ restrict h A = mk m A :=
  mk_desc _ _ _

instance (h : m ∣ n) (A : C) : Epi (restrict h A) :=
  epi_of_epi_fac (mk_restrict h A)

@[simp]
lemma restrict_refl (n : ℕ) (A : C) : restrict (dvd_refl n) A = 𝟙 (Red n A) := by
  rw [← cancel_epi (mk n A)]; simp

@[reassoc (attr := simp)]
lemma restrict_restrict (u : m ∣ n) (v : k ∣ m) (A : C) :
    restrict u A ≫ restrict v A = restrict (v.trans u) A := by
  rw [← cancel_epi (mk n A)]; simp

@[reassoc]
lemma map_restrict (f : A ⟶ B) (h : m ∣ n) :
    map n f ≫ restrict h B = restrict h A ≫ map m f := by
  rw [← cancel_epi (mk n A)]; simp

lemma nsmul_id (n : ℕ) (A : C) : n • 𝟙 (Red n A) = 0 := by
  rw [← cancel_epi (mk n A), comp_nsmul, comp_id, nsmul_mk, comp_zero]

end Red

def tower (p : ℕ) (A : C) : ℕᵒᵖ ⥤ C where
  obj n := Red (p ^ n.unop) A
  map f := Red.restrict (pow_dvd_pow _ (leOfHom f.unop)) A
  map_id _ := Red.restrict_refl _ A
  map_comp _ _ := (Red.restrict_restrict _ _ A).symm

def cone (p : ℕ) (A : C) : Cone (tower p A) where
  pt := A
  π :=
    { app := fun n ↦ mk (p ^ n.unop) A
      naturality := fun _ _ f ↦
        (id_comp _).trans (Red.mk_restrict (pow_dvd_pow _ (leOfHom f.unop)) _).symm }

variable [HasLimitsOfShape ℕᵒᵖ C]

def Hat (p : ℕ) (A : C) : C := limit (tower p A)

def Hat.π (p : ℕ) (A : C) (n : ℕ) :
    Hat p A ⟶ Red (p ^ n) A := limit.π (tower p A) (op n)

def ι (p : ℕ) (A : C) : A ⟶ Hat p A := limit.lift _ (cone p A)

def Separated (p : ℕ) (A : C) : Prop := Mono (ι p A)
def Complete (p : ℕ) (A : C) : Prop := IsIso (ι p A)

namespace Hat

@[reassoc (attr := simp)]
lemma ι_π (p : ℕ) (A : C) (n : ℕ) : ι p A ≫ π p A n = mk (p ^ n) A :=
  limit.lift_π (cone p A) (op n)

instance (p : ℕ) (A : C) (n : ℕ) : Epi (π p A n) :=
  epi_of_epi_fac (ι_π p A n)

@[reassoc]
lemma π_restrict (p : ℕ) (A : C) (h : m ≤ n) :
    π p A n ≫ Red.restrict (pow_dvd_pow _ h) A = π p A m :=
  limit.w (tower p A) (homOfLE h).op

lemma hom_ext {f g : X ⟶ Hat p A} (h : ∀ n, f ≫ π p A n = g ≫ π p A n) : f = g :=
  limit.hom_ext (F := tower p A) (fun i ↦ h i.unop)

def lift (f : ∀ n : ℕ, X ⟶ Red (p ^ n) A)
    (h : ∀ {m n} (hmn : m ≤ n), f n ≫ Red.restrict (pow_dvd_pow _ hmn) A = f m) :
    X ⟶ Hat p A :=
  limit.lift (tower p A)
    { pt := X
      π :=
        { app := fun n ↦ f n.unop
          naturality := fun _ _ a ↦ (id_comp _).trans (h (leOfHom a.unop)).symm } }

@[reassoc (attr := simp)]
lemma lift_π (f : ∀ n : ℕ, X ⟶ Red (p ^ n) A)
    (h : ∀ {m n} (hmn : m ≤ n), f n ≫ Red.restrict (pow_dvd_pow _ hmn) A = f m)
    (n : ℕ) : lift f (@h) ≫ π p A n = f n :=
  limit.lift_π _ (op n)

def map (p : ℕ) (f : A ⟶ B) : Hat p A ⟶ Hat p B :=
  lift (fun n ↦ π p A n ≫ Red.map _ f) (fun h ↦ by
    rw [assoc, Red.map_restrict, π_restrict_assoc _ _ h])

@[reassoc (attr := simp)]
lemma map_π (p : ℕ) (f : A ⟶ B) (n : ℕ) :
    map p f ≫ π p B n = π p A n ≫ Red.map _ f :=
  lift_π _ _ _

@[reassoc]
lemma ι_map (p : ℕ) (f : A ⟶ B) : ι p A ≫ map p f = f ≫ ι p B := by
  apply hom_ext; simp

@[simp] lemma map_id (p : ℕ) (A : C) : map p (𝟙 A) = 𝟙 (Hat p A) := by
  apply hom_ext; simp

@[reassoc] lemma map_comp (p : ℕ) (f : A ⟶ B) (g : B ⟶ X) :
    map p (f ≫ g) = map p f ≫ map p g := by
  apply hom_ext; simp [Red.map_comp]

@[simp] lemma map_add (p : ℕ) (f g : A ⟶ B) :
    map p (f + g) = map p f + map p g := by
  apply hom_ext; simp [add_comp, comp_add]

@[simps] def functor (p : ℕ) : C ⥤ C where
  obj := Hat p
  map := map p
  map_id := map_id p
  map_comp := map_comp p

instance (p : ℕ) : (functor (C := C) p).Additive := ⟨map_add p _ _⟩

end Hat

lemma Separated.mono (h : Separated p A) : Mono (ι p A) := h

lemma Separated.hom_ext (h : Separated p A) {f g : X ⟶ A}
    (eq : ∀ n : ℕ, f ≫ mk (p ^ n) A = g ≫ mk (p ^ n) A) : f = g := by
  have := h.mono
  rw [← cancel_mono (ι p A)]
  apply Hat.hom_ext
  simpa

namespace Complete

lemma isIso (h : Complete p A) : IsIso (ι p A) := h

lemma separated (h : Complete p A) : Separated p A :=
  letI := h.isIso
  inferInstanceAs (Mono (ι p A))

lemma hom_ext (h : Complete p A) {f g : X ⟶ A}
    (eq : ∀ n : ℕ, f ≫ mk (p ^ n) A = g ≫ mk (p ^ n) A) : f = g :=
  h.separated.hom_ext eq

def lift (h : Complete p A) (f : ∀ n : ℕ, X ⟶ Red (p ^ n) A)
    (hf : ∀ {m n} (hmn : m ≤ n), f n ≫ Red.restrict (pow_dvd_pow _ hmn) A = f m) :
    X ⟶ A :=
  letI := h.isIso
  Hat.lift f hf ≫ inv (ι p A)

@[reassoc (attr := simp)]
lemma lift_mk (h : Complete p A) (f : ∀ n : ℕ, X ⟶ Red (p ^ n) A)
    (hf : ∀ {m n} (hmn : m ≤ n), f n ≫ Red.restrict (pow_dvd_pow _ hmn) A = f m)
    (n : ℕ) : h.lift f (@hf) ≫ mk (p ^ n) A = f n := by
  have := h.isIso
  unfold lift
  rw [← Hat.ι_π, assoc, IsIso.inv_hom_id_assoc, Hat.lift_π]

def desc (h : Complete p A) (f : X ⟶ A) : Hat p X ⟶ A :=
  h.lift (fun n ↦ Hat.π p X n ≫ Red.map _ f) (fun hmn ↦ by
    rw [assoc, Red.map_restrict, Hat.π_restrict_assoc _ _ hmn])

@[reassoc (attr := simp)]
lemma desc_mk (h : Complete p A) (f : X ⟶ A) (n : ℕ) :
    h.desc f ≫ mk (p ^ n) A = Hat.π p X n ≫ Red.map _ f :=
  h.lift_mk _ _ _

@[reassoc (attr := simp)]
lemma ι_desc (h : Complete p A) (f : X ⟶ A) :
    ι p X ≫ h.desc f = f := by
  apply h.hom_ext; simp

end Complete

lemma separated_of_hom_ext
    (h : ∀ {X} {f g : X ⟶ A}, (∀ n : ℕ, f ≫ mk (p ^ n) A = g ≫ mk (p ^ n) A) → f = g) :
    Separated p A :=
  ⟨fun _ _ e ↦ h (fun n ↦ by rw [← Hat.ι_π, ← assoc, e, assoc])⟩

lemma Separated.complete (h : Separated p A) (r : Hat p A ⟶ A)
    (hr : ∀ n : ℕ, r ≫ mk (p ^ n) A = Hat.π p A n) : Complete p A :=
  ⟨r, h.hom_ext (by simp [hr]), Hat.hom_ext (by simp [hr])⟩

lemma Separated.of_mono (h : Separated p B) (f : A ⟶ B) [Mono f] :
    Separated p A :=
  letI := h.mono
  mono_of_mono_fac (Hat.ι_map p f)

omit [HasLimitsOfShape ℕᵒᵖ C]

lemma condition (n : ℕ) (A : C) : (n • 𝟙 A) ≫ mk n A = 0 :=
  cokernel.condition _

def isColimit (n : ℕ) (A : C) : IsColimit (CokernelCofork.ofπ _ (condition n A)) :=
  cokernelIsCokernel _

lemma TF.of_mono (h : TF p B) (f : A ⟶ B) [Mono f] : TF p A := by
  have := h.mono
  exact mono_of_mono_fac (show (p • 𝟙 A) ≫ f = f ≫ (p • 𝟙 B) by
    rw [nsmul_comp, id_comp, comp_nsmul, comp_id])

lemma TF.pow (h : TF p A) (n : ℕ) : TF (p ^ n) A := by
  have := h.mono
  induction n with
  | zero => unfold TF; rw [pow_zero, one_smul]; infer_instance
  | succ n ih =>
    have := ih.mono
    unfold TF
    rw [pow_succ, mul_smul, ← id_comp (p • 𝟙 A), ← nsmul_comp]
    infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
