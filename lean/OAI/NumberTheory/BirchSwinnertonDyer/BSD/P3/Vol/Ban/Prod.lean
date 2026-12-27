module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products

/-!
# Binary products in Ban

See also `Pi` for finite biproducts in general.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Ban

variable (X Y : Ban 𝕜 P) {U : P.C}

/-- Binary biproduct. -/
@[instance_reducible]
def prod : Ban 𝕜 P where
  obj := X.obj.prod Y.obj
  gauge := X.gauge.prod Y.gauge

@[simp] theorem prod_obj : (X.prod Y).obj = X.obj.prod Y.obj := rfl

@[simp] theorem prod_ball (r : ℝ) (x : (X.prod Y).obj U) :
    (X.prod Y).ball r x ↔ X.ball r x.1 ∧ Y.ball r x.2 := Iff.rfl

@[simp] theorem prod_scalar (a : 𝕜) (x : (X.prod Y).obj U) :
    (X.prod Y).scalar a x = (X.scalar a x.1, Y.scalar a x.2) := rfl

def fst : X.prod Y ⟶ X := ⟨RAb.fst _ _, fun _ => rfl⟩
def snd : X.prod Y ⟶ Y := ⟨RAb.snd _ _, fun _ => rfl⟩

@[simp] theorem fst_hom : (fst X Y).hom = RAb.fst X.obj Y.obj := rfl
@[simp] theorem snd_hom : (snd X Y).hom = RAb.snd X.obj Y.obj := rfl

variable {X Y} {A : Ban 𝕜 P}

theorem prod_ext {f g : A ⟶ X.prod Y}
    (h : f ≫ fst X Y = g ≫ fst X Y) (k : f ≫ snd X Y = g ≫ snd X Y) : f = g :=
  hom_ext (RAb.prod_ext (congrArg Hom.hom h) (congrArg Hom.hom k))

def lift (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ X.prod Y :=
  ⟨RAb.pair f.hom g.hom, fun a => RAb.prod_ext (f.linear a) (g.linear a)⟩

@[simp] theorem lift_hom (f : A ⟶ X) (g : A ⟶ Y) :
    (lift f g).hom = RAb.pair f.hom g.hom := rfl

@[reassoc (attr := simp)] theorem lift_fst (f : A ⟶ X) (g : A ⟶ Y) :
    lift f g ≫ fst X Y = f := rfl
@[reassoc (attr := simp)] theorem lift_snd (f : A ⟶ X) (g : A ⟶ Y) :
    lift f g ≫ snd X Y = g := rfl

@[simp] theorem lift_eta (f : A ⟶ X.prod Y) :
    lift (f ≫ fst X Y) (f ≫ snd X Y) = f := rfl

variable (X Y)

@[simp] theorem lift_id : lift (fst X Y) (snd X Y) = 𝟙 _ := rfl

def inl : X ⟶ X.prod Y := lift (𝟙 X) 0
def inr : Y ⟶ X.prod Y := lift 0 (𝟙 Y)

@[simp] theorem inl_hom :
    (inl X Y).hom = RAb.pair (𝟙 X.obj) (0 : _ ⟶ Y.obj) := rfl
@[simp] theorem inr_hom :
    (inr X Y).hom = RAb.pair (0 : _ ⟶ X.obj) (𝟙 Y.obj) := rfl

@[reassoc (attr := simp)] theorem inl_fst : inl X Y ≫ fst X Y = 𝟙 X := rfl
@[reassoc (attr := simp)] theorem inl_snd : inl X Y ≫ snd X Y = 0 := rfl
@[reassoc (attr := simp)] theorem inr_fst : inr X Y ≫ fst X Y = 0 := rfl
@[reassoc (attr := simp)] theorem inr_snd : inr X Y ≫ snd X Y = 𝟙 Y := rfl

instance : IsSplitMono (inl X Y) := ⟨⟨fst X Y, rfl⟩⟩
instance : IsSplitMono (inr X Y) := ⟨⟨snd X Y, rfl⟩⟩
instance : IsSplitEpi (fst X Y) := ⟨⟨inl X Y, rfl⟩⟩
instance : IsSplitEpi (snd X Y) := ⟨⟨inr X Y, rfl⟩⟩

@[instance_reducible]
def prodBicone : BinaryBicone X Y :=
  ⟨X.prod Y, fst X Y, snd X Y, inl X Y, inr X Y, rfl, rfl, rfl, rfl⟩

def prodBilimit : (prodBicone X Y).IsBilimit :=
  isBinaryBilimitOfIsLimit _ (BinaryFan.isLimitMk (fun s => lift s.fst s.snd)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h k => prod_ext h k))

theorem prod_total : fst X Y ≫ inl X Y + snd X Y ≫ inr X Y = 𝟙 _ := by
  apply prod_ext <;> simp

variable {X Y}

theorem prod_ext' {f g : X.prod Y ⟶ A}
    (h : inl X Y ≫ f = inl X Y ≫ g) (k : inr X Y ≫ f = inr X Y ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← prod_total]
  simp [h, k]

def desc (f : X ⟶ A) (g : Y ⟶ A) : X.prod Y ⟶ A :=
  fst X Y ≫ f + snd X Y ≫ g

theorem desc_apply (f : X ⟶ A) (g : Y ⟶ A) (x : (X.prod Y).obj U) :
    (desc f g).hom x = f.hom x.1 + g.hom x.2 := rfl

@[reassoc (attr := simp)] theorem inl_desc (f : X ⟶ A) (g : Y ⟶ A) :
    inl X Y ≫ desc f g = f := by simp [desc]

@[reassoc (attr := simp)] theorem inr_desc (f : X ⟶ A) (g : Y ⟶ A) :
    inr X Y ≫ desc f g = g := by simp [desc]

@[simp] theorem desc_eta (f : X.prod Y ⟶ A) :
    desc (inl X Y ≫ f) (inr X Y ≫ f) = f := prod_ext' (by simp) (by simp)
@[simp] theorem desc_id : desc (inl X Y) (inr X Y) = 𝟙 _ := prod_total _ _

variable {X' Y' X'' Y'' : Ban 𝕜 P}

@[reassoc] theorem lift_desc (f : A ⟶ X) (g : A ⟶ Y) (a : X ⟶ X') (b : Y ⟶ X') :
    lift f g ≫ desc a b = f ≫ a + g ≫ b := rfl

def prodMap (f : X ⟶ X') (g : Y ⟶ Y') : X.prod Y ⟶ X'.prod Y' :=
  lift (fst X Y ≫ f) (snd X Y ≫ g)

@[simp] theorem prodMap_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (prodMap f g).hom = RAb.prodMap f.hom g.hom := rfl

@[reassoc (attr := simp)] theorem prodMap_fst (f : X ⟶ X') (g : Y ⟶ Y') :
    prodMap f g ≫ fst _ _ = fst X Y ≫ f := rfl
@[reassoc (attr := simp)] theorem prodMap_snd (f : X ⟶ X') (g : Y ⟶ Y') :
    prodMap f g ≫ snd _ _ = snd X Y ≫ g := rfl

@[reassoc (attr := simp)] theorem inl_prodMap (f : X ⟶ X') (g : Y ⟶ Y') :
    inl X Y ≫ prodMap f g = f ≫ inl X' Y' := by apply prod_ext <;> simp
@[reassoc (attr := simp)] theorem inr_prodMap (f : X ⟶ X') (g : Y ⟶ Y') :
    inr X Y ≫ prodMap f g = g ≫ inr X' Y' := by apply prod_ext <;> simp

@[simp] theorem prodMap_id : prodMap (𝟙 X) (𝟙 Y) = 𝟙 _ := rfl

@[reassoc] theorem prodMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' := rfl

def prodIso (e : X ≅ X') (d : Y ≅ Y') : X.prod Y ≅ X'.prod Y' where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  hom_inv_id := by simp [← prodMap_comp]
  inv_hom_id := by simp [← prodMap_comp]

@[simp] theorem prodIso_hom (e : X ≅ X') (d : Y ≅ Y') :
    (prodIso e d).hom = prodMap e.hom d.hom := rfl
@[simp] theorem prodIso_inv (e : X ≅ X') (d : Y ≅ Y') :
    (prodIso e d).inv = prodMap e.inv d.inv := rfl

instance (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  inferInstanceAs (IsIso (prodIso (asIso f) (asIso g)).hom)

theorem inv_prodMap (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    inv (prodMap f g) = prodMap (inv f) (inv g) :=
  IsIso.Iso.inv_hom (prodIso (asIso f) (asIso g))

theorem prod_real : (X.prod Y).real = X.real.prod Y.real := rfl
theorem lift_real (f : A ⟶ X) (g : A ⟶ Y) : (lift f g).real = lift f.real g.real := rfl
theorem desc_real (f : X ⟶ A) (g : Y ⟶ A) : (desc f g).real = desc f.real g.real := rfl
theorem prodMap_real (f : X ⟶ X') (g : Y ⟶ Y') :
    (prodMap f g).real = prodMap f.real g.real := rfl
theorem fst_real : (fst X Y).real = fst X.real Y.real := rfl
theorem snd_real : (snd X Y).real = snd X.real Y.real := rfl
theorem inl_real : (inl X Y).real = inl X.real Y.real := rfl
theorem inr_real : (inr X Y).real = inr X.real Y.real := rfl

variable [P.Saturated]

@[simp] theorem ocost_fst : ocost (fst X Y) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact hx.1

@[simp] theorem ocost_inl : ocost (inl X Y) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact ⟨hx, Part.zero _⟩

theorem ocost_comp_fst_le (f : A ⟶ X.prod Y) (t : ℝ) :
    ocost (f ≫ fst X Y) t ≤ ocost f t := by
  simpa using ocost_comp f (fst X Y) t 0

theorem ocost_inl_comp_le (f : X.prod Y ⟶ A) (t : ℝ) :
    ocost (inl X Y ≫ f) t ≤ ocost f t := by
  simpa using ocost_comp (inl X Y) f 0 t

@[simp] theorem ocost_comp_inl (f : A ⟶ X) (t : ℝ) :
    ocost (f ≫ inl X Y) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp f (inl X Y) t 0
  · simpa using ocost_comp_fst_le (f ≫ inl X Y) t

@[simp] theorem ocost_fst_comp (f : X ⟶ A) (t : ℝ) :
    ocost (fst X Y ≫ f) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp (fst X Y) f 0 t
  · simpa using ocost_inl_comp_le (fst X Y ≫ f) t

@[simp] theorem ocost_snd : ocost (snd X Y) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact hx.2

@[simp] theorem ocost_inr : ocost (inr X Y) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact ⟨Part.zero _, hx⟩

theorem ocost_comp_snd_le (f : A ⟶ X.prod Y) (t : ℝ) :
    ocost (f ≫ snd X Y) t ≤ ocost f t := by
  simpa using ocost_comp f (snd X Y) t 0

theorem ocost_inr_comp_le (f : X.prod Y ⟶ A) (t : ℝ) :
    ocost (inr X Y ≫ f) t ≤ ocost f t := by
  simpa using ocost_comp (inr X Y) f 0 t

@[simp] theorem ocost_comp_inr (f : A ⟶ Y) (t : ℝ) :
    ocost (f ≫ inr X Y) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp f (inr X Y) t 0
  · simpa using ocost_comp_snd_le (f ≫ inr X Y) t

@[simp] theorem ocost_snd_comp (f : Y ⟶ A) (t : ℝ) :
    ocost (snd X Y ≫ f) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp (snd X Y) f 0 t
  · simpa using ocost_inr_comp_le (snd X Y ≫ f) t

@[simp] theorem ocost_lift_eq_zero {f : A ⟶ X} {g : A ⟶ Y} {t : ℝ} :
    ocost (lift f g) t = 0 ↔ ocost f t = 0 ∧ ocost g t = 0 := by
  simp [ocost_eq_zero_iff_forall, forall_and]

@[simp] theorem ocost_prodMap_eq_zero {f : X ⟶ X'} {g : Y ⟶ Y'} {t : ℝ} :
    ocost (prodMap f g) t = 0 ↔ ocost f t = 0 ∧ ocost g t = 0 := by
  simp [prodMap]

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
