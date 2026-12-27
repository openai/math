module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products

/-!
# Finite products in Ban

Explicit finite biproducts, with their sup ball gauges. Projections
and injections are contractions. See also `Prod` for explicit binary
products and `Bpi` for bounded products; `ProductCost` for cost estimates.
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

variable {I : Type} [Finite I] {U : P.C}

/-- Finite biproduct. -/
@[instance_reducible]
def pi (X : I → Ban 𝕜 P) : Ban 𝕜 P where
  obj := RAb.pi fun i => (X i).obj
  gauge := Banach.pi fun i => (X i).gauge

variable (X : I → Ban 𝕜 P)

@[simp] theorem pi_obj : (pi X).obj = RAb.pi (fun i => (X i).obj) := rfl

@[simp] theorem pi_ball (r : ℝ) (x : (pi X).obj U) :
    (pi X).ball r x ↔ ∀ i, (X i).ball r (x i) := Iff.rfl

@[simp] theorem pi_scalar (a : 𝕜) (x : (pi X).obj U) (i : I) :
    (pi X).scalar a x i = (X i).scalar a (x i) := rfl

def π (i : I) : pi X ⟶ X i := ⟨RAb.proj _ i, fun _ => rfl⟩

@[simp] theorem π_hom (i : I) : (π X i).hom = RAb.proj (fun i => (X i).obj) i := rfl

theorem π_apply (i : I) (x : (pi X).obj U) : (π X i).hom x = x i := rfl

variable {X} {A B : Ban 𝕜 P}

theorem pi_ext {f g : A ⟶ pi X}
    (h : ∀ i, f ≫ π X i = g ≫ π X i) : f = g :=
  hom_ext (RAb.pi_ext (fun i => congrArg Hom.hom (h i)))

def liftPi (f : ∀ i, A ⟶ X i) : A ⟶ pi X :=
  ⟨RAb.piLift (fun i => (f i).hom), fun a => RAb.pi_ext fun i => (f i).linear a⟩

@[simp] theorem liftPi_hom (f : ∀ i, A ⟶ X i) :
    (liftPi f).hom = RAb.piLift fun i => (f i).hom := rfl

@[reassoc (attr := simp)] theorem liftPi_π (f : ∀ i, A ⟶ X i) (i : I) :
    liftPi f ≫ π X i = f i := rfl

variable (X)

open Classical in
def ι (i : I) : X i ⟶ pi X :=
  liftPi fun j => if h : i = j then eqToHom (congrArg X h) else 0

@[reassoc] theorem ι_π [DecidableEq I] (i j : I) :
    ι X i ≫ π X j = if h : i = j then eqToHom (congrArg X h) else 0 := by
  by_cases h : i = j <;> simp [ι, h]

@[reassoc (attr := simp)] theorem ι_π_self (i : I) : ι X i ≫ π X i = 𝟙 _ := by
  classical exact by simp [ι_π]

@[reassoc (attr := simp)] theorem ι_π_ne {i j : I} (h : i ≠ j) :
    ι X i ≫ π X j = 0 := by
  classical exact by simp [ι_π, h]

@[simp] theorem ι_apply_self (i : I) (x : (X i).obj U) : (ι X i).hom x i = x :=
  congr_apply (congrArg Hom.hom (ι_π_self X i)) x

@[simp] theorem ι_apply_ne {i j : I} (h : i ≠ j) (x : (X i).obj U) :
    (ι X i).hom x j = 0 :=
  congr_apply (congrArg Hom.hom (ι_π_ne X h)) x

instance (i : I) : IsSplitMono (ι X i) := ⟨⟨π X i, ι_π_self _ _⟩⟩
instance (i : I) : IsSplitEpi (π X i) := ⟨⟨ι X i, ι_π_self _ _⟩⟩

@[instance_reducible]
def piBicone : Bicone X where
  pt := pi X
  π := π X
  ι := ι X
  ι_π i j := by split; subst j; simp; simp [*]

def piBilimit : (piBicone X).IsBilimit := by
  letI := Fintype.ofFinite I
  exact isBilimitOfIsLimit _ (Fan.IsLimit.mk _ (fun s => liftPi s.proj)
    (fun _ _ => rfl) (fun _ _ h => pi_ext h))

instance : HasFiniteBiproducts (Ban 𝕜 P) :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk ⟨_, piBilimit F⟩⟩⟩

theorem pi_total {I : Type} [Fintype I] (X : I → Ban 𝕜 P) :
    ∑ i, π X i ≫ ι X i = 𝟙 (pi X) :=
  IsBilimit.total (piBilimit X)

variable {X}

theorem pi_ext' {f g : pi X ⟶ A} (h : ∀ i, ι X i ≫ f = ι X i ≫ g) : f = g :=
  (piBilimit X).isColimit.hom_ext fun i => h i.as

def descPi (f : ∀ i, X i ⟶ A) : pi X ⟶ A :=
  (piBilimit X).isColimit.desc (Cofan.mk A f)

@[reassoc (attr := simp)] theorem ι_descPi (f : ∀ i, X i ⟶ A) (i : I) :
    ι X i ≫ descPi f = f i :=
  (piBilimit X).isColimit.fac _ ⟨i⟩

theorem descPi_eq_sum {I : Type} [Fintype I] {X : I → Ban 𝕜 P} (f : ∀ i, X i ⟶ A) :
    descPi f = ∑ i, π X i ≫ f i := by
  rw [← Category.id_comp (descPi f), ← pi_total]
  simp [Preadditive.sum_comp]

theorem liftPi_eq_sum {I : Type} [Fintype I] {X : I → Ban 𝕜 P} (f : ∀ i, A ⟶ X i) :
    liftPi f = ∑ i, f i ≫ ι X i := by
  rw [← Category.comp_id (liftPi f), ← pi_total]
  simp [Preadditive.comp_sum]

theorem descPi_apply {I : Type} [Fintype I] {X : I → Ban 𝕜 P} (f : ∀ i, X i ⟶ A)
    (x : (pi X).obj U) :
    (descPi f).hom x = ∑ i, (f i).hom (x i) := by
  rw [descPi_eq_sum, sum_hom, RAb.sum_apply]
  rfl

@[simp] theorem liftPi_π_all : liftPi (π X) = 𝟙 _ := rfl
@[simp] theorem liftPi_eta (f : A ⟶ pi X) : liftPi (fun i => f ≫ π X i) = f := rfl
@[simp] theorem descPi_ι_all : descPi (ι X) = 𝟙 _ := pi_ext' (by simp)
@[simp] theorem descPi_eta (f : pi X ⟶ A) :
    descPi (fun i => ι X i ≫ f) = f := pi_ext' (by simp)

variable {Y Z : I → Ban 𝕜 P}

def mapPi (f : ∀ i, X i ⟶ Y i) : pi X ⟶ pi Y :=
  liftPi fun i => π X i ≫ f i

@[simp] theorem mapPi_hom (f : ∀ i, X i ⟶ Y i) :
    (mapPi f).hom = RAb.piMap (fun i => (f i).hom) := rfl

@[reassoc (attr := simp)] theorem mapPi_π (f : ∀ i, X i ⟶ Y i) (i : I) :
    mapPi f ≫ π Y i = π X i ≫ f i := rfl

@[reassoc (attr := simp)] theorem ι_mapPi (f : ∀ i, X i ⟶ Y i) (i : I) :
    ι X i ≫ mapPi f = f i ≫ ι Y i := by
  apply pi_ext
  intro j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

@[simp] theorem mapPi_id : mapPi (fun i => 𝟙 (X i)) = 𝟙 _ := rfl

@[reassoc] theorem mapPi_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    mapPi (fun i => f i ≫ g i) = mapPi f ≫ mapPi g := rfl

@[simp] theorem mapPi_zero : mapPi (fun i => (0 : X i ⟶ Y i)) = 0 := rfl

theorem mapPi_add (f g : ∀ i, X i ⟶ Y i) :
    mapPi (fun i => f i + g i) = mapPi f + mapPi g := rfl

@[instance_reducible]
def isoPi (e : ∀ i, X i ≅ Y i) : pi X ≅ pi Y where
  hom := mapPi fun i => (e i).hom
  inv := mapPi fun i => (e i).inv
  hom_inv_id := by simp [← mapPi_comp]
  inv_hom_id := by simp [← mapPi_comp]

@[simp] theorem isoPi_hom (e : ∀ i, X i ≅ Y i) :
    (isoPi e).hom = mapPi fun i => (e i).hom := rfl
@[simp] theorem isoPi_inv (e : ∀ i, X i ≅ Y i) :
    (isoPi e).inv = mapPi fun i => (e i).inv := rfl

instance (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] : IsIso (mapPi f) :=
  inferInstanceAs (IsIso (isoPi fun i => asIso (f i)).hom)

theorem inv_mapPi (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] :
    inv (mapPi f) = mapPi fun i => inv (f i) :=
  IsIso.Iso.inv_hom (isoPi fun i => asIso (f i))

theorem pi_real (X : I → Ban 𝕜 P) : (pi X).real = pi (fun i => (X i).real) := rfl
theorem π_real (X : I → Ban 𝕜 P) (i : I) :
    (π X i).real = π (fun j => (X j).real) i := rfl
theorem liftPi_real (f : ∀ i, A ⟶ X i) :
    (liftPi f).real = liftPi (fun i => (f i).real) := rfl
theorem mapPi_real (f : ∀ i, X i ⟶ Y i) :
    (mapPi f).real = mapPi (fun i => (f i).real) := rfl

theorem ι_real (X : I → Ban 𝕜 P) (i : I) :
    (ι X i).real = ι (fun j => (X j).real) i := by
  let Y := (fun j => (X j).real)
  apply pi_ext (X := Y)
  intro j
  change (ι X i ≫ π X j).real = ι Y i ≫ π Y j
  by_cases h : i = j
  · subst j; simp only [ι_π_self, id_real]; rfl
  · simp only [ι_π_ne _ h, zero_real]

theorem descPi_real (f : ∀ i, X i ⟶ A) :
    (descPi f).real = descPi (fun i => (f i).real) := by
  apply pi_ext' (X := fun i => (X i).real)
  intro i
  erw [ι_descPi, ← ι_real, ← comp_real, ι_descPi]

theorem ι_ball (i : I) {r : ℝ} {x : (X i).obj U} (hx : (X i).ball r x) :
    (pi X).ball r ((ι X i).hom x) := by
  rw [pi_ball]
  intro j
  by_cases h : i = j
  · subst j; rwa [ι_apply_self]
  · rw [ι_apply_ne _ h]; exact Part.zero _

variable [P.Saturated]

@[simp] theorem ocost_π (X : I → Ban 𝕜 P) (i : I) : ocost (π X i) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact hx i

@[simp] theorem ocost_ι (X : I → Ban 𝕜 P) (i : I) : ocost (ι X i) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact ι_ball i hx

theorem ocost_comp_π_le (f : A ⟶ pi X) (i : I) (t : ℝ) :
    ocost (f ≫ π X i) t ≤ ocost f t := by
  simpa using ocost_comp f (π X i) t 0

theorem ocost_ι_comp_le (f : pi X ⟶ A) (i : I) (t : ℝ) :
    ocost (ι X i ≫ f) t ≤ ocost f t := by
  simpa using ocost_comp (ι X i) f 0 t

@[simp] theorem ocost_comp_ι (i : I) (f : A ⟶ X i) (t : ℝ) :
    ocost (f ≫ ι X i) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp f (ι X i) t 0
  · simpa using ocost_comp_π_le (f ≫ ι X i) i t

@[simp] theorem ocost_π_comp (i : I) (f : X i ⟶ A) (t : ℝ) :
    ocost (π X i ≫ f) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp (π X i) f 0 t
  · simpa using ocost_ι_comp_le (π X i ≫ f) i t

@[simp] theorem ocost_liftPi_eq_zero {f : ∀ i, A ⟶ X i} {t : ℝ} :
    ocost (liftPi f) t = 0 ↔ ∀ i, ocost (f i) t = 0 := by
  simp only [ocost_eq_zero_iff_forall, pi_ball]
  exact ⟨fun h i _ x hx => h x hx i, fun h _ x hx i => h i x hx⟩

@[simp] theorem ocost_mapPi_eq_zero {f : ∀ i, X i ⟶ Y i} {t : ℝ} :
    ocost (mapPi f) t = 0 ↔ ∀ i, ocost (f i) t = 0 := by
  simp [mapPi]

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
