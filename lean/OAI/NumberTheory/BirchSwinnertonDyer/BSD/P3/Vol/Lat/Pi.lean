module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FormProd

/-!
# Finite products of lattices

API mirrors `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi` (many lemma statements/proofs adapted
directly). Archimedean arrows strictly as in `Ban.pi`.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} [P.Saturated]
variable {I : Type} [Finite I] {U : P.C}

theorem isLatticeMap_pi (X : I → Lat P) :
    IsLatticeMap (RAb.piMap (fun i => (X i).incl)) := by
  exact IsLatticeMap.pi _ (fun i => (X i).isLatticeMap)

/-- Finite biproduct. -/
@[instance_reducible]
def pi (X : I → Lat P) : Lat P where
  disc := RAb.pi fun i => (X i).disc
  arch := Ban.pi fun i => (X i).arch
  incl := RAb.piMap fun i => (X i).incl
  isLatticeMap := isLatticeMap_pi X

variable (X : I → Lat P)

@[simp] theorem pi_arch : (pi X).arch = Ban.pi (fun i => (X i).arch) := rfl
@[simp] theorem pi_disc : (pi X).disc = RAb.pi (fun i => (X i).disc) := rfl
theorem pi_incl : (pi X).incl = RAb.piMap (fun i => (X i).incl) := rfl

theorem pi_L (x : (pi X).arch.obj U) :
    (pi X).L x ↔ ∀ i, (X i).L (x i) := by
  simp only [mem_L_iff]
  exact ⟨by rintro ⟨y, rfl⟩ i; exact ⟨_, rfl⟩, fun h => ⟨_, funext (fun i => (h i).choose_spec)⟩⟩

def π (i : I) : pi X ⟶ X i :=
  ofDisc _ _ (Ban.π (fun i => (X i).arch) i) (RAb.proj (fun i => (X i).disc) i) rfl

@[simp] theorem π_arch (i : I) : (π X i).arch = Ban.π (fun i => (X i).arch) i := rfl

@[simp] theorem integral_π (i : I) : (π X i).Integral := integral_ofDisc ..

@[simp] theorem π_disc (i : I) :
    (π X i).disc (integral_π X i) = RAb.proj (fun i => (X i).disc) i := ofDisc_disc ..

theorem ι_le (i : I) :
    (X i).L ≤ (pi X).L.preimage (Ban.ι (fun i => (X i).arch) i).hom := by
  intro U x hx
  apply (pi_L ..).mpr
  intro j
  by_cases h : i = j
  · subst j; erw [Ban.ι_apply_self]; exact hx
  · erw [Ban.ι_apply_ne _ h]; exact Part.zero _

def ι (i : I) : X i ⟶ pi X :=
  ⟨_, rational_of_le (ι_le X i)⟩

@[simp] theorem ι_arch (i : I) : (ι X i).arch = Ban.ι (fun i => (X i).arch) i := rfl

@[simp] theorem integral_ι (i : I) : (ι X i).Integral :=
  (ι X i).integral_iff_le.mpr (ι_le X i)

@[reassoc (attr := simp)] theorem ι_π_self (i : I) : ι X i ≫ π X i = 𝟙 _ :=
  hom_ext (Ban.ι_π_self _ _)

@[reassoc (attr := simp)] theorem ι_π_ne {i j : I} (h : i ≠ j) :
    ι X i ≫ π X j = 0 := hom_ext (Ban.ι_π_ne _ h)

@[reassoc] theorem ι_π [DecidableEq I] (i j : I) :
    ι X i ≫ π X j = if h : i = j then eqToHom (congrArg X h) else 0 := by
  by_cases h : i = j
  · subst j; simp
  · simp [h]

variable {X} {A B : Lat P}

theorem pi_ext {f g : A ⟶ pi X} (h : ∀ i, f ≫ π X i = g ≫ π X i) : f = g :=
  hom_ext (Ban.pi_ext (fun i => congrArg Hom.arch (h i)))

def liftPi (f : ∀ i, A ⟶ X i) : A ⟶ pi X :=
  ⟨Ban.liftPi (fun i => (f i).arch), by
    let := Fintype.ofFinite I
    erw [Ban.liftPi_eq_sum, ← sum_arch _ (fun i => f i ≫ ι X i)]
    exact Hom.rational _⟩

def descPi (f : ∀ i, X i ⟶ A) : pi X ⟶ A :=
  ⟨Ban.descPi (fun i => (f i).arch), by
    let := Fintype.ofFinite I
    erw [Ban.descPi_eq_sum, ← sum_arch _ (fun i => π X i ≫ f i)]
    exact Hom.rational _⟩

@[simp] theorem liftPi_arch (f : ∀ i, A ⟶ X i) :
    (liftPi f).arch = Ban.liftPi fun i => (f i).arch := rfl

@[simp] theorem descPi_arch (f : ∀ i, X i ⟶ A) :
    (descPi f).arch = Ban.descPi fun i => (f i).arch := rfl

@[reassoc (attr := simp)] theorem liftPi_π (f : ∀ i, A ⟶ X i) (i : I) :
    liftPi f ≫ π X i = f i := rfl

variable (X)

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

instance : HasFiniteBiproducts (Lat P) :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk ⟨_, piBilimit F⟩⟩⟩

theorem pi_total {I : Type} [Fintype I] (X : I → Lat P) :
    ∑ i, π X i ≫ ι X i = 𝟙 (pi X) :=
  IsBilimit.total (piBilimit X)

variable {X}

theorem pi_ext' {f g : pi X ⟶ A} (h : ∀ i, ι X i ≫ f = ι X i ≫ g) : f = g :=
  (piBilimit X).isColimit.hom_ext fun i => h i.as

@[reassoc (attr := simp)] theorem ι_descPi (f : ∀ i, X i ⟶ A) (i : I) :
    ι X i ≫ descPi f = f i :=
  hom_ext (Ban.ι_descPi _ _)

theorem descPi_eq_sum {I : Type} [Fintype I] {X : I → Lat P} (f : ∀ i, X i ⟶ A) :
    descPi f = ∑ i, π X i ≫ f i := by
  rw [← Category.id_comp (descPi f), ← pi_total]
  simp [Preadditive.sum_comp]

theorem liftPi_eq_sum {I : Type} [Fintype I] {X : I → Lat P} (f : ∀ i, A ⟶ X i) :
    liftPi f = ∑ i, f i ≫ ι X i := by
  rw [← Category.comp_id (liftPi f), ← pi_total]
  simp [Preadditive.comp_sum]

@[simp] theorem liftPi_π_all : liftPi (π X) = 𝟙 _ := rfl
@[simp] theorem liftPi_eta (f : A ⟶ pi X) : liftPi (fun i => f ≫ π X i) = f := rfl
@[simp] theorem descPi_ι_all : descPi (ι X) = 𝟙 _ := pi_ext' (by simp)
@[simp] theorem descPi_eta (f : pi X ⟶ A) :
    descPi (fun i => ι X i ≫ f) = f := pi_ext' (by simp)

variable {Y Z : I → Lat P}

def mapPi (f : ∀ i, X i ⟶ Y i) : pi X ⟶ pi Y :=
  liftPi fun i => π X i ≫ f i

@[simp] theorem mapPi_arch (f : ∀ i, X i ⟶ Y i) :
    (mapPi f).arch = Ban.mapPi fun i => (f i).arch := rfl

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

/-! ### Integrality -/

theorem integral_pi_iff (f : A ⟶ pi X) :
    f.Integral ↔ ∀ i, (f ≫ π X i).Integral := by
  let := Fintype.ofFinite I
  refine ⟨fun hf i => hf.comp (integral_π ..), fun h => ?_⟩
  rw [← liftPi_eta f, liftPi_eq_sum]
  exact integral_sum fun i _ => (h i).comp (integral_ι ..)

theorem integral_pi_iff' (f : pi X ⟶ A) :
    f.Integral ↔ ∀ i, (ι X i ≫ f).Integral := by
  let := Fintype.ofFinite I
  refine ⟨fun hf i => (integral_ι ..).comp hf, fun h => ?_⟩
  rw [← descPi_eta f, descPi_eq_sum]
  exact integral_sum fun i _ => (integral_π ..).comp (h i)

@[simp] theorem integral_liftPi (f : ∀ i, A ⟶ X i) :
    (liftPi f).Integral ↔ ∀ i, (f i).Integral :=
  integral_pi_iff _

@[simp] theorem integral_descPi (f : ∀ i, X i ⟶ A) :
    (descPi f).Integral ↔ ∀ i, (f i).Integral := by
  rw [integral_pi_iff']; simp

@[simp] theorem integral_mapPi (f : ∀ i, X i ⟶ Y i) :
    (mapPi f).Integral ↔ ∀ i, (f i).Integral := by
  rw [integral_pi_iff]
  simp only [mapPi_π]
  exact ⟨fun h i => by simpa using (integral_ι X i).comp (h i),
    fun h i => (integral_π ..).comp (h i)⟩

omit [P.Saturated] in
theorem disc_comp_of_eq {C : Lat P} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}
    (hf : f.Integral) (hg : g.Integral) (hk : k.Integral) (h : f ≫ g = k) :
    f.disc hf ≫ g.disc hg = k.disc hk := by
  subst k; exact (comp_disc hf hg).symm

theorem liftPi_disc (f : ∀ i, A ⟶ X i) (hf : ∀ i, (f i).Integral) :
    (liftPi f).disc ((integral_liftPi f).mpr hf) =
      RAb.piLift fun i => (f i).disc (hf i) := by
  refine RAb.pi_ext fun i => ?_
  erw [RAb.piLift_proj, ← π_disc]
  exact disc_comp_of_eq _ _ _ (liftPi_π ..)

theorem mapPi_disc (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, (f i).Integral) :
    (mapPi f).disc ((integral_mapPi f).mpr hf) =
      RAb.piMap fun i => (f i).disc (hf i) := by
  refine (liftPi_disc _ (fun i => (integral_π ..).comp (hf i))).trans ?_
  apply congrArg RAb.piLift
  funext i
  rw [comp_disc (integral_π ..) (hf i), π_disc]

@[simp] theorem ι_disc_apply_self (i : I) (x : (X i).disc U) :
    (ι X i).disc (integral_ι ..) x i = x := by
  have h := disc_comp_of_eq (integral_ι ..) (integral_π ..) (integral_id _) (ι_π_self X i)
  rw [π_disc, id_disc] at h
  exact congr_apply h x

@[simp] theorem ι_disc_apply_ne {i j : I} (h : i ≠ j) (x : (X i).disc U) :
    (ι X i).disc (integral_ι ..) x j = 0 := by
  have e := disc_comp_of_eq (integral_ι ..) (integral_π ..) (integral_zero ..) (ι_π_ne X h)
  rw [π_disc, zero_disc] at e
  exact congr_apply e x

theorem descPi_disc {I : Type} [Fintype I] {X : I → Lat P}
    (f : ∀ i, X i ⟶ A) (hf : ∀ i, (f i).Integral) :
    (descPi f).disc ((integral_descPi f).mpr hf) =
      ∑ i, RAb.proj (fun i => (X i).disc) i ≫ (f i).disc (hf i) := by
  apply Hom.disc_eq
  rw [descPi_eq_sum, sum_arch, Ban.sum_hom, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← π_disc, ← comp_disc, Hom.disc_incl]

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
