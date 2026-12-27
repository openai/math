module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore
public import Mathlib.RingTheory.Localization.BaseChange

/-! Rational realization: Tate module with fractions on each cohomology group. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

variable (p : Nat.Primes) {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Rational Tate module. -/
abbrev Vrat (p : Nat.Primes) (A : Type) [AddCommGroup A] :=
  ℚ_[p] ⊗[ℤ_[p]] Tate p A

namespace Vrat

def incl (p : Nat.Primes) (A : Type) [AddCommGroup A] : Tate p A →ₗ[ℤ_[p]] Vrat p A :=
  TensorProduct.mk _ _ _ 1

/-- Functoriality, extended to fractions. -/
def map : (A →+ B) →+ Vrat p A →ₗ[ℚ_[p]] Vrat p B where
  toFun f := (Tate.map f).baseChange _
  map_zero' := LinearMap.baseChange_zero ..
  map_add' f g := (LinearMap.baseChange_add (A := ℚ_[p]) (Tate.map (p := p) f) (Tate.map g) : _)

@[simp] theorem map_tmul (f : A →+ B) (r : ℚ_[p]) (x : Tate p A) :
    map p f (r ⊗ₜ[ℤ_[p]] x) = r ⊗ₜ[ℤ_[p]] Tate.map f x :=
  LinearMap.baseChange_tmul (Tate.map f) r x

theorem map_incl (f : A →+ B) (x : Tate p A) :
    map p f (incl p A x) = incl p B (Tate.map f x) := map_tmul p f 1 x

@[simp] theorem map_id : map p (AddMonoidHom.id A) = LinearMap.id :=
  LinearMap.baseChange_id

theorem map_comp (f : B →+ C) (g : A →+ B) :
    map p (f.comp g) = map p f ∘ₗ map p g :=
  (LinearMap.baseChange_comp (A := ℚ_[p]) (Tate.map (p := p) g) (Tate.map f) : _)

theorem map_map (f : B →+ C) (g : A →+ B) (x) :
    map p f (map p g x) = map p (f.comp g) x := by rw [map_comp]; rfl

open scoped nonZeroDivisors

instance : IsLocalizedModule (nonZeroDivisors ℤ_[p]) (incl p A) := by
  unfold incl
  infer_instance

theorem incl_injective : Injective (incl p A) := by
  intro x y h
  obtain ⟨s, e⟩ := IsLocalizedModule.exists_of_eq (S := (ℤ_[p])⁰) h
  exact smul_right_injective _ (nonZeroDivisors.coe_ne_zero s) e

theorem exists_incl (x : Vrat p A) :
    ∃ (r : ℚ_[p]) (y : Tate p A), r ≠ 0 ∧ r • incl p A y = x := by
  obtain ⟨⟨y, s⟩, h⟩ := IsLocalizedModule.surj (ℤ_[p])⁰ (incl p A) x
  have hs : algebraMap ℤ_[p] ℚ_[p] s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero s)
  refine ⟨_, y, inv_ne_zero hs, (inv_smul_eq_iff₀ hs).mpr ?_⟩
  rw [IsScalarTower.algebraMap_smul]
  exact h.symm

/-- `Vrat` preserves jointly injective families. -/
theorem joint {ι : Type} {B : ι → Type} [∀ i, AddCommGroup (B i)]
    (f : ∀ i, A →+ B i) (hf : ∀ x, (∀ i, f i x = 0) → x = 0)
    (x) (h : ∀ i, map p (f i) x = 0) : x = 0 := by
  obtain ⟨r, y, hr, rfl⟩ := exists_incl p x
  have hi (i) := (map_eq_zero_iff _ (incl_injective p)).mp (show
      incl p _ (Tate.map (f i) y) = 0 from by simpa [hr, map_incl] using h i)
  have : y = 0 := Tate.ext fun n => hf _ fun i => DFunLike.congr_fun (hi i) n
  simp [this]

theorem map_injective (f : A →+ B) (hf : Injective f) : Injective (map p f) :=
  (injective_iff_map_eq_zero (map p f)).mpr fun _ h =>
    joint p (fun _ : Unit => f) (fun _ hx => (map_eq_zero_iff f hf).mp (hx ())) _ (fun _ => h)

end Vrat

end BSD.Moon

namespace BSD.Moon

open Plate

variable (p : Nat.Primes) (A : DG)

/-- Grading on `Vrat`, possibly infinite support. -/
def Vweak : DG.Weak (Vrat p A) where
  d := 0
  part i := (Vrat.map p (A.part i)).toAddMonoidHom
  d_d _ := rfl
  part_d _ _ := map_zero _
  part_part i j x := by
    change Vrat.map _ _ (Vrat.map p _ x) =
      if i = j then Vrat.map _ _ x else 0
    rw [Vrat.map_map]
    have := show (A.part i).comp (A.part j) = if i = j then A.part i else 0 from by
      split <;> ext <;> simp [*]
    rw [this]
    split
    · rfl
    simp
  part_ext {x y} e := sub_eq_zero.mp (Vrat.joint p A.part
    (fun a h => DG.part_ext fun i => (h i).trans (map_zero _).symm) _
    (fun i => (map_sub _ _ _).trans (sub_eq_zero.mpr (e i))))

instance : (Vweak p A).Linear ℚ_[p] :=
  ⟨fun _ _ => (smul_zero _).symm, fun i => map_smul (Vrat.map p (A.part i))⟩

/-- Abstract out the carrier to keep definitional equality light. -/
structure Vmodel where
  D : DG
  [module_ : Module ℚ_[p] D]
  [linear : D.Linear ℚ_[p]]
  d (x) : D.d x = 0
  val : D →ₗ[ℚ_[p]] Vrat p A
  val_part (i x) : val (D.part i x) = Vrat.map p (A.part i) (val x)
  injective : Injective val
  range (y) : y ∈ Set.range val ↔ (Vweak p A).Small y

theorem has_model : Nonempty (Vmodel p A) :=
  ⟨{ D := (Vweak p A).trim
     d := fun _ => rfl
     val := { toFun := (Vweak p A).incl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
     val_part := fun _ _ => rfl
     injective := (Vweak p A).incl_injective
     range := fun y => ⟨by rintro ⟨x,rfl⟩; exact (Vweak p A).small_incl x, fun h => ⟨⟨y,h⟩,rfl⟩⟩ }⟩

def vpick := (has_model p A).some

/-- Graded rational Tate module (finite-support part of `Vrat`).
Zero differential. -/
def Vdg : DG := (vpick p A).D

namespace Vdg

instance : Module ℚ_[p] (Vdg p A) := (vpick p A).module_

instance : (Vdg p A).Linear ℚ_[p] := (vpick p A).linear

def val : Vdg p A →ₗ[ℚ_[p]] Vrat p A := (vpick p A).val

theorem val_injective : Injective (val p A) := (vpick p A).injective

@[simp] theorem val_part (i) (x) :
    val p A ((Vdg p A).part i x) = Vrat.map p (A.part i) (val p A x) := (vpick p A).val_part ..

@[simp] theorem d (x) : (Vdg p A).d x = 0 := (vpick p A).d x

theorem deg_iff (i x) :
    (Vdg p A).Deg i x ↔ Vrat.map p (A.part i) (val p A x) = val p A x := by
  rw [← val_part, (val_injective p A).eq_iff]
  rfl

theorem range_val (y) : y ∈ Set.range (val p A) ↔ (Vweak p A).Small y :=
  (vpick p A).range _

theorem range_of_deg (i) (y) (h : Vrat.map p (A.part i) y = y) :
    y ∈ Set.range (val p A) := (range_val ..).mpr ((Vweak p A).small_of_deg i h)

theorem val_bijective (hl : A.BddBelow) (hu : A.BddAbove) :
    Bijective (val p A) := by
  refine ⟨val_injective p A, fun y => (range_val ..).mpr ?_⟩
  obtain ⟨l,hl⟩ := hl
  obtain ⟨u,hu⟩ := hu
  refine ⟨Finset.Icc l u, fun i hi => ?_⟩
  rw [Finset.mem_Icc] at hi
  have : A.Vanishes i := (show i < l ∨ u < i by omega).elim (fun h => hl h) (fun h => hu h)
  change Vrat.map p (A.part i) y = 0
  rw [show A.part i = 0 by ext; exact this.part _, map_zero, LinearMap.zero_apply]

section Slice

variable (i : ℤ)

def sf : (Vdg p A).slice i →ₗ[ℚ_[p]] Vrat p (A.slice i) :=
  Vrat.map p (A.sliceProj i) ∘ₗ val p A ∘ₗ ((Vdg p A).sliceSubmodule ℚ_[p] i).subtype

theorem val_sf (x) :
    Vrat.map p (A.slice i).subtype (sf p A i x) = val p A x := by
  change Vrat.map _ _ (Vrat.map p (A.sliceProj i) (val p A x)) = _
  rw [Vrat.map_map]
  exact (deg_iff ..).mp x.prop

theorem sf_bij : Bijective (sf p A i) := by
  constructor
  · intro x y h
    apply Subtype.ext; apply val_injective p A
    rw [← val_sf, h, val_sf]
  intro y
  have hy : Vrat.map p (A.part i) (Vrat.map p (A.slice i).subtype y)
      = Vrat.map p (A.slice i).subtype y := by
    rw [Vrat.map_map]
    congr 2
    exact DFunLike.ext _ _ fun x => x.prop
  obtain ⟨x,hx⟩ := range_of_deg _ _ _ _ hy
  have dx := (deg_iff p A i x).mpr (by rw [hx, hy])
  refine ⟨⟨x,dx⟩, Vrat.map_injective p (A.slice i).subtype Subtype.val_injective ?_⟩
  rw [val_sf]
  exact hx

/-- Slices are rational Tate modules. -/
def slice : (Vdg p A).slice i ≃ₗ[ℚ_[p]] Vrat p (A.slice i) :=
  LinearEquiv.ofBijective _ (sf_bij p A i)

theorem slice_apply (x) :
    slice p A i x = Vrat.map p (A.sliceProj i) (val p A x) := rfl

@[simp] theorem val_slice (x) :
    Vrat.map p (A.slice i).subtype (slice p A i x) = val p A x := val_sf p A i x

@[simp] theorem val_slice_symm (x) :
    val p A ((slice p A i).symm x) = Vrat.map p (A.slice i).subtype x := by
  rw [← val_slice, LinearEquiv.apply_symm_apply]

end Slice

theorem vanishes {i} (h : A.Vanishes i) : (Vdg p A).Vanishes i := by
  intro x hx
  apply val_injective p A
  rw [← (deg_iff ..).mp hx, show A.part i = 0 by ext; exact h.part _]
  simp

theorem ge {i} (h : A.GE i) : (Vdg p A).GE i :=
  fun _ hi => vanishes p A (h hi)

theorem le {i} (h : A.LE i) : (Vdg p A).LE i :=
  fun _ hi => vanishes p A (h hi)

theorem single {i} (h : A.Single i) : (Vdg p A).Single i := by
  intro x
  rw [deg_iff, show A.part i = AddMonoidHom.id _ by ext; exact h _, Vrat.map_id]
  rfl

theorem finite [Module.Finite ℚ_[p] (Vrat p A)] :
    Module.Finite ℚ_[p] (Vdg p A) := Module.Finite.of_injective _ (val_injective p A)

end Vdg

/-- Graded `ℚ_p` vector space of a stalk. -/
abbrev Box.V {X : Land} (p : Nat.Primes) (x : X.Pt) (A : Box X) : DG :=
  Vdg p (A.stalk x).H

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
