module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pin
public import Mathlib.RepresentationTheory.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseGalois
import OAI.NumberTheory.BirchSwinnertonDyer.ModuleTop

/-! Galois representations on extracted fibers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

variable {p : Nat.Primes}

theorem Vrat.probe {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {T : Type*} [TopologicalSpace T] (hb : Cofin p B)
    (f : T → A →+ B) (hf : ∀ a, IsLocallyConstant (fun t => f t a))
    (x : Vrat p A) (e : Vrat p B →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun t => e (map p (f t) x)) := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := hb.finite
  have := IsModuleTopology.of_compact ℤ_[p] (Tate p B)
  have : ContinuousSMul ℤ_[p] ℚ_[p] :=
    ⟨((show Continuous ((↑) : ℤ_[p] → ℚ_[p]) from continuous_subtype_val).comp
      continuous_fst).mul continuous_snd⟩
  have h := IsModuleTopology.continuous_of_linearMap ((e.restrictScalars ℤ_[p]).comp (incl p B))
  obtain ⟨r,x,-,rfl⟩ := exists_incl p x
  simp only [map_smul, map_incl]
  have f' : Continuous (fun t => Tate.map (f t) x) :=
    Tate.continuous_iff.mpr fun _ => (hf _).continuous
  exact (continuous_const (y := r)).smul (h.comp f')

theorem Vdg.probe {A B : DG}
    {T : Type*} [TopologicalSpace T] (hb : Cofin p B)
    (f : T → A.iHom B) (hf : ∀ a, IsLocallyConstant (fun t => f t a))
    (x : Vdg p A) (e : Vdg p B →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun t => e (map p (f t) x)) := by
  let v := LinearEquiv.ofBijective _ hb.val_bijective
  have h := Vrat.probe hb (fun t => f t) hf (val p A x) (e.comp v.symm.toLinearMap)
  refine h.congr (fun t => congrArg e ?_)
  exact v.symm_apply_eq.mpr (val_map p (f t) x).symm

namespace Box

open CategoryTheory

variable {X Y : Land} {x y : X.Pt} (p)

/-- Stalk transport on the rational realization. -/
def vfly (t : Jet x y) (A : Box X) : V p x A →ₗ[ℚ_[p]] V p y A :=
  Vdg.mh p (A.fly t).H

theorem vfly_graded (t : Jet x y) (A : Box X) :
    DG.Graded _ _ (vfly p t A) := Vdg.mh_graded ..

@[simp] theorem val_vfly (t : Jet x y) (A : Box X) (a) :
    Vdg.val p _ (vfly p t A a) =
      Vrat.map p (A.fly t).H.toAddMonoidHom (Vdg.val p _ a) := Vdg.val_mh ..

theorem vfly_map (t : Jet x y) (f : X ⟶ Y) (A : Box Y) :
    vfly p (t.map f) A = vfly p t (pull f A) := by
  rw [vfly,vfly,fly_map]

@[simp] theorem vfly_refl (x : X.Pt) (A : Box X) :
    vfly p (.refl x) A = LinearMap.id := by
  simp [vfly, fly_refl]

theorem Lisse.vfly_bijective {A : Box X} (h : Lisse A) (t : Jet x y) :
    Bijective (vfly p t A) := Vdg.mh_bijective _ _ (h t)

/-- Convenient point in each field. -/
abbrev pt (k : Type) [Field k] [Countable k] : (spec k).Pt :=
  (Pin.std k).pt

variable {k L : Type} [Field k] [Countable k] [Field L] [Countable L]
variable (s t u : Pin k) (A : Box (spec k))

theorem vfly_pin_comp (σ τ : Gabs k) :
    (vfly p (t.jet u σ) A) ∘ₗ (vfly p (s.jet t τ) A) =
      vfly p (s.jet u (σ * τ)) A := by
  rw [vfly,vfly,vfly,← Vdg.mh_comp,← DG.Hom.H_comp,fly_pin_comp]

@[simp] theorem vfly_pin_one :
    vfly p (s.jet s 1) A = LinearMap.id := by
  simp [vfly, fly_pin_one]

theorem vfly_pin_bijective (σ : Gabs k) :
    Bijective (vfly p (s.jet t σ) A) :=
  Vdg.mh_bijective _ _ ((A.fly _).qi_of_bijective (bijective_fly_pin ..))

/-- Action of the absolute Galois group. -/
def vgal : Representation ℚ_[p] (Gabs k) (V p s.pt A) where
  toFun σ := vfly p (s.jet s σ) A
  map_one' := vfly_pin_one ..
  map_mul' _ _ := (vfly_pin_comp ..).symm

theorem vgal_apply (σ : Gabs k) :
    vgal p s A σ = vfly p (s.jet s σ) A := rfl

theorem vgal_graded (σ : Gabs k) : DG.Graded _ _ (vgal p s A σ) := vfly_graded ..

@[simp] theorem val_vgal (σ : Gabs k) (a) :
    Vdg.val p _ (vgal p s A σ a) =
      Vrat.map p (A.gal s σ).H.toAddMonoidHom (Vdg.val p _ a) := val_vfly ..

theorem vgal_pin (σ : Gabs k) (a) :
    vgal p t A σ (vfly p (s.jet t 1) A a) =
      vfly p (s.jet t 1) A (vgal p s A σ a) := by
  simp only [vgal_apply, ← LinearMap.comp_apply, vfly_pin_comp, one_mul, mul_one]

theorem vgal_pull (f : spec L ⟶ spec k)
    (j : AlgebraicClosure k →+* AlgebraicClosure L)
    (h : j.comp (algebraMap _ _) = (algebraMap _ _).comp f.ring)
    (s : Pin L) (σ : Gabs k) (τ : Gabs L)
    (e : ∀ x, τ (j x) = j (σ x)) :
    vgal p s (pull f A) τ = vgal p (s.map f j h) A σ := by
  rw [vgal_apply,vgal_apply,vfly,vfly,fly_pin_pull A f j h _ _ σ τ e]

/-- The action in a single degree. -/
def vgalN (i : ℤ) : Representation ℚ_[p] (Gabs k) ((V p s.pt A).slice i) where
  toFun σ := (vgal_graded p s A σ).slice i
  map_one' := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    rw [DG.Graded.coe_slice,map_one]; rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    simp

@[simp] theorem coe_vgalN (i : ℤ) (σ : Gabs k) (a) :
    (vgalN p s A i σ a : V p s.pt A) = vgal p s A σ a := rfl

theorem slice_vgal (i : ℤ) (σ : Gabs k) (a) :
    Vdg.slice p _ i (vgalN p s A i σ a) =
      Vrat.map p ((A.gal s σ).H.slice i) (Vdg.slice p _ i a) :=
  Vdg.slice_mh p (A.gal s σ).H i a

theorem gal_H_lc (x) : IsLocallyConstant (fun σ => (A.gal s σ).H x) := by
  induction x using DG.H_induction with
  | cl x hx =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (A.gal_lc s x) σ] with τ e
    rw [DG.Hom.H_cl,DG.Hom.H_cl]
    exact DG.cl_congr e

/-- Matrix coefficients are continuous. -/
theorem vgal_probe (h : Cofin p (A.stalk s.pt).H) (x)
    (e : V p s.pt A →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun σ => e (vgal p s A σ x)) :=
  Vdg.probe h (fun σ => DG.iHom.ofHom (A.gal s σ).H) (gal_H_lc s A) x e

theorem vgalN_probe (i) (h : Cofin p (A.stalk s.pt).H) (x)
    (e : (V p s.pt A).slice i →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun σ => e (vgalN p s A i σ x)) :=
  (vgal_probe p s A h x (e.comp ((V p s.pt A).sliceProjLinear ℚ_[p] i))).congr
    fun σ => congrArg e (Subtype.ext (vgalN p s A i σ x).prop)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
