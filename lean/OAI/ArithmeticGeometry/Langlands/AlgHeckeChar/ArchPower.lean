module

public import OAI.ArithmeticGeometry.Langlands.AlgHeckeChar.AlgHecke
public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Oriented
import Mathlib.Analysis.Complex.Convex
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-!
# Archimedean type of algebraic Hecke characters
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.AlgHeckeChar

open NumberTheory.Langlands

open NumberField Topology Filter Classical
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] (v : InfinitePlace F)

variable (k : (F →+* ℂ) → ℤ)

/-- The v-component of the archimedean correction. -/
def archComponent : v.Compˣ →ₜ* ℂˣ :=
  let f : v.Compˣ →ₜ* ℂˣ :=
    ⟨Units.map (archEmb v.Comp), Continuous.units_map _ (continuous_archEmb _)⟩
  let g : ℂˣ →ₜ* ℂˣ := ⟨Units.map (starRingEnd ℂ), Continuous.units_map _ continuous_star⟩
  f ^ k v.oriented * (g.comp f) ^
    (if v.IsReal then (0:ℤ) else k (ComplexEmbedding.conjugate v.oriented))

lemma archComponent_val (z : v.Compˣ) :
    (archComponent v k z : ℂ) = archEmb v.Comp z ^ k v.oriented *
      conj (archEmb v.Comp z) ^ (if v.IsReal then (0:ℤ) else k (ComplexEmbedding.conjugate v.oriented)) := by
  simp only [archComponent, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.zpow_apply,
    Units.val_mul, Units.val_zpow_eq_zpow_val]
  rfl

lemma cm_prod_apply {M E ι : Type} [Monoid M] [TopologicalSpace M] [CommMonoid E]
    [TopologicalSpace E] [ContinuousMul E] (s : Finset ι) (f : ι → M →ₜ* E) (x : M) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x :=
  map_prod (⟨⟨fun u => u x, rfl⟩, fun _ _ => rfl⟩ : (M →ₜ* E) →* E) f s

/-- The archimedean correction. -/
def archPower : Idele F →ₜ* ℂˣ :=
  ∏ v : InfinitePlace F, (archComponent v k).comp (Idele.eval v.toPlace)

lemma archPower_apply (x : Idele F) :
    archPower k x = ∏ v : InfinitePlace F, archComponent v k (x v.toPlace) := by
  simp [archPower, cm_prod_apply]

lemma archPower_inf (z : v.Compˣ) :
    archPower k (Idele.single v.toPlace z) = archComponent v k z := by
  rw [archPower_apply, Fintype.prod_eq_single v]
  · rw [Idele.single_same]
  · intro w h
    rw [Idele.single_of_ne (Place.infinite_inj.not.mpr h), map_one]

lemma archPower_fin (w : FinPlace F) (z : w.Compˣ) :
    archPower k (Idele.single w.toPlace z) = 1 := by
  rw [archPower_apply]
  exact Finset.prod_eq_one fun _ _ => by rw [Idele.single_of_ne, map_one]; exact nofun

lemma archPower_principal (x : Fˣ) :
    archPower k (Idele.principal F x) = labelPower k x := by
  ext
  rw [archPower_apply, Units.coe_prod, labelPower_val,
    InfinitePlace.prod_oriented (fun τ => τ x.val ^ k τ)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [archComponent_val, Idele.principal_apply_val]
  split
  · rw [zpow_zero]
    rfl
  · rfl

open LocalWeil

lemma archComponent_axis (z : ℂˣ) :
    (archComponent v k (classGeom _ (ofComplex v.Comp z)) : ℂ) =
      z.val ^ k v.oriented * conj z.val ^ k (ComplexEmbedding.conjugate v.oriented) := by
  rw [archComponent_val]
  by_cases h : v.IsReal
  · rw [archEmb_classGeom_real, ite_eq_left h, zpow_zero, mul_one, v.oriented_conj.mpr h,
      Complex.normSq_eq_conj_mul_self, mul_comm (conj _), mul_zpow]
    rw [v.absDegree_comp, InfinitePlace.mult, ite_eq_left h]
  rw [archEmb_classGeom_complex, ite_eq_right h]
  rw [v.absDegree_comp, InfinitePlace.mult, ite_eq_right h]

variable (χ : AlgHeckeChar F ℂ)

/-- Associated complex Hecke character. -/
def hecke : HeckeChar F :=
  χ.correct (archPower χ.label) (archPower_principal χ.label)

lemma hecke_fin (w : FinPlace F) (z : w.Compˣ) :
    χ.hecke.localComponent w.toPlace z = χ.φ (Idele.single w.toPlace z) := by
  rw [hecke, HeckeChar.localComponent_apply, ← IdeleClass.mk_single, correct_mk, archPower_fin,
    mul_one]

lemma φ_axis (f : ℂˣ →ₜ* Idele F) (z : ℂˣ) : χ.φ (f z) = 1 := by
  let H := (χ.φ.comp f.toMonoidHom).ker
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa using f.continuous.tendsto 1
  have ho := H.isOpen_of_mem_nhds (g := 1) (ht.eventually χ.smooth)
  have hc : IsClopen (H : Set ℂˣ) := ⟨H.isClosed_of_isOpen ho, ho⟩
  exact (hc.eq_univ ⟨1, H.one_mem⟩).ge (Set.mem_univ z)


lemma hecke_axis (z : ℂˣ) :
    (χ.hecke.localComponent v.toPlace (classGeom _ (ofComplex v.Comp z)) : ℂ) =
      z.val ^ χ.label v.oriented * conj z.val ^ χ.label (ComplexEmbedding.conjugate v.oriented) := by
  rw [hecke, HeckeChar.localComponent_apply, ← IdeleClass.mk_single, correct_mk, archPower_inf,
    ← archComponent_axis]
  have h : χ.φ (Idele.single v.toPlace (classGeom _ (ofComplex v.Comp z))) = 1 :=
    χ.φ_axis ((Idele.single v.toPlace).comp ((classGeom _).comp (ofComplex v.Comp))) z
  rw [h, one_mul]

lemma hecke_j (h : v.IsReal) :
    (χ.hecke.localComponent v.toPlace (classGeom _ (j v.Comp)) : ℂ) =
      (χ.φ (Idele.single v.toPlace (classGeom _ (j v.Comp))) : ℂ) *
        (-1) ^ χ.label v.oriented := by
  rw [hecke, HeckeChar.localComponent_apply, ← IdeleClass.mk_single, correct_mk, archPower_inf,
    Units.val_mul, archComponent_val, ite_eq_left h, zpow_zero, mul_one, classGeom_j]
  · simp
  rw [v.absDegree_comp, InfinitePlace.mult, ite_eq_left h]

end OAI.ArithmeticGeometry.Langlands.AlgHeckeChar
