module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Cohomology classes in complexes of modules

Convenience API for `CochainComplex (ModuleCat R) ℤ`.
-/

@[expose] public section
noncomputable section
universe u v

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)

/-- The cycle defined by a representative. -/
def cyc (x : K.X i) (hx : K.d i (i+1) x = 0) : K.cycles i :=
  cyclesMk K x _ (by simp) hx

@[simp] lemma iCycles_cyc (x : K.X i) (hx : K.d i (i+1) x = 0) :
    K.iCycles i (K.cyc i x hx) = x :=
  i_cyclesMk K x _ (by simp) hx

/-- The cohomology class defined by a representative. -/
def cls (x : K.X i) (hx : K.d i (i+1) x = 0) : K.homology i :=
  K.homologyπ i (K.cyc i x hx)

lemma iCycles_injective : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

lemma d_iCycles_zero (x : K.cycles i) : K.d i (i+1) (K.iCycles i x) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) x

@[simp] lemma cyc_iCycles (x : K.cycles i) :
    K.cyc i (K.iCycles i x) (K.d_iCycles_zero i x) = x :=
  K.iCycles_injective i (K.iCycles_cyc ..)

@[simp] lemma cls_iCycles (x : K.cycles i) :
    K.cls i (K.iCycles i x) (K.d_iCycles_zero i x) = K.homologyπ i x := by
  rw [cls, cyc_iCycles]

lemma exists_cls (c : K.homology i) : ∃ x hx, K.cls i x hx = c := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance c
  exact ⟨_, _, K.cls_iCycles i x⟩

lemma cls_congr {x y : K.X i} {hx hy} (h : x = y) :
    K.cls i x hx = K.cls i y hy := by cases h; rfl

lemma d_d_apply (j k : ℤ) (x : K.X i) : K.d j k (K.d i j x) = 0 :=
  ConcreteCategory.congr_hom (K.d_comp_d i j k) x

lemma cyc_d (j : ℤ) (y : K.X j) :
    K.cyc i (K.d j i y) (K.d_d_apply ..) = K.toCycles j i y := by
  apply K.iCycles_injective i
  rw [iCycles_cyc, ← ModuleCat.comp_apply, toCycles_i]

@[simp] lemma cls_d (j : ℤ) (y : K.X j) :
    K.cls i (K.d j i y) (K.d_d_apply ..) = 0 := by
  rw [cls, cyc_d]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ j i) y

lemma cls_eq_zero_iff' (j : ℤ) (h : j + 1 = i) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    K.cls i x hx = 0 ↔ ∃ y : K.X j, K.d j i y = x := by
  constructor
  · intro H
    let S := ShortComplex.mk (K.toCycles j i) (K.homologyπ i) (K.toCycles_comp_homologyπ j i)
    have hS : S.Exact :=
      S.exact_of_g_is_cokernel (K.homologyIsCokernel j i (by simpa [sub_eq_iff_eq_add] using h.symm))
    obtain ⟨y, hy⟩ := S.moduleCat_exact_iff.mp hS (K.cyc i x hx) H
    refine ⟨y, ?_⟩
    change K.toCycles j i y = _ at hy
    rw [← K.toCycles_i j i, ModuleCat.comp_apply, hy, iCycles_cyc]
  · rintro ⟨y,rfl⟩
    exact K.cls_d i j y

lemma cls_eq_zero_iff (x : K.X i) (hx : K.d i (i+1) x = 0) :
    K.cls i x hx = 0 ↔ ∃ y : K.X (i-1), K.d (i-1) i y = x :=
  K.cls_eq_zero_iff' i _ (sub_add_cancel ..) x hx

/-- Identification of the module of cycles. -/
def cyclesEquivKer : K.cycles i ≃ₗ[R] LinearMap.ker (K.d i (i+1)).hom :=
  { (K.iCycles i).hom.codRestrict _ (K.d_iCycles_zero i) with
    invFun := fun x ↦ K.cyc i x x.prop
    left_inv := K.cyc_iCycles i
    right_inv := fun _ ↦ Subtype.ext (K.iCycles_cyc ..) }

/-- The class map from the concrete kernel. -/
def clsMap : LinearMap.ker (K.d i (i+1)).hom →ₗ[R] K.homology i :=
  (K.homologyπ i).hom.comp (K.cyclesEquivKer i).symm.toLinearMap

lemma clsMap_apply (x : LinearMap.ker (K.d i (i+1)).hom) :
    K.clsMap i x = K.cls i x x.prop := rfl

lemma clsMap_surjective : Function.Surjective (K.clsMap i) := by
  intro c
  obtain ⟨x,hx,h⟩ := K.exists_cls i c
  exact ⟨⟨x,hx⟩, h⟩

@[simp] lemma cls_zero : K.cls i 0 (map_zero _) = 0 :=
  (K.clsMap i).map_zero

section
variable {x y : K.X i} (hx : K.d i (i+1) x = 0) (hy : K.d i (i+1) y = 0)

lemma cls_add : K.cls i (x+y) (by rw [map_add, hx, hy, add_zero]) =
    K.cls i x hx + K.cls i y hy :=
  (K.clsMap i).map_add ⟨x,hx⟩ ⟨y,hy⟩

lemma cls_sub : K.cls i (x-y) (by rw [map_sub, hx, hy, sub_zero]) =
    K.cls i x hx - K.cls i y hy :=
  map_sub (K.clsMap i) ⟨x,hx⟩ ⟨y,hy⟩

lemma cls_neg : K.cls i (-x) (by rw [map_neg, hx, neg_zero]) = -K.cls i x hx :=
  map_neg (K.clsMap i) ⟨x,hx⟩

lemma cls_smul (r : R) :
    K.cls i (r • x) (by rw [map_smul, hx, smul_zero]) = r • K.cls i x hx :=
  (K.clsMap i).map_smul r ⟨x,hx⟩

lemma cls_eq_iff' (j : ℤ) (h : j + 1 = i) :
    K.cls i x hx = K.cls i y hy ↔ ∃ z : K.X j, K.d j i z = x - y := by
  rw [← sub_eq_zero, ← cls_sub, cls_eq_zero_iff' _ _ j h]

lemma cls_eq_iff :
    K.cls i x hx = K.cls i y hy ↔ ∃ z : K.X (i-1), K.d (i-1) i z = x - y :=
  K.cls_eq_iff' i hx hy _ (sub_add_cancel ..)

end

variable {K i} {L : CochainComplex (ModuleCat.{v} R) ℤ}

lemma d_f_apply (f : K ⟶ L) (i j : ℤ) (x : K.X i) :
    L.d i j (f.f i x) = f.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

lemma d_f_zero (f : K ⟶ L) (i : ℤ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    L.d i (i+1) (f.f i x) = 0 := by
  rw [d_f_apply, hx, map_zero]

lemma cyclesMap_cyc (f : K ⟶ L) (i : ℤ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    cyclesMap f i (K.cyc i x hx) = L.cyc i (f.f i x) (d_f_zero f i x hx) := by
  apply L.iCycles_injective i
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, iCycles_cyc, iCycles_cyc]

lemma homologyMap_cls (f : K ⟶ L) (i : ℤ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    homologyMap f i (K.cls i x hx) = L.cls i (f.f i x) (d_f_zero f i x hx) := by
  rw [cls, ← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply, cyclesMap_cyc]
  rfl

end CochainComplex

namespace CategoryTheory.ShortComplex.ShortExact
open _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R] {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
  (hS : S.ShortExact) (i j : ℤ)

/-- Compute the connecting map on representatives given cochain lifts. -/
lemma δ_cls (hij : i + 1 = j)
    (x : S.X₃.X i) (hx : S.X₃.d i (i+1) x = 0)
    (y : S.X₂.X i) (hy : S.g.f i y = x)
    (z : S.X₁.X j) (hz : S.f.f j z = S.X₂.d i j y) :
    hS.δ i j hij (S.X₃.cls i x hx) = S.X₁.cls j z
      (d_eq_zero_of_f_eq_d_apply hS i j y z hz (j+1)) := by
  subst j
  exact hS.δ_apply i (i+1) rfl x hx y hy z hz _ (by simp)

end CategoryTheory.ShortComplex.ShortExact

end OAI.NumberTheory.BirchSwinnertonDyer
