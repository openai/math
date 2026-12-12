import OAI.CategoryTheory.FilteredDG.Convolution

/-!
Eigenspaces for the scaling action define a weight filtration compatible with sums and tensor
products.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open FilteredDG
open scoped TensorProduct

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def eigenspace (d : V →ₗ[ℂ] V) (w : Weight) : Submodule ℂ V :=
  LinearMap.ker (d - eigenvalue w • LinearMap.id)

def Diagonalizable (d : V →ₗ[ℂ] V) : Prop :=
  (⨆ w, GroupoidCoefficients.eigenspace d w) = ⊤

variable {d : V →ₗ[ℂ] V} {e : W →ₗ[ℂ] W} {b c : Weight}

theorem mem_eigenspace {v} :
    v ∈ GroupoidCoefficients.eigenspace d b ↔ d v = eigenvalue b • v := sub_eq_zero

theorem map_eigenspace {f : V →ₗ[ℂ] W} (h : ∀ v, f (d v) = e (f v))
    {v} (hv : v ∈ GroupoidCoefficients.eigenspace d b) : f v ∈
      GroupoidCoefficients.eigenspace e b := by
  rw [GroupoidCoefficients.mem_eigenspace, ← h, GroupoidCoefficients.mem_eigenspace.mp hv, map_smul]

theorem span_eigenspace {v} (h : v ∈ GroupoidCoefficients.eigenspace d b) :
    v ∈ ⨆ w, GroupoidCoefficients.eigenspace d w :=
  le_iSup (GroupoidCoefficients.eigenspace d) b h

namespace Diagonalizable

section Flag
open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

def filtration {C : Cochain} (f : C ⟶ C) (h : Diagonalizable f.map) : WeightFiltration C where
  weightOperator := f
  span := h
  F _ := ⊤
  F_mono := monotone_const
  exhaustive _ := ⟨0, trivial⟩
  stable _ _ _ _ := trivial
  diff_mem _ _ _ := trivial
  weightOperator_mem _ _ _ := trivial

theorem fits_filtration {C : Cochain} (f : C ⟶ C) (h : Diagonalizable f.map) :
    (h.filtration f).Fits GradingBounds.bigraded :=
  ⟨fun _ hn => (hn trivial).elim, fun _ _ => rfl⟩

private def base (V : Type) [AddCommGroup V] [Module ℂ V] : Grading ℂ V where
  proj i := if i = 0 then LinearMap.id else 0
  proj_idempotent i v := by split <;> rfl
  proj_orthogonal i j v h := by
    by_cases hj : j = 0
    · subst j; rw [ite_eq_right h]; rfl
    · rw [ite_eq_right hj, LinearMap.zero_apply, map_zero]
  spans _ _ h v := h 0 v (by rw [ite_eq_left rfl]; rfl)

private def datum (d : V →ₗ[ℂ] V) :
    Cochain.zeroDifferential (base V) ⟶ Cochain.zeroDifferential (base V) where
  map := d
  preservesDegree i x hx := by
    change V at x
    change x ∈ (base V).component i at hx
    change d x ∈ (base V).component i
    rw [Grading.mem_component] at hx ⊢
    by_cases h : i = 0
    · simp [base, h]
    · have e : (0 : V) = x := by simpa only [base,h,ite_false] using! hx
      subst x; simp
  comm _ := map_zero _

private def datumFiltration (h : Diagonalizable d) :
    WeightFiltration (Cochain.zeroDifferential (base V)) :=
  filtration (datum d) h

end Flag

theorem of_span (h : ∀ v : V, v ∈ ⨆ w, GroupoidCoefficients.eigenspace d w) : Diagonalizable d :=
  top_unique fun v _ => h v

variable (h : Diagonalizable d)
include h

theorem induction (v : V) {motive : V → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (weight : ∀ w, ∀ x ∈ GroupoidCoefficients.eigenspace d w, motive x) : motive v :=
  h.datumFiltration.induction zero add weight v

def projection (h : Diagonalizable d) (w : Weight) : V →ₗ[ℂ] V := h.datumFiltration.component w

theorem mem (w v) : h.projection w v ∈ GroupoidCoefficients.eigenspace d w :=
  h.datumFiltration.component_mem w v

theorem projection_eq_self {v} (hv : v ∈ GroupoidCoefficients.eigenspace d b) :
    h.projection b v = v :=
  h.datumFiltration.component_of hv

theorem other {v} (hv : v ∈ GroupoidCoefficients.eigenspace d b) (e : b ≠ c) :
    h.projection c v = 0 :=
  h.datumFiltration.component_complementWeight hv e

theorem stable (L : Submodule ℂ V) (hL : ∀ v ∈ L, d v ∈ L)
    (w) {v} (hv : v ∈ L) : h.projection w v ∈ L :=
  h.datumFiltration.component_stable L hL w hv

theorem total (v : V) :
    ∃ s : Finset Weight, ∀ t : Finset Weight, s ⊆ t → ∑ w ∈ t, h.projection w v = v :=
  h.datumFiltration.component_total v

theorem sum (v : V) : ∃ s : Finset Weight, ∑ w ∈ s, h.projection w v = v :=
  let ⟨s, hs⟩ := h.total v
  ⟨s, hs s le_rfl⟩

theorem natural (k : Diagonalizable e) (f : V →ₗ[ℂ] W) (hf : ∀ v, f (d v) = e (f v))
    (w v) : f (h.projection w v) = k.projection w (f v) := by
  induction v using h.induction with
  | zero => simp
  | add => simp [*]
  | weight b v hv =>
    have hu := map_eigenspace hf hv
    by_cases eb : b = w
    · subst w; rw [h.projection_eq_self hv, k.projection_eq_self hu]
    · rw [h.other hv eb, k.other hu eb, map_zero]

theorem descend (f : V →ₗ[ℂ] W) (hf : ∀ v, f (d v) = e (f v))
    (surj : Surjective f) : Diagonalizable e := by
  apply of_span
  intro y
  obtain ⟨x, rfl⟩ := surj y
  induction x using h.induction with
  | zero => simp
  | add => rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  | weight b x hx => exact span_eigenspace (map_eigenspace hf hx)

theorem reflect (f : W →ₗ[ℂ] V) (hf : ∀ u, f (e u) = d (f u))
    (inj : Injective f) : Diagonalizable e := by
  apply of_span
  intro x
  have hs (w) : h.projection w (f x) ∈ f.range :=
    h.stable f.range (by rintro _ ⟨v, rfl⟩; exact ⟨_, hf v⟩) w ⟨x, rfl⟩
  choose y hy using hs
  obtain ⟨s, es⟩ := h.sum (f x)
  have e' : ∑ w ∈ s, y w = x := inj (by rw [map_sum]; simp only [hy]; exact es)
  rw [← e']
  apply Submodule.sum_mem
  intro w _
  refine span_eigenspace (b := w) (GroupoidCoefficients.mem_eigenspace.mpr (inj ?_))
  rw [map_smul, hf, hy]
  exact GroupoidCoefficients.mem_eigenspace.mp (h.mem w _)

end Diagonalizable

theorem eigenspace_id_zero :
    GroupoidCoefficients.eigenspace (LinearMap.id : V →ₗ[ℂ] V) 0 = ⊤ :=
  top_unique fun v _ => GroupoidCoefficients.mem_eigenspace.mpr (by rw [eigenvalue_zero, one_smul]; rfl)

theorem Diagonalizable.id : Diagonalizable (LinearMap.id : V →ₗ[ℂ] V) :=
  .of_span fun v => span_eigenspace (b := 0) (by rw [eigenspace_id_zero]; trivial)

theorem eigenspace_tmul {v y} (hv : v ∈ GroupoidCoefficients.eigenspace d b)
    (hy : y ∈ GroupoidCoefficients.eigenspace e c) :
    v ⊗ₜ[ℂ] y ∈ GroupoidCoefficients.eigenspace (TensorProduct.map d e) (b+c) := by
  rw [GroupoidCoefficients.mem_eigenspace, TensorProduct.map_tmul,
      GroupoidCoefficients.mem_eigenspace.mp hv, GroupoidCoefficients.mem_eigenspace.mp hy,
      eigenvalue_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

namespace Diagonalizable

/-- To show a property on a chamber it suffices to show it on that component of arbitrary
vectors. -/
theorem on_projection (h : Diagonalizable d) {v : V} (hv : v ∈ GroupoidCoefficients.eigenspace d b)
    {motive : V → Prop} (H : ∀ x, motive (h.projection b x)) : motive v :=
  h.projection_eq_self hv ▸ H v

theorem induction_tensor (h : Diagonalizable d) (k : Diagonalizable e) (t : V ⊗[ℂ] W)
    {motive : V ⊗[ℂ] W → Prop}
    (zero : motive 0)
    (add : ∀ t u, motive t → motive u → motive (t+u))
    (tmul : ∀ b c, ∀ v ∈ GroupoidCoefficients.eigenspace d b, ∀ y ∈
        GroupoidCoefficients.eigenspace e c, motive (v ⊗ₜ[ℂ] y)) :
    motive t := by
  induction t using TensorProduct.inductionOn with
  | add => exact add _ _ ‹_› ‹_›
  | tmul v y =>
    induction v using h.induction with
    | zero => rwa [TensorProduct.zero_tmul]
    | add => rw [TensorProduct.add_tmul]; exact add _ _ ‹_› ‹_›
    | weight b v hv =>
      induction y using k.induction with
      | zero => rwa [TensorProduct.tmul_zero]
      | add => rw [TensorProduct.tmul_add]; exact add _ _ ‹_› ‹_›
      | weight c y hy => exact tmul b c v hv y hy

theorem tensor (h : Diagonalizable d) (k : Diagonalizable e) :
    Diagonalizable (TensorProduct.map d e) := by
  refine of_span fun t => ?_
  induction t using h.induction_tensor k with
  | zero => exact Submodule.zero_mem _
  | add => exact Submodule.add_mem _ ‹_› ‹_›
  | tmul b c v hv y hy => exact span_eigenspace (eigenspace_tmul hv hy)

theorem tensor_left (k : Diagonalizable e) (w) :
    (id.tensor k).projection w =
      TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (k.projection w) := by
  apply LinearMap.ext; intro t
  induction t using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul v y =>
    let f := TensorProduct.mk ℂ V W v
    rw [TensorProduct.map_tmul]
    exact (k.natural (id.tensor k) f (by simp [f]) w y).symm

end Diagonalizable

/-- Injective with image exactly a specified chamber. -/
structure IdentifiesEigenspace (d : V →ₗ[ℂ] V) (w : Weight) (f : W →ₗ[ℂ] V) : Prop where
  inj : Injective f
  range : f.range = GroupoidCoefficients.eigenspace d w

namespace IdentifiesEigenspace

variable {f : W →ₗ[ℂ] V}

theorem subtype : IdentifiesEigenspace d b (GroupoidCoefficients.eigenspace d b).subtype :=
  ⟨(GroupoidCoefficients.eigenspace d b).subtype_injective, Submodule.range_subtype _⟩

theorem mem (h : IdentifiesEigenspace d b f) (y : W) :
    f y ∈ GroupoidCoefficients.eigenspace d b := by
  rw [← h.range]; exact ⟨y, rfl⟩

theorem lift (h : IdentifiesEigenspace d b f) {v} (hv : v ∈ GroupoidCoefficients.eigenspace d b) :
    ∃ y, f y = v :=
  (LinearMap.mem_range).mp (h.range.symm ▸ hv)

theorem of_split (k : Diagonalizable d) (g : V →ₗ[ℂ] W)
    (left : g ∘ₗ f = LinearMap.id) (right : f ∘ₗ g = k.projection b) :
    IdentifiesEigenspace d b f := by
  have l (y) : g (f y) = y := LinearMap.congr_fun left y
  have r (v) : f (g v) = k.projection b v := LinearMap.congr_fun right v
  refine ⟨LeftInverse.injective l, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [← l y, r]; exact k.mem ..
  · exact fun v hv => ⟨g v, (r v).trans (k.projection_eq_self hv)⟩

theorem split (h : IdentifiesEigenspace d b f) (k : Diagonalizable d) :
    ∃ g : V →ₗ[ℂ] W, g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = k.projection b := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  have l (y) : g (f y) = y := LinearMap.congr_fun hg y
  refine ⟨g ∘ₗ k.projection b, LinearMap.ext fun y => ?_, LinearMap.ext fun v => ?_⟩
  · change g (k.projection b (f y)) = y
    rw [k.projection_eq_self (h.mem y), l]
  · obtain ⟨y, hy⟩ := h.lift (k.mem b v)
    change f (g (k.projection b v)) = _
    rw [← hy, l]

theorem tensor (h : IdentifiesEigenspace d b f) (k : Diagonalizable d) :
    IdentifiesEigenspace (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) d) b
      (TensorProduct.map LinearMap.id f) := by
  obtain ⟨g, l, r⟩ := h.split k
  refine of_split (.tensor .id k) (TensorProduct.map LinearMap.id g) ?_ ?_
  · rw [← TensorProduct.map_comp, LinearMap.id_comp, l]; simp
  · rw [← TensorProduct.map_comp, LinearMap.id_comp, r, k.tensor_left]

end IdentifiesEigenspace

end

end OAI.CategoryTheory.GroupoidCoefficients
