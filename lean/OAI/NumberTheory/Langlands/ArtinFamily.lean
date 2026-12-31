module

public import OAI.NumberTheory.Langlands.ParamFamilyArtinDefs
public import OAI.NumberTheory.Langlands.ParamFamily.Basic
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.Param.FixedParam
import OAI.NumberTheory.Langlands.AverageParam

/-!
# Basic properties of Artin families
-/

public section

set_option autoImplicit false

open NumberField Filter

namespace OAI.NumberTheory.Langlands

open Langlands
open Langlands.WeilDegree

variable {F : Type} [Field F] [NumberField F]
variable (P Q : Param (AbsGal F)) (χ η : HeckeChar F) (v : Place F)

lemma artinLocal_zero : artinLocal 0 χ v = 0 := by
  simp [artinLocal]

lemma artinLocal_one : artinLocal 1 1 v = 1 := by
  simp [artinLocal]

lemma artinLocal_add : artinLocal (P + Q) χ v = artinLocal P χ v + artinLocal Q χ v := by
  simp [artinLocal, add_mul]

lemma artinLocal_mul : artinLocal (P * Q) (χ * η) v = artinLocal P χ v * artinLocal Q η v := by
  simp [artinLocal, mul_mul_mul_comm]

lemma artinLocal_dual : artinLocal P.dual χ⁻¹ v = (artinLocal P χ v).dual := by
  simp [artinLocal, Param.dual_comp]

lemma artinFamily_zero : artinFamily 0 χ = 0 := by
  apply ParamFamily.ext
  · simp [artinFamily_dim]
  · ext1; simp [artinFamily_finite, artinLocal_zero]
  · ext1; simp [artinFamily_infinite, artinLocal_zero]

lemma artinFamily_one : artinFamily 1 1 (F := F) = 1 := by
  apply ParamFamily.ext
  · simp [artinFamily_dim]
  · ext1; simp [artinFamily_finite, artinLocal_one]
  · ext1; simp [artinFamily_infinite, artinLocal_one]

lemma artinFamily_add : artinFamily (P + Q) χ = artinFamily P χ + artinFamily Q χ := by
  apply ParamFamily.ext
  · simp [artinFamily_dim]
  · ext1; simp [artinFamily_finite, artinLocal_add]
  · ext1; simp [artinFamily_infinite, artinLocal_add]

lemma artinFamily_mul : artinFamily (P * Q) (χ * η) = artinFamily P χ * artinFamily Q η := by
  apply ParamFamily.ext
  · simp [artinFamily_dim]
  · ext1; simp [artinFamily_finite, artinLocal_mul]
  · ext1; simp [artinFamily_infinite, artinLocal_mul]

lemma artinFamily_dual : artinFamily P.dual χ⁻¹ = (artinFamily P χ).dual := by
  apply ParamFamily.ext
  · simp [artinFamily_dim]
  · ext1; simp [artinFamily_finite, artinLocal_dual, Param.dual_comp]
  · ext1; simp [artinFamily_infinite, artinLocal_dual]

lemma artinLocal_unitary (hχ : χ.IsUnitary) : (artinLocal P χ v).Unitary :=
  (P.unitary_of_compact.comp _).mul
    (Param.Unitary.dual ((Param.unitary_lineUnit _).mpr fun _ ↦ hχ.localComponent v _))

lemma artinFamily_unitary (hχ : χ.IsUnitary) : (artinFamily P χ).Unitary where
  finite _ := (artinLocal_unitary _ _ _ hχ).dual.comp _
  infinite _ := (artinLocal_unitary _ _ _ hχ).dual

open _root_.MeasureTheory in
private lemma triv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Param G) (S : Subgroup G) [CompactSpace S]
    (h : ∀ g ∈ S, P.char g = P.dim) : P.TrivialOn S := by
  borelize G
  rw [← Param.fixedDim_eq_dim]
  apply Nat.cast_injective (R := ℂ)
  rw [P.fixedDim_eq_integral S, show (fun s : S ↦ P.char s) = (fun _ : S ↦ (P.dim : ℂ)) from
    funext (fun s ↦ h _ s.property)]
  simp

private lemma norm_char_compact {K G : Type} [NontriviallyNormedField K]
    [Group G] [TopologicalSpace G] (ψ : G →ₜ* Kˣ)
    (S : Subgroup G) [CompactSpace S] (x : G) (hx : x ∈ S) : ‖(ψ x : K)‖ = 1 := by
  have hc : Continuous (fun g : G ↦ ‖(ψ g : K)‖) :=
    (Units.continuous_val.comp ψ.continuous).norm
  have hS := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)
  obtain ⟨y, hy, h⟩ := hS.exists_isMaxOn ⟨_, S.one_mem⟩ hc.continuousOn
  apply (mul_left_inj' (norm_ne_zero_iff.mpr (ψ y).ne_zero)).mp
  rw [one_mul]
  refine le_antisymm ?_ ?_
  · simpa using h (S.mul_mem hx hy)
  · calc
      _ = ‖(ψ x : K)‖ * ‖(ψ (x⁻¹*y) : K)‖ := by rw [← norm_mul, ← Units.val_mul, ← map_mul]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h (S.mul_mem (S.inv_mem hx) hy)) (norm_nonneg _)

lemma eventually_artinLocal_trivialOn :
    ∀ᶠ v : FinPlace F in cofinite, (artinLocal P χ v.toPlace).TrivialOn (inertia _) := by
  let U : OpenSubgroup (AbsGal F) := ⟨P.rep.ρ.ker, P.isContinuous_rep.openKer⟩
  filter_upwards [FinPlace.eventually_inertia U, χ.eventually_unramified_finite]
    with v hv hχ
  have hp : P.TrivialOn ((AbsGal.inertia v.Comp).map v.loc.galMap.toMonoidHom) := by
    rintro _ ⟨_,hx,rfl⟩
    exact hv _ hx
  refine triv _ _ fun w hw ↦ ?_
  rw [artinLocal_char, hχ _ (norm_char_compact _ _ _ hw), Units.val_one, mul_one,
    dim_artinLocal]
  exact hp.char ⟨_, (LocalWeil.mem_inertia w).mp hw, rfl⟩

lemma artinFamily_almostUnramified : (artinFamily P χ).AlmostUnramified := by
  filter_upwards [eventually_artinLocal_trivialOn P χ] with v hv
  have : CompactSpace ((inertia (LocalWeil v.Comp)).prod (⊤ : Subgroup SU2)) :=
    isCompact_iff_compactSpace.mp ((isCompact_iff_compactSpace.mpr
      (inferInstance : CompactSpace (inertia (LocalWeil v.Comp)))).prod isCompact_univ)
  refine triv _ _ fun g hg ↦ ?_
  rw [artinFamily_finite, Param.char_comp, Param.char_dual, Param.dim_comp, Param.dim_dual]
  exact hv.char ((inertia _).inv_mem hg.1)

end OAI.NumberTheory.Langlands
