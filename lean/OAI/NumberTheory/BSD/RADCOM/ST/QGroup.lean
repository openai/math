module
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Quaternionic phase groups

Basic API for closed subgroups of the unit quaternions and their Haar probability measures.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Quaternion
open MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM
attribute [fun_prop] Quaternion.continuous_coe Quaternion.continuous_normSq
  Quaternion.continuous_re Quaternion.continuous_imI Quaternion.continuous_imJ
  Quaternion.continuous_imK Quaternion.continuous_im

instance : MeasurableSpace ℍ := borel ℍ
instance : BorelSpace ℍ := ⟨rfl⟩

/-- Closed subgroup of the unit quaternions. -/
structure QGroup where
  carrier : Set ℍ
  norm_eq_one' : ∀ {q}, q ∈ carrier → ‖q‖ = 1
  isClosed' : IsClosed carrier
  one_mem' : 1 ∈ carrier
  mul_mem' : ∀ {p q}, p ∈ carrier → q ∈ carrier → p * q ∈ carrier
  inv_mem' : ∀ {q}, q ∈ carrier → q⁻¹ ∈ carrier

namespace QGroup

instance : SetLike QGroup ℍ where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {G H : QGroup} (h : ∀ q, q ∈ G ↔ q ∈ H) : G = H := SetLike.ext h

instance : PartialOrder QGroup := .ofSetLike QGroup ℍ

instance : SubgroupClass QGroup ℍ where
  one_mem := one_mem'
  mul_mem := @mul_mem'
  inv_mem := @inv_mem'

instance : OrderTop QGroup where
  top := {
    carrier := {q | ‖q‖ = 1}
    norm_eq_one' := fun h => h
    isClosed' := isClosed_eq (by fun_prop) continuous_const
    one_mem' := norm_one
    mul_mem' := by simp +contextual
    inv_mem' := by simp +contextual
  }
  le_top G := fun _ => G.norm_eq_one'

@[simp] lemma mem_top {q : ℍ} : q ∈ (⊤ : QGroup) ↔ ‖q‖ = 1 := Iff.rfl

variable {G H : QGroup}

@[simp] lemma norm_coe (q : G) : ‖(q : ℍ)‖ = 1 := G.norm_eq_one' q.2

@[simp] lemma normSq_coe (q : G) : Quaternion.normSq (q : ℍ) = 1 := by
  simp [Quaternion.normSq_eq_norm_mul_self]

@[simp] lemma coe_ne_zero (q : G) : (q : ℍ) ≠ 0 := by
  simp [← norm_ne_zero_iff]

instance : Group G where
  __ := Subtype.val_injective.divInvMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  inv_mul_cancel q := Subtype.ext (inv_mul_cancel₀ (coe_ne_zero q))

@[simp, norm_cast] lemma coe_div (x y : G) : ↑(x / y : G) = (x : ℍ) / (y : ℍ) := rfl

@[simp, norm_cast] lemma coe_inv (x : G) : ↑(x⁻¹ : G) = (x : ℍ)⁻¹ := rfl

@[simp, norm_cast] lemma coe_zpow (x : G) (n : ℤ) : ↑(x ^ n : G) = (x : ℍ) ^ n := rfl

lemma inv_coe_eq_star (x : G) : (x : ℍ)⁻¹ = star (x : ℍ) := by simp [Quaternion.inv_def]

def inclusion (h : G ≤ H) : G →* H where
  toFun x := ⟨x, h x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_inclusion (h : G ≤ H) (x : G) : (inclusion h x : ℍ) = (x : ℍ) := rfl

@[fun_prop] lemma continuous_inclusion (h : G ≤ H) : Continuous (inclusion h) :=
  continuous_subtype_val.subtype_mk _

variable (G)

lemma isClosed : IsClosed (G : Set ℍ) := G.isClosed'

lemma isCompact : IsCompact (G : Set ℍ) :=
  (isCompact_sphere (0 : ℍ) 1).of_isClosed_subset G.isClosed <| by
    intro x hx; simpa using G.norm_eq_one' hx

instance : CompactSpace G := isCompact_iff_compactSpace.mp G.isCompact

instance : IsIsometricSMul G G := ⟨fun g => Isometry.of_dist_eq fun x y => by
  change dist ((g : ℍ) * x) ((g : ℍ) * y) = dist (x : ℍ) y
  simp [dist_eq_norm, ← mul_sub]⟩

instance : IsIsometricSMul Gᵐᵒᵖ G := ⟨fun g => Isometry.of_dist_eq fun x y => by
  change dist ((x : ℍ) * g.unop) ((y : ℍ) * g.unop) = dist (x : ℍ) y
  simp [dist_eq_norm, ← sub_mul]⟩

instance : IsTopologicalGroup G where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv :=
    (continuous_subtype_val.inv₀ coe_ne_zero).subtype_mk _

/-- Haar probability measure on a phase group. -/
def haar : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : G.haar.IsHaarMeasure := by unfold haar; infer_instance

instance : IsProbabilityMeasure G.haar := ⟨Measure.haarMeasure_self⟩

lemma eq_haar (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    μ = G.haar :=
  ((Measure.haarMeasure_eq_iff _ μ).mpr (measure_univ (μ := μ))).symm

instance : G.haar.IsMulRightInvariant where
  map_mul_right_eq_self _ :=
    eq_haar _ _

instance : G.haar.IsInvInvariant where
  inv_eq_self :=
    have : IsProbabilityMeasure G.haar.inv :=
      inferInstanceAs (IsProbabilityMeasure (G.haar.map Inv.inv))
    eq_haar _ G.haar.inv

end QGroup

/-- The unit quaternions. -/
abbrev UQuat : Type := (⊤ : QGroup)

end OAI.NumberTheory.BSD.RADCOM
