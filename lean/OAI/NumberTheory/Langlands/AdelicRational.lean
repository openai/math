module

public import OAI.NumberTheory.Langlands.MGL.Maps
public import OAI.NumberTheory.Langlands.ParabolicMap
public import OAI.NumberTheory.Langlands.HaarBase
import OAI.NumberTheory.Langlands.HaarDiscrete
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
# Rational points in adelic GL
-/

public section

open Topology Filter

namespace OAI.NumberTheory.Langlands.MGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

lemma discreteEmbedding_rat : DiscreteEmbedding (rat : MGL n F →* G) := by
  have h (i j : Fin n) : ∀ᶠ g : G in 𝓝 (rat 1), ∀ x : MGL n F,
      g = rat x → x.val i j = (1 : MGL n F).val i j := by
    have hc : Continuous (fun g : G ↦ g.val i j) := by fun_prop
    have hd := Adele.isDiscrete_range_algebraMap F
    have he : (rat (1 : MGL n F)).val i j ∈ Set.range (algebraMap F (Adele F)) :=
      ⟨_, val_rat_apply _ _ _ |>.symm⟩
    have hn : ∀ᶠ y in 𝓝[Set.range (algebraMap F (Adele F))] ((rat (1 : MGL n F)).val i j),
        y = (rat (1 : MGL n F)).val i j := by rw [hd.nhdsWithin _ he]; exact eventually_pure.mpr rfl
    filter_upwards [(hc.tendsto _).eventually (eventually_nhdsWithin_iff.mp hn)]
    rintro _ hh x rfl
    exact (algebraMap F (Adele F)).injective (hh ⟨_, rfl⟩)
  rw [map_one] at h
  refine DiscreteEmbedding.of_nhds
    (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ h i j) ?_
  exact fun x hx ↦ Units.ext (Matrix.ext fun i j ↦ hx i j x rfl)

instance : DiscreteTopology (rat : MGL n F →* G).range :=
  (discreteEmbedding_rat n F).discreteTopology

instance : Countable (MGL n F) :=
  (discreteEmbedding_rat n F).countable

lemma isClosedEmbedding_rat [TopologicalSpace F] [DiscreteTopology F] :
    IsClosedEmbedding (rat : MGL n F → G) :=
  (discreteEmbedding_rat n F).isClosedEmbedding

variable {n F}

lemma finite_preimage_rat {S : Set G} (hS : IsCompact S) :
    (rat ⁻¹' S).Finite := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  exact ((isClosedEmbedding_rat n F).isCompact_preimage hS).finite_of_discrete

lemma discreteEmbedding_rat_subgroup (H : Subgroup (MGL n F)) (H' : Subgroup G)
    (f : H →* H') (h : ∀ x, (f x).val = rat x.val) :
    DiscreteEmbedding f := by
  refine DiscreteEmbedding.of_comp (j := H'.subtype) ?_ continuous_subtype_val
  rw [show H'.subtype.comp f = rat.comp H.subtype from DFunLike.ext _ _ h]
  exact (discreteEmbedding_rat n F).comp Subtype.val_injective

lemma discreteEmbedding_unip (n : ℕ) (F : Type) [Field F] [NumberField F] :
    DiscreteEmbedding (unipMap (n := n) (algebraMap F (Adele F))) :=
  discreteEmbedding_rat_subgroup _ _ _ fun _ ↦ rfl

end OAI.NumberTheory.Langlands.MGL

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (F : Type) [Field F] [NumberField F]

lemma discreteEmbedding_parabolic :
    DiscreteEmbedding (s.parabolicMap (algebraMap F (Adele F))) :=
  MGL.discreteEmbedding_rat_subgroup _ _ _ fun _ ↦ rfl

lemma discreteEmbedding_unipotent :
    DiscreteEmbedding (s.unipotentMap (algebraMap F (Adele F))) :=
  MGL.discreteEmbedding_rat_subgroup _ _ _ fun _ ↦ rfl

lemma discreteEmbedding_lower :
    DiscreteEmbedding (s.lowerMap (algebraMap F (Adele F))) :=
  MGL.discreteEmbedding_rat_subgroup _ _ _ fun _ ↦ rfl

lemma discreteEmbedding_lowerUnipotent :
    DiscreteEmbedding (s.lowerUnipotentMap (algebraMap F (Adele F))) :=
  MGL.discreteEmbedding_rat_subgroup _ _ _ fun _ ↦ rfl

end OAI.NumberTheory.Langlands.Blocks

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

@[simp]
lemma detNorm_rat (g : MGL n F) : detNorm (rat g) = 1 := by
  rw [detNorm_eq_finprod]
  refine Eq.trans ?_ (Place.product_formula_real (det g).ne_zero)
  congr 1
  funext v
  change uvol (det (eval v (rat g))) = _
  rw [det_eval, det_rat]
  rfl

@[simp]
lemma logDet_rat (g : MGL n F) : logDet (rat g) = 1 :=
  logDet_eq_one.mpr (detNorm_rat g)

@[simp]
lemma centered_rat (g : MGL n F) : centered (rat g) = rat g :=
  centered_of_detNorm (detNorm_rat g)

@[simp]
lemma nu_rat (s : ℂ) (g : MGL n F) : nu s (rat g) = 1 := by
  simp [nu_apply]

end OAI.NumberTheory.Langlands.MGL
