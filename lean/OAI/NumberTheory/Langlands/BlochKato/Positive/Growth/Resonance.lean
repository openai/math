module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Results
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.FRep.SemisimpleGalois

/-!
# Resonance from growth
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
open FRep Filter
open scoped TensorProduct

local notation "G" => AbsGal ℚ

section embedding

variable {k : Type} [Field k] {f : G → k}

theorem line_mem (hf : FiniteTranslates f) (χ : G →* k)
    (hχ : (χ : G → k) ∈ translateSpan f) :
    ∃ i : (line χ).Hom (translateRep hf),
      (∀ a : k, (i a).val = a • (χ : G → k)) ∧ Function.Injective i := by
  let L := LinearMap.toSpanSingleton k (translateSpan f) ⟨χ, hχ⟩
  have e (g) (a : k) : L ((line χ).ρ g a) = (translateRep hf).ρ g (L a) := by
    refine Subtype.ext (funext fun x => ?_)
    change χ g * a * χ x = a * χ (x * g)
    rw [map_mul]
    ring
  refine ⟨Hom.mk' _ _ L e, fun _ => rfl, ?_⟩
  intro (a : k) (b : k) hab
  have : a * χ 1 = b * χ 1 := congrFun (congrArg Subtype.val hab) 1
  simpa using this

end embedding

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (QpBar p)}
  {f : G → K}

local notation "k" => QpBar p

def extend : (G → K) →ₗ[K] G → k where
  toFun u x := u x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extend_cyclo (w : ℤ) :
    extend (cycloPowOver ℚ p K w) = cycloPow ℚ p w := by
  funext x
  change algebraMap K k (cycloPowOver ℚ p K w x) = _
  rw [cycloPowOver_apply', map_zpow₀, ← IsScalarTower.algebraMap_apply]
  rfl

variable [PeriodRings]

public theorem extend_class (hf : GeoClassOver K f) :
    GeoClass (fun g => (f g : k)) := by
  change GeoClass (extend f)
  refine ⟨(fun x y => congrArg Subtype.val (hf.1 x y)), ?_⟩
  suffices Submodule.span K (coefficients (fun X => (X.baseChange k).Geometric)) ≤
      ((Submodule.span k (coefficients Geometric)).restrictScalars K).comap extend
    from this hf.2
  rw [Submodule.span_le]
  rintro u ⟨X, geo, x, L, eq⟩
  change extend u ∈ Submodule.span k (coefficients Geometric)
  refine Submodule.subset_span ⟨_, geo, (1 : k) ⊗ₜ[K] x,
    ((Algebra.linearMap K k).comp L).liftBaseChange k, fun g => ?_⟩
  rw [ρ_baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
  exact congrArg Subtype.val (eq g)

public theorem resonance [GeoAPI]
    (growth : ∀ {g : G → k}, GeoClass g → Result g)
    (hf : GeoClass (fun g => (f g : k))) :
    Resonance K f := by
  have r : Result (extend f) := growth hf
  have fin : FiniteTranslates f := (finiteTranslates_map (algebraMap K k)).mp r.finite
  have ss := ((translateRep_map fin (algebraMap K k)).semisimple.mpr r.semisimple).of_map
  refine ⟨fin, ?_, ss, ?_, ?_⟩
  · filter_upwards [r.independent] with v hv x hx
    exact Subtype.ext (hv x hx)
  · intro w mem
    obtain ⟨i, eq, hi⟩ := line_mem fin _ mem
    obtain ⟨j, e⟩ := ss.exists_leftInverse i hi
    exact ⟨i, j, eq, e⟩
  · intro S δ γ ρ hδ hγ approx w lt mem
    have threshold := (r.threshold S δ γ ρ hδ hγ).mp (admissible_of_approximation approx)
    have m : extend (cycloPowOver ℚ p K w) ∈ translateSpan (extend f) :=
      (mem_translateSpan_map (algebraMap K k)).mpr mem
    rw [extend_cyclo] at m
    obtain ⟨i, _, hi⟩ := line_mem r.finite _ m
    have wgt : (2 : ℝ)*w ∈ weights (translateRep r.finite) :=
      ⟨tateLine ℚ p w, simple_line _, Embeds.isSubquotient ⟨i, hi⟩, by
        rw [arithWeight_tateLine]; push_cast; rfl⟩
    linarith [threshold wgt]

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
