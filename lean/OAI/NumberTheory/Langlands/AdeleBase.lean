module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Adele
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.AdeleMap
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Base change for adelic periods

Standard local maps from rational adèles commute with extending the field.
The finite lattice of a period varies locally constantly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

namespace Adele

open Langlands

variable {E : Type} [Field E] [NumberField E]

lemma eval_map_rat {w : Place E} {v : Place ℚ}
    (h : w.restrict (algebraMap ℚ E) = v)
    (L : Type) [NormedField L] [CompleteSpace L]
    [NormedAlgebra L v.Comp] [NormedAlgebra L w.Comp]
    (x : Adele ℚ) :
    eval w (map (algebraMap ℚ E) x) =
      algebraMap L _ (v.standardRat L (eval v x)) := by
  rw [eval_apply, map_apply _ h]
  refine v.comp_ext (Place.continuous_map ..)
    ((isometry_algebraMap _ _).continuous.comp (v.standardRat_isometry L).continuous)
    ?_ _
  intro q
  simp

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_map_rat_finite {p : Nat.Primes} (w : AbovePrime E p) (x : Adele ℚ) :
    eval w.val.toPlace (map (algebraMap ℚ E) x) =
      algebraMap ℚ_[p.val] _ (padic p.val x) := by
  have : w.val.toPlace.restrict (algebraMap ℚ E) = (FinPlace.rat p.val).toPlace := by
    rw [Place.restrict_finite]
    congr 1
    exact FinPlace.p_injective (by simp [FinPlace.p_restrict, w.property])
  exact eval_map_rat this _ _
lemma eval_map_rat_infinite (w : InfinitePlace E) (x : Adele ℚ) :
    eval w.toPlace (map (algebraMap ℚ E) x) =
      algebraMap ℝ _ (real x) := by
  have : w.toPlace.restrict (algebraMap ℚ E) = (default : InfinitePlace ℚ).toPlace := by
    rw [Place.restrict_infinite]
    exact congrArg _ (Subsingleton.elim ..)
  exact eval_map_rat this _ _

/-- Descent of principality to ℚ. -/
lemma rat_principal [IsGalois ℚ E] {x : Adele ℚ} {y : E}
    (h : map (algebraMap ℚ E) x = algebraMap E _ y) :
    ∃ q : ℚ, algebraMap ℚ _ q = x := by
  have hy : y ∈ Set.range (algebraMap ℚ E) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have c : σ.toRingHom.comp (algebraMap ℚ E) = algebraMap ℚ E :=
      Subsingleton.elim _ _
    apply (algebraMap E (Adele E)).injective
    change algebraMap E _ (σ.toRingHom y) = _
    rw [← map_algebraMap, ← h, ← map_comp, c]
  obtain ⟨q, rfl⟩ := hy
  refine ⟨q, map_injective (algebraMap ℚ E) ?_⟩
  rw [map_algebraMap, h]

end Adele

open Matrix.GeneralLinearGroup

namespace LatticeModifications

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma glMap_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : Function.Injective (map (n := ι) f) := by
  intro g h e
  ext i j
  exact hf (congrArg (fun x => x.val i j) e)

lemma rat_principal_gl {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {g : GL ι (Adele ℚ)} {y : GL ι E}
    (h : map (Adele.map (algebraMap ℚ E)) g = map (algebraMap E _) y) :
    ∃ d : GL ι ℚ, map (algebraMap ℚ _) d = g := by
  have h₁ (i j) := Adele.rat_principal (congrArg (fun x => x.val i j) h)
  choose q hq using h₁
  have e : (algebraMap ℚ (Adele ℚ)).mapMatrix (Matrix.of q) = g.val := by
    ext i j : 1
    exact hq i j
  have ne : (Matrix.of q).det ≠ 0 := by
    intro he
    apply g.det.ne_zero
    change g.val.det = 0
    rw [← e, ← RingHom.map_det, he, map_zero]
  exact ⟨mkOfDetNeZero _ ne, Units.ext e⟩

namespace Period

open Filter Topology

variable (g : GL ι (Adele ℚ))

/-- The real part varies continuously. -/
lemma continuous_real_fromAdele : Continuous (fun g : GL ι (Adele ℚ) => (fromAdele g).real) :=
  Adele.continuous_real.generalLinearGroup_map.inv

lemma eventually_same_fin :
    ∀ᶠ g' in 𝓝 g, ∀ p [Fact p.Prime], Same ((fromAdele g).fin p) ((fromAdele g').fin p) := by
  have basis : ∀ᶠ h : GL ι (Adele ℚ) in 𝓝 1, ∀ p [Fact p.Prime],
      Whole (map (Adele.padic p) h) := by
    have good : ∀ᶠ h : GL ι (Adele ℚ) in 𝓝 1, ∀ i j (v : Place ℚ), h i j v ∈ v.ring := by
      refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
      refine ((Units.continuous_val.matrix_elem i j).tendsto _)
        ((RestrictedProduct.isOpen_forall_mem Place.isOpen_ring).mem_nhds ?_)
      intro v
      simp only [Units.val_one, Matrix.one_apply]
      split
      · exact one_mem _
      · exact zero_mem _
    filter_upwards [good] with h hh p _ i j
    rw [Matrix.GeneralLinearGroup.map_apply, Adele.norm_padic]
    exact hh i j (FinPlace.rat p).toPlace
  have s : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using! ((continuous_const (y := g⁻¹)).mul continuous_id).tendsto g
  have t : Tendsto (fun h => h⁻¹ * g) (𝓝 g) (𝓝 1) := by
    simpa using! (continuous_id.inv.mul (continuous_const (y := g))).tendsto g
  filter_upwards [s.eventually basis, t.eventually basis] with h h₁ h₂ p _
  simpa [fromAdele, Same] using And.intro (h₁ p) (h₂ p)

lemma rat_congr {Λ Λ' : Period ι}
    (h : ∀ p [Fact p.Prime], Same (Λ.fin p) (Λ'.fin p)) :
    Λ.rat = Λ'.rat := by
  ext
  simp only [mem_rat, (same_iff_lat_eq _ _).mp (h _)]

lemma locallyConstant_rat :
    IsLocallyConstant (fun g : GL ι (Adele ℚ) => (fromAdele g).rat) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (eventually_same_fin g).mono fun _ h => (rat_congr h).symm

end Period
end LatticeModifications
end OAI.NumberTheory.Langlands
