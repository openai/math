module

public import OAI.NumberTheory.Langlands.PlacesCompletion
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.PlacesAction
import OAI.NumberTheory.Langlands.PlacesLocal

/-!
# Clearing finitely many conjugate-place denominators without changing local sizes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Finite ι]

private lemma broader {V T : Finset (FinPlace E)} (sub : V ⊆ T) (x : ι → E)
    (h : ∀ v ∈ V, ∀ i, v.toPlace.abv (x i) ≤ 1) :
    ∃ a : E, (∀ v ∈ V, v.toPlace.abv a = 1) ∧
      ∀ v ∈ T, ∀ i, v.toPlace.abv (a * x i) ≤ 1 := by
  classical
  let q : T → Place E := fun v => v.val.toPlace
  have inj : Function.Injective q :=
    fun _ _ e => Subtype.ext (Place.finite.inj e)
  let s (v : T) : Set v.val.Comp :=
    {a | v.val ∈ V → ‖a‖ = 1} ∩
    ⋂ i, {a | ‖a * algebraMap E v.val.Comp (x i)‖ ≤ 1}
  have op (v : T) : IsOpen (s v) := by
    apply IsOpen.inter
    · by_cases hv : v.val ∈ V
      · simpa [hv, Metric.sphere] using
          IsUltrametricDist.isOpen_sphere (0 : v.val.Comp) one_ne_zero
      · simp [hv]
    · refine isOpen_iInter_of_finite fun i => ?_
      have c := continuous_id'.mul
        (continuous_const (y := algebraMap E v.val.Comp (x i)))
      simpa [Set.preimage, Metric.closedBall] using
        (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage c

  have ne (v : T) : (s v).Nonempty := by
    by_cases hv : v.val ∈ V
    · refine ⟨1, fun _ => norm_one, Set.mem_iInter.mpr fun i => ?_⟩
      change ‖1 * _‖ ≤ 1
      rw [one_mul, Place.norm_algebraMap]
      exact h _ hv _
    · refine ⟨0, fun m => (hv m).elim, Set.mem_iInter.mpr fun i => ?_⟩
      simp
  have oo : IsOpen (Set.univ.pi s) := isOpen_set_pi (Set.toFinite _) (fun v _ => op v)
  have nn : (Set.univ.pi s).Nonempty :=
    ⟨fun v => (ne v).choose, fun v _ => (ne v).choose_spec⟩
  obtain ⟨a, mem⟩ := (Place.denseRange_pi q inj).exists_mem_open oo nn
  refine ⟨a, ?_, ?_⟩
  · intro v hv
    rw [← Place.norm_algebraMap]
    exact (mem ⟨v,sub hv⟩ trivial).1 hv
  · intro v hv i
    rw [← Place.norm_algebraMap, map_mul]
    exact Set.mem_iInter.mp (mem ⟨v,hv⟩ trivial).2 i

lemma clearing (V : Finset (FinPlace E)) (x : ι → E)
    (h : ∀ v ∈ V, ∀ i, v.toPlace.abv (x i) ≤ 1) :
    ∃ a : E, (∀ v ∈ V, v.toPlace.abv a = 1) ∧
      ∀ v ∈ V, ∀ σ : Gal(E/ℚ), ∀ i,
        v.toPlace.abv (σ (a * x i)) ≤ 1 := by
  classical
  let := Fintype.ofFinite Gal(E/ℚ)
  let T : Finset (FinPlace E) :=
    Finset.univ.biUnion (fun σ : Gal(E/ℚ) => V.image (σ • ·))
  have mem (σ : Gal(E/ℚ)) (v) (hv : v ∈ V) : σ • v ∈ T :=
    Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
  have sub : V ⊆ T := fun v hv => by simpa using mem 1 v hv
  obtain ⟨a, norm, ok⟩ := broader sub x h
  refine ⟨a, norm, ?_⟩
  intro v hv σ i
  have k : (σ.symm • v.toPlace).abv (a * x i) ≤ 1 := ok _ (mem σ.symm v hv) i
  rw [Place.abv_smul] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
