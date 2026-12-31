module

public import OAI.AlgebraicGeometry.Langlands.Stability.AS
public import OAI.AlgebraicGeometry.Langlands.Stability.Induction
import OAI.AlgebraicGeometry.Langlands.Stability.Wild
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Purely inseparable and immediate curve case. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

lemma complete_power (F : Type) [NormedField F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    IsComplete (Set.range (frobenius F p)) := by
  suffices IsUniformInducing (frobenius F p) from this.isComplete_range
  refine Metric.isUniformInducing_iff.mpr ⟨?_, ?_⟩
  · apply uniformContinuous_of_continuousAt_zero
    exact (continuous_id.pow p).continuousAt
  · intro δ hδ
    refine ⟨δ^p, pow_pos hδ p, fun h => ?_⟩
    rw [dist_eq_norm, ← map_sub, frobenius_def, norm_pow] at h
    rw [dist_eq_norm]
    exact lt_of_not_ge fun e => h.not_ge (pow_le_pow_left₀ hδ.le e _)

lemma gen_closed {K F : Type} [NontriviallyNormedField K] [NormedField F]
    [NormedAlgebra K F] {x : F} (hd : Dense (K⟮x⟯ : Set F))
    (B : IntermediateField K F) [CompleteSpace B] (h : IsIntegral B x) :
    B⟮x⟯ = ⊤ := by
  let := nalgTop B
  have := adjoin.finiteDimensional h
  have cl : IsClosed (B⟮x⟯ : Set F) := by
    exact (B⟮x⟯.toSubalgebra.toSubmodule).closed_of_finiteDimensional
  have ss : K⟮x⟯ ≤ B⟮x⟯.restrictScalars K :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self B x)
  exact top_unique fun y _ => (closure_minimal (show (_ : Set F) ⊆ _ from ss) cl) (hd y)

variable {K F L : Type} [NontriviallyNormedField K] [IsAlgClosed K]
    [NormedField F] [NormedField L] [NormedAlgebra K F] [NormedAlgebra K L]
    [NormedAlgebra F L] [IsScalarTower K F L] [FiniteDimensional F L]
    {p : ℕ} [Fact p.Prime]

lemma pure_step [CompleteSpace F] [CharP F p] {x : F} (hd : Dense (K⟮x⟯ : Set F))
    {y : L} (hy : F⟮y⟯ = ⊤) (hn : y ∉ (⊥ : IntermediateField F L))
    (ht : y^p ∈ (⊥ : IntermediateField F L)) :
    ∃ z : L, Dense (K⟮z⟯ : Set L) := by
  have hp : p.Prime := Fact.out
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  have d : finrank F L = p := Wild.degree ⟨y, hy, hn, .inl ht⟩
  obtain ⟨t, ht⟩ := mem_bot.mp ht
  let B : IntermediateField K F := (frobenius F p).fieldRange.toIntermediateField (by
    intro a
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
    exact ⟨_, (map_pow (algebraMap K F) z p).symm⟩)
  have pown : x^p ∈ (⊥ : IntermediateField B F) :=
    mem_bot.mpr ⟨⟨_, x, rfl⟩, rfl⟩
  have : CompleteSpace B := (complete_power F p).completeSpace_coe
  have integral : IsIntegral B x := by
    obtain ⟨a, ha⟩ := mem_bot.mp pown
    apply IsIntegral.of_pow hp.pos
    rw [← ha]
    exact isIntegral_algebraMap
  have gen := gen_closed hd B integral
  have tnt : t ∉ (⊥ : IntermediateField B F) := by
    intro h
    obtain ⟨⟨_,u,rfl⟩,rfl⟩ := mem_bot.mp h
    refine hn (mem_bot.mpr ⟨u, (frobenius L p).injective ?_⟩)
    rw [frobenius_def, frobenius_def, ← ht, ← map_pow]
    rfl
  have xnt : x ∉ (⊥ : IntermediateField B F) := fun h =>
    tnt (by rw [← adjoin_simple_eq_bot_iff.mpr h, gen]; trivial)
  have := adjoin.finiteDimensional integral
  rw [gen] at this
  have : FiniteDimensional B F := topEquiv.toLinearEquiv.finiteDimensional
  have dB : finrank B F = p := Wild.degree ⟨x, gen, xnt, .inl pown⟩
  let C : IntermediateField B F :=
    ((frobenius L p).fieldRange.comap (algebraMap F L)).toIntermediateField (by
      rintro ⟨_,u,rfl⟩
      exact ⟨_, (map_pow (algebraMap F L) u p).symm⟩)
  have := isSimpleOrder_of_finrank_prime B F (by rw [dB]; exact hp)
  have top : C = ⊤ := (eq_bot_or_eq_top C).resolve_left fun e =>
    tnt (e ▸ (show t ∈ C from ⟨y, ht.symm⟩))
  have hx : x ∈ C := by rw [top]; trivial
  obtain ⟨z, hz : z^p = algebraMap F L x⟩ := hx
  have := isSimpleOrder_of_finrank_prime F L (by rw [d]; exact hp)
  have zg : F⟮z⟯ = ⊤ := by
    refine (eq_bot_or_eq_top _).resolve_left fun e => ?_
    obtain ⟨u,rfl⟩ := mem_bot.mp (adjoin_simple_eq_bot_iff.mp e)
    rw [← map_pow] at hz
    exact xnt (mem_bot.mpr ⟨⟨_,u,rfl⟩, (algebraMap F L).injective hz⟩)
  refine ⟨z, dense_gen fun A c h => ?_⟩
  exact closed_all hd zg A c (hz ▸ _root_.pow_mem h p) 0 (by simpa)

omit [IsAlgClosed K] in
lemma bot_surj [CompleteSpace K] {x : F} (hd : Dense (K⟮x⟯ : Set F))
    (h : x ∈ (⊥ : IntermediateField K F)) : Function.Surjective (algebraMap K F) := by
  rw [adjoin_simple_eq_bot_iff.mpr h] at hd
  let B : IntermediateField K F := ⊥
  have : FiniteDimensional K B :=
    finite_of_finrank_pos (by rw [finrank_eq_one_iff.mpr rfl]; omega)
  have c : IsClosed (B : Set F) := B.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  intro y
  exact mem_bot.mp (c.closure_subset (hd y))

omit [IsAlgClosed K] in
lemma bot_immediate [CompleteSpace K] {x : F} (hd : Dense (K⟮x⟯ : Set F))
    (h : x ∈ (⊥ : IntermediateField K F)) : Immediate K F := by
  intro y hy
  obtain ⟨u,rfl⟩ := bot_surj hd h y
  exact ⟨u, by rw [sub_self, norm_zero]; exact norm_pos_iff.mpr hy⟩

variable (p K)
theorem immediate_stable [CharP K p] [IsUltrametricDist K] [CompleteSpace K] :
    ImmediateStable p (K := K)
      (fun F _ _ => Immediate K F ∧ ∃ x : F, Dense (K⟮x⟯ : Set F)) where
  immediate F L := fun ⟨h,_⟩ => h.extend L
  upgrade F L := by
    intro _ _ _ _ _ _ _ _ _ _ _
    rintro ⟨h,x,hd⟩ hh
    refine ⟨h.extend L, ?_⟩
    rcases hh with hh | ⟨y,hy,hn, ht⟩
    · have gen : F⟮(0 : L)⟯ = ⊤ :=
        top_unique fun y _ => bot_le (a := F⟮(0 : L)⟯) (mem_bot.mpr
          ((Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hh).2 y))
      refine ⟨algebraMap F L x, dense_gen fun A c hx => ?_⟩
      exact closed_all hd gen A c hx 0 (by simp)
    have := charP_of_injective_algebraMap (algebraMap K F).injective p
    rcases ht with ht|ht
    · exact pure_step hd hy hn ht
    apply as_step _ hd hy hn ht
    have nt : x ∉ (⊥ : IntermediateField K F) := by
      intro h
      apply hn
      have := Module.Finite.of_surjective (Algebra.linearMap K F) (bot_surj hd h)
      have : FiniteDimensional K L := .trans K F L
      obtain ⟨u,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 y
      rw [IsScalarTower.algebraMap_apply K F L]
      exact mem_bot.mpr ⟨_,rfl⟩
    intro c
    obtain ⟨d,hd⟩ := h (x - algebraMap K F c)
      (sub_ne_zero.mpr fun e => nt (mem_bot.mpr ⟨_,e.symm⟩))
    exact ⟨c+d, by rwa [map_add, ← sub_sub]⟩

end OAI.AlgebraicGeometry.Langlands.Stability
