module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.EmbeddingPackets
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FieldExtension
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Trimming packets

Single-coordinate step; this suffices, by saturation with an
infinitesimal budget per step.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.Trim

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds

variable {I : Type}

structure Inside (L T : Leaf I) : Prop where
  field : L.D ≤ T.D
  picks {i σ} : T.Has i σ → L.Has i σ

lemma Inside.refl (L : Leaf I) : Inside L L := ⟨le_rfl,id⟩

lemma Inside.trans {L T U : Leaf I} (h : Inside L T) (g : Inside T U) :
    Inside L U := ⟨h.field.trans g.field, fun x => h.picks (g.picks x)⟩

structure Kept (L : Leaf I) (z : ℂ) (r : ℝ) : Prop where
  mem : z ∈ L.D
  cost {i σ} : L.Has i σ → ‖σ z‖ ≤ Real.exp r

lemma Kept.of_inside {L T : Leaf I} {z : ℂ} {r : ℝ} (h : Kept L z r) (g : Inside L T) :
    Kept T z r := ⟨g.field h.mem, fun x => h.cost (g.picks x)⟩

open scoped BigOperators

private lemma tail (K : Type) [Field K] [NumberField K]
    (x : K) (r : ℝ) (bad : Set (K →+* ℂ))
    (b : ∀ f ∈ bad, Real.exp r < ‖f x‖) :
    bad.ncard * r / Module.finrank ℚ K ≤ Arith.height x := by
  have m := LocalEstimates.Facet.hasSum_logpos x
  have s := m.summable.le_tsum none (fun _ _ => Finset.expect_nonneg (fun _ _ => le_max_left ..))
  rw [m.tsum_eq] at s
  change (𝔼 f : K →+* ℂ, max 0 (Real.log ‖f x‖)) ≤ _ at s
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card] at s
  apply le_trans _ s
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let e := bad.toFinite
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ e.toFinset)
    (fun _ _ _ => le_max_left ..))
  rw [Set.ncard_eq_toFinset_card _ e, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun i h => le_trans ?_ (le_max_right ..))
  simpa using Real.log_le_log (Real.exp_pos _) (b _ (by simpa using h)).le

private lemma trim (L : Leaf I) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ L.D) (h : Arith.height z ≤ r * (L.δ-δ)) :
    ∃ T, Inside L T ∧ Kept T z r ∧ T.δ = δ := by
  let : NumberField L.D := by constructor
  let x : L.D := ⟨z,hz⟩
  let P (i) := {f ∈ L.P i | ‖f x‖ ≤ Real.exp r}
  have m (i) : δ ≤ (P i).ncard / (Module.finrank ℚ L.D : ℝ) := by
    let bad := L.P i \ P i
    have t := tail L.D x r bad fun f g => lt_of_not_ge fun e => g.2 ⟨g.1,e⟩
    rw [← Arith.height_map L.D.val x, mul_comm, mul_div_assoc] at t
    have d := le_of_mul_le_mul_left (le_trans t h) hr
    have e := L.mass i
    rw [← Set.ncard_sdiff_add_ncard_of_subset (show P i ⊆ L.P i from fun _ b => b.1),
      Nat.cast_add, add_div] at e
    dsimp [bad] at d
    linarith only [d,e]
  refine ⟨⟨L.D,P,δ,hδ,m⟩, ⟨le_rfl, fun e => e.1⟩, ⟨hz, fun e => e.2⟩, rfl⟩

lemma refine_once (L : Leaf I) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {z : ℂ} (hz : IsAlgebraic ℚ z) (h : Arith.height z ≤ r * (L.δ-δ)) :
    ∃ T, Inside L T ∧ Kept T z r ∧ T.δ = δ := by
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let F := L.D ⊔ IntermediateField.adjoin ℚ {z}
  let d := ArithmeticOrbits.Dispatch.of_prerequisites
  let S := L.extend d (show L.D ≤ F from le_sup_left)
  have m : z ∈ S.D :=
    (show _ ≤ F from le_sup_right) (IntermediateField.subset_adjoin _ _ rfl)
  obtain ⟨T,i,k,v⟩ := trim S hr hδ m h
  have : Inside L S := ⟨le_sup_left, id⟩
  exact ⟨T,this.trans i,k,v⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability.Trim
