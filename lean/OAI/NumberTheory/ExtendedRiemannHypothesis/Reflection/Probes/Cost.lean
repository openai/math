module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Implementation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Model
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Increment
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic

/-!
# The radial probe tariff

Existence of the tariff, with costs characterized as suprema of rates.
This provides depth models, increment rule, and convexity. The remaining
rules comparing to finite prices are proved separately.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
  {J : ColdPrice (ZMod q)} {T : View Plane E} {X : Batch q E}

private theorem rates_empty : rates J T ∅ = {0} := by
  ext
  constructor
  · rintro ⟨t, ht, α, _, m, x, h, rfl⟩
    have : IsEmpty α := ⟨fun i ↦ (h i).elim fun _ hx ↦ hx.1⟩
    rw [Pricing.maskPrice_empty _ ht]
    exact Set.mem_singleton_iff.mpr (sub_self _)
  · rintro rfl
    refine ⟨1, one_pos, Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, ?_⟩
    rw [Pricing.maskPrice_empty _ one_pos]
    exact (sub_self _).symm

private theorem rates_bdd (hX : Good X) : BddAbove (rates J T X) := by
  classical
  induction X, hX.finite using Set.Finite.induction_on with
  | empty =>
    rw [rates_empty]
    exact bddAbove_singleton
  | @insert p X _ _ ih =>
    obtain ⟨x, f⟩ := p
    have h := hX.subset (Set.subset_insert _ _)
    have hf : IsProbe f := hX.probes _ (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := ih h
    exact ⟨_, insert_bound h hf measurable_const (fun _ ↦ le_rfl) (Forced.bottom T X x) hc⟩

/-- Radial probes: depth models and cost satisfying increment rule
and convexity, with the supremum formula. -/
public theorem exists_tariff (J : ColdPrice (ZMod q)) (T : View Plane E) :
    ∃ D : Tariff q T, D.Realizes J := by
  choose A hA using exists_depth (q := q) T
  let c (X) := sSup (rates J T X)
  have hc (X) (hX : Good X) : IsLUB (rates J T X) (c X) :=
    isLUB_csSup ⟨0, rates_mono (Set.empty_subset X) (by rw [rates_empty]; rfl)⟩ (rates_bdd hX)
  exact ⟨{
    depth := A
    request h := (hA ..).mpr (Forced.request h)
    holds _ _ _ h := (hA ..).mpr (Forced.holds h)
    persist h hx := (hA ..).mpr (((hA ..).mp hx).mono h)
    cost := c
    empty := by simp [c, rates_empty]
    mono hY h := (hc _ (hY.subset h)).mono (hc _ hY) (rates_mono h)
    inc hX hf hg hg0 hx := (hc _ (hX.insert _ hf)).2
      (insert_bound hX hf hg hg0 ((hA ..).mp hx) (hc _ hX).1)
    convex hX hf _ _ x := cost_convex_band hc hX hf x
  }, hc⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
