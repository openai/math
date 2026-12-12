module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.LocalCost
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.AdelicBounds

/-!
Construct a common cap. Only externally finite data are involved;
induct, so the cap remains internal.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open Nonstandard

private theorem common : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {s : Set (★ qbar)}, s.Finite → (∀ z ∈ s, ☆(algebraMap qbar ℂ z) ∈ S.K) →
    ∃ a : ★ AdelicCost, LocalCostBound S a ∧ ☆(lamp ≤ a) ∧
      ∀ z ∈ s, ☆(petal z ≤ a ∧ petal z⁻¹ ≤ a) := by
  eventually M =>
  intro S g s fs
  induction s, fs using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨_, ‡LocalCostBound.lit g,by transfer; exact le_rfl, by simp⟩
  | @insert z s _ _ ih =>
    intro h
    obtain ⟨a,t,b,c⟩ := ih (fun _ hx => h _ (.inr hx))
    have hz := h z (.inl rfl)
    have zi : ☆(algebraMap qbar ℂ ⬡(☆(z⁻¹))) ∈ S.K := by
      rw [show ☆(algebraMap qbar ℂ ⬡(☆(z⁻¹))) = (☆(algebraMap qbar ℂ z))⁻¹ by
        transfer; simp]
      exact S.K.inv_mem hz
    have u := ‡LocalCostBound.add (‡LocalCostBound.petals g hz) (‡LocalCostBound.petals g zi)
    refine ⟨_, ‡LocalCostBound.add t u, ?_, ?_⟩
    · transfer [b]
      exact b.trans (pair_cost ..).1

    · rintro x (e|e)
      · have : x = z := e
        subst x
        transfer
        obtain ⟨i,j⟩ := pair_cost (petal z) (petal z⁻¹)
        exact ⟨i.trans (pair_cost ..).2,j.trans (pair_cost ..).2⟩
      · have k := c x e
        transfer [k]
        exact ⟨k.1.trans (pair_cost ..).1,k.2.trans (pair_cost ..).1⟩

theorem canopy : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {O : ★ VariationTuple} {d : ★ ℕ}, Standard d →
      {x : ★ ℂ | ☆(x ∈ inventory O d)}.Finite →
      (∀ x : ★ ℂ, ☆(x ∈ inventory O d) → x ∈ S.K) →
      ∃ a : ★ AdelicCost, LocalCostBound S a ∧ ☆(Covers O d a) := by
  eventually M =>
  intro S g O d e a b
  let P := ☆(inventory O d)
  have step (x : ★ ℂ) : ☆(x ∈ P) → ☆(x ∈ inventory O d) := by unfold P; transfer; exact id
  obtain ⟨p,q⟩ := ‡stitch_domestic (P := P) (a.subset (fun x => step x))
    (fun x h => b x (step x h)) (‡standard_reach e).1
  have inj : Function.Injective (fun z : ★ qbar => ☆(algebraMap qbar ℂ z)) := by
    intro x y
    transfer
    exact fun e => (algebraMap qbar ℂ).injective e
  obtain ⟨r,t,c,m⟩ := ‡common g (p.preimage inj.injOn) (fun _ h => q _ h)
  have ok (x : ★ qbar) (h : ☆(scalar O d (algebraMap qbar ℂ x))) :
      ☆(petal x ≤ r ∧ petal x⁻¹ ≤ r) := by
    apply m
    rw [Set.mem_preimage,Set.mem_ofPred_eq]
    unfold P
    transfer [h]
    exact h
  exact ⟨r,t,by transfer [c,ok]; exact ⟨c,ok⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
