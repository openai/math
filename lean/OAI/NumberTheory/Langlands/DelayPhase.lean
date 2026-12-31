module

public import OAI.NumberTheory.Langlands.DelayedPrice.Delay
public import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit

/-!
# Phase measure of a delayed price
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter Topology

namespace DelayedPrice

variable {C : TriCat} (D : DelayedPrice C) {a b : ℝ} {X : C}

noncomputable def phase (X : C) : FiniteMeasure ℝ :=
  limUnder D.near fun P => P.phase X

noncomputable abbrev τ (X : C) : Measure ℝ := (D.phase X).toMeasure

private lemma phase_spec (hx : D.base.Ioc a b X) :
    PhaseLaw (D.τ X) (D.mass X) (D.Z X) (fun p => D.r p X) ∧
    Tendsto (fun P : Price C => P.phase X) D.near (𝓝 (D.phase X)) ∧
    ∀ᵐ x ∂D.τ X, x ∈ Set.Icc (a - D.K) (b + D.K) :=
  PhaseLaw.limit (Eventually.of_forall fun P => P.phaseLaw X)
    (D.eventually_fits.mono fun P f => P.ae_Icc_of_ioc ⟨f.disp.high hx.1, f.disp.low hx.2⟩)
    (D.tendsto_mass X) (D.tendsto_Z X) (fun p => D.tendsto_r p X)

lemma phaseLaw (X : C) : PhaseLaw (D.τ X) (D.mass X) (D.Z X) (fun p => D.r p X) :=
  let ⟨_, _, h⟩ := D.base.bounded X
  (D.phase_spec h).1

lemma tendsto_phase (X : C) :
    Tendsto (fun P : Price C => P.phase X) D.near (𝓝 (D.phase X)) :=
  let ⟨_, _, h⟩ := D.base.bounded X
  (D.phase_spec h).2.1

lemma ae_Icc (hx : D.base.Ioc a b X) :
    ∀ᵐ x ∂D.τ X, x ∈ Set.Icc (a - D.K) (b + D.K) :=
  (D.phase_spec hx).2.2

end DelayedPrice

lemma Price.phase_delay {C : TriCat} (P : Price C) (X : C) :
    P.delay.phase X = P.phase X :=
  FiniteMeasure.toMeasure_injective ((P.delay.phaseLaw X).unique (P.phaseLaw X) fun _ => rfl)

end OAI.NumberTheory.Langlands
