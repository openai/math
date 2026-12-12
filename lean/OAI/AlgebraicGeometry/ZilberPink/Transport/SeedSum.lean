module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Seed
public import OAI.AlgebraicGeometry.ZilberPink.Transport.CommonResidue
public import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeSums
import OAI.AlgebraicGeometry.ZilberPink.Transport.FlagWidth
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

/-! Seed merging. -/

public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard OAI.NumberTheory.Transcendence Groups PeriodBounds

private lemma splitting :
    ∀ᵂ M, ∀ (n m : Ix) (R : ★ Region), ∃ (e : Relabel ((stereo n R).prod (stereo m R))
      (stereo (n.sum m) R)), (∃ f, e.Mirrors f) ∧ ☆(e = (R.sumCLabels n.α m.α).symm) := by
  eventually M =>
  transfer
  exact fun n m R => ⟨_,(DigitWindows.PairedData.trEquiv _ _).surjective _,rfl⟩

lemma seed_budget_sum :
    ∀ᵂ M, ∀ [RegisterKit M] (ρ : ★ ℝ) (_ : 0 ≤ ρ) (n m : Ix) (R : ★ Region),
    budget ρ (n.sum m) R = budget ρ n R + budget ρ m R := by
  eventually M =>
  intro _ ρ hρ n m R
  obtain ⟨_,⟨_,e⟩,_⟩ := ‡splitting n m (high R)
  exact (e.bij.mass hρ).symm.trans Wire.mass_prod

theorem merge_seed [Tangent.Current] :
    ∀ᵂ M, ∀ [RegisterKit M] [IndexWorld M]
      {S : Scale} {P : Protocol S} {W : P.Lineup},
      0 ≤ S.ρ → Timed W → ∀ {R : ★ Region} {n m : Ix}
        {x : S.PhaseSection n} {y : S.PhaseSection m} {u v},
      Seed W R x u → Seed W R y v →
      ∃ z, Seed W R (x.sum y) z ∧ Yields z (pair u v) := by
  eventually M =>
  intro _ _ S P W r h R n m x y u v hx hy
  obtain ⟨e,⟨f,hf⟩,ee⟩ := ‡splitting n m R
  have p := hx.power.sum hy.power
  let z : P.Sample (stereo (n.sum m) R) := fun q => push f (prod (u q) (v q))
  refine ⟨z, ⟨?_,p,?_,?_⟩, ⟨.ofInj f hf.bij.inj, ?_⟩⟩
  · have := hx.fin
    have := hy.fin
    exact Finite.of_equiv _ (n.sumEquiv m)
  · intro q
    have rep := ((hx.rep q).pack (hy.rep q)).play hf
    refine (Eq.mp (congrArg (fun t => q.seat.bench.Rep t (z q)) ?_) rep)
    have a := ‡Scale.regular_powered hx.power q.visitor
    have b := ‡Scale.regular_powered hy.power q.visitor
    have mm := ‡Scale.margin_powered p q.visitor
    have hW (i : ★ ℤ) (hi : pitch i ≤ Scale.margin (x.sum y q.visitor)) :=
      h.maxwell q.seat.thermalData i (mm.of_le hi)
    transfer [ee,a,b,hW]
    subst e
    symm
    apply Smooth.rawSong_sum a b
    intro i hi
    apply hW
    rw [abs_le] at hi
    omega
  · intro q
    change size (push _ _) ≤ budget _ (n.sum m) _
    have mrg := ‡seed_budget_sum _ r n m R
    rw [size_push_inj hf.bij.inj,size_prod,mrg]
    exact add_le_add (hx.cheap q) (hy.cheap q)
  · intro q
    exact (residue_ofInj ..).trans (pull_push hf.bij.inj _)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
