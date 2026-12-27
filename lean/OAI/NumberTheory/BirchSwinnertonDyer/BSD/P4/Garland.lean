module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Award
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Blossom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant

/-!
# Arithmetic fold with Bloch markings

Combine finite case and period readout with global ascent at any
guarded good puncture set. This yields the central torsion comparison,
with shifts even identifying the Lie key. Also records an arithmetic
tether before using the archimedean torsion calculation, in the
one-column case, for use with a spectator on fresh axes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Graph

open Common P3 Lambda Filter EchoChamber

variable (B : Basin) (A : AV ℚ) [A.BlochSetup]

/-- In the one-column Bloch case the arithmetic unit is tethered to Lie. -/
public theorem av_tether_impl [Unique A.MarkIdx] :
    Tether B.R.W B.R.W (B.R.W.evalA.obj (B.pool.J A.G.primary)) := by
  obtain ⟨s, f, c⟩ := ((blooms B A).and (bloch B A).eventually_call).exists
  obtain ⟨S, h⟩ := c.exists
  exact quorum_tether h (h.defaultLoad.sonorous default (f S h _ _).1)

end BSD.P4.Graph

namespace BSD.P4.Relative

open Common P3 Lambda Graph _root_.CategoryTheory CategoryTheory Log Filter

private lemma readout (B : Basin) (A : AV ℚ) [A.BlochSetup] : (bloch B A).Readout A.perG := by
  intro i j
  let e := P3.Raw.Sheet.flame B.toContext
  have f : e.hom.real ≫ e.inv.real = 𝟙 _ :=
    ((Raw.baseChange B.R.W.aAQ ⋙ Raw.baseChange B.R.W.archAQ).mapIso e).hom_inv_id
  have v : A.G.lieDualOver ℝ (A.basisG.coord j) (A.markLog i) = A.perG j i := by
    simp only [GS.lieDualOver, ← GS.lieBasisBC_coord]
    rfl
  change B.pool.wickCol (A.marking i) ≫
      (B.pool.archLie A.G.emptyMotive).row (A.basisG.coord j) ≫ e.inv.real = _
  rw [← Category.assoc, B.pool.wickCol_marking_row, Linear.smul_comp, f, v]

public theorem center_key_impl (B : Basin) (A : AV ℚ) [A.BlochSetup]
    {S : Finset Nat.Primes} (hs : Guarded S) (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    ∃ hg,
      Dyad.Acyclic (atCenter B A S hs hg) ∧
      ∃ ρ t, Shifts (B.lambda A.G) A S (Dyad.τ (atCenter B A S hs hg)) ρ t ∧
        Key.entry (both ρ t) = B.pool.stamp A.G := by
  revert S
  obtain ⟨s, f, c⟩ := ((blooms B A).and (bloch_call B A)).exists
  intro S hs g
  have h := c S hs g
  let k := h.defaultLoad
  have good := k.sonorous default (f S h k _).1
  obtain ⟨acyclic, t⟩ := k.torsion good A.det_perG_ne_zero (readout B A) gauge
  have v := (k.volume good).trans (B.pool.lieFrame_key A.G A.basisG)
  refine ⟨h.entry, acyclic, _, _, ⟨?_, t, fun p => (f S h k p).2 g⟩, v⟩
  rw [B.lambda_eq, B.pool.charge_eq_reduce, ← v, reduce_entry]

end BSD.P4.Relative

end OAI.NumberTheory.BirchSwinnertonDyer
