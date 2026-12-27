module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Lanyard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots.PlotStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Retract.Portrait


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Common P3 Paired Vol Fold Depth Filter MeasureTheory OpenPort
open scoped TensorProduct Topology

variable {P : Probe} [P.Saturated]
  {S : Finset Nat.Primes}

lemma plots_potential (i : Precision.Index) {Q : Pair (EntCat (Ban ℂ P)) ℤ}
    {b : Q ⟶ Q} (hb : b ≫ b = b) (h : Fold.Strict Ban.rank (Q.mask b hb)) :
    Plots i b (potential (Q.mask b hb)) := by
  exact Plots.of_strict i hb h gauge

variable (B : Basin)

section Primary

variable {Y : GS ℚ} [Y.IsSplitSemiAV] (hs : Guarded S)
  (hy : Entry S Y.primary)
  {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)

/-- The primary potential is the determinant series of the projected
short recurrence, and its curvature on each closed disk is given by
projected Euler (for growth-germ cohomology), for any choice of
precision index. -/
theorem primary_result :
    SeriesResult (sheet B hs hy hb) (primary B Y b S) ∧
      ∀ i, Plots i (entryProj (analytic B S hs) hy b)
        (primary B Y b S) := by
  exact P8.Retract.via_linear B hs hy hb

/-- Unprojected primary potential. -/
theorem primary_whole :
    SeriesResult (ambient B hs hy) (primary B Y 1 S) ∧
      ∀ i, Plots i (𝟙 (ambient B hs hy)) (primary B Y 1 S) := by
  simpa only [sheet_one, entryProj_one] using primary_result B hs hy .one

end Primary

section Marked

variable (A : AV ℚ) [A.BlochSetup] {b : ℂ ⊗[ℤ] End A.toGS}

theorem marked_eq : marked B A b S = primary B A.G (A.Gact b) S := by
  rfl

theorem marked_one : marked B A 1 S = primary B A.G 1 S := by
  rw [marked_eq B, map_one]

variable (hs : Guarded S) (hg : Entry S A.G.primary)

theorem marked_via_root (hb : IsIdempotentElem b) :
    SeriesResult (markedSheet B A hs hg hb) (marked B A b S) ∧
      ∀ i, Plots i (entryProj (analytic B S hs) hg (A.Gact b)) (marked B A b S) := by
  exact P8.Retract.via_root B hs hg (hb.map A.Gact)

/-- Marked series result, with lifted projector. -/
theorem marked_result (hb : IsIdempotentElem b) :
    SeriesResult (markedSheet B A hs hg hb) (marked B A b S) := by
  exact (marked_via_root B A hs hg hb).1

/-- Marked central limit in the projected setting, given acyclicity for
the whole marked fold. Transport of acyclicity uses the perturbations,
not a direct fold of the projector. -/
theorem marked_center (hac : Dyad.Acyclic (atCenter B A S hs hg))
    (hb : IsIdempotentElem b) :
    Tendsto (marked B A b S) (Potential.ap 0) (𝓝 (torsion B A b S)) := by
  exact (P8.Retract.projected B hs A hg hac hb).2.2.2

theorem torsion_one (hac : Dyad.Acyclic (atCenter B A S hs hg)) :
    torsion B A 1 S = Dyad.τ (atCenter B A S hs hg) := by
  have h := marked_result B A hs hg .one
  rw [markedSheet_one] at h
  exact tendsto_nhds_unique (marked_center B A hs hg hac .one) (h.ap_center hac)

variable (ha : Entry S A.toGS.primary)

/-- Exact decomposition including the projector version, in any guarded set
of punctures where Bloch and the variety are entries. -/
theorem projected_decomposition (hb : IsIdempotentElem b) :
    Decomposes
      (markedSheet B A hs hg hb)
      (sheet B hs ha hb)
      (ambient B hs (Entry.gm _))
      (marked B A b S)
      (primary B A.toGS b S)
      (primary B (GS.Gm ℚ) 1 S)
      (A.projRank b) := by
  -- Decompose the disk curvature via the projected exact sequence.
  -- Normalization removes harmonic ambiguity.
  obtain ⟨sg, pg⟩ := marked_via_root B A hs hg hb
  obtain ⟨sa, pa⟩ := primary_result B hs ha hb
  obtain ⟨st, pt⟩ := primary_whole B hs (Entry.gm _)
  exact Decomposes.of_ae sg sa st
    ((pg default).decomposition (pa _) (pt _) (fun _ _ _ _ =>
      A.Gact_twist _ hg ha (Entry.gm _) hb (analytic_halyard B S hs _)))

theorem decomposition_at :
    Decomposes
      (ambient B hs hg)
      (ambient B hs ha)
      (ambient B hs (Entry.gm _))
      (marked B A 1 S)
      (primary B A.toGS 1 S)
      (primary B (GS.Gm ℚ) 1 S)
      A.rank := by
  simpa only [markedSheet_one, sheet_one, A.projRank_one_finrank, A.finrank_tensor_pts]
    using projected_decomposition B A hs hg ha .one

end Marked

theorem exact_decomposition (A : AV ℚ) [A.BlochSetup] :
    ∀ᶠ S : Finset Nat.Primes in atTop,
      ∃ (hs : Guarded S) (hg : Entry S A.G.primary) (ha : Entry S A.toGS.primary),
        Decomposes
          (ambient B hs hg)
          (ambient B hs ha)
          (ambient B hs (Entry.gm _))
          (marked B A 1 S)
          (primary B A.toGS 1 S)
          (primary B (GS.Gm ℚ) 1 S)
          A.rank := by
  filter_upwards [eventually_guarded, eventually_entry A.G.primary,
    eventually_entry A.toGS.primary] with S hs hg ha
  exact ⟨hs,hg,ha,decomposition_at B A hs hg ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
