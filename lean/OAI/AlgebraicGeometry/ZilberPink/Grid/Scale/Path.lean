module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.EdgeCost
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs

/-!
Path sweep after clipping, with dilation and conjugation variants.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open Vec
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds
open scoped SweepEstimates.Aura SweepEstimates.Compass SweepEstimates.Kinetic

private lemma budgets :
    ∃ b : Bond, ∀ e x, Ready e x →
      (Rig.clip x).Close b e.k ∧ (Rig.clip x).conj.Close b e.k ∧
      ∀ z : ℝ, |z| ≤ e.k → ((Rig.clip x).dial z).Close b e.k := by
  obtain ⟨a,h⟩ := ready_close
  obtain ⟨u,f⟩ := StateSpace.slice_rate (ι := Unit × Bool) Therm.unit.width a
  obtain ⟨v,g⟩ := StateSpace.slice_rate (ι := Unit × Bool) (Therm.unit.top Rig.lower).width u
  obtain ⟨c,j⟩ := StateSpace.conj_close (I := Unit) ScaleCap.width v
  obtain ⟨d,i⟩ := StateSpace.dial_close (ι := Unit × Bool) ScaleCap.width v 1
  obtain ⟨w,cw,dw⟩ := exists_ge_ge c d
  obtain ⟨b,vb,wb⟩ := exists_ge_ge v w
  refine ⟨b,fun e x r => ?_⟩
  have q : (Rig.clip x).Close v e.k :=
    (g le_rfl Rig.higher (f le_rfl Rig.lower (h e x r)).2.1).1
  exact ⟨q.mono vb,(j le_rfl q).mono (cw.trans wb),
    fun _ hz => (i le_rfl q (by simpa [e.fuel.k_one])).mono (dw.trans wb)⟩

abbrev track {e : Engine} (x : Path e) (i : ℤ) : Tile e := Rig.clip (x i)

private lemma track_edge {e : Engine} {n x} (h : Ellipse e n x) (i j) :
    Edge (track x i) (track x j) :=
  (Laws.domains.edge.slice (Laws.domains.edge.slice
    (ready_edge (h.ready i) (h.ready j)) _).2 _).1

theorem track_sweep :
    ∃ C : ℕ, ∀ e n x, Ellipse e n x → ↑C ≤ e.k →
      ∀ i j : ℤ, i.natAbs ≤ n → j.natAbs ≤ n →
      let f := track x
      let error := C * (1 + 2 * (rho e / (n+1)))
      |(f i).length - (f (i+1)).length| ≤ error ∧
      |((f i).D (f (j+1)).conj).toReal - ((f (i+1)).D (f j).conj).toReal| ≤ error ∧
      ∀ z, |z| ≤ e.k →
        |(((f i).dial z).D (f j)).toReal - (((f (i+1)).dial z).D (f (j+1))).toReal| ≤ error := by
  obtain ⟨a,g⟩ := budgets
  obtain ⟨C,s⟩ := sweep_bound ScaleCap (by rw [rig_width]; norm_num) a 0 le_rfl
  refine ⟨C, ?_⟩
  intro e n x h he i j hi hj f b
  have bound (u : ℤ) (hu : u.natAbs ≤ n) :
      e.k * gauge.H (f u) (f (u+1)) ≤ rho e / (n+1) :=
    (mul_le_mul_of_nonneg_left (clip_cost (h.ready u) (h.ready (u+1)))
      (zero_le_one.trans e.fuel.k_one)).trans (h.cheap u (by omega) (by omega))
  have ok : C * (1 + e.k * (gauge.H (track x i) (track x (i+1)) +
      gauge.H (track x j) (track x (j+1)))) ≤ b := by
    unfold b
    rw [mul_add e.k, _root_.two_mul]
    gcongr
    · exact bound i hi
    exact bound j hj
  have ti := track_edge h i (i+1)
  have tj := track_edge h j (j+1)
  have k u := g _ _ (h.ready u)
  have r := s e he _ _ _ _ ti (Laws.domains.edge.turn tj)
    (k _).1 (k _).1 (k _).2.1 (k _).2.1
  rw [(Laws.atA Meter.canonical).turn (Meter.formulas.arc_of tj)] at r
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (r.trans ok),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (r.trans ok), fun z hz => ?_⟩
  have d := s e he _ _ _ _ (Laws.domains.edge.dial ti z) tj
    ((k _).2.2 z hz) ((k _).2.2 z hz) (k _).1 (k _).1
  rw [(Laws.atA Meter.canonical).dial (Meter.formulas.arc_of ti)] at d
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (d.trans ok)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
