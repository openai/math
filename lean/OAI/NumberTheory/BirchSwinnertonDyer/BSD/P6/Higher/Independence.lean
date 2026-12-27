module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Strand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse.Travel

/-!
# Joint independence via travel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Impulse

variable {t : Impulse} {b : ℕ}

theorem Impulse.Quiet.fixed (h : t.Quiet b) : exhibitField b ≤ t.journey.stationary := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  obtain ⟨M, _, _, _, r, e, v, hr, hs, s⟩ := hz
  have path : t.journey.Travel z (e v) := by
    simpa [h hr hs] using travel (t := t) hr e v s (by simp [h hr hs])
  have he : e v = z := by simpa [hr.one] using s.at_one
  rw [he] at path
  exact path

theorem OverRow.travel_eval {t : Journey} {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {x y : ℂ ⊗[ℚ] V} {e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ}
    (he : OverRow t.stationary e)
    (h : ∀ r, t.Travel (BC.row r x) (BC.row r y)) :
    t.Travel (e x) (e y) := by
  let d := finBasis ℚ V
  rw [← (d.baseChange ℂ).sum_repr x, ← (d.baseChange ℂ).sum_repr y,
    map_sum, map_sum]
  apply Journey.Travel.sum
  intro i _
  rw [map_smul, map_smul, repr_row, repr_row, Basis.baseChange_apply]
  exact (h _).mul (Journey.stationary_travel (he (d i)))

namespace Strand

/-- Actual translation on periods. -/
theorem Translates.travel_row {s : Strand b} {v} (h : s.Translates t v)
    {e} (he : OverRow t.journey.stationary e) {x} (hx : x ∈ s.u.M.X.D) :
    t.journey.Travel (e x) (e (x + s.u.p x • s.u.i v)) := by
  rw [← h]
  refine he.travel_eval fun r => travel (rhoC_localRep s.u.M.X) _ _
    (see s.u.isGlobal.eligible r hx) ?_
  change kick s.R t _ = _
  rw [h, s.p_kick, zero_smul]

variable {ι : Type*} {κ : Type} {S : ι → Strand b}
  {K : IntermediateField ℚ ℂ} {x : ι → κ → ℂ}

/-- We can vary the coordinates freely. -/
theorem Separate.vary (hd : Separate S) (le : K ≤ exhibitField b)
    (hx : ∀ i, (S i).u.Coordinates K (x i)) (y : ι → κ → ℂ) :
    ∃ t : Impulse, K ≤ t.journey.stationary ∧ ∀ i j, t.journey.Travel (x i j) (y i j) := by
  choose e he he' using fun i => (hx i).frame (S i).filtration
  choose v hv using fun i => (he i).2.2 (y i - x i)
  obtain ⟨t, hq, ht⟩ := hd.attain v
  have hk := le.trans hq.fixed
  refine ⟨t, hk, fun i j => ?_⟩
  have eq : e i ((S i).u.i (v i)) = _ := hv i
  simpa [eq, he'] using (ht i).travel_row (((he i).mono hk).1 j) (S i).u.center_mem_D

/-- Coordinates of all the strands are jointly algebraically independent. -/
theorem Separate.independent (hd : Separate S) (le : K ≤ exhibitField b)
    (hx : ∀ i, (S i).u.Coordinates K (x i)) :
    AlgebraicIndependent K (fun p : ι × κ => x p.1 p.2) := by
  apply Journey.algebraicIndependent
  intro y
  obtain ⟨t, hk, h⟩ := hd.vary le hx (fun i j => y (i, j))
  exact ⟨_, hk, fun p => h p.1 p.2⟩

end Strand

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
