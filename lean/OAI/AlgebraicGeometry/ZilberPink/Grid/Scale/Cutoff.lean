module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeat
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservationProofs

/-!
Absolute clamp-separation consequence of PeriodBounds.SweepEstimates.LengthBounds.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open SweepEstimates LimitStates Filter Topology
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Compass.holds
open scoped Compass Kinetic

lemma separates (a : Bond) :
    ∃ (C : ℝ) (N : ℕ), ∀ e : Engine, ↑N ≤ e.k → ∀ x : Pod e.arena,
      x.Maxwell → x.Close a e.k → dist (clamp e.k C x) x ^ 2 ≤ N := by
  obtain ⟨p,hp⟩ := Oven.pole_budget (- (1/2))
  obtain ⟨g,ag,pg⟩ := exists_ge_ge a p
  use girth g
  by_contra! h
  choose e he x mx cx fail using h
  let q n := dist (clamp (e n).k (girth g) (x n)) (x n) ^ 2
  have qpos n : 0 < q n := (Nat.cast_nonneg _).trans_lt (fail n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  let B : Batch ℕ :=
    ⟨⟨U, fun n => (q n)⁻¹, fun n => inv_nonneg.mpr (qpos n).le⟩, fun n => (e n).arena⟩
  have grows : Tendsto (fun n : ℕ => (n:ℝ)) B.U atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  let : B.VanishingBatch := {
    flare := fun n => inferInstanceAs (e n).arena.FlagInterpolation
    fold := fun n => inferInstanceAs (e n).arena.Fold
    weight := (tendsto_atTop_mono (fun n => (fail n).le) grows).inv_tendsto_atTop
  }
  let o : Oven B := ⟨⟨fun n => (e n).k,tendsto_atTop_mono he grows⟩, girth g⟩
  have hx : Corral a o.k (show Stick B from x) := .of_forall fun n => ⟨mx n,cx n⟩
  have eq := o.repeatable.fixed hx.good
    (o.brackets ((hp o).weaken pg) (hx.weaken ag) le_rfl)
  have w : B.eval q = 0 := by
    exact ((o.pinch_good hx.good).shows.sq hx.good.shows).trans (by rw [eq, FullBand.sq_self])
  rw [B.eval_eq_zero_iff] at w
  have wo : Tendsto (fun n => B.weight n * q n) B.U (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (inv_mul_cancel₀ (qpos n).ne').symm
  exact zero_ne_one (tendsto_nhds_unique w wo)

@[expose] public def beacon (e : Engine) : Bool → Pod e.arena
  | false => (Theta.activation e).conj
  | true => Theta.activation e

public theorem beacon_maxwell (e : Engine) (i : Bool) : (beacon e i).Maxwell := by
  cases i
  · exact StateSpace.Maxwell.conj (Theta.activation_maxwell e)
  exact Theta.activation_maxwell e

public theorem beacon_close : ∃ a, ∀ e i, (beacon e i).Close a e.k := by
  obtain ⟨a,f⟩ := Theta.activation_close
  obtain ⟨b,h⟩ := StateSpace.conj_close (I := Unit) Therm.unit.width a
  obtain ⟨g,ag,bg⟩ := exists_ge_ge a b
  use g
  rintro e (_|_)
  · exact (h le_rfl (f e).1).mono bg
  exact (f e).1.mono ag

lemma threshold : ∃ C, ∃ N : ℕ, ∀ e : Engine, ↑N ≤ e.k → ∀ i,
    dist (clamp e.k C (beacon e i)) (beacon e i) ^ 2 ≤ N := by
  obtain ⟨a,f⟩ := beacon_close
  obtain ⟨C,N,h⟩ := separates a
  exact ⟨C,N,fun e he i => h _ he _ (beacon_maxwell e i) (f e i)⟩

public def cutoff : ℝ := threshold.choose

public theorem beacon_clamp : ∃ N : ℕ, ∀ e : Engine, ↑N ≤ e.k → ∀ i,
    dist (clamp e.k cutoff (beacon e i)) (beacon e i) ^ 2 ≤ N :=
  threshold.choose_spec

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
