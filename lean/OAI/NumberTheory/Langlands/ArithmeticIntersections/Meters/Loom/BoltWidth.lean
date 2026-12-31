module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Bolt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire

/-!
# Loom: room for arbitrary bounded clusters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes}

variable (c)

abbrev rail (x : ℝ) : Book c.N := c.ap.atTime 0 x

@[implicit_reducible] def cell (s : ℕ) (u : c.space p s) : Epoch p c.N :=
  ⟨fun _ => ((c.S s).fixed p u).toLocalScene, c.ap⟩

section
variable [VerticalSystem] [TestAPI]

lemma runs {N : Type} [Nontrivial N] (s) (e : Epoch p N) {x : ℝ} (h : |x| ≤ reach s) :
    (e.c s).D.record (e.ap.atTime 0 x) id ≤ e.guard s := by
  have c : (e.c s).Held (e.guard s) (0,0) id :=
    (e.c s).held_iff.mpr (le_sup_left.trans le_sup_left)
  refine (e.c s).held_iff.mp ((((e.c s).spectrum _).bits_iff c e.ap x).mpr ?_)
  intro y q
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  rcases le_total 0 q.re with hq|hq
  · apply le_trans _ ((((e.c s).spectrum _).bits_iff c e.ap (reach s)).mp
      ((e.c s).held_iff.mpr (le_sup_right.trans le_sup_left)) y q)
    simp [Complex.inner]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · apply le_trans _ ((((e.c s).spectrum _).bits_iff c e.ap (-(reach s : Plane))).mp
      ((e.c s).held_iff.mpr le_sup_right) y q)
    simp [Complex.inner]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)


lemma rail_stitchable (p : Nat.Primes) (s) {x} (h : |x| ≤ reach s) :
    Stitchable ((c.X s).localD p) (c.ceiling s) (rail c x) := by
  intro X Y _ _ u f
  let e := cell c s u
  change Mosaic ((e.c s).D.records (e.fence s) id) ((e.c s).D.record (e.ap.atTime 0 x) f)
  have hg : Mosaic (e.guard s) ((e.c s).D.record (e.ap.atTime 0 x) (id : Y → Y)) :=
    Cuts.mosaic_record _ (runs s e h)
  rw [e.fence_records]
  simpa only [Scene.pull_record,id_eq] using hg.pull f

end
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
