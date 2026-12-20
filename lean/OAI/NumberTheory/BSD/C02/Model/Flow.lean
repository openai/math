module
public import OAI.NumberTheory.BSD.C02.Model.Picture
public import OAI.NumberTheory.BSD.C02.Model.LatFacts

/-!
# Lattice shifts as paths
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tower

variable [LatFacts] {K : NF} {v : K.Pl} {T : Tower v} {s : Scale}

lemma Lat.speed {X : Coord s} {k : ℕ} (U : T.Lat X k)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (U.shift t).dsq (U.shift u) = (t-u)^2 * T.rate X k := by
  rw [dsq_shift_left _ _ ht, dsq_comm U, dsq_shift_left _ _ hu, dsq_self, col_shift _ hu]
  ring

lemma shift_path {i : Coord s × ℕ} (U : T.Lat i.1 i.2) :
    (T.diorama s).Path (i := i) U U.shift where
  start := by
    change (U.shift 0).dsq U = 0
    rw [U.shift_zero, U.dsq_self]
  speed := U.speed
  pace := by
    intro t ht
    change (U.shift t).dsq (T.anchor i.1 i.2 t) = U.dsq (T.anchor i.1 i.2 0)
    rw [anchor_zero, ← shift_top]
    exact U.dsq_shift _ ht

theorem flows (T : Tower v) (s : Scale) : (T.diorama s).Flows := by
  intro i U V
  exact ⟨_, _, shift_path U, shift_path V, fun _ ht => Lat.dsq_shift U V ht⟩

end OAI.NumberTheory.BSD.C02.Tower
