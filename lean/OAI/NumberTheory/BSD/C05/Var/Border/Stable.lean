module
public import OAI.NumberTheory.BSD.C05.Var.Border.Stability
public import OAI.NumberTheory.BSD.C05.Var.Border.Hatch
import OAI.NumberTheory.BSD.C05.Var.Scope

/-!
# Proof of stability given axial variation
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ} {s t : P.Lot}
variable {X : Bundle W} {U : X.Cut}

namespace Axial
variable (ax : Axial W)
include ax

theorem ink_stable (le : s ≤ t) (hu : PP s.scope U) {z} (hz : P.Good z) :
    t.ink z U = s.ink z U :=
  Lot.step_induction (q := fun v => v.ink z U = s.ink z U) le rfl fun hv _ e ih =>
    (ax.step_ink e (hu.mono hv) (hu.mono (hv.trans e.le)) hz).trans ih

theorem ink_eq (hs : PP s.scope U) (ht : PP t.scope U) {z} (hz : P.Good z) :
    s.ink z U = t.ink z U :=
  (ax.ink_stable (le_sup_left (b := t)) hs hz).symm.trans
    (ax.ink_stable le_sup_right ht hz)

theorem center (le : s ≤ t) (hu : PP s.scope U) :
    t.center U = s.center U := by
  simpa only [Lot.ink_zero] using ax.ink_stable le hu P.good_zero

theorem profile (le : s ≤ t) (hu : PP s.scope U) (b q T) :
    t.profile U b q T = s.profile U b q T :=
  Lot.step_induction (q := fun v => v.profile U b q T = s.profile U b q T) le rfl fun hv _ e ih =>
    (e.stable_profile ax (hu.mono hv) (hu.mono (hv.trans e.le)) b q T).trans ih

theorem intercept (m : MassLaws W P) (le : s ≤ t) (hu : PP s.scope U) (b q T) :
    t.intercept U b q T = s.intercept U b q T := by
  apply tendsto_nhds_unique (m.tendsto_profile (hu.mono le) b q T)
  simpa only [ax.profile le hu, ax.center le hu] using m.tendsto_profile hu b q T

end Axial

namespace Lot

theorem mass_pull (s : P.Lot) (U : X.Cut) (d : DWidth s.ax) (A) :
    s.mass (U.pull (shiftWidth d)) A = s.mass U (A + d) := by
  change s.mass U (A + (show DWidth s.ax from (Site.own s.scope).width d)) = _
  rw [Site.width_own]

namespace Step
variable {b : Bool} {p : s.ax b → ℝ} {u : κ b → ℝ}
variable (e : s.Step t b p u 1) (ax : Axial W)
include ax

private theorem shift_center (hu : PP s.scope U) {a : ℝ} (ha : 0 < 1 + a) :
    t.center (U.pull (shiftWidth (a • e.wall.cost))) =
      (1+a) * s.mass U (s.B.A + DWidth.single b ((a/(1+a)) • Herm.outer p)) := by
  simpa [profile_zero, cross_zero, tail_zero, curve_flat] using
    e.tick_profile ax hu (hu.mono e.le) 0 (dotProduct_zero _) ha (mass_pull _ _ _) 1

include e in
private theorem exists_spectator (m : MassLaws W P)
    (q : κ b → ℝ) {h : ℝ} (he : u ⬝ᵥ q = h) :
    Nonempty (s.Spectator W b q p h) := ⟨{
  t := t
  le := e.le
  wall := e.wall
  center hu _ ha := e.shift_center ax hu ha
  profile hu _ ha T := e.tick_profile ax hu (hu.mono e.le) q he ha (mass_pull _ _ _) T
  intercept := by
    intro X U hu a ha T
    dsimp only
    apply chi_transport (m.diff_mass ((hu.mono e.le).pullWidth _) _) (m.diff_mass hu _)
      (e.shift_center ax hu ha)
    intro r
    rw [add_right_comm (s.tail ..) _ r, ← tail_add, ← tail_add]
    exact e.tick_profile ax hu (hu.mono e.le) q he ha (mass_pull _ _ _) (T+r)
}⟩

end Step
end Lot

theorem Axial.stability (ax : Axial W) (m : MassLaws W P) : Stability W P where
  toMassLaws := m
  center le _ _ hu := ax.center le hu
  profile le _ _ hu := ax.profile le hu
  intercept le _ _ hu := ax.intercept m le hu
  spectator_exists := by
    classical
    intro s b q hq p h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    obtain ⟨t, ⟨e⟩⟩ := s.exists_step b p (Pi.single i (h / q i)) zero_lt_one
    exact e.exists_spectator ax m q (by rw [single_dotProduct, div_mul_cancel₀ _ hi])

end OAI.NumberTheory.BSD.C05.Plot
