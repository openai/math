module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Working margins

Geometry transfer through the working-cylinder levels. Also reexports
`Fourth.View.Regular` for localization at points (e.g. `View.Reg.local_negl`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims

set_option autoImplicit false

variable [Epoch]

-- Monotonicity convenience methods on Rims, for a uniform interface;
-- available even without assuming Rims via ev_mono_work.

theorem work_mono (_h : Rims) {a b : ℋ ℝ} (hab : Ev (a ≤ b)) :
    Ev (work a ⊆ work b) :=
  ev_mono_work hab

theorem work_sub_ev (h : Rims) {a b : ℋ ℝ} (hab : Ev (a ≤ b)) :
    (workV a).Sub (workV b) :=
  View.of_sub (h.work_mono hab)

variable {a b : ℝ}

theorem work_sub (h : Rims) (hab : a ≤ b) :
    (workV a).Sub (workV b) :=
  h.work_sub_ev (Ev.all hab)

theorem work_margin (h : Rims) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b) :
    ∃ r : ℋ ℝ, K.Mag 0 r ∧ Ev (0 < r) ∧
      Ev (∀ x ∈ work a, Metric.closedBall x r ⊆ interior (work b)) := by
  obtain ⟨C, hp, hC⟩ := h.point_pos
  have hd : 0 < b-a := sub_pos.mpr hab
  refine ⟨(b-a) * rimDelta / C, ?_,
    h.deltaPos.mono (fun ht => div_pos (mul_pos hd ht) hp),
    hC.mono fun h => (h.work a ha).margin b hb hab⟩
  simpa only [add_zero, sub_zero] using
    ((K.const_mag hd.ne').mul h.deltaMag).div (K.const_mag hp.ne')

theorem work_interior (h : Rims) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b) :
    Ev (work a ⊆ interior (work b)) := by
  obtain ⟨_, _, hp, hr⟩ := h.work_margin ha hb hab
  evt [hp, hr]
  exact fun _ hx => hr _ hx (Metric.mem_closedBall_self hp.le)

theorem work_near (h : Rims) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {x y : ℋ (X 4)} (hx : (workV a).has x) {c : ℝ} (hxy : K.Bd c (y-x)) (hc : c < 0) :
    (workV b).has y := by
  obtain ⟨r, hm, hp, hr⟩ := h.work_margin ha hb hab
  change Ev (x ∈ work a) at hx
  change Ev (y ∈ work b)
  evt [hx, hp, hr, hxy.ev_lt hm.lo hc] with hx hp hr hh
  apply interior_subset (hr _ hx _)
  simpa [dist_eq_norm, abs_of_pos hp] using hh.le

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
