module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

-- internal

/-!
# Extension of the stable fixtures to the torus

CK extension and spatial periodization; use before macro propagation.
The field agrees on the entire tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

public section
noncomputable section

open Cyl Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- begin internal

private theorem d_tail (x y : X 4) : dist x.tail y.tail ≤ dist x y := by
  simpa only [dist_eq_norm, X.tail_sub] using X.norm_tail_le (x - y)

private theorem tube_cones : ∃ r, CKCones (tube 1) univ r r := by
  obtain ⟨r, hr, hc⟩ := (ball_lip one_pos).commonCones (ball_compact 1).isBounded
  have tubes : CommonCones {tube 1} r := by
    intro x
    obtain ⟨v, hv, step⟩ := hc x.tail
    refine ⟨X.cons 0 v, by simpa [X.norm_cons] using hv, ?_⟩
    rintro _ rfl y hy ey w ew t ht
    rw [(tube_closed _).closure_eq] at hy
    have ew' : dist w.tail v ≤ r := by simpa using (d_tail _ _).trans ew
    have into := step (ball 1) rfl y.tail (subset_closure hy)
      ((d_tail _ _).trans ey) w.tail ew' t ht
    rw [ball_interior] at into
    rw [tube_interior]
    exact into
  exact ⟨_, (tubes.mono (min_le_left r 1)).ckCones (lt_min hr one_pos) (min_le_right ..)⟩

private def span : ℝ := tube_cones.choose

private theorem cones : CKCones (tube 1) univ span span :=
  tube_cones.choose_spec

private def ex (f : X 4 → E) := ckExtend (tube 1) univ span span f

private theorem off (f : X 4 → E) (x : X 4)
    (hx : ‖x.tail‖ ∈ Icc (Real.pi - 0.1) (Real.pi + 0.1)) :
    ex f x = 0 := by
  refine cones.ckExtend_vanish (fun y hy => ?_) f
  have d := d_tail y x
  have t := norm_sub_norm_le x.tail y.tail
  rw [← dist_eq_norm, dist_comm] at t
  have g : ‖y.tail‖ ≤ 1 := (norm_le_len _).trans hy
  linarith only [g, hx.1, t, d, Real.pi_gt_three, cones.rle]

-- end internal

/-- Extend from the tube and periodize in space. -/
def fixture {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : X 4 → E) : X 4 → E := /-impl-/
  ex f ∘ foldX

theorem fixture_eq (f : X 4 → E) : Set.EqOn (fixture f) f (tube 1) := /-impl-/ by
  intro x hx
  have htail : ‖x.tail‖ < Real.pi :=
    ((norm_le_len _).trans hx).trans_lt (by linarith only [Real.pi_gt_three])
  rw [fixture, Function.comp_apply, foldX_of_lt htail]
  exact cones.ckExtend_eqOn f (subset_closure hx)

-- begin internal

private theorem reg {f : X 4 → E} {k : ℕ} (hf : COn k f (tube 1)) (x : X 4) :
    CAt k (fixture f) x := by
  refine cat_comp_foldX (off f) (cones.ckExtend_cAt ?_ ?_)
  · intro hx
    rw [(tube_closed _).closure_eq] at hx
    exact (hf _ hx).ckAt _
  · exact hf.continuousOn.mono (fun _ hx => interior_subset hx.1)

private theorem per {f : X 4 → E} {L : ℝ} (hp : Periodic f L) :
    PerX L (fixture f) := by
  refine perX_fold fun x => ?_
  unfold ex
  rw [cones.ckExtend_period, funext hp]
  intro y
  simp [tube, rad]

-- end internal

theorem fixture_pd {f : X 4 → E} (hf : COn ⊤ f (tube 1)) (i : Fin 4) :
    EqOn (pd i (fixture f)) (pd i f) (tube 1) := /-impl-/
  fun x hx => pd_eq_boundary (tube_thick one_pos hx) (fixture_eq f).eventuallyEq_nhdsWithin i
    (reg (k := 1) (hf.lower le_top) x) ((hf x hx).lower le_top)

/-- A uniformly smooth (time-periodic) field on the tube extends
to a uniformly smooth field on the torus. -/
theorem stable_fixture [Epoch] {f : ℋ (X 4 → E)}
    (hf : Ev (COn ⊤ f (tube 1)))
    (hp : Ev (Periodic f Δ))
    (hs : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → ordinary.Sym ⊤ f x 1 1) :
    Stable (fixture f) := /-impl-/ by
  have sm : Ev (∀ x, CAt ⊤ (fixture f) x) := hf.mono fun h x =>
    contDiffAt_infty.mpr fun n => reg (h.lower (le_top (a := (n : ℕ∞)))) x
  refine ⟨sm.mono (fun h x _ => h x), hp.mono (fun h => per h), fun x => ?_⟩
  have h : ordinary.Sym ⊤ (ex f) (foldX x) 1 1 := by
    refine Gauge.sym_ckExtend (Ev.all cones) (Gauge.Dom.const _) (Gauge.Dom.const _) ?_ ?_
    · intro hx n hn
      evt [hx, hf]
      rw [(tube_closed _).closure_eq] at hx
      exact ((hf _ hx).lower hn).ckAt _
    · intro y hy
      exact hs y (hy.mono fun h => interior_subset h.1)
  refine ⟨fun n hn => sm.mono (fun h => (h x).lower hn), fun w hw hm => ?_⟩
  exact (h.bound w hw hm).congr (Ev.all (pds_comp_foldX (off f) w x).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
