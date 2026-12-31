module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Clearance of the negative-v gate strip

In station coordinates a thin strip at definitely negative v near
the axis is free from rulings. This is the common geometry behind
parts of `Path.Routing` (the backwards exclusion box) and `Drop.Light`
(the inner regular WKB pier). Key: `depth_test` in comoving coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
@[expose] public section
noncomputable section

open Drop

section
variable [Epoch]

def strip [Cur] (r : ℝ) : Set (X 4) :=
  {p | stationV p ∈ Set.Icc (-(r^34)) (-0.4*r^90) ∧ ‖stationTheta p‖ ≤ 2*r^14}

/-- Clearance from rulings, whenever r is positive infinitesimal. -/
def StripClear : Prop :=
  ∀ r : ℋ ℝ, Ev (0 < r) → (¬ ordinary.Dom (1 : ℋ ℝ) r) →
    Ev (∀ p ∈ strip r, Away Region.interior.rulings (r^92) p)

end

-- begin internal

namespace Strip
open scoped Dominance VDom
open Cyl Wedge Ep Kit

variable [Epoch] {x : ℋ (X 4)} {r : ℋ ℝ}

omit [Epoch] in
private theorem chop (z : ℋ (X 3)) : Ev (‖z‖ = max |z 0| ‖X.tail z‖) :=
  Ev.all ((X.consEquiv 2).symm.norm_map z).symm

private theorem robust (rp : Ev (0 < r)) (rs : ¬ ordinary.Dom (1 : ℋ ℝ) r)
    (h : Ev (x ∈ strip r)) {y : ℋ (X 3)}
    (hy : ordinary.Dom (dist (X.tail (station.orbit.psi x) - focus) y) (r^92)) :
    Ev (‖y‖ ≤ r^13 ∧ y 0 ≤ -(r^91)) := by
  let z : ℋ (X 3) := X.tail (station.orbit.psi x) - focus
  change ordinary.Dom (dist z y) _ at hy
  change Ev (z 0 ∈ Set.Icc _ _ ∧ ‖X.tail z‖ ≤ _) at h
  vdom +npow [h, hy, rp, rs, chop z]

/-- A point near the strip is impossible on a tail: the negative `v`
coordinate forces a (rather weak) lower bound on depth. Even this is
enough to see that the comoving angular coordinates are tiny, due to
the small angular exponents. -/
private theorem depth_test (rp : Ev (0 < r)) (rs : ¬ ordinary.Dom (1 : ℋ ℝ) r)
    (hw : Weights rates)
    {B : ℝ} (hb : 0 < B) {y : ℋ (X 3)} {d : ℋ ℝ}
    (hd : Ev (0 < d)) (hy : Ev (‖y‖ ≤ r^13 ∧ y 0 ≤ -(r^91)))
    (hz : Ev (let z := dil rates d⁻¹ y
              B⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ B ∧ (d ≤ B⁻¹ → B⁻¹ ≤ ‖X.tail z‖))) :
    False := by
  have low : ordinary.Dom (r^91) d := by
    have v : Ev (r^91 ≤ ‖y 0‖) := by vdom [hy]
    have b : Ev (‖d⁻¹ * y 0‖ ≤ B) := by
      evt [hz]
      rw [← dil_first rates]
      exact (norm_le_pi_norm ..).trans hz.2.1
    dominance only [b, v, hd, rp]
  have cap (j : Fin 3) : Ev (‖y j‖ ≤ r^13) := hy.mono fun h =>
    (norm_le_pi_norm ..).trans h.1
  let z : ℋ (X 3) := dil rates d⁻¹ y

  have angle : Ev (∀ i : Fin 2, ‖z i.succ‖ ≤ r) := by
    refine Filter.eventually_all.mpr fun i => ?_
    change Ev (‖z i.succ‖ ≤ r)
    simp only [z, dil_apply, wt_succ]
    dominance only [low, cap i.succ, rp, rs, hd, (hw i).1, (hw i).2]
  have tail : Ev (‖X.tail z‖ ≤ r) := by
    evt [angle, rp]
    exact (pi_norm_le_iff_of_nonneg rp.le).mpr angle
  have tiny : Ev (r < B⁻¹) := by dominance only [rs, hb]
  have shallow : Ev (B⁻¹ < d) := by
    evt [tail, tiny, hz]
    by_contra! he
    exact tiny.not_ge ((hz.2.2 he).trans tail)
  have v : Ev (‖z 0‖ ≤ r) := by
    simp only [z, dil_first]
    dominance only [shallow, hb, rp, rs, cap 0, hd]
  have high : Ev (B⁻¹ ≤ ‖z‖) := hz.mono fun h => h.1
  vdom [chop z, high, tail, v, tiny]

private theorem away (hw : Rims) (sp : Spacing)
    (weights : Weights rates) (hb : 0 < design.B)
    (rates' : Ev (station.v = rates))
    (rp : Ev (0 < r)) (rs : ¬ ordinary.Dom (1 : ℋ ℝ) r)
    (h : Ev (x ∈ strip r)) :
    Ev (Away Region.interior.rulings (r^92) x) := by
  suffices g : Ev (∀ l : Lens, l.Ok → ∀ t ≤ (Cast.rule l).finish,
      r^92 ≤ dist x ((Cast.rule l).pt t)) by
    evt [g]
    intro z hz t ht
    obtain ⟨l, hl, rfl⟩ := Region.mem_rulings.mp hz
    exact g l hl t ht
  refine Ev.forall_imp.mpr fun l hl => Ev.forall_imp.mpr fun t ht => ?_
  let c : ℋ Cast := .rule l
  by_contra he
  have small : Ev (dist x (c.pt t) < r^92) :=
    (Ev.not_iff.mpr he).mono fun a => lt_of_not_ge a
  have mix := (hw.lip_stat_rel x (c.pt t)).trans
    (show ordinary.Dom (dist x (c.pt t)) (r^92) by vdom [small])
  apply depth_test (d := c.d t) rp rs weights hb
    (Ev.all (depth_pos ..)) (robust rp rs h mix)
  obtain ⟨_, _, f⟩ := sp.cast_flight (c := c) hl
  evt [rates', f, rule_not_printing (l := l), ht] with rates' f no ht
  obtain ⟨a, b, e, -⟩ := (f.run no).bounds t ht
  unfold Cast.d
  rw [← rates']
  exact ⟨a, b, e⟩

end Strip

-- end internal

theorem stripClear : Usually StripClear := /-impl-/ by
  filter_upwards [Ep.rims, Kit.spacing, Ep.rates_good,
    Ep.flatStation_roomy, Ep.station_rates] with _ hw hk good room hr
  have hb : 0 < Ep.design.B := lt_of_lt_of_le (by norm_num) room.wide.large
  intro _ rp rs
  exact Ev.forall_imp.mpr fun _ => Strip.away hw hk good.weights hb hr rp rs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
