module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import Mathlib.Analysis.Calculus.Deriv.Slope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

-- internal

/-!
# Timelike polygons
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {s : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}

/-- In a convex coordinate region the endpoints of an everywhere
timelike differentiable path can be joined by a broken line of timelike
segments (timelike throughout, including endpoints of each).
No continuity of the derivative needed: at a given point the short
chords to/from it are timelike, and we chain by interval induction.

This direction of the polygon criterion (`coord_lt_iff`) is also
useful directly to certify chronology from paths in explicit coordinates.
-/
lemma polygonal (hs : (coord s G τ).Regular 1) (hc : Convex ℝ s)
    {a b : ℝ} {x v : ℝ → X 4} (hab : a < b)
    (hm : MapsTo x (Icc a b) s)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (ht : ∀ t ∈ Icc a b, StableAttractors.Timelike (G (x t)) (τ (x t)) (v t)) :
    Relation.TransGen (fun x y =>
      x ∈ s ∧ y ∈ s ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        StableAttractors.Timelike (G (x + t • (y - x))) (τ (x + t • (y - x))) (y - x)) (x a) (x b) := /-impl-/ by
  let R := fun x y => x ∈ s ∧ y ∈ s ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      StableAttractors.Timelike (G (x + t • (y - x))) (τ (x + t • (y - x))) (y - x)
  refine propagate_rel (fun t u => t < u → Relation.TransGen R (x t) (x u)) hab.le ?_ ?_ hab
  · intro t u hat htu _ h k l
    rcases hat.eq_or_lt with (rfl | lt)
    · exact k l
    rcases htu.eq_or_lt with (rfl | lt')
    · exact h l
    · exact (h lt).trans (k lt')
  intro t h
  obtain ⟨W, hw, V, hv, w⟩ := mem_prod_iff.mp <|
    hs.timelike_coord (hm h) (ht t h) tendsto_fst tendsto_snd
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp hw
  let U := Metric.ball (x t) r ∩ s
  have con : Convex ℝ U := (convex_ball ..).inter hc
  have step {i j} (hi : x i ∈ U) (hj : x j ∈ U) (m : slope x i j ∈ V) (l : i < j) :
      Relation.TransGen R (x i) (x j) := by
    refine .single ⟨hi.2, hj.2, fun z hz => ?_⟩
    let a := x i + z • (x j - x i)
    have tim : StableAttractors.Timelike (G a) (τ a) (slope x i j) :=
      @w (a, _) ⟨sub (con.add_smul_sub_mem hi hj hz), m⟩
    simpa only [sub_smul_slope, vsub_eq_sub] using tim.smul (sub_pos.mpr l)
  have hu : x t ∈ U := ⟨Metric.mem_ball_self hr, hm h⟩
  have slope_mem := eventually_nhdsWithin_iff.mp <|
    (hasDerivWithinAt_iff_tendsto_slope.mp (hx _ h)).eventually (eventually_mem_set.mpr hv)
  filter_upwards [self_mem_nhdsWithin, slope_mem.filter_mono nhdsWithin_le_nhds,
    (hx _ h).continuousWithinAt (Metric.ball_mem_nhds _ hr)] with i hi m b
  have h' : x i ∈ U := ⟨b, hm hi⟩
  exact ⟨fun _ l => step h' hu (slope_comm x t i ▸ m ⟨hi, l.ne⟩) l,
    fun _ l => step hu h' (m ⟨hi, l.ne'⟩) l⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
