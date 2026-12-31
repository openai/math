module

public import Mathlib.Topology.GDelta.Basic
public import OAI.NumberTheory.Langlands.BLine.Rigidity
import OAI.NumberTheory.Langlands.BLine.Trim
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import Mathlib.Data.Rat.Encodable

/-!
# Baire specialization of gap tests

A width test is run on a punctured disk, in forms compatible enough
that its answer scales at most linearly with the width. Suppose moreover
the test is continuous at fixed width, and weakly subharmonic when
run at harmonic width. Then the supremum of its normalized readings
at a point is as large as possible for residually many points.
-/

public section

namespace OAI.NumberTheory.Langlands.BLine.Scale

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]

/-- The hypotheses `hgap` and `hac` just compare ultimate gap readings
`g z` at points with the supremum over width. To get a residual *lower*
bound it suffices to know
* true ultimate gap ≥ finite-width normalized reading;
* somewhere, finite-width reading arbitrarily close to target or higher.
-/
theorem residual_high (s : Scale) (P : K → Prop)
    (hP : ∀ z, P z ↔ pt z ∈ s.band 0) (f : K → ℝ → ℝ)
    (hw : ∀ x ∈ s.band 0, ∀ w, HarmAt x w → 0 < extend w x →
      WPSHAt x (fun y => f y (w y)))
    (hc : ∀ t > 0, Continuous (fun z : Subtype P => f z t))
    (hb : ∃ M : ℝ, ∀ z, P z → ∀ t > 0, f z t ≤ M*t)
    (g : Subtype P → ℝ) (target : ℝ)
    (hgap : ∀ z : Subtype P, ∀ t > 0, f z t ≤ g z * t)

    (hac : ∀ c < target, ∃ z, P z ∧ ∃ t > 0, c*t < f z t) :
    ∀ᶠ z in residual (Subtype P), target ≤ g z := by
  suffices step : ∀ c < target, ∀ᶠ z in residual (Subtype P), c < g z by
    filter_upwards [eventually_countable_forall.mpr
      (fun q : {q : ℚ // (q : ℝ) < target} => step q.1 q.2)] with z hz
    by_contra! h
    obtain ⟨q,hq,hlt⟩ := exists_rat_btwn h
    exact hq.asymm (hz ⟨q,hlt⟩)
  intro c clt
  let U := {z : Subtype P | ∃ t > 0, c*t < f z t}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨t,ht,hz⟩
    filter_upwards [(hc t ht).continuousAt (x := z) (Ioi_mem_nhds hz)] with z hz
    exact ⟨t,ht,hz⟩
  suffices d : Dense U by
    filter_upwards [residual_of_dense_open op d] with z ⟨t,ht,hz⟩
    exact lt_of_mul_lt_mul_right (hz.trans_le (hgap z t ht)) ht.le
  rw [dense_iff_inter_open]
  rintro V hV ⟨a,ha⟩
  by_contra hempty
  have opP : IsOpen {z | P z} := by
    simp only [hP]
    exact (s.isOpen_band _).preimage continuous_pt
  have near : ∀ᶠ y in 𝓝 a.val, ∀ t > 0, f y t + -c*t ≤ 0 := by
    filter_upwards [(opP.isOpenMap_subtype_val _ hV).mem_nhds ⟨a,ha,rfl⟩] with y h
    obtain ⟨u,hu,rfl⟩ := h
    intro t ht
    by_contra! hgt
    exact hempty ⟨u,hu,t,ht,by linarith⟩
  obtain ⟨z,hz,t,ht,hzt⟩ := hac c clt
  suffices f z t + -c*t ≤ 0 by linarith
  refine patch (f := fun y u => f y u + -c*u) ?_ ?_ ((hP _).mp a.2)
    near ((hP _).mp hz) ht
  · exact fun x hx w h₁ h₂ => (hw x hx w h₁ h₂).add (h₁.const_mul _).wpshAt
  · obtain ⟨M,hM⟩ := hb
    exact ⟨M + -c, fun y hy u hu => by
      rw [add_mul]
      gcongr
      exact hM y ((hP _).mpr hy) u hu⟩

end OAI.NumberTheory.Langlands.BLine.Scale
