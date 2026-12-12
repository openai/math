import OAI.CategoryTheory.BigradedDG.Morita.SmoothingTriangles
import OAI.CategoryTheory.ShiftedCones

/-!
Perfect triangles associated to shifted cones and the two orientations of a crossing.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

variable {x : Bool → S} {p : Bool → Degree} {u v z : S}

/-- Extension triangle on any shifted terms. -/
theorem ShiftedCone.perfectTriangle (h : S.ShiftedCone z x p)
    (a : S.ShiftedIso (x true) u (p true)) (b : S.ShiftedIso (x false) v (p false)) :
    ∃ (i : S.cohomology u z) (j : S.cohomology z v), ∃ k, S.PerfectTriangle i j k := by
  obtain ⟨w, c, _, ⟨d⟩, _, ⟨o⟩⟩ := h
  exact ⟨_, _, _, (perfectTriangleOpen o).conjugate ((c _).compare a) d ((c _).compare b)⟩

lemma ShiftedCone.shift_exists (h : S.ShiftedCone z x p) (i : Bool) :
    ∃ w, Nonempty (S.ShiftedIso (x i) w (p i)) := by
  obtain ⟨w, c, _⟩ := h
  exact ⟨_, ⟨c i⟩⟩

lemma ShiftedCone.some_perfectTriangle (h : S.ShiftedCone z x p) :
    ∃ (w : Bool → S) (_ : ∀ i, S.ShiftedIso (x i) (w i) (p i))
      (i : S.cohomology (w true) z) (j : S.cohomology z (w false)), ∃ k,
        S.PerfectTriangle i j k := by
  obtain ⟨w, c, _⟩ := id h
  exact ⟨w, c, h.perfectTriangle (c _) (c _)⟩

open Crossing

lemma PerfectTriangle.ne_last_of_scalar {i : S.cohomology u z} {j : S.cohomology z v} {k}
    (t : S.PerfectTriangle i j k) (nu : S.underlying.one u ≠ 0) (nv : S.underlying.one v ≠ 0)
    (scalar : ∀ {f}, Homogeneous 0 f → ∃ c : ℂ, f = c • S.underlying.one z) :
    k ≠ 0 := by
  rintro rfl
  obtain ⟨r, gr, ri⟩ := (t.pre u).fg.graded_zero (S.underlying.one_degree u) (map_zero _)
  obtain ⟨s, _, js⟩ := (t.post v).gh.graded_zero (S.underlying.one_degree v) (by rw [cohomComp_id])
  change r ⋄ i = _ at ri
  obtain ⟨c, h⟩ := scalar (add_zero (0 : Degree) ▸ t.gr₁.mul gr)
  have ji : j ≠ 0 := by
    intro e
    exact nv (by rw [← js, e, map_zero]; rfl)
  have : c • j = 0 := by
    rw [← cohomComp_id j, ← map_smul, ← h, ← cohomComp_assoc, t.gf, map_zero]
    rfl
  have := (smul_eq_zero.mp this).resolve_right ji
  rw [this, zero_smul] at h
  have : r = 0 := by rw [← id_cohomComp r, ← ri, cohomComp_assoc,h,map_zero]
  exact nu (by rw [← ri, this, map_zero]; rfl)

lemma ShiftedCone.minus (h : S.ShiftedCone z x p)
    (e : p true = smoothingShift) (d : p false = 0)
    (Pz : SimpleDegreeZeroEnd z) (Pt : SimpleDegreeZeroEnd (x true))
      (Pf : SimpleDegreeZeroEnd (x false)) :
    ∃ (k : S.cohomology (x true) z) (a : S.cohomology z (x false)) (s : S.cohomology (x false)
        (x true)),
      NegativeTriangle k a s ∧ Homogeneous saddleDegree s ∧ s ≠ 0 := by
  obtain ⟨u, ⟨m⟩⟩ := h.shift_exists true
  obtain ⟨i, j, l, t⟩ := h.perfectTriangle m (d.symm ▸ ShiftedIso.refl S (x false))
  rw [e] at m
  refine ⟨i ⋄ m.val, j, m.inv ⋄ l, ⟨_, m, ?_⟩, (show -smoothingShift + step = saddleDegree by rfl) ▸
      m.grInv.mul t.gr₃, ?_⟩
  · rwa [m.crossing_before', m.crossing_after']
  · exact m.symm.crossing_left_ne (t.ne_last_of_scalar (Pt.shiftedIso m).ne Pf.ne Pz.spans)

lemma ShiftedCone.plus (h : S.ShiftedCone z x p)
    (d : p true = 0) (e : p false = -smoothingShift)
    (Pz : SimpleDegreeZeroEnd z) (Pt : SimpleDegreeZeroEnd (x true))
      (Pf : SimpleDegreeZeroEnd (x false)) :
    ∃ (i : S.cohomology (x true) z) (j : S.cohomology z (x false)) (t : S.cohomology (x false)
        (x true)),
      PositiveTriangle i j t ∧ Homogeneous saddleDegree t ∧ t ≠ 0 := by
  obtain ⟨v, ⟨m⟩⟩ := h.shift_exists false
  obtain ⟨i, j, l, t⟩ := h.perfectTriangle (d.symm ▸ ShiftedIso.refl S (x true)) m
  rw [e] at m

  refine ⟨i, m.inv ⋄ j, l ⋄ m.val, ⟨_, m, ?_⟩, (show step + -smoothingShift = saddleDegree by rfl) ▸
      t.gr₃.mul m.gr, ?_⟩
  · rwa [m.crossing_after', m.crossing_before']
  · exact m.crossing_right_ne (t.ne_last_of_scalar Pt.ne (Pf.shiftedIso m).ne Pz.spans)

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
