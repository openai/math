module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Sec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Apartment splitting, including cuts through zero
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

variable {a : Apt N} {f k : Price}

/-- Promote the raw existence of a split to one on names.
Secant bootstrap for differences gives the uniqueness needed here. -/
lemma Bound.split_pos (hx : Bound X) (a) (hd : f.1 ≠ 0) (hb : 0 < f.2) :
    ∃ Y Z, X = Y+Z ∧ Beam a Y f ∧ Beam a Z (-f) := by
  have proto : Proto w t (fun u y =>
      d.Compact u y ∧ d.Ray u a y f ∧ ∃ z, d.Compact u z ∧ d.Ray u a z (-f) ∧ X.Rep u (y+z)) := {
    valid := by
      rintro _ _ ⟨cy, _, _, _, _, h⟩; exact ⟨h.le, cy.live t⟩
    extend := by
      rintro _ _ _ ⟨cy, ry, _, cz, rz, h⟩ le
      exact ⟨cy.extend le, ry.extend (cy.live t) le, _,
        cz.extend le, rz.extend (cz.live t) le, h.extend le⟩
    rename := by
      rintro _ _ _ ⟨cy, ry, _, cz, rz, h⟩ fix
      exact ⟨cy.rename _, ry.rename (cy.live t) _, _,
        cz.rename _, rz.rename (cz.live t) _, by rw [← map_add]; exact h.rename fix⟩
    realize := by
      obtain ⟨_, c, _, h, cx⟩ := hx
      obtain ⟨_, k, _, cy, ry, rz⟩ := Law.split cx a hd hb
      exact ⟨_, c.trans_free k, _, cy, ry, _, (cx.extend k.le).sub cy, rz, by simpa using h.extend k.le⟩
    unique := by
      rintro _ _ _ ⟨cy, ry, _, cz, rz, h⟩ ⟨cy', ry', _, cz', rz', h'⟩ b
      have r := ry.sub ry' cy cy'
      have g := (h.unique h' b).secured a
      rw [add_sub_add_comm] at g
      exact ⟨(cy.sub cy').live t, (secured_vert ..).mp
        (secant (cy.sub cy') (cz.sub cz') r (rz.sub rz' cz cz') hd r hd hb g).1⟩
  }
  refine ⟨proto.name, X-proto.name, (add_sub_cancel ..).symm, ?_⟩
  obtain ⟨_, c, _, hy⟩ := proto.realize
  have rep := proto.rep hy
  obtain ⟨cy, ry, _, cz, rz, h⟩ := hy
  exact ⟨CRep.beam ⟨rep, cy⟩ c ry, CRep.beam ⟨by simpa using h.sub rep, cz⟩ c rz⟩

lemma Bound.split_ne (hx : Bound X) (a) (hd : f.1 ≠ 0) (hb : f.2 ≠ 0) :
    ∃ Y Z, X = Y+Z ∧ Beam a Y f ∧ Beam a Z (-f) := by
  rcases hb.lt_or_gt with h | h
  · obtain ⟨_, _, eq, hy, hz⟩ := hx.split_pos a (f := -f)
      (neg_ne_zero.mpr hd) (neg_pos.mpr h)
    rw [neg_neg] at hz
    exact ⟨_, _, eq.trans (add_comm ..), hz, hy⟩
  · exact hx.split_pos a hd h

lemma Beam.pass_ne (hf : Beam a X f) (hg : Beam a Y (-f))
    (hd : f.1 ≠ 0) (hb : f.2 ≠ 0) :
    Pass a (X+Y) X := by
  rcases hb.lt_or_gt with h | h
  · rw [add_comm]
    exact (hg.pass (by simpa) (neg_ne_zero.mpr hd) hg
      (neg_ne_zero.mpr hd) (neg_pos.mpr h)).other
  · exact hf.pass hg hd hf hd h

/-- Complementary splitting proves closure for cost convergence. -/
lemma Limits.beam {seq} (lim : Limits seq X) (hx : Bound X)
    (hd : f.1 ≠ 0) (hb : f.2 ≠ 0)
    (h : ∀ᶠ i in atTop, Beam a (seq i) f) :
    Beam a X f := by
  obtain ⟨Y, Z, rfl, hy, hz⟩ := hx.split_ne a hd hb
  suffices Z = 0 by simpa [this]
  apply eq_zero_of_grade
  intro b
  apply grade_of_close
  intro ε he
  obtain ⟨i, hi, c⟩ := (h.and (lim ε he b)).exists
  apply c.symm.transfer
  intro u le g
  rw [show Y + Z - seq i = (Y - seq i) + Z by abel, map_add] at g
  have h₁ := (hy.sub hi).extend le
  have h₂ := hz.extend le
  exact (h₁.pass_ne h₂ hd hb).other.grade (h₁.bound.add h₂.bound) g

lemma Limits.beam_zero {seq} (lim : Limits seq X) (hx : Bound X)
    (hd : f.1 ≠ 0) (hb : f.2 = 0) (h : ∀ i, Beam a (seq i) (lower f (gap i))) :
    Beam a X f := by
  have all (i : ℕ) : Beam a X (lower f (gap i)) := by
    apply lim.beam (f := lower f (gap i)) hx hd (by simpa [hb] using (gap_pos i).ne')
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (h j).mono rfl (sub_le_sub_left (gap_anti hj) _)
  rw [← lower_zero f]
  exact (hx.isClosed_beam a).mem_of_tendsto (((continuous_lower f).tendsto _).comp gap_lim)
    (Eventually.of_forall all)

/-- Approximate a central-line split from one side. -/
private lemma approx_split (hx : Bound X) (a) (hd : f.1 ≠ 0) (hb : f.2 = 0) (i : ℕ) :
    ∃ Y, Beam a Y f ∧ Beam a (X-Y) (lower (-f) (gap i)) ∧
      Pass a X Y := by
  let g := lower (-f) (gap i)
  have gd : g.1 ≠ 0 := neg_ne_zero.mpr hd
  have gb : g.2 ≠ 0 := by simpa [g, hb] using (gap_pos i).ne'
  obtain ⟨Z, Y, rfl, hz, hy⟩ := hx.split_ne a gd gb
  refine ⟨Y, ?_⟩
  rw [add_sub_cancel_right]
  have p := hz.pass_ne hy gd gb
  exact ⟨hy.mono (by simp [g]) (by simpa [g, hb] using (gap_pos i).le), hz, p.other⟩

/-- Split with a line through zero, assuming some other noncentral guard.
Return `Pass` as well since for a central line this will need the guard. -/
lemma Beam.split_zero (rx : Beam a X k) (kd : k.1 ≠ 0) (kb : 0 < k.2)
    (hd : f.1 ≠ 0) (hb : f.2 = 0) :
    ∃ Y Z, X = Y+Z ∧ Beam a Y f ∧ Beam a Z (-f) ∧ Pass a X Y := by
  choose y ry rz py using approx_split rx.bound a hd hb
  obtain ⟨b, g⟩ := exists_grade X
  have gy i := (py i).grade rx.bound g
  have ky i := (py i).beam rx
  have hz : 0 ∉ side k := by simpa using kb.le
  have cauchy : CostCauchy y := by
    intro ε he r
    have lim := strip_lim (open_side k) (Λ_lt_top (away_side kb)) f
    filter_upwards [eventual_small lim (r-b) he] with i hi j hij
    -- The difference has both outer rays and the guard.
    have fence := Fence.single ((ky i).sub (ky j)) kd kb.ne'
    have neg : Beam a (y i - y j) (lower (-f) (gap i)) := by
      have high : Beam a (X - y j) (lower (-f) (gap i)) :=
        (rz j).mono rfl (sub_le_sub_left (gap_anti hij) _)
      rw [show y i - y j = (X-y j) - (X-y i) by abel]
      exact high.sub (rz i)
    exact close_fence
      ((fence.cut hz ((ry i).sub (ry j)) hd).cut (fun h => hz h.2) neg (neg_ne_zero.mpr hd))
      (fun h => hz h.2.2) ((gy i).sub (gy j)) hi
  obtain ⟨Y, lim⟩ := cauchy.exists_limit (Eventually.of_forall gy)
  have hy := lim.bound_of_pass rx.bound py
  have fy := lim.beam_zero hy hd hb fun i =>
    (ry i).mono rfl (sub_le_self _ (gap_pos i).le)
  have gz : Beam a (X-Y) (-f) :=
    ((limits_const X).sub lim).beam_zero (rx.bound.sub hy) (neg_ne_zero.mpr hd)
      (by simp [hb]) rz
  have guard := lim.beam hy kd kb.ne' (Eventually.of_forall ky)
  exact ⟨Y, X-Y, (add_sub_cancel ..).symm, fy, gz,
    by simpa using fy.pass gz hd guard kd kb⟩

lemma Bound.split (hx : Bound X) (a) (hd : f.1 ≠ 0)
    (guard : f.2 = 0 → ∃ k : Price, Beam a X k ∧ k.1 ≠ 0 ∧ 0 < k.2) :
    ∃ Y Z, X = Y+Z ∧ Beam a Y f ∧ Beam a Z (-f) ∧ Pass a X Y := by
  by_cases hb : f.2 = 0
  · obtain ⟨_, rx, kd, kb⟩ := guard hb
    exact rx.split_zero kd kb hd hb
  · obtain ⟨_, _, rfl, hy, hz⟩ := hx.split_ne a hd hb
    exact ⟨_, _, rfl, hy, hz, hy.pass_ne hz hd hb⟩

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
