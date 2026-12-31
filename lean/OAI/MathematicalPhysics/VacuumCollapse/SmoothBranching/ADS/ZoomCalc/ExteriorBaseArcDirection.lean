module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# One-sided bounds for analytic arcs

A positive parameter value suffices to test prices for a countable
family of arcs. In particular, price bounds holding at *all*
positive nonzero parameters give bounds on the whole arc. This is
convenient at domain boundaries, for instance when applying Cauchy
estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

variable [Zoom] [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] {p : ℝ}

theorem arc_exists_pos_test {ι : Type} [Countable ι] {f : ι → K → A}
    (h : ∀ i, Arc (f i)) {r : ℝ} (hr : 0 < r) :
    ∃ t, 0 < t ∧ ExactPrice r t ∧
      ∀ i p, Price p (f i t) → ∀ u, Price r u → Price p (f i u) := by
  let g : Bool × ι → K → A := fun
    | (false, i), x => f i x
    | (true, i), x => f i (-x)
  have a : ∀ j, Arc (g j) := by
    rintro ⟨_ | _, i⟩
    · exact h i
    · exact (h i).comp (.neg .id) (fun _ hx => (mem_delta.mp hx).neg)
  obtain ⟨t, ht, htest⟩ := arc_exists_test a hr
  rcases lt_or_gt_of_ne ht.ne_zero with ht' | ht'
  · refine ⟨-t, neg_pos.mpr ht', ht.neg, ?_⟩
    intro i p hp u hu
    have hb : Price p (f i (- -u)) := htest (true, i) p hp _ hu.neg
    simpa only [neg_neg] using hb
  · exact ⟨t, ht', ht, fun i => htest (false, i)⟩

variable {f g : K → A} {x : K}

theorem Arc.test_pos (h : Arc f) (hx : x ∈ delta) :
    ∃ t ∈ delta, 0 < t ∧ ∀ p, Price p (f t) → Price p (f x) := by
  obtain ⟨r, hr, hxr⟩ := mem_delta.mp hx
  obtain ⟨t, ht, htr, htest⟩ := arc_exists_pos_test (f := fun _ : Unit => f) (fun _ => h) hr
  exact ⟨t, htr.price.high hr, ht, fun p hp => htest () p hp x hxr⟩

theorem Arc.price_of_pos (h : Arc f) (hp : ∀ t ∈ delta, 0 < t → Price p (f t))
    (hx : x ∈ delta) : Price p (f x) := by
  obtain ⟨t, ht, ht', htest⟩ := h.test_pos hx
  exact htest p (hp t ht ht')

theorem Arc.eq_of_pos (h : Arc f) (k : Arc g) (he : ∀ t ∈ delta, 0 < t → f t = g t)
    (hx : x ∈ delta) : f x = g x := by
  refine eq_of_price fun p => (h.sub k).price_of_pos ?_ hx
  intro t ht ht'
  rw [he t ht ht', sub_self]
  exact .zero

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
