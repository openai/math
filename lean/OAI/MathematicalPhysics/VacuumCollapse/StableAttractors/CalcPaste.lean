module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

/-!
# Pasting jets

Locally finite gluing, with no boundary regularity assumption.
At positive order prove differentiability directly by pasting
first-order Peano remainders, then apply induction to each first partial.
-/

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Axes E ι] [Fintype ι] {x : E} {f : E → F}

variable {J : Type*} {P : E → J → Prop} {U : Set E}

/-- Criterion for pasting. The set of active pieces only shrinks locally.
Thus locally finite closed pieces work (`LocallyFinite.eventually_subset`),
with matching on the intersections. -/
theorem paste_jets (ho : IsOpen U) (hp : ∀ y ∈ U, ∃ j, P y j)
    (hs : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, ∀ j, P z j → P y j)
    {n : ℕ} {g : J → E → F}
    (hg : ∀ y ∈ U, ∀ j, P y j → CAt n (g j) y)
    (hf : ∀ y ∈ U, ∀ j, P y j → f y = g j y)
    (he : ∀ y ∈ U, ∀ i j, P y i → P y j →
      ∀ w : List ι, w.length ≤ n → pds w (g i) y = pds w (g j) y)
    (hfin : ∀ y ∈ U, {j | P y j}.Finite := by exact fun _ _ => Set.toFinite _) :
    COn n f U ∧ ∀ y ∈ U, ∀ j, P y j →
      ∀ w : List ι, w.length ≤ n → pds w f y = pds w (g j) y := /-impl-/ by
  have pick {y : E} (hy : y ∈ U) {r : E → Prop}
      (h : ∀ i, P y i → ∀ᶠ z in 𝓝 y, z ∈ U → P z i → r z) :
      ∀ᶠ z in 𝓝 y, r z := by
    have h := (eventually_all_finite (hfin y hy)).mpr h
    filter_upwards [h, hs y hy, ho.mem_nhds hy] with z hz hz' hzU
    obtain ⟨i, hi⟩ := hp z hzU
    exact hz i (hz' i hi) hzU hi

  induction n generalizing f g with
  | zero =>
    have hc : ContinuousOn f U := by
      intro y hy
      apply ContinuousAt.continuousWithinAt
      intro s hs
      show ∀ᶠ z in 𝓝 y, f z ∈ s
      apply pick hy
      intro i hi
      rw [hf y hy i hi] at hs
      filter_upwards [(hg y hy i hi).continuousAt.eventually hs] with z hz hu hi
      rwa [hf z hu i hi]
    refine ⟨?_, ?_⟩
    · intro y hy
      simpa [CAt] using contDiffAt_zero (𝕜 := ℝ) |>.mpr ⟨U, ho.mem_nhds hy, hc⟩
    · intro y hy i hi w hw
      simp only [List.length_eq_zero_iff, Nat.le_zero] at hw
      subst w
      exact hf y hy i hi
  | succ n ih =>
    have hd (y) (hy : y ∈ U) (i) (hi : P y i) :
        HasFDerivAt f (fderiv ℝ (g i) y) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      apply pick hy
      intro j hj
      have hm : fderiv ℝ (g i) y = fderiv ℝ (g j) y := by
        rw [fderiv_columns (g i), fderiv_columns (g j)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have e : pd k (g i) y = _ := he y hy i j hi hj [k] (by simp)
        rw [e]
        rfl
      have hj' := (hg y hy j hj).diff (by exact_mod_cast Nat.succ_pos n)
      filter_upwards [hj'.hasFDerivAt.isLittleO.bound hε] with z hz hu hp
      rwa [hm, hf y hy j hj, hf z hu j hp]

    have ih' (k) := ih (f := pd k f) (g := fun i => pd k (g i))
      (fun y hy i hi => (hg y hy i hi).pd k (by simp))
      (fun y hy i hi => pd_of k (hd y hy i hi))
      (fun y hy i j hi hj w hw => by
        have e := he y hy i j hi hj (w ++ [k]) (by simpa using hw)
        rw [pds_append, pds_append] at e
        exact e)
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [Nat.cast_add, Nat.cast_one]
      refine CAt.succ_of_pd ?_ (fun k => (ih' k).1 y hy)
      filter_upwards [ho.mem_nhds hy] with z hz
      obtain ⟨i, hi⟩ := hp z hz
      exact (hd z hz i hi).differentiableAt
    · intro y hy i hi w hw
      cases w using List.reverseRecOn with
      | nil => exact hf y hy i hi
      | append_singleton w k =>
        rw [pds_append, pds_append]
        exact (ih' k).2 y hy i hi w (by simpa using hw)

/-- Binary gluing with jet matching at the frontier in a neighborhood.
`f` should agree with `g` on the first side, `h` on the second side. -/
theorem paste_frontier {n : ℕ} {g h : E → F} {s : Set E}
    (hx : x ∈ frontier s)
    (hg : CAt n g x) (hh : CAt n h x)
    (hf : ∀ᶠ y in 𝓝 x, (y ∈ s → f y = g y) ∧ (y ∉ s → f y = h y))
    (he : ∀ᶠ y in 𝓝 x, y ∈ frontier s →
      ∀ w : List ι, w.length ≤ n → pds w g y = pds w h y) :
    CAt n f x ∧ ∀ w : List ι, w.length ≤ n → pds w f x = pds w g x := /-impl-/ by
  obtain ⟨u, hu, ho, hxu⟩ := mem_nhds_iff.mp
    ((hf.and he).and (hg.ev_nat.and hh.ev_nat))
  let a : Bool → Set E
    | true => closure s
    | false => closure sᶜ
  let v : Bool → E → F
    | true => g
    | false => h
  have hp (y : E) (_ : y ∈ u) : ∃ i, y ∈ a i := by
    by_cases hy : y ∈ s
    · exact ⟨true, subset_closure hy⟩
    · exact ⟨false, subset_closure (show y ∈ sᶜ from hy)⟩
  have hs (y : E) (_ : y ∈ u) : ∀ᶠ z in 𝓝 y, ∀ i, z ∈ a i → y ∈ a i := by
    have hc (i) : IsClosed (a i) := by cases i <;> exact isClosed_closure
    exact (locallyFinite_of_finite a).eventually_subset hc y
  have hfro {y : E} (h₁ : y ∈ a true) (h₂ : y ∈ a false) : y ∈ frontier s := by
    rw [frontier_eq_closure_inter_closure]; exact ⟨h₁, h₂⟩
  obtain ⟨hc, hj⟩ := paste_jets (P := fun y i => y ∈ a i)
    (n := n) (g := v) (f := f) ho hp hs
    (fun _ hy i _ => by cases i; exact (hu hy).2.2; exact (hu hy).2.1)
    (fun y hy i hi => by
      by_cases hz : y ∈ s
      · rw [(hu hy).1.1.1 hz]
        cases i
        · exact (hu hy).1.2 (hfro (subset_closure hz) hi) [] (Nat.zero_le _)
        · rfl
      · rw [(hu hy).1.1.2 hz]
        cases i
        · rfl
        · exact ((hu hy).1.2 (hfro hi (subset_closure hz)) [] (Nat.zero_le _)).symm)
    (fun y hy i j hi hj w hw => by
      cases i <;> cases j
      · rfl
      · exact ((hu hy).1.2 (hfro hj hi) w hw).symm
      · exact (hu hy).1.2 (hfro hi hj) w hw
      · rfl)
  exact ⟨hc _ hxu, hj _ hxu true hx.1⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
