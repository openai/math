module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad

-- internal

/-!
# Uniform control from coefficient tracking
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Tracks

set_option autoImplicit false

public section
noncomputable section

open scoped Price VDom

open Wave Set

variable {ι : Type} [Fintype ι] {D S : ℋ (Set (X 4))}
  {A : ℋ (LinearEq ι)} {R : LinearEq ι} {I : ℋ (Set ℝ)}

lemma mono (ht : Tracks D A R) (h : Ev (S ⊆ D)) : Tracks S A R := /-impl-/ by
  intro τ
  obtain ⟨r, hr⟩ := ht τ
  exact ⟨r, fun x y hx => hr x y ((h.and hx).mono fun k => k.1 k.2)⟩

lemma to_through (ht : Tracks D A R) : TracksThrough D I A R := /-impl-/ by
  intro τ _
  obtain ⟨r, hr⟩ := ht τ
  exact ⟨r, fun x y hx h => (hr x y (hx.mono (·.1)) h).lower (by norm_num)⟩

lemma perturb (ht : Tracks D A R) {B : ℋ (LinearEq ι)}
    (hB : ∀ (x : ℋ (X 4)) (y : X 4), Ev (x ∈ D) → CvJet 100 B x (fun _ => 0) y) :
    Tracks D (A+B) R := /-impl-/ by
  intro τ
  obtain ⟨r, hr⟩ := ht τ
  refine ⟨r, fun x y hx cv => ?_⟩
  have j := (hr x y hx cv).add (hB x y hx)
  simp only [add_zero] at j
  exact j

/-- After an appropriate time translation we get a point in the compact
spatial tube. Read coefficient limits by Tracks at that point. -/
lemma cluster (ht : Tracks D A R)
    (h : Ev (D ⊆ Cyl.tube 1)) {x : ℋ (X 4)} (hx : Ev (x ∈ D)) :
    ∃ z ∈ Cyl.tube 1, CvJet 100 A x R z := /-impl-/ by
  obtain ⟨r, hr⟩ := ht (x 0)
  have hz : Ev (x + X.cons (r - x 0) 0 ∈ Cyl.slab {r}) := by
    evt [h, hx]
    constructor
    · change len _ ≤ 1
      rw [X.tail_add, X.tail_cons, add_zero]
      exact h hx
    · rw [mem_singleton_iff, Pi.add_apply, X.cons_zero, add_sub_cancel]
  obtain ⟨z, hz, he⟩ := exists_cv_mem (Cyl.slab_compact isCompact_singleton) hz
  exact ⟨z, hz.1, hr _ _ hx he⟩

lemma good_of_symm (ht : Tracks D A R) (h : Ev (D ⊆ Cyl.tube 1))
    (hg : ∀ x ∈ Cyl.tube 1, (R x).p.Good)
    (sym : Ev (∀ x ∈ D, ∀ i j, (A x).p.c i j = (A x).p.c j i)) :
    Ev (∀ x ∈ D, (A x).p.Good) := /-impl-/ by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨z, hz, cv⟩ := ht.cluster h hx
  have quad : Ev (∀ ξ ≠ 0, 0 < (A x).p.quad ξ) :=
    cv.fst.val.ev (WP.quad_open.eventually_mem (hg z hz).2)
  evt [hx, sym, quad]
  exact ⟨sym x hx, quad⟩

/-- Low-frequency tracking implies the uniform quad bound and low-order
coefficient bounds needed for making an extension. -/
lemma to_bare (ht : Tracks D A R)
    (hg : ∀ x ∈ Cyl.tube 1, (R x).p.Good) (hd : Ev (Domain D))
    (hi : Ev (IsClosed I ∧ IsLowerSet I))
    (good : Ev (∀ x ∈ D, (A x).p.Good))
    (bar : Ev (∀ x ∈ frontier D, x 0 ∈ I → Barrier D (A x).p.metric x)) :
    ∃ M : ℝ, 0 < M ∧ Ev (BareAt D I A M) := /-impl-/ by
  suffices ∀ m : ℋ ℝ, ¬ ordinary.Dom m 1 → Ev (1 ≤ m) → Ev (∀ M ≥ m, BareAt D I A M) by
    obtain ⟨m, ⟨M, hm⟩, hb⟩ := Gauge.Dom.underspill
      (p := fun m => ∀ M ≥ m, BareAt D I A M) this
    refine ⟨max M 1, by positivity, ?_⟩
    evt [hm, hb]
    exact hb.2 _ (by price only [hm])
  intro m hm hm'
  refine Ev.forall_imp.mpr fun M hM => ?_
  have h : Ev (∀ x ∈ D, CAt 100 A x ∧
      (∀ ξ, ‖ξ‖^2 ≤ M * (A x).p.quad ξ) ∧
      ∀ w : List (Fin 4), w.length ≤ 100 → ‖pds w A x‖ ≤ M) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨z, hz, cv⟩ := ht.cluster (hd.mono Domain.sub) hx
    refine cv.uc.ev_nat.and (Ev.and ?_ ?_)
    · obtain ⟨U, ho, hsub, C, -, hC⟩ :=
        exists_quad_bound_open (isCompact_singleton (x := (R z).p))
          (by rintro _ rfl; exact (hg z hz).2)
      have hU : Ev ((A x).p ∈ U) := cv.fst.val.eventually (ho.mem_nhds (hsub rfl))
      have le : Ev (C ≤ M) := by vdom [hm, hm', hM]
      evt [good, hx, hU, le]
      exact fun ξ => (hC _ hU ξ).trans
        (mul_le_mul_of_nonneg_right le ((good _ hx).quad_nonneg ξ))
    · apply Ev.forall_words
      intro w hw
      vdom [hm, hm', hM, (cv.cv w (by exact_mod_cast hw)).dom]
  evt [hd, hi, good, bar, h]
  exact ⟨hi.1, hi.2, hd, (fun _ hx => (h _ hx.1).1), (fun _ hx => good _ hx.1),
    (fun _ hx => (h _ hx.1).2.1), (fun _ hx => (h _ hx.1).2.2), bar⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Tracks
