module
public import OAI.Geometry.PlaneColoring.Cover.KnotRules
public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Neighbors
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.Cover.Knot
variable {H : Cover} [H.ArcRules] (k : H.Knot)

theorem trace_disjoint {l : H.Knot} (h : k.x = l.x) (ne : k ≠ l) :
    Disjoint k.trace l.trace := by
  unfold trace
  rw [l.arc_eq_antipode h.symm ne.symm, ← h]
  exact k.arc.antipode_disjoint _

theorem eq_of_trace {l : H.Knot} (h : k.x = l.x) {z}
    (hz : z ∈ k.trace) (hz' : z ∈ l.trace) : k = l := by
  by_contra ne
  exact disjoint_left.mp (k.trace_disjoint h ne) hz hz'

private theorem nbr_spec (b : Bool) :
    k.Adj (k.nbr b) ∧ (k.nbr b).x = k.tip b := by
  let : Nonempty H.Knot := ⟨k⟩
  apply Classical.epsilon_spec (p := fun l => k.Adj l ∧ l.x = k.tip b)
  obtain ⟨l,c,hl,hc⟩ := (k.ntie_tip b).symm.exists_tip
  exact ⟨l, ⟨⟨b,hl⟩, ⟨c,hc.symm⟩⟩, hl⟩

theorem adj_nbr (b : Bool) : k.Adj (k.nbr b) := (k.nbr_spec b).1
theorem nbr_x (b : Bool) : (k.nbr b).x = k.tip b := (k.nbr_spec b).2

theorem nbr_injective : Function.Injective k.nbr := by
  intro b c h
  apply k.arc.tip_injective k.x
  change k.tip b = k.tip c
  rw [← k.nbr_x, ← k.nbr_x, h]

theorem Adj.exists_nbr {k l : H.Knot} (h : k.Adj l) : ∃ b, k.nbr b = l := by
  obtain ⟨b, hb⟩ := h.1
  refine ⟨b, eq_of_trace _ ((k.nbr_x b).trans hb.symm) ?_ h.symm.mem⟩
  exact (k.adj_nbr b).symm.mem

theorem adj_iff {k l : H.Knot} : k.Adj l ↔ ∃ b, k.nbr b = l :=
  ⟨Adj.exists_nbr, by rintro ⟨b,rfl⟩; exact adj_nbr _ _⟩

theorem nbr_pair {l u : H.Knot} (hl : k.Adj l) (hu : k.Adj u) (hne : l ≠ u) :
    ∃ b, k.nbr b = l ∧ k.nbr (!b) = u := by
  obtain ⟨b,rfl⟩ := hl.exists_nbr
  obtain ⟨c,rfl⟩ := hu.exists_nbr
  refine ⟨b, rfl, ?_⟩
  cases b <;> cases c <;> first | rfl | contradiction

omit [H.ArcRules] in
theorem double_of_ne {l : H.Knot} (h : k.x = l.x) (ne : k ≠ l) :
    H.Double k.x := ⟨k,l,rfl,h.symm,ne⟩

omit [H.ArcRules] in
theorem exists_other (h : H.Double k.x) : ∃ l : H.Knot, l.x = k.x ∧ l ≠ k := by
  obtain ⟨u,v,hu,hv,ne⟩ := h
  by_cases he : u = k
  · subst u
    exact ⟨v,hv,ne.symm⟩
  exact ⟨u,hu,he⟩

theorem finite_fiber (H : Cover) [H.ArcRules] (x : ℂ) :
    Set.Finite {k : H.Knot | k.x = x} := by
  by_cases he : ∃ k : H.Knot, k.x = x
  · obtain ⟨k,hk⟩ := he
    apply Set.Finite.of_finite_image (f := Knot.arc)
    · apply (Set.toFinite {k.arc, k.arc.antipode}).subset
      rintro _ ⟨l,hl,rfl⟩
      change l.x = x at hl
      by_cases h : l = k
      · subst l; simp
      · simp [l.arc_eq_antipode (hl.trans hk.symm) h]
    · intro l hl u hu h
      exact Knot.ext (Eq.trans hl (Eq.symm hu)) h
  · exact Set.finite_empty.subset (fun k hk => False.elim (he ⟨k,hk⟩))

end OAI.Geometry.PlaneColoring.Cover.Knot
