module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form
public import OAI.NumberTheory.Langlands.BlochKato.Section.Twists

/-! # Disjoint patches

Near d, a change commutes with any disjoint positive twist. Also,
every divisor is equivalent modulo principals to a relative one
with prescribed sign and arbitrarily small degree in one direction.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

section
variable {D : DivSys} {M : Type} [Lattice M] [Twists M D] {d e : D} {x y : M}

lemma Section.Near.twist_inf (h : Near d x y) (hle : x ≤ y) (he : d ⊓ e = 0) :
    twist e x ⊓ y = x := by
  have he' := he.symm.trans_le inf_le_right
  refine le_antisymm (LeOff.le ((LeOff.of_le inf_le_right).trans h.symm.1)
    ⟨1,zero_le_one,?_⟩ he) (le_inf (twist_ge he' _) hle)
  rw [one_smul]
  exact inf_le_left

lemma Section.Near.twist_sup (h : Near d x y) (hle : x ≤ y) (he : d ⊓ e = 0) :
    twist e x ⊔ y = twist e y := by
  refine le_antisymm (sup_le ((twist e).monotone hle)
    (twist_ge (he.symm.trans_le inf_le_right) y)) ?_
  refine LeOff.le ((h.tw e).symm.1.trans (LeOff.of_le le_sup_left)) ⟨1,zero_le_one,?_⟩ he
  rw [one_smul]
  exact (twist e).monotone le_sup_right

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Surface

variable (B : Surface G)

lemma inf_rel_zero {d : B.D} (hd : 0 ≤ d) (ha : B.age d = 0)
    {f} (hf : 0 ≤ f) : d ⊓ B.rel f = 0 := by
  refine B.extDiv ?_ (fun i => ?_)
  · rw [map_inf, ha, B.age_rel, map_zero, inf_eq_left.mpr hf]
  · rw [map_inf, B.side_rel, map_zero, inf_eq_right.mpr ((B.side i).nonneg hd)]

lemma rel_age_le {d : B.D} (hd : 0 ≤ d) :
    B.rel (B.age d) ≤ d :=
  (B.le_iff).mpr ⟨by simp, fun i => (B.side_rel ..).trans_le ((B.side i).nonneg hd)⟩

/-- Principal-equivalent positive relative change of small degree. -/
lemma rel_tiny (d) (i) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, 0 ≤ f ∧ B.D.deg (B.rel f) i < ε ∧ ∃ p : B.D.pr, p.val + d = B.rel f := by
  obtain ⟨q,hq,h⟩ := B.D.majorize i (-d) hε
  have hq' : 0 ≤ q.val + d := neg_le_iff_add_nonneg.mp hq
  refine ⟨_,B.age.nonneg hq', (B.D.deg_mono (B.rel_age_le hq') i).trans_lt ?_,
    ⟨⟨B.rel (B.age (q.val + d)) - d,?_⟩,sub_add_cancel _ _⟩⟩
  · rw [map_add, Pi.add_apply]
    rwa [← lt_sub_iff_add_lt, sub_eq_add_neg, add_comm ε,
      ← Pi.neg_apply, ← map_neg]
  · rw [← B.cls_eq_zero, map_sub, B.cls_rel, ← B.cls_eq, map_add,
      B.cls_pr, zero_add, sub_self]

lemma neg_rel_pr (d) :
    ∃ f, 0 ≤ f ∧ ∃ p : B.D.pr, p.val + -B.rel f = d := by
  obtain ⟨f,hf,-,p,h⟩ := B.rel_tiny (-d) false one_pos
  exact ⟨f,hf,p,by rw [← h]; abel⟩

end Surface

end OAI.NumberTheory.Langlands.BlochKato
