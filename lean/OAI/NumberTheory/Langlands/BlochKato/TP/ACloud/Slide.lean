module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Cuts

/-! Sliding a gauge under a predicate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- Changing gauge B to gauge A. Uniform approximate containment of
A bounded collections satisfying p in B bounded collections. -/
structure Slide (A B : ACloud E X) (p : X → Prop) : Prop where
  cuts : B.Cuts p
  stable : E.Stable {x | p x}
  reach (r) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ d, E.h (A.ball r ∩ {x | p x}) (B.ball d ∩ {x | p x}) ≤ c

namespace Slide

variable {A B : ACloud E X} {p : X → Prop} (h : A.Slide B p)

theorem attain {x} (hx : x ∈ A.tame) (hp : E.cost {m | p (m • x)} = 0) :
    x ∈ h.cuts.space.tame := by
  intro c hc
  have hh : 0 < c/2 := ENNReal.half_pos hc.ne'
  obtain ⟨r,w⟩ := hx _ hh
  obtain ⟨d,f⟩ := h.reach r _ hh
  refine ⟨d,le_trans ?_ (ENNReal.add_halves c).le⟩
  have g : E.cost {m | m • x ∈ A.ball r ∩ {x | p x}} ≤ c/2 := by
    simpa only [add_zero] using E.payBoth w hp.le
      (R := fun m => m • x ∈ A.ball r ∩ {x | p x}) (fun _ => And.intro)
  refine E.payBind g fun m hm => ?_
  simp_rw [mul_smul]
  exact E.h_le.mp f _ hm

theorem achieved {x} (hx : x ∈ A.tame) (hp : p x) : x ∈ h.cuts.space.tame :=
  h.attain hx (nonpos_iff_eq_zero.mp (E.payFree fun m => h.stable m hp))

include h

theorem compact (r) : E.Compact (A.ball r ∩ {x | p x}) := by
  let T := h.cuts.space
  let D (n : ℕ) := A.ball r ∩ T.ball n
  have cp (n) : E.Compact (D n) := A.stone.inter (A.compact _) (T.compact _)
  suffices A.ball r ∩ {x | p x} = E.hull (⋃ n, D n) from
    this.symm ▸ A.stone.compact_hull _
  apply Subset.antisymm
  · refine A.stone.reflect (A.stone.compact_hull _) (nonpos_iff_eq_zero.mp ?_)
    refine le_of_forall_pos_le_add fun c hc => ?_
    rw [zero_add]
    obtain ⟨d,w⟩ := h.reach r c hc
    obtain ⟨n,hn⟩ := exists_nat_gt d
    exact E.h_le.mpr fun x hx => E.payMono (E.h_le.mp w _ hx) fun m hz =>
      E.subset_hull _ (mem_iUnion.mpr ⟨n,A.stable _ m hx.1,T.mono hn.le hz⟩)
  · refine subset_inter ((A.compact _).hull_min (iUnion_subset fun _ => inter_subset_left)) ?_
    intro x hx
    refine (h.cuts.tame.mp ?_).2
    intro c hc
    obtain ⟨d,w⟩ := h.reach r c hc
    have k : E.h (E.hull (⋃ n, D n)) (T.ball d) ≤ c := by
      rw [A.stone.h_hull_iUnion cp (T.compact _)]
      exact iSup_le fun _ => le_trans (E.h_mono
        (A' := A.ball r ∩ {x | p x}) (fun _ t => ⟨t.1,t.2.2⟩) Subset.rfl) w
    exact ⟨d,E.h_le.mp k _ hx⟩

theorem slid : A.Cuts p where
  zero := h.cuts.zero
  sub hx hy px py := (h.cuts.tame.mp (h.cuts.space.tame.sub_mem
    (h.achieved (A.bounded hx) px) (h.achieved (A.bounded hy) py))).2
  desmul hn hx hp := (h.cuts.tame.mp (h.cuts.space.of_nsmul_tame hn
    (h.achieved (A.bounded (A.nsmul _ hx)) hp))).2
  compact := h.compact
  move _ hp m := h.stable m hp
  reflect hx hp := (h.cuts.tame.mp (h.attain hx hp)).2

end Slide

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
