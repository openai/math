module

public import OAI.NumberTheory.Langlands.AG.Wing.Door
public import OAI.NumberTheory.Langlands.AG.Wing.Plume
public import OAI.NumberTheory.Langlands.AG.QPFlat

/-! # Dimension consequences and irreducibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatCyclesAPI k] [ChowModelAPI k] [QPFlatAPI k]
  {X Y : Space k} {d : ℕ}

namespace Body

variable (h : Body X d)
include h

omit [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [QPFlatAPI k] in
lemma good : Good X :=
  letI := h.qp
  inferInstance

omit [FlatCyclesAPI k] [ChowModelAPI k] in
lemma fresh : FreshDim X d :=
  ⟨h.qp, h.smooth, (QPFlatAPI.smooth_pt _ _).mpr ⟨h.qp, h.smooth, h.pure⟩⟩

omit [FlatCyclesAPI k] [ChowModelAPI k] in
lemma flat : BFlat (toPt X) d :=
  (QPFlatAPI.flat_pt _ _).mpr ⟨h.qp, h.pure⟩

lemma full : Full (Cy.fund X) d :=
  letI := h.qp
  ⟨Cy.fund_graded h.flat, Cy.carrier_fund h.flat, Cy.fund_nonneg h.flat⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

omit [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [QPFlatAPI k] in
lemma perfGood : Good (X.perfection p) :=
  letI := h.qp
  inferInstance

lemma perfFull : Full (Cy.fundPerf p X) d :=
  letI := h.qp
  ⟨Cy.fundPerf_graded p h.flat, Cy.carrier_fundPerf p h.flat, Cy.fundPerf_nonneg p h.flat⟩

lemma bound [Good Y] (f : X ⟶ Y) : Set.range (ptMap f) ⊆ dimLE Y d :=
  letI := h.good
  h.full.bound_range f

lemma perfBound [Good Y] (f : X.perfection p ⟶ Y) : Set.range (ptMap f) ⊆ dimLE Y d :=
  letI := h.perfGood p
  (h.perfFull p).bound_range f

end Body

namespace Stem.Clean

variable [AmpleAPI] [Grass.API] [ProjB.CellAPI] {ι : Type} {u : Stem X ι}
    (h : u.Clean d)
include h

omit [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] [QPFlatAPI k] in
lemma proper : BProper u.s :=
  letI := h.body_X.qp
  letI := h.body_S.qp
  letI := h.finite
  u.projective.proper.bproper

lemma dense_s : Dense (Set.range (ptMap u.ds))ᶜ :=
  letI := h.body_S.good
  h.body_S.full.crowd (h.body_D.bound _) (by have := h.pos; omega)

omit [ProjB.CellAPI] in
lemma dense_q : Dense (Set.range (ptMap u.dq))ᶜ :=
  letI := h.body_Q.good
  h.body_Q.full.crowd (h.body_D.bound _) (by have := h.pos; omega)

lemma stamp_dense : Dense u.stamp.ideal.good := by
  rw [← u.stamp.nonvanishing_sec, ← compl_compl u.stamp.sec.nonvanishing,
    ← Sec.zeroSet_eq, u.cuts_s.range]
  exact h.dense_s

lemma preirr_s : PreirreducibleSpace u.S.Pt := by
  obtain ⟨_, _, i, j, p, _, _, hj, hp, _, e⟩ := u.chart_s
  have := h.plain.preirr
  have := ((OpenImm.of_isIso p).comp hj).pt.preirreducibleSpace
  exact preirr_dense (e.symm ▸ h.dense_s)

omit [ProjB.CellAPI] in
lemma preirr_q : PreirreducibleSpace u.Q.Pt := by
  obtain ⟨_, i, _, e, _⟩ := h.chart_q
  exact preirr_dense (e.symm ▸ h.dense_q)

lemma push_s : Cy.push u.s (Cy.fund u.S) = Cy.fund X := by
  have := h.body_X.good
  have := h.body_S.good
  obtain ⟨_, _, i, j, p, s, hi, hj, hp, e, _⟩ := u.chart_s
  have := ((OpenImm.of_isIso p).comp hj).bsmooth.rep.source
  have jd : Door j d :=
    Door.of_low hj
      (by rw [e, compl_compl]; exact h.body_C.bound _)
      (show ((d - Nat.card ι : ℕ):ℤ) < d by have := h.lower; have := h.le; omega)
  exact push_fund s hi jd h.proper h.body_S.flat h.body_X.flat

end Stem.Clean
end OAI.NumberTheory.Langlands.AG.Wing
