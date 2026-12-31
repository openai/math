module

public import OAI.NumberTheory.Langlands.AG.LineCut
public import OAI.NumberTheory.Langlands.AG.Wing.Real

/-! # Clean-wing fundamental cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Sec (toTotal toTotal_proj)

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatCyclesAPI k] [ChowModelAPI k] [QPFlatAPI k] [FlatAPI k] [TotalChowAPI k]
  {X B W D : Space k} {n : ℕ} {M : QC B} {r : ℕ}

omit [ChowModelAPI k] [QPFlatAPI k] in
/-- Use the zero-section splitting (as in SupMul coordinate normalization). -/
private lemma identify (hm : M.HasRank r) (p : W ⟶ B) (t : ((pull p).obj M).Sec) :
    ∃ a, ∃ h : IsPullback a t.zeros.ι (toTotal (0 : M.Sec)) (totalLift p t),
      (zeroEuler M).base h = euler t := by
  let z := (0 : ((pull p).obj M).Sec)
  have A := isPullback_total p M
  have C : IsPullback p (toTotal z) (toTotal (0 : M.Sec)) (totalPull p M) :=
    .of_bot (.id_vert p) rfl A
  refine ⟨_, t.zeros_pb.paste_horiz C, ?_⟩
  have s := hm.bsmooth
  have e := s.strong.divide_base (s.rep.of_section (toTotal_proj 0)) (toTotal_proj 0)
    A C (toTotal_proj z) (.id_vert p) (Op.unit B)
  rw [flatOp_base s.flat, Op.unit_base] at e
  change (zeroEuler M).base C = zeroEuler _ at e
  rw [euler, ← e, Op.base_base]
  rfl

lemma zero_cut (hb : Body B n) (hm : M.HasRank r) :
    Cy.cut (zeroEuler M) (Cy.fund M.total) = Cy.fund B := by
  have := hb.good
  have := hm.bsmooth.rep.source
  rw [← Cy.pull_fund hm.bsmooth.flat hb.flat, Cy.pull,
    Cy.cut_cut (toTotal_proj _) hm.bsmooth.flat.degree (zeroEuler_degree hm) hb.full.graded,
    then_zeroEuler hm, Cy.cut_unit]
  rw [neg_add_cancel, sub_zero]
  exact fun _ _ => hb.full.bound _

lemma chart_cut (hb : Body B n) (hm : M.HasRank r) (p : W ⟶ B) (t : ((pull p).obj M).Sec)
    (hg : OpenImm (totalLift p t)) :
    Cy.cut (euler t) (Cy.fund W) = Cy.fund t.zeros.space := by
  have := hb.good
  have := hm.bsmooth.rep.source
  have f := hg.bsmooth.flat
  have := f.rep.source
  obtain ⟨a, s, e⟩ := identify hm p t
  have fa := f.base s.flip
  have := fa.rep.source
  have flat : BFlat (toPt M.total) (r+n) := hm.bsmooth.flat.comp hb.flat
  rw [← Cy.pull_fund f flat, Cy.pull, ← e, Cy.cut_interchange s (zeroEuler_degree hm)
    f.degree (Cy.fund_graded flat), zero_cut hb hm, flatOp_base f, ← Cy.pull, Cy.pull_fund fa hb.flat]
  rw [Nat.cast_add, add_sub_cancel_left]
  exact fa.dimLE_pre fun _ _ => hb.full.bound _

variable [EulerOnAPI k] {K : Line X} {s : K.sheaf.Sec} {i : D ⟶ X}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k]
  [ChowModelAPI k] [QPFlatAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k] in
lemma cuts_zeros_iso {M N : QC W} (e : M ≅ N) (v : M.Sec) :
    Cuts v (v.map e.hom).zeros.ι := by
  let t := v.map e.hom
  have c : Cuts t t.zeros.ι := by
    refine ⟨inferInstance, fun f => ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      exact Sec.ext fun _ y => (g.app y).2
    · exact fun h => ⟨t.zeros.lift f (fun x => congrArg (fun s => Sec.eval s x) h), rfl⟩
  have h : t.map e.symm.hom = v := Sec.map_inv_hom e v
  simpa only [h] using c.map e.symm

lemma Nib.cut (hx : Body X (n+1)) (hd : Body D n)
    (c : Cuts s i) (h : Nib s i n) :
    Cy.eCut s (Cy.fund X) = Cy.push i (Cy.fund D) := by
  have := hx.good
  have := hd.good
  obtain ⟨B, hb, L, W, j, g, hj, hg, ⟨r, w⟩, e, eg⟩ := h
  have ran : Set.range (ptMap i) ⊆ Set.range (ptMap j) := by
    rw [← w, ptMap_comp']
    exact Set.range_comp_subset_range _ _
  have f := hj.bsmooth.flat
  have := f.rep.source
  apply restrict_eq hj
  · intro x hx
    apply ran
    rw [← c.range]
    exact (Cy.carrier_eCut K.isLine s _ (Cy.supported_carrier _ hx)).2
  · exact Cy.push_supported (fun x _ => ran ⟨x, rfl⟩) Cy.supported_univ
  let p := g ≫ L.sheaf.totalProj
  let t := (s.pull j).map e.hom
  obtain ⟨a, q⟩ := c.square (u := j) (cuts_zeros_iso e _)
  have fa := f.base q.flip
  have := fa.rep.source
  have I : OpenImm (totalLift p t) := by
    unfold t
    rw [eg]
    exact hg
  have bd : ptMap j ⁻¹' s.zeroSet ⊆ dimLE W ((n+1:ℕ) - (1:ℕ)) := by
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [c.range]
    simpa using f.dimLE_pre (hd.bound i)
  rw [Cy.pull_push q.flip c.closed.bproper f, Cy.pull_fund fa hd.flat,
    Cy.pull, Cy.cut_eCut f.degree K.isLine s hx.full.graded, ← Cy.pull,
    ← Cy.eCut_iso e (K.isLine.pull j) (L.isLine.pull p) _
      (hx.full.pull hj).graded, Cy.pull_fund f hx.flat,
    Cy.eCut, LinearMap.comp_apply, chart_cut hb L.isLine p t I]
  · rw [Sec.zeroSet_pull]
    exact Set.inter_subset_right.trans bd
  · rw [Nat.cast_zero, neg_zero, sub_zero]
    exact fun _ h => bd h.2

lemma Stem.Clean.fresh [AmpleAPI] [Grass.API] [ProjB.CellAPI] {ι : Type}
    {u : Stem X ι} {d} (h : u.Clean d) : u.Fresh d :=
  let w : d-1+1 = d := Nat.sub_add_cancel h.pos
  ⟨h.body_X.fresh, h.body_C.fresh, h.body_S.fresh, h.body_Q.fresh, h.body_D.fresh, h.proper,
    u.closed_c.bproper, u.cuts_s.closed.bproper, u.cuts_q.closed.bproper,
    u.closed_c, u.cuts_s.closed, u.cuts_q.closed, h.push_s,
    h.nib_s.cut (w.symm ▸ h.body_S) h.body_D u.cuts_s,
    h.nib_q.cut (w.symm ▸ h.body_Q) h.body_D u.cuts_q⟩

end OAI.NumberTheory.Langlands.AG.Wing
