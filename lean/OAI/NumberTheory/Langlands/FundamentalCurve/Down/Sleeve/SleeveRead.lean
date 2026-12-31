module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bundle.SampleRecover

/-!
# Reading markers through a lens from an assembled scanner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]


namespace Sleeve

section

variable {G D : Ac.{0}} [Abel G] [Abel D] {g : AF G D}
  (hg : g.Exact) (hm : g.Faithful)
  {U : G} {Y : D} (i : Lens g U Y)
  {A : G} {B : D} (j : Lens g A B)
omit [Division] [TorsionData] [Phases]

omit [Abel G] [Abel D] in
theorem col_map (a : Mor A U) (c : Col) :
    (j.col c).send (i.col c) (c.map a) = c.map (j.send i a) := by
  apply (c.pack Y).ext_in
  intro k
  rw [Col.map, Col.map, Pack.map_proj, ← i.send_col_proj, ← Lens.send_seq,
    Pack.map_proj,Lens.send_seq _ j,j.send_col_proj]

include hg in
theorem cut_sub {V : Sb Y} {K} (hv : i.cut K = V) :
    ∃ l : Lens g K.obj V.obj, l.send i K.incl = V.incl := by
  have e : (g.map K.incl ≫ₐ i.i.hom).range = V.incl.range := by
    rw [Mor.range_seq,V.range_incl]
    exact hv
  exact ⟨⟨((hg.map_monic K.incl_monic).seq i.i.hom_monic).iso V.incl_monic e⟩,
    Mor.Monic.iso_inv ..⟩

include hg hm in
theorem restrict (a : Mor A U) (ha : (j.send i a).Monic)
    (f : Mor U U) (b : Mor B B)
    (hb : j.send i a ≫ₐ i.send i f = b ≫ₐ j.send i a) :
    ∃ h, j.send j h = b := by
  apply j.exists_send j hg hm b (U := (bip.map a a).pull f.graph)
  rw [Lens.cut_pull _ (i.plus i) hg,i.cut_graph _ hg,j.send_map]
  ext x
  rw [Mor.mem_pull,Mor.mem_graph,Mor.mem_graph,bip.map_apply,bip.fst_pair,
    bip.snd_pair,← Mor.seq_apply,hb,Mor.seq_apply,ha.eq_iff]

include hg in
theorem cut_sup {L : Type} (k : L → Sb U) (s : Finset L) :
    i.cut (s.sup k) = s.sup (fun l => i.cut (k l)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert,i.cut_sup hg, ih]

end

section

variable {D : Ac.{0}} [Abel D] {Y : D} {L : Type} [Fintype L] (V : L → Sb Y)

omit [Division] [TorsionData] [Phases]

theorem merge_pull (l)
    {f} (hf : (V l).incl ≫ₐ f = aid _) (hz : ∀ m, l ≠ m → (V m).incl ≫ₐ f = 0)
    (c : Col) (x : ∀ l, Sb (c.eval (V l).obj)) :
    (c.map (V l).incl).pull (Hull.merge (fun m => (V m).incl) c x) = x l := by
  unfold Hull.merge Col.map
  apply le_antisymm
  · have h : Hull.merge (fun m => (V m).incl) c x ≤ (c.map f).pull (x l) := by
      apply Finset.sup_le
      intro m _
      rw [Mor.push_le_iff, ← Mor.seq_pull,Col.map,Pack.map_seq]
      by_cases e : l = m
      · subst m; rw [hf,Pack.map_id]; simp
      · have t : (c.pack (V m).obj).map (c.pack (V l).obj) 0 = 0 :=
          (c.pack _).ext_in (by simp)
        rw [hz _ e,t]; simp
    have := (c.map (V l).incl).pull_mono h
    rwa [← Mor.seq_pull,Col.map,Col.map,Pack.map_seq,hf,Pack.map_id,Mor.aid_pull] at this
  · exact Mor.push_le_iff.mp (Finset.le_sup (f := fun m => (c.map (V m).incl).push (x m))
      (Finset.mem_univ l))

end

variable {C D N : Ac.{0}} [Tensor C] [Abel C] [Space C] [Abel N] [Space N]
  [Tensor D] [Abel D] [Measured D] [LengthComplete D] [Space D]
  {I Λ : Type} [Fintype Λ] {x : I → C} {Z : D} {M : ModeAlg}
variable {s : Studio M Z} {e : Exhibition Λ x Z} {t : Stamp N e}
  {G : Ac.{0}} [Abel G] {g : AF G D}
  (ht : t.Valid) (ha : Tailored s e)
  (hg : g.Exact) (hm : g.Faithful)
  {U : G} {w : Spindle.Tree} (i : Lens g U (w.eval Z))

variable [TorsionLaws]

include ht ha hg hm

open scoped Classical in
theorem read {p : Channel w} (hp : p ≠ 0)
    (haveBid : ∀ c q, q = 0 ∨ q = p →
      ∀ V, e.bid w c q V → ∃ K, (i.col c).cut K = V)
    (z : P) : ∃ f, i.send i f = t.F w p z := by
  let V := e.cell w
  let b := t.post w
  have get f (hf : e.bid w (.plus .one .one) 0 f.graph) : ∃ k, i.send i k = f := by
    obtain ⟨K,hK⟩ := haveBid _ _ (.inl rfl) _ hf
    exact i.exists_send i hg hm _ hK
  have localGraph l :
      ∃ K, (i.plus i).cut K = ((V l).incl ≫ₐ bip.lift (aid _) (t.F w p z)).range := by
    obtain ⟨K,hK⟩ := haveBid _ _ (.inl rfl) _ (ha.cell w l)
    change Sb U at K
    obtain ⟨j,hj⟩ := cut_sub hg i hK
    have sub f f' (hf : e.bid w (.plus .one .one) 0 f.graph)
        (hc : (V l).incl ≫ₐ f = f' ≫ₐ (V l).incl) :
        ∃ k, j.send j k = f' := by
      obtain ⟨k,rfl⟩ := get f hf
      exact restrict hg hm i j K.incl (hj.symm ▸ (V l).incl_monic) k f'
        (hj.symm ▸ hc)
    have can : ∃ f, j.send j f = (b l).F p z := by
      apply Bundle.recover j hg hm (ht.marker w l) _ _ hp (e.toll w)
      · intro J _ q eq hq _ hall
        obtain ⟨K',hK'⟩ := haveBid _ _ (.inr eq) _ (ht.sample_bid w q hq hall)
        refine ⟨((Col.num J).map K.incl).pull K',?_⟩
        rw [Lens.cut_pull _ (i.col _) hg,hK',col_map,hj]
        obtain ⟨f,hf,hz⟩ := ha.proj w l
        exact merge_pull V l hf hz _ (fun m => (b m).scanner J q)
      · intro a
        exact sub _ _ (ht.scalar_bid w a) (Space.nat _ _).symm
      · intro a
        obtain ⟨f,hf,-,hf'⟩ := ht.v_bid w l a
        exact sub f _ hf' hf
    obtain ⟨f,hf⟩ := can
    refine ⟨(bip.lift K.incl (f ≫ₐ K.incl)).range, ?_⟩
    rw [j.cut_range _ hg,Lens.send_lift,Lens.send_seq _ j,hj,hf,bip.seq_lift,
      Mor.seq_aid,ht.restrict]
  choose k hk using localGraph
  apply i.exists_send i hg hm _ (U := Finset.univ.sup k)
  rw [cut_sup hg]
  let f := bip.lift (aid _) (t.F w p z)
  have r : (t.F w p z).graph = f.push ⊤ := by
    rw [Mor.push_top]; exact (bip.range_graph _).symm
  rw [r]
  apply le_antisymm
  · apply Finset.sup_le
    intro l _
    rw [hk,Mor.range_seq]
    exact f.push_mono le_top
  · rw [Mor.push_le_iff]
    apply ha.total w
    intro l
    rw [← Mor.push_le_iff]
    change f.push (V l) ≤ _
    unfold f
    rw [← (V l).range_incl, ← Mor.range_seq, ← hk]
    exact Finset.le_sup (f := fun m => (i.plus i).cut (k m)) (Finset.mem_univ l)

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
