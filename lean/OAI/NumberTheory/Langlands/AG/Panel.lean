module

public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Pure
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Dimension bound on a product of charted spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [Field k] [ChartDimAPI k] {X Y W : Space k}

private lemma thin (hx : Charted X) (x : X.Pt) :
    ∃ (U : Space k) (i : U ⟶ X) (n : ℕ), Charted U ∧ x ∈ Set.range (ptMap i) ∧
      dimCl x = n ∧ PureDim U n := by
  obtain ⟨n,en⟩ : ∃ n : ℕ, dimCl x = n := by
    obtain ⟨n,d⟩ := hx.exists_dimLE
    have le := (dimCl_le_dim x).trans d
    cases n with
    | negSucc n => exact (WithBot.coe_ne_bot (le.antisymm bot_le)).elim
    | ofNat n =>
      obtain ⟨m,em⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
        (WithBot.coe_le_coe.mp le))
      exact ⟨m,em.symm⟩
  have cl := (isClosed_closure (s := {x})).isLocallyClosed
  have hu := hx.red cl
  let i := (X.red (closure {x})).ι
  have ran : Set.range (ptMap i) = closure {x} := range_red ..
  have hit : x ∈ Set.range (ptMap i) := ran.symm ▸ subset_closure (by rfl)
  refine ⟨_,i,n,hu,hit,en,fun u mu => ?_⟩
  obtain ⟨v,ev⟩ := hit
  have le : ptMap i v ⤳ ptMap i u := by
    rw [ev,specializes_iff_mem_closure]
    exact ran.subset (Set.mem_range_self _)
  have t : v ≤ u := (hx.red_closed isClosed_closure).pt.isInducing.specializes_iff.mp le
  exact ((dimCl_le t).antisymm (dimCl_le (mu t))).trans
    ((hu.dimCl_immersion hx (hx.red_immersion cl) v).symm.trans
      ((congrArg dimCl ev).trans en))

variable {a : W ⟶ X} {b : W ⟶ Y}

omit [ChartDimAPI k] in
/-- Through a change of first factor. -/
private lemma lift_panel (s : IsPullback a b (toPt X) (toPt Y)) (w : W.Pt)
    {U : Space k} {i : U ⟶ X} (e : ptMap a w ∈ Set.range (ptMap i)) :
    ∃ (f : U ×ₛ Y ⟶ W) (z : (U ×ₛ Y).Pt), ptMap f z = w ∧ ptMap prod.snd z = ptMap b w := by
  let f := s.lift (prod.fst ≫ i) prod.snd rfl
  have p : IsPullback prod.fst f i a := by
    apply IsPullback.of_bot _ (s.lift_fst ..).symm s
    erw [s.lift_snd]
    exact prod.isPullback ..
  have : w ∈ Set.range (ptMap f) := by rw [p.flip.range_ptMap]; exact e
  obtain ⟨z,ez⟩ := this
  exact ⟨f,z,ez,by erw [← ez, ← ptMap_comp,s.lift_snd]⟩


lemma Charted.dimCl_panel (hx : Charted X) (hy : Charted Y)
    (s : IsPullback a b (toPt X) (toPt Y)) (w : W.Pt) :
    dimCl w ≤ dimCl (ptMap a w) + dimCl (ptMap b w) := by
  have hw := Charted.of_iso (s.isoIsPullback _ _ (prod.isPullback X Y)) (hx.prod hy)
  obtain ⟨U,i,n,hu,hi,en,pu⟩ := thin hx (ptMap a w)
  obtain ⟨V,j,m,hv,hj,em,pv⟩ := thin hy (ptMap b w)
  obtain ⟨f,z,ez,eb⟩ := lift_panel s w hi
  rw [← eb] at hj
  obtain ⟨g,q,eq,_⟩ := lift_panel (prod.isPullback ..).flip z hj
  have h := (hv.prod hu).dimCl_map_le hw (g ≫ f) q
  rw [ptMap_comp,eq,ez] at h
  have := (hv.prod hu).quasiSober
  rw [en,em,add_comm, ← Nat.cast_add]
  exact h.trans ((hv.pureDim_prod hu pv pu).dimCl_le q)

lemma Charted.dimLE_panel (hx : Charted X) (hy : Charted Y)
    (s : IsPullback a b (toPt X) (toPt Y))
    {m n : ℤ} (dx : DimLE X m) (dy : DimLE Y n) :
    DimLE W (m + n) := by
  apply dim_le_iff.mpr
  intro w
  have x := (dimCl_le_dim (ptMap a w)).trans dx
  have y := (dimCl_le_dim (ptMap b w)).trans dy
  obtain (_|_) := m
  swap; · exact (WithBot.coe_ne_bot (x.antisymm bot_le)).elim
  obtain (_|_) := n
  swap; · exact (WithBot.coe_ne_bot (y.antisymm bot_le)).elim
  rename_i m n
  change (dimCl w : WithBot ℕ∞) ≤ ((m+n:ℕ) : WithBot ℕ∞)
  rw [Nat.cast_add]
  exact (WithBot.coe_le_coe.mpr (hx.dimCl_panel hy s w)).trans (add_le_add x y)

end OAI.NumberTheory.Langlands.AG
