module

public import OAI.NumberTheory.Langlands.Medium
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Going down in width at a fixed return

Corollary of general pairing projection and resonance.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open First OrdFrame Arith Mixed
open RankProjection (ofEpic)

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {m : o.Axes} {W V : o.Width} {F : GField}
  {R : Arith} [R.Coherent] [R.Complete] {Y : R.Bundle}
  {E : Reed F Y.Cut} {P : ScorePair (M.Slab F m W) Y.Cut}
  {n : ℕ} {A : Palette R (T.K n)} {i : Ix}

/-- Project modulo finitely many prime kernels. Projection independent
of level; gives the pair laws and strict-level pairing on the quotient,
including all the paired ramps. -/
theorem prime_quotient [ResonanceTheory] (slots : M.Slots)
    (hy : Y.Neutral)
    (he : E.Full (P.ratio * m.r F) W.w) (hs : (M.reed F m W).Sync E P)
    (hspec : ∀ v, (A.spec v).Good)
    (hr : P.Resonant (M.ar n) _ A Y)
    (hm : 0 < m.ρ) (hw : 0 < W.w) (hv : 0 < V.w) (hop : Hop W.w V.w i) :
    let x := E.index i
    let q := ofEpic (M.epic_rad (F := F) (m := m) hop)
    let q' := ofEpic (Y.dropGen_epic x)
    let E' := E.project i q'.map
    Y.Rational x ∧ (Y.drop x).Neutral ∧
      E'.Full (P.ratio * m.r F) V.w ∧
      ∃ ker, (M.reed F m V).Sync E' (P.project q q' ker) ∧
        (P.project q q' ker).Resonant (M.ar n) _ A (Y.drop x) := by
  intro x q q' E'
  have pq := M.epic_rad (F := F) (m := m) hop
  have pq' := Y.dropGen_epic x
  have hw := slots.valid (F := F) hm hw
  have hk : P.cut (M.gen.map (rad F m W V i)).ker x := by
    rw [M.rad_ker hop]
    exact hs.index hw he.toValid hop.nn
  have hc := hr.clear (M.flat n) pq ⟨_,rfl⟩ hk

  have rx : Y.Rational x := Bundle.d_ne_bot.mp fun e => EReal.zero_ne_bot (hc.symm.trans e)
  have hy' := hy.drop hc
  rw [← rx.ker_dropGen] at hk
  have ker := hk.ofEpic pq pq'
  obtain ⟨he',hs'⟩ := hs.project_full hw he (slots.valid hm hv) hop.nn q q' (slots.steps hop) ker
  exact ⟨rx, hy', he', ker, hs', hr.project (M.flat n) hspec hy hy' pq pq' ⟨_,rfl⟩
    ⟨_,Y.dropProj_epic x,rfl⟩ hk⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.Valid

open Mixed

/-- The multi-index cut is the join of the single-prime cuts
(non-bottom for only finitely many primes). -/
theorem index_le_iff {F : GField} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Reed F L} {r w : ℝ} (h : D.Valid r w) {i : Ix} (hi : 0 ≤ i) (x : L) :
    D.index i ≤ x ↔ ∀ p, D.index (Finsupp.single p (i p)) ≤ x := by
  constructor
  · intro hle p
    refine (h.index_mono (Finsupp.single_nonneg.mpr (hi p)) ?_).trans hle
    intro q
    rw [Finsupp.single_apply]
    split
    · subst q; exact le_rfl
    exact hi q
  apply Ix.induction hi
  · rw [h.index_zero]
    exact fun _ => bot_le
  · exact fun p t _ he => by simpa only [Finsupp.single_eq_same] using he p
  · intro i j hi hj ih jh he
    rw [h.index_sup hi hj]
    refine sup_le (ih fun p => le_trans ?_ (he p)) (jh fun p => le_trans ?_ (he p))
    · exact h.index_mono (Finsupp.single_nonneg.mpr (hi p))
        (Finsupp.single_le_single.mpr le_sup_left)
    · exact h.index_mono (Finsupp.single_nonneg.mpr (hj p))
        (Finsupp.single_le_single.mpr le_sup_right)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.Valid
