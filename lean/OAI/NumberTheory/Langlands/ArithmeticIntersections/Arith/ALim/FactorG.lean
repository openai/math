module

public import OAI.NumberTheory.Langlands.Under
import OAI.NumberTheory.Langlands.TFun.EquivBack
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Descent through the wide generic functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

namespace ALim

variable [Serre.Available.{0}]
  (l : ALim U R s) {D : Ac.{0}} [Tensor D]

theorem q_seq_descT (k : TFun (GSeq U R) D)
    (h : k.toAF.Inverts (plan U R).negligible.Weak) :
    (plan U R).qT.seq ((plan U R).descT k h) = k := by
  let E := (plan U R).descT k h
  refine TFun.hext (fun _ => rfl) (fun f => heq_of_eq ((plan U R).desc_q_map _ h f)) ?_ ?_
  · intro X Y
    apply heq_of_eq; apply IsoA.ext
    change (k.mul X Y).hom ≫ₐ E.map (aid _) = _
    erw [E.map_aid,Mor.seq_aid]
  · apply heq_of_eq; apply IsoA.ext
    change k.unit.hom ≫ₐ E.map (aid _) = _
    erw [E.map_aid,Mor.seq_aid]

theorem q_seq_under : (plan U R).qT.seq l.under = l.g :=
  q_seq_descT ..

variable [Abel D]

theorem factorG (k : TFun (GSeq U R) D) (hk : k.toAF.Exact)
    (hv : ∀ X : GSeq U R, Tendsto (fun i => (R i).rank (X.1 i)) U.f (𝓝 0) → IsZeroA (k X)) :
    ∃ F : TFun L.G D, F.toAF.Exact ∧ Nonempty (TI k (l.g.seq F)) := by
  let P := plan U R
  have hi : k.toAF.Inverts P.negligible.Weak := by
    apply Serre.inverts hk
    intro X h
    apply hv
    have e : len _ (P.q X) = 0 := by
      rw [P.len_eq]
      exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_zero
    rw [← e]
    exact U.ranked_transfers _ (P.q X)
  let H := P.descT k hi
  let F := l.under.inverse l.under_isEquiv
  have a : F.toAF.Exact := l.under_isEquiv.equiv.symm.exact
  have b : H.toAF.Exact := P.desc_exact _ hi hk
  refine ⟨F.seq H, a.seq b,⟨?_⟩⟩
  refine (((l.under.η l.under_isEquiv).pre P.qT).post H).copyEnds ?_ ?_
  · rw [TFun.seq_id]
    exact q_seq_descT ..
  · rw [← TFun.seq_assoc, TFun.seq_assoc, show P.qT.seq l.under = _ from l.q_seq_under]

theorem factorRank {S : Arith} (k : TFun (GSeq U R) S.G) (hk : k.toAF.Exact)
    (hr : ∀ X : GSeq U R,
      Tendsto (fun i => (R i).rank (X.1 i)) U.f (𝓝 (S.rank (k X)))) :
    ∃ F : TFun L.G S.G, F.toAF.Exact ∧ (∀ Y, S.rank (F Y) = L.rank Y) ∧
      Nonempty (TI k (l.g.seq F)) := by
  have hv (X : GSeq U R) (h : Tendsto (fun i => (R i).rank (X.1 i)) U.f (𝓝 0)) :
      IsZeroA (k X) := by
    by_contra hx
    exact (S.rank_pos hx).ne' (tendsto_nhds_unique (hr X) h)
  obtain ⟨F,hF,⟨q⟩⟩ := l.factorG k hk hv
  refine ⟨F,hF,?_,⟨q⟩⟩
  intro Y; obtain ⟨X,⟨i⟩⟩ := l.eso Y
  rw [← S.rank_iso ((q.app X).trans (F.iso i)), ← L.rank_iso i]
  exact tendsto_nhds_unique (hr X) (l.rank X)

end ALim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
