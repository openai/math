module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongTI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.EquivExact

/-! A cut of degree tending to zero lands in the neutrals of the
trimmed companion, also through any embedding unchanged on neutrals. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R S T L : Arith}
  {s : Map T L} {l : ALim U (fun _ => R) s}

theorem skew {m : Map R S} {n : Map S T} (d : Diagonal l.pass (m.seq n))
    (X : R.Bundle) (p : ∀ _ : I, X.Cut)
    (hp : Tendsto (fun i => X.d (p i)) U.f (𝓝 0)) :
    ∃ Y : (n.bundle (m.bundle X)).Cut, 0 ≤ (n.bundle (m.bundle X)).d Y ∧
      (d.sideTI.app X).hom.push (l.gCut (d.bridge X).ui.gen p) = s.g.sub Y := by
  obtain ⟨Y,h⟩ := (d.bridge X).exists_Cut_of_tight (tight_of_bdd p (-1)
    (hp.eventually (le_mem_nhds (by norm_num))))
  refine ⟨Y,(h.upper hp).trans (le_of_eq ?_), ?_⟩
  · exact congrArg (fun i => ({ n.bundle (m.bundle X) with iso := i } : T.Bundle).d Y)
      (m.seq_bundle_iso n.toAddMap X)
  · erw [d.side_push, (Bridge.Cut_iff ..).mp h, ← s.exactG.sub_push,
      (IsoA.hom_epic _).push_pull]

variable [S.NeutralTensor] [T.NeutralTensor]

theorem slide {n : Map S T} (hn : n.Strong) (he : hn.neutral.IsEquiv)
    (X : S.N) (p : (n.bundle (S.ofN X)).Cut)
    (h : 0 ≤ (n.bundle (S.ofN X)).d p) :
    ∃ Y : Sb X, n.g.sub (S.nGen.sub Y) = p := by
  let Z := hn.neutral X
  obtain ⟨q,hq⟩ := (T.exists_sub_nGen_iff Z p).mpr
    (((T.neutral_ofN Z).nonpos p).antisymm h)
  obtain ⟨Y,hY⟩ := he.sub_surjective q
  refine ⟨Y, ?_⟩
  change n.g.sub (S.nGen.map Y.incl).range = _
  rw [n.exactG.sub_range]
  apply Eq.trans _ hq
  rw [← hY]
  change _ = T.nGen.sub (hn.neutral.map Y.incl).range
  rw [T.exact_nGen.sub_range]
  have e : T.nGen.map (hn.neutral.map Y.incl) ≫ₐ aid _ =
      aid _ ≫ₐ n.g.map (S.nGen.map Y.incl) := hn.neutralGenTI.natural _
  rw [Mor.seq_aid, Mor.aid_seq] at e
  exact congrArg Mor.range e.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal
