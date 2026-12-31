module

public import OAI.NumberTheory.Langlands.AG.Reliquary
import OAI.NumberTheory.Langlands.AG.Invariant
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.PerfectionPullback

/-! Geometry of the common port. -/

namespace OAI.NumberTheory.Langlands.AG.Reliquary

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

private lemma leg_nonempty {X X' M : Space k} (A : Port X) (B : Port X')
    {h : X ⟶ X'} (hh : PerfectEquiv p h)
    {v : A.E ⟶ B.E} (sv : IsPullback v A.q B.q h)
    {a : M ⟶ B.Z} {i : M ⟶ A.E} (sm : IsPullback a i B.i v)
    {m : A.Z ⟶ M} (emi : m ≫ i = A.i) (hm : PerfectEquiv p m) :
    Nonempty (Leg p A B h) := by
  have cm := B.classified.base sm sv rfl
  have sa : IsPullback a (i ≫ A.q) B.f h := by
    rw [← B.classified.w]
    exact sm.paste_vert sv
  have s : Set.range (ptMap i) = A.support := by
    unfold Port.support
    rw [← emi, show ptMap (m ≫ i) = ptMap i ∘ ptMap m from funext (ptMap_comp m i),
      Set.range_comp, hm.isHomeomorph.surjective.range_eq, Set.image_univ]
  refine ⟨⟨v, sv, M, a, i, i ≫ A.q, cm, sm, sa, s,
    sm.flip.range_ptMap.symm.trans s, m, emi, ?_, hm, hh, hm.comp (hh.base sa.flip)⟩⟩
  rw [← Category.assoc, emi, A.classified.w]
public lemma geometry [PerfectRing k p] (g : Branch.Grounded p k)
    {X X₀ : Space k} [QP X₀] {h : X₀.perfection p ⟶ X} (hh : PerfectEquiv p h)
    (A : Port X) :
    ∃ (B : Port X₀) (C : Port (X₀.perfection p)),
      QP B.Z ∧ Reduced B.Z ∧
      Nonempty (Leg p C A h) ∧ Nonempty (Leg p C B (perfection.proj p X₀)) := by
  obtain ⟨E, v, q, sv⟩ := obtain_pb A.q h
  obtain ⟨M, a, i, sm⟩ := obtain_pb A.i v
  have cm := A.classified.base sm sv rfl
  obtain ⟨W, D, j, r, qp, red, cw, t, st, U, u, b, su, cu, -, hl, hr⟩ :=
    g X₀ M E inferInstance i q cm
  have branch := cu.closedImm.branch.pb_fst i
  have apex := cm.perfectEquiv hl (branch.comp cm.branch)
  let B : Port X₀ := ⟨W, D, j ≫ r, j, r, cw⟩
  let C : Port (X₀.perfection p) :=
    ⟨pb i b, E, pb.fst i b ≫ i ≫ q, pb.fst i b ≫ i, q, apex⟩
  exact ⟨B, C, qp, red,
    leg_nonempty C A hh sv sm rfl hl,
    leg_nonempty C B (.proj _ _) st su (pb.isPullback i b).w.symm hr⟩

end OAI.NumberTheory.Langlands.AG.Reliquary
