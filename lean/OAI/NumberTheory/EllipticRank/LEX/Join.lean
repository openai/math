module

public import OAI.NumberTheory.EllipticRank.LEX.Raw
public import OAI.NumberTheory.EllipticRank.LEX.Rename

/-! Disjoint union price formula. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Chart
variable [DecidableEq E.Spot]
variable {c d : E.Chart} (g : Disjoint c d)
include g

def sumUnion : c ⊕ d ≃ (↑(c ∪ d : E.Chart) : Type) :=
  let f : c ⊕ d → ↥(c ∪ d : E.Chart) := Sum.elim
    (fun p => ⟨p.val,Finset.mem_union_left _ p.2⟩)
    (fun p => ⟨p.val,Finset.mem_union_right _ p.2⟩)
  Equiv.ofBijective f (by
    refine ⟨?_, ?_⟩
    · rintro (⟨p,h⟩|⟨p,h⟩) (⟨q,k⟩|⟨q,k⟩) e
      all_goals obtain rfl : p = q := congrArg Subtype.val e
      · rfl
      · exact (Finset.disjoint_left.mp g h k).elim
      · exact (Finset.disjoint_left.mp g k h).elim
      · rfl
    · rintro ⟨p,h⟩
      rcases Finset.mem_union.mp h with l|r
      · exact ⟨.inl ⟨p,l⟩,rfl⟩
      · exact ⟨.inr ⟨p,r⟩,rfl⟩)

def join : (c.ctx.prod d.ctx).Rename (ctx (c ∪ d)) where
  key := sumUnion g
  agrees := by rintro (_|_) <;> rfl

lemma join_fst : c.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.fst := by
  funext x p
  change p.val.sym (emb _ _) = _
  rw [emb_at (Finset.mem_union_left _ p.2)]
  exact ((join g).apply (Sum.inl p) x).symm

lemma pull_join_fst {P} {T : Test P E.Ω} (h : Scoped c T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull c.emb).pull Prod.fst := by
  rw [← join_fst g, ← Test.pull_pull (T.pull c.emb), h.emb, Test.pull_pull]

lemma join_snd : d.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.snd := by
  funext x p
  change p.val.sym (emb _ _) = _
  rw [emb_at (Finset.mem_union_right _ p.2)]
  exact ((join g).apply (Sum.inr p) x).symm

lemma pull_join_snd {P} {T : Test P E.Ω} (h : Scoped d T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull d.emb).pull Prod.snd := by
  rw [← join_snd g, ← Test.pull_pull (T.pull d.emb), h.emb, Test.pull_pull]

lemma starts_join (s : E.Spot → ℝ) :
    (fun i => s i.val) ∘ (join g).key =
    Sum.elim (fun i : c.ctx.I => s i.val) (fun j : d.ctx.I => s j.val) := by
  funext i
  cases i <;> rfl

lemma union_atQ (v : E.Mode) (s)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    atQ (c ∪ d) v s (X + Y) = c.atQ v s X + d.atQ v s Y := by
  unfold atQ
  rw [← (join g).reindex, starts_join g (fun p => E.D * s p),
    Test.add_dil, Test.add_pull, Test.add_pull, pull_join_fst g (Scoped.dil_iff.mpr h),
    pull_join_snd g (Scoped.dil_iff.mpr j), Kit.prod_add, add_div]

lemma union_q (v : E.Mode) (u)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    q (c ∪ d) v u (X + Y) = c.q v u X + d.q v u Y :=
  union_atQ g v (fun _ => u) h j

omit g

lemma insert_q (v : E.Mode) {u} {p} (m : p ∉ c) {T : Test (E.port v) E.Ω}
    (h : Scoped c T) {b} (hu : u ≤ b) :
    q (insert p c) v u (T + .exact b p.sym) = c.q v u T + (b-u)*p.e := by
  rw [← Finset.union_singleton, union_q (by simpa) _ _ h
    (Scoped.exact_iff.mpr (Uses.spot (by simp))), single_price _ _ _ hu]

end Chart

lemma Chart.q_sub (v : E.Mode) (u) {c d : E.Chart} (l : c ⊆ d)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    d.q v u T = c.q v u T := by
  classical
  have g : Disjoint c (d \ c) := Finset.disjoint_sdiff
  simpa [Finset.union_sdiff_of_subset l] using union_q g v u h Scoped.zero

end Env
end OAI.NumberTheory.EllipticRank.LEX
