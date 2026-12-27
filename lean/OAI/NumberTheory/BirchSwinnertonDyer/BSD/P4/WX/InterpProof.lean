module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Query
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Trial.Trial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat


/-!
# Interpolation by cancelling thin test arrays

Take a unary axis with integral bounded support. The restriction
query resolves after stacking with a thin spectator. Repeat the
experiment for an array of trial spectator axes. Packing gives a
splitting on support enlarged by the pool, and hence a splitting
in any suitably rich window.
-/

namespace WX.Query
open Pool Thin Trial

variable {C : Context} {q : Query C}
variable {W : WX C} {i : W.I}

variable (b : W.b.Bounded) (P : W.α → Pool C)
  (hp : ∀ k, Disjoint (W.support k) (P k).supp)

private lemma trial_txn :
    Nonempty (Txn (Obj.change (Trial.test P hp b.light q.s (.clear _)))
      ((enlarge W).trans (trial P hp).step).tm W.sheet
      (q.aux (b.light.comp Prod.fst) (⊤ : (trial P hp).both.I))) := by
  let a := trial P hp
  have b' : (grow W).b.Bounded := b.comp Prod.fst
  let t : Txn (Obj.change (enlarge W).pull) (enlarge W).tm W.sheet (grow W).sheet :=
    (enlarge W).txnToG (.clear _) W.seed_valid rfl
  obtain ⟨u⟩ := a.frozen_bead (g := .clear _) (grow W).seed_valid
    (a.right.wx.loose_bounded _ b') (a.both.loose_bounded _ b') b'.light q.s
  rw [Step.trans_tm]
  exact ⟨(t.trans u).changeF (Obj.changeComp _ _).symm⟩

variable [Subsingleton W.I]
include hp in
private lemma Desk.packed (D : q.Desk b.light i) :
    q.Split ((widen P (.clear _)).map D.restrict) := by
  let a := trial P hp
  have b' : a.both.b.Bounded := b.comp Prod.fst
  have hl := a.both.loose_bounded (.clear _) b'
  let s := (enlarge W).trans a.step
  have hne : ⊤ ≠ s.e i := (a.ne_top i).symm
  have c : Nat.card a.both.I = 2 := by
    rw [a.card]
    change Nat.card W.I + 1 = 2
    have : Nonempty W.I := ⟨i⟩
    rw [Nat.card_unique]
  have f : ∀ r : a.both.I, r = ⊤ ∨ r = s.e i := by
    rintro (_|r)
    · left; rfl
    · right; exact congrArg s.e (Subsingleton.elim r i)
  obtain ⟨t⟩ := trial_txn (q := q) b P hp
  have g := (D.transfer s b'.light (W.loose_bounded _ b)
    (q.aux_blank b'.light hl ⊤).pm (q.test_reg b'.light hl hne) t).1
      (q.pass b'.light hl hne c f)
  let k := firstKit C q.s
  obtain ⟨d⟩ := descends P hp b.light (.clear _) k k.armed
  exact ⟨fun hc => d.mono _ (g.1 hc),
    fun hc => d.epi _ (g.2 hc)⟩

include b hp in
private lemma via_step {V : WX C} (s : W.Step V) (b' : V.b.Bounded)
    (sub : ∀ k, (P (s.r k)).supp ⊆ V.support k) :
    q.Split (q.ask b'.light (s.e i) V.sheet) := by
  obtain ⟨D⟩ := q.desk b.light (W.loose_bounded _ b) i
  apply (D.transfer s b'.light (W.loose_bounded _ b) (F := s.pull)
    (V.isPMatG _ V.seed_valid) (q.reg _ (V.loose_bounded _ b') _)
    (s.txnToG (.clear _) W.seed_valid rfl)).2
  have g := D.packed b P hp
  let f := (widen P (.clear _)).map D.restrict
  let j : _ ⥤ V.vp := VP.pull s.r s.linLe.le
    (S := fun k => C.R.palette.live (W.support k ∪ (P k).supp))
    (fun k => C.R.palette.live.mono (Set.union_subset (s.support k) (sub k)))
  change q.Split f at g
  change q.Split (j.map f)
  constructor <;> intro hc
  · have := g.1 hc; infer_instance
  · have := g.2 hc; infer_instance

omit [Subsingleton W.I]
variable (q i)

/-- Sufficient spectator support. -/
def Plenty (W : WX C) : Prop :=
  ∀ k, Set.Infinite {x : ℝ | x ∈ C.model.axes ∧ C.model.pool x ⊆ W.support k}

private lemma allocate (hs : Plenty W) (k) :
    ∃ P : Pool C, Disjoint (C.model.pool (W.k k i)) P.supp ∧ P.supp ⊆ W.support k := by
  obtain ⟨P,h⟩ := Pool.exists_within C (fun _ hx => hx.1.1)
    ((hs k).sdiff (Set.finite_singleton (W.k k i)))
  refine ⟨P, Disjoint.symm ((P.disjoint_supp_iff _).mpr (fun n =>
    C.model.pool_disjoint (P.axis n).prop ((W.allows k).mem i)
      (fun e => (h (P.axis_mem_active n)).2 (Set.mem_singleton_iff.mpr e)))),
    C.model.spread_subset_iff.mpr (fun _ hx => (h hx).1.2)⟩

theorem resolved (hs : Plenty W) :
    q.Split (q.ask b.light i W.sheet) := by
  choose P hp sub using allocate i hs
  let L := (W.beadStep b.light i).limb
  have bd : L.wx.b.Bounded := b
  exact via_step (i := ()) bd P hp L.step b sub


open Real (exp)

private lemma setup (C : Context) (a b : ℝ) (le : a ≤ b) (m : ℕ) (P : Pole)
    (pos : 0 < C.R.b + P.width) (ne : C.R.b + P.width ≠ m * (exp b - exp a)) :
    ∃ q : Query C, q.a = a ∧ q.b = b ∧ q.m = m ∧ q.P = P := by
  obtain h|h := ne.lt_or_gt
  · obtain ⟨u,v,hu,hv,p,hp,t⟩ := Sep.inner h
    exact ⟨⟨a,b,le,m,P,pos,⟨u,v,hu,hv⟩,p,hp,fun _ => t,fun g => (h.not_gt g).elim⟩,
      rfl,rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,p,hp,t,width⟩ := Sep.outer h le
    refine ⟨⟨a,b,le,m,P,pos,⟨u,v,hu,hv⟩,p,hp,fun g => (h.not_gt g).elim,fun _ => ⟨?_,width⟩⟩,
      rfl,rfl,rfl,rfl⟩
    intro s hs x hx
    norm_num
    exact t s hs x hx

end WX.Query
namespace WX

variable {C : Context} (W : WX C)

theorem interpolation_impl
    (hb : W.b.Bounded)
    (hs : ∀ j, Set.Infinite {x : ℝ | x ∈ C.model.axes ∧ C.model.pool x ⊆ W.support j})
    (i : W.I) (p : Cut W.L) (a t : ℝ) (h : a ≤ t) (m : ℕ)
    (hp : ∀ j, p.val j = m • Leg.band a t)
    (P : Pole) (hP : 0 < C.R.b + P.width)
    (d : W.T)
    (hd : d = LegTwist.base W.ref + LegTwist.unary i (Ctrl.const _ P)) :
    let f := (Γmap (QSlot.π (W.XG (.clear _) 1) [LegTwist.legCut i p])).app d
    (C.R.b + P.width < m * (Real.exp t - Real.exp a) → IsSplitMono f) ∧
    (m * (Real.exp t - Real.exp a) < C.R.b + P.width → IsSplitEpi f) := by
  subst d
  by_cases ne : C.R.b + P.width = m * (Real.exp t - Real.exp a)
  · simp [ne]
  obtain ⟨q,rfl,rfl,rfl,rfl⟩ := Query.setup C a t h m P hP ne
  have : p = q.m • q.fibre hb.light := Subtype.ext (ClosedLeg.ext (funext hp))
  subst p
  exact q.resolved i hb hs

end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
