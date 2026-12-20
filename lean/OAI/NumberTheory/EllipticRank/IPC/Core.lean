module

public import OAI.NumberTheory.EllipticRank.IPC.Wire
public import OAI.NumberTheory.EllipticRank.IPC.Play
public import OAI.NumberTheory.EllipticRank.Inv.API.Reindex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {c d : Ctx P.W.Sym}

lemma Model.query (g : S.Model T) (x : D.Draw c.toSlotList) (a : x.box ⊆ T.box) (v s t) :
    S.wallet.q ⟨c,v,s,t⟩ = T.τ.q (D.mode v)
      (widen (T.base x.box) + D.test v ((c.reveals s + t).pull (x.read c))) :=
  g.cost v ⟨c,s,t⟩ x a

lemma noquery (h : ¬ S.wallet.Has c.toSlotList) (v s t) : S.wallet.q ⟨c,v,s,t⟩ = 0 :=
  value_empty _ h

private lemma reroute (r : Ctx.Reindex c d) (y : D.Draw d.toSlotList) :
    ∃ x : D.Draw c.toSlotList, x.box = y.box ∧ r.b ∘ x.read c = y.read d ∧
      ∀ s, x.starts (s ∘ r.a) = y.starts s := by
  let x : D.Draw c.toSlotList := y.pick _ r.a.injective (fun i => (r.ha i).symm)
  have eq (i) : x.atTicket i = y.atTicket (r.a i) := Draw.pick_at ..
  refine ⟨x,y.pick_box _ r.a.surjective ..,?_,?_⟩
  · refine (y.read_eq d _ ?_).symm
    intro j
    obtain ⟨i,rfl⟩ := r.a.surjective j
    funext w
    apply sigma_mk_injective (β := P.W.Sym)
    rw [Function.comp_apply, Function.comp_apply]
    calc
      _ = _ := (r.cell_eq i _).symm

      _ = ⟨_,x.sig i w⟩ := congrArg (Sigma.mk _) (congrFun (x.sym_read c i) w)
      _ = _ := congrArg (fun p : D.Ticket => (⟨p.slot,p.sig w⟩ : Sigma P.W.Sym)) (eq i)
  · intro s
    exact Fintype.sum_equiv r.a _ _ (fun i =>
      congrArg (fun p : D.Ticket => tap p.sig (s (r.a i))) (eq i))

lemma State.invariant (R : D.Ready) (g : S.State) : S.wallet.q.Invariant where
  mono c v s s' t t' h := by
    by_cases m : S.wallet.Has c.toSlotList
    · obtain ⟨T,x,b,a⟩ := g.draw R m
      rw [b.query x a,b.query x a]
      exact (b.sound.toSafe.watch_valid v ⟨c,s,t⟩ (x := x) a).mono
        (b.sound.toSafe.watch_valid v ⟨c,s',t'⟩ (x := x) a)
        (add_le_add le_rfl (D.test_mono v (Test.pull_mono h _)))
    · rw [noquery m,noquery m]
  reindex {c d} r v s t := by
    by_cases m : S.wallet.Has d.toSlotList
    · obtain ⟨T,y,b,a⟩ := g.draw R m
      obtain ⟨x,e,eq,starts⟩ := reroute r y
      change S.wallet.q.cost v ⟨c,s ∘ r.a,t.pull r.b⟩ = S.wallet.q.cost v ⟨d,s,t⟩
      rw [b.cost v ⟨c, s ∘ r.a, t.pull r.b⟩ x (e ▸ a), b.cost v ⟨d, s, t⟩ y a, watch, watch,e,
        Draw.show_starts,Draw.show_starts]
      simp only [starts,test_pull,Test.pull_pull,eq]
    · rw [noquery, noquery m]
      exact fun i => m (i.of_bag r.bag.symm)

lemma Model.cold_q (g : S.Model T) (x : D.Draw c.toSlotList) (a : x.box ⊆ T.box) (s t) :
    S.wallet.q ⟨c,none,s,t⟩ = T.τ.p (T.block ⟨c,s,t⟩ x) :=
  g.cold ⟨c,s,t⟩ x a

lemma State.core (R : D.Ready) (g : S.State) (c : Ctx P.W.Sym)
    (h : S.wallet.Has c.toSlotList) : S.wallet.q.LocalCore c := by
  obtain ⟨T,x,m,a⟩ := g.draw R h
  have safe := m.sound.toSafe
  constructor
  · intro v
    change S.wallet.q.cost v (.noop c) = 0
    rw [m.cost v (.noop c) x a,watch, Draw.show_noop, ← map_add,T.restore a]
    simpa using safe.good.at_zero (D.mode v)
  · intro v s u r t b d i
    rw [m.cold_q x a r d,m.query x a,m.query x a]
    apply (safe.watch_valid v ⟨c,s,t⟩ (x := x) a).stitch
      (safe.watch_valid v ⟨c,u,b⟩ (x := x) a)
      (safe.block_good ⟨c,r,d⟩ (x := x) a).cold
    exact Test.Stitch.pair
      (by simpa using Test.stitch_widen_dil (P := E.port (D.mode v)) 1 1 (T.base x.box))
      (D.test_stitch v (i.pull (x.read c)))

  · intro k hk s t
    change S.wallet.q ⟨c,none,k • s,t.dil k⟩ = _
    rw [m.cold_q x a, m.cold_q x a, ← (safe.block_good ⟨c,s,t⟩ (x := x) a).scale hk]
    have e : c.reveals (P := Gems.Clock.dry) (k • s) = (c.reveals s).dil k := by simp [Ctx.reveals]
    simp [block, Draw.film, e]

lemma State.noop (R : D.Ready) (g : S.State)
    (v) (A : Block P.W.Sym (P.K.ports v)) (c : Ctx P.W.Sym)
    (h : S.wallet.Has (A.prod (.noop c)).slots) :
    S.wallet.q.cost v (A.prod (.noop c)) = S.wallet.q.cost v A := by
  obtain ⟨T,p,m,a⟩ := g.draw R h
  obtain ⟨x,y,d,rfl⟩ := Draw.unpair (l := A.slots) (m := c.toSlotList) p
  rw [Draw.pair_box, Finset.union_subset_iff] at a
  rw [m.cost v (A.prod (.noop c)) (x.pair y d) (by rw [Draw.pair_box]; exact Finset.union_subset a.1 a.2),
    m.cost v A x a.1,watch,watch,Draw.pair_box,Draw.show_pair,Draw.show_noop,add_comm (x.showAt v A),
    ← add_assoc, ← map_add,T.base_union a.2 d]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
