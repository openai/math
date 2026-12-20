module

public import OAI.NumberTheory.EllipticRank.IPC.Core

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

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

variable {S T : D.Stage} {α β : Shape P.g}

lemma Model.ent (g : S.Model T) (c : Ctx P.W.Sym) {F : Type} (f : c.Ω → F)
    (x : D.Draw c.toSlotList) (m : x.box ⊆ T.box) :
    S.wallet.q.ent c f = T.τ.H T.foot (f ∘ x.read c) := by
  rw [Db.ent, g.cold_q x m, block, Draw.film_cold, Trace.H, foot_stamp]
  change T.τ.p (T.base x.box + (x.starts 0 + (Test.exact 1 f).pull (x.read c))) = _
  rw [Test.exact_pull,Draw.starts_zero, ← add_assoc,T.restore m]

lemma Model.full (g : S.Model T) (a : Bundle P.W α) (x : D.Draw a.slots)
    (m : x.box ⊆ T.box) :
    S.wallet.q.full a = T.τ.H T.foot (x.beam a) := g.ent a.ctx id x m

lemma Model.proj (g : S.Model T) (a : Bundle P.W (α.prod β)) (x : D.Draw a.slots)
    (m : x.box ⊆ T.box) :
    S.wallet.q.proj a = T.τ.H T.foot (right (x.beam a)) :=
  g.ent a.ctx (fun z r => (z r).2) x m

lemma Model.two (g : S.Model T) (a : Bundle P.W α) (b : Bundle P.W β) {F : Type}
    (f : (α.prod β).Label → F) (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.ent (a.prod b).ctx f =
      T.τ.H T.foot (f ∘ zip (x.beam a) (y.beam b)) := by
  rw [g.ent (a.prod b).ctx f (Draw.duo a b x y d) (by rw [Draw.duo_box]; exact Finset.union_subset mx my)]
  exact congrArg (fun z => T.τ.H T.foot (f ∘ z)) (Draw.duo_beam ..)

lemma Model.diff (g : S.Model T) (a : Bundle P.W α) (b : Bundle P.W α)
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.diff a b = T.τ.H T.foot (x.beam a - y.beam b) :=
  g.two a b (fun z r => (z r).1 - (z r).2) x y mx my d

lemma Model.minusK (g : S.Model T) (a : Bundle P.W (α.prod β)) (b : Bundle P.W α)
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.minusK a b = T.τ.H T.foot (x.beam a - zip (y.beam b) 0) := by
  rw [Db.minusK,g.two a b _ x y mx my d]
  generalize x.beam a = u, y.beam b = v
  rfl

lemma Model.minusI (g : S.Model T) (a : Bundle P.W β) (b : Bundle P.W (α.prod β))
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.minusI a b = T.τ.H T.foot (x.beam a - right (y.beam b)) :=
  g.two a b (fun z r => (z r).1 - (z r).2.2) x y mx my d

lemma Model.rate (g : S.Model T) (s : P.W.Slot) (x : D.Tag s) (m : x.ticket ∈ T.box) :
    S.wallet.q.rate s = T.τ.H T.foot x.sig :=
  g.ent (.single P.W.Sym s) id (.single x) (by simpa using m)

lemma State.cap (R : D.Ready) (g : S.State) (t : P.Port)
    (h : S.wallet.Has (.single (.key t))) :
    S.wallet.q.rkey t ≤ t.shape.vol := by
  obtain ⟨T,x,i,a⟩ := g.draw R h
  let y : D.Tag (.key t) := x.atSlot ()
  have m : y.ticket ∈ T.box := a (x.mem ())
  rw [Db.rkey,i.rate _ y m]
  apply i.sound.good.H_cap (.le (T.in_foot m))
  simpa [Ticket.sig,Tag.ticket] using (R.works.capacity _ _ (i.sound.toSafe.type m) 0 1 zero_le_one T.τ).up
    (T.in_foot m)

lemma State.rate (R : D.Ready) (g : S.State) (s : P.W.Slot)
    (h : S.wallet.Has (.single s)) (t : ℝ) (ht : |t| ≤ 1) :
    S.wallet.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ ≤ t * wrate s + werr s := by
  obtain ⟨T,x,i,a⟩ := g.draw R h
  let y := x.atSlot ()
  have m : y.ticket ∈ T.box := a (x.mem ())
  rw [i.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ (.single y) (by simpa using m), block, Draw.film_cold, Draw.single_box]
  erw [Draw.starts_const,Draw.single_box,tray_singleton,Test.zero_pull,add_zero]
  exact i.sound.linear _ m t ht

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
