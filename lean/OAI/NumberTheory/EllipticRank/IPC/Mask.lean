module

public import OAI.NumberTheory.EllipticRank.IPC.Fresh
public import OAI.NumberTheory.EllipticRank.Inv.API.WalletSlots

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable (u : P.Mask) (c : Ctx P.C.tokens.Sym)

abbrev Play (D : Expedition E P) (u : P.Mask) (c : Ctx P.C.tokens.Sym) :=
  D.Draw (u.play.ctx c).toSlotList

def Acts (x : D.Play u c) (f : E.Ω → c.Ω) :=
  x.read (u.play.ctx c) = f

variable {u c}

lemma acts_iff (x : D.Play u c) (f : E.Ω → c.Ω) :
    Acts u c x f ↔ ∀ i, u.play.alphabet (c.slot i) ∘ (c.sym i ∘ f) = x.sig i :=
  ⟨fun h i => h ▸ x.sym_read (u.play.ctx c) i,x.read_eq (u.play.ctx c) f⟩

private lemma mask_typed (s : P.C.tokens.Slot) (f : E.Ω → P.C.tokens.Sym s)
    (x : D.Tag (u.play.slot s)) (h : typed x) (e : u.play.alphabet s ∘ f = x.sig) :
    D.type s f := by
  cases s with
  | aux _ => trivial
  | key t => change f = x.sig at e; rw [e]; exact h

lemma Acts.typed {x : D.Play u c} {f} (h : Acts u c x f) {S : D.Stage}
    (g : S.Safe) (a : x.box ⊆ S.box) (i) :
    D.type _ (c.sym i ∘ f) :=
  mask_typed _ _ (x.atSlot i) (g.typed _ (a (x.mem i))) ((acts_iff _ _).mp h i)

lemma mask_same (u : P.Mask) {Q : Flow.Ports} {Ω : Type} (s : P.C.tokens.Slot)
    (f : Ω → P.C.tokens.Sym s) (d : ℝ) :
    Test.exact (P := Q) d (u.play.alphabet s ∘ f) = Test.exact d f := by
  cases s <;> rfl

lemma Acts.film {x : D.Play u c} {f} (h : Acts u c x f)
    {Q : Flow.Ports} (s) (t : Test Q c.Ω) :
    x.film ⟨u.play.ctx c,s,t⟩ = (c.reveals s + t).pull f := by
  have e : (u.play.ctx c).reveals (P := Q) s = c.reveals s :=
    Finset.sum_congr rfl (fun i _ => mask_same u _ (c.sym i) _)
  unfold Acts at h
  change ((u.play.ctx c).reveals s + t).pull (x.read (u.play.ctx c)) = _
  rw [h,e]

lemma Acts.prod {d : Ctx P.C.tokens.Sym} {x : D.Play u c} {y : D.Play u d} {f j}
    (h : Acts u c x f) (k : Acts u d y j) (dc : Disjoint x.box y.box) :
    ∃ z : D.Play u (c.prod d), z.box = x.box ∪ y.box ∧
      Acts u (c.prod d) z (fun w => (f w,j w)) := by
  let z : D.Play u (c.prod d) :=
    ⟨Sum.rec x.atSlot y.atSlot, by
      intro i j h
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (x.inj h)
      · exact (((Draw.dis_iff x y).mp dc) i j h).elim
      · exact (((Draw.dis_iff x y).mp dc) j i h.symm).elim
      · exact congrArg Sum.inr (y.inj h)⟩
  refine ⟨z,?_,(acts_iff _ _).mpr ?_⟩
  · ext; rw [Draw.mem_iff,Finset.mem_union,Draw.mem_iff,Draw.mem_iff]; exact Sum.exists

  · rintro (i|i)
    · exact (acts_iff _ _).mp h i
    · exact (acts_iff _ _).mp k i

private lemma mask_import (u : P.Mask) (s : P.C.Slot) (z : E.Seat (D.raw s)) :
    (⟨u.play.alphabet (P.C.offer.slot s) ∘ (P.C.offer.alphabet s ∘ D.issue s z),z.root,0⟩ :
      D.Tag (u.play.slot (P.C.offer.slot s))).ticket =
      (D.buy s z).ticket := by
  cases s with
  | aux _ => rfl
  | key k =>
    change Ticket.mk (.key ⟨P.C.shape k,u.tag (.seed k)⟩)
      ⟨D.issue _ z,z.root,0⟩ = _
    rw [u.seed]; rfl

lemma acts_import (u : P.Mask) (b : Ctx P.C.Sym) (z : D.Fresh b.toSlotList) :
    ∃ x : D.Play u (P.C.offer.ctx b), x.box = (importTag z).box ∧
      Acts u (P.C.offer.ctx b) x (D.label b z) := by
  let q := P.C.offer.ctx b
  let f := D.label b z
  let ts (i) : D.Tag (u.play.slot (q.slot i)) :=
    ⟨u.play.alphabet (q.slot i) ∘ (q.sym i ∘ f), z.root i, 0⟩
  have e (i) : (ts i).ticket = (importTag z).atTicket i := by
    have h : q.sym i ∘ f = P.C.offer.alphabet (b.slot i) ∘ D.issue _ (z.seat i) := by
      funext w
      have r : b.sym i (f w) = D.issue _ (z.seat i) w := by simp [f,label,Ctx.sym]
      exact congrArg (P.C.offer.alphabet (b.slot i)) r

    unfold ts
    rw [h]
    exact mask_import u _ _
  let x : D.Play u q := ⟨ts, fun _ _ h => z.inj (congrArg Ticket.loc h)⟩
  exact ⟨x,Finset.image_congr (fun i _ => e i), (acts_iff _ _).mpr (fun _ => rfl)⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
