module

public import OAI.NumberTheory.EllipticRank.IPC.Symmetry
public import OAI.NumberTheory.EllipticRank.IPC.Draw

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

def Ticket.sound (p : D.Ticket) : (s : P.W.Slot) × (E.Ω → P.W.Sym s) := ⟨p.slot,p.sig⟩

namespace Stage

variable {S : D.Stage} {π : E.Perm} {s : P.W.Slot} {x y : D.Tag s} {l : P.Lot}

lemma Switch.sound (h : S.Switch x y π) {p : D.Ticket} (m : p ∈ S.box) :
    (Equiv.swap x.ticket y.ticket p).sound = ⟨p.slot,p.sig ∘ π.act⟩ := by
  by_cases e : p = x.ticket
  · rw [e,Equiv.swap_apply_left]; exact congrArg (Sigma.mk _) h.fst.symm
  by_cases d : p = y.ticket
  · rw [d,Equiv.swap_apply_right]; exact congrArg (Sigma.mk _) h.snd.symm
  rw [Equiv.swap_apply_of_ne_of_ne e d,h.fixed p m e d]; rfl

lemma box_swap {a : D.Box} (i : x.ticket ∈ a) (j : y.ticket ∈ a) {p} (m : p ∈ a) :
    Equiv.swap x.ticket y.ticket p ∈ a := by
  by_cases e : p = x.ticket
  · rw [e,Equiv.swap_apply_left]; exact j
  by_cases d : p = y.ticket
  · rw [d,Equiv.swap_apply_right]; exact i
  rw [Equiv.swap_apply_of_ne_of_ne e d]; exact m

lemma Switch.tray_eq (h : S.Switch x y π) {a : D.Box} (m : a ⊆ S.box)
    (i : x.ticket ∈ a) (j : y.ticket ∈ a) (d) :
    (tray a d).pull π.act = tray a d := by
  unfold tray
  rw [Test.sum_pull]
  refine Finset.sum_nbij' (Equiv.swap x.ticket y.ticket) (Equiv.swap x.ticket y.ticket)
    (fun _ => box_swap i j) (fun _ => box_swap i j) (by simp) (by simp) ?_
  intro p mp
  rw [Test.exact_pull]
  exact congrArg (fun z => tap z.2 d) (h.sound (m mp)).symm

lemma Switch.draw (h : S.Switch x y π) (i : x.ticket ∈ S.box) (j : y.ticket ∈ S.box)
    {z : D.Draw l} (b : z.box ⊆ S.box) :
    ∃ w : D.Draw l, w.box ⊆ S.box ∧
      (∀ k, w.atTicket k = Equiv.swap x.ticket y.ticket (z.atTicket k)) ∧
      (∀ k, z.sig k ∘ π.act = w.sig k) := by
  have e (k) := h.sound (b (z.mem k))
  choose v f using fun k => Ticket.by_slot _ (s := l.slot k) (congrArg Sigma.fst (e k))
  let w : D.Draw l := ⟨v,fun k l g => z.inj
    ((Equiv.swap ..).injective ((f k).trans (g.trans (f l).symm)))⟩
  refine ⟨w,w.sub_iff.mpr ?_,fun k => (f k).symm,?_⟩
  · intro k
    show (v k).ticket ∈ _
    rw [← f]; exact box_swap i j (b (z.mem k))
  · intro k
    exact (sigma_mk_injective
      (((congrArg Ticket.sound (f k)).symm).trans (e k))).symm

structure Sends (S : D.Stage) (z w : D.Draw l) (π : E.Perm) : Prop extends S.Motion π where
  foot : S.foot.pull π.act = S.foot
  sig : ∀ i, z.sig i ∘ π.act = w.sig i
  fixed : ∀ p ∈ S.box, p ∉ z.box → p ∉ w.box → p.sig ∘ π.act = p.sig

private lemma partial_draw (h : S.Symmetric) (u : Finset l.I)
    {z w : D.Draw l} (a : z.box ⊆ S.box) (b : w.box ⊆ S.box)
    (matchEq : ∀ k, k ∉ u → z.atTicket k = w.atTicket k) :
    ∃ π, S.Sends z w π := by
  induction u using Finset.induction_on generalizing z with
  | empty =>
    obtain rfl : z = w := Draw.ext fun _ => Tag.ticket_injective (matchEq _ (by simp))
    exact ⟨1,.one, by simp, by simp, by simp⟩
  | @insert k u _ ih =>
    have i := a (z.mem k)
    have j := b (w.mem k)
    obtain ⟨π,g⟩ := h.get i j
    obtain ⟨v,c,d,e⟩ := g.draw i j a
    obtain ⟨ρ,t⟩ := ih c (by
      intro r m
      rw [d]
      by_cases n : r = k
      · rw [n]; exact Equiv.swap_apply_left ..
      have f := matchEq r (by simp [n,m])
      rw [Equiv.swap_apply_of_ne_of_ne (fun p => n (z.inj p))
        (fun p => n (w.inj (f.symm.trans p)))]
      exact f)

    refine ⟨ρ * π,t.toMotion.mul g.toMotion,?_,?_,?_⟩
    · have f : S.foot.pull π.act = S.foot := by
        rw [Stage.foot,Test.add_pull,Test.exact_pull,g.toMotion.sym,g.tray_eq le_rfl i j]
      rw [Perm.act_mul, ← Test.pull_pull, f,t.foot]
    · intro r; rw [Perm.act_mul, ← Function.comp_assoc,e,t.sig]
    · intro p m nz nw
      have np : p ≠ z.atTicket k := fun f => nz (f.symm ▸ z.mem k)
      have nq : p ≠ w.atTicket k := fun f => nw (f.symm ▸ w.mem k)
      have nv : p ∉ v.box := by
        intro mv
        obtain ⟨r,eq⟩ := v.mem_iff.mp mv
        rw [d, ← Equiv.swap_apply_of_ne_of_ne np nq] at eq
        exact nz ((Equiv.swap ..).injective eq ▸ z.mem r)
      rw [Perm.act_mul, ← Function.comp_assoc,g.fixed p m np nq,t.fixed p m nv nw]

variable {z w : D.Draw l}

lemma Symmetric.draw (h : S.Symmetric) (a : z.box ⊆ S.box) (b : w.box ⊆ S.box) :
    ∃ π, S.Sends z w π :=
  partial_draw h .univ a b (by simp)

lemma Sends.base (t : S.Sends z w π) (a : z.box ⊆ S.box) (b : w.box ⊆ S.box) :
    (S.base z.box).pull π.act = S.base w.box := by
  have e : (tray z.box).pull π.act = tray w.box := by simp [Draw.tray_box,t.sig]
  have : IsRightCancelAdd (Exact E.Ω) := inferInstanceAs (IsRightCancelAdd (Multiset _))
  apply add_right_cancel (b := tray w.box)
  rw [S.restore b, ← e, ← Test.add_pull,S.restore a,t.foot]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
