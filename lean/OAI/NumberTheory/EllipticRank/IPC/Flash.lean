module

public import OAI.NumberTheory.EllipticRank.IPC.Wedge
public import OAI.NumberTheory.EllipticRank.IPC.Shadow
public import OAI.NumberTheory.EllipticRank.IPC.Carousel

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage} {A : D.Press a true n}

open Stage
namespace Fit

lemma cable (h : A.Fit T) (i : Fin n)
    (y : D.Draw a.slots) (my : y.box ⊆ T.box)
    (d : Disjoint (A.x.nth i).box y.box)
    (l : (A.post T).τ.Live (A.post T).foot (right (y.beam a)))
    {f : E.Seat D.machine.fuel} (m : f.root ∉ (A.post T).τ.roots) :
    (A.post T).wireAt f (right (y.beam a)) (A.out i) ≤ A.stamp.rate + A.stamp.err := by
  have ty := typed_right h.R (y.typed_beam a h.R h.g.toSafe my)
  refine (h.feasible.burn h.g.toSafe m
    (burn_live h.R ty (live_right (live_src h i)) (live_right (y.live_beam a my)))
    (burn_live h.R ty (A.live_out T i) l)).trans ?_
  refine (h.g.image a h.nh h.R _ y (h.ith i) my d (fun p => m (A.cut.roots T p))).trans ?_
  erw [h.proj i]
  refine add_le_add le_rfl ?_
  pay [A.loss_nn,A.fines,we_nn a]

lemma image_abs (h : A.Fit T) {i j} (n : i ≠ j) :
    (A.post T).Absorbs (A.tag i) (A.tag j) :=
  fun _ m => h.cable i (A.x.nth j) (h.ith j) (A.x.nth_dis n) (A.live_out T j) m

lemma sound {B : D.Press a img n} (h : B.Fit T) : B.cut.Sound T where
  toFeasible := h.feasible
  linear x m := by
    obtain ⟨i,rfl⟩ := B.mem_iff.mp m; exact h.linear i
  absorb := by
    intro t _ x y mx my n
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : B.port = t := by
      have k : (Catalog.Slot.key B.port : P.W.Slot) = .key t := congrArg Ticket.slot e
      injection k
    subst t
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    have r : i ≠ j := by rintro rfl; exact n rfl
    cases img
    · exact h.kernel_abs r
    · exact h.image_abs r
  stable π f _ := B.stable π f
  swaps := by
    intro s x y mx my _
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : (Catalog.Slot.key B.port : P.W.Slot) = s := congrArg Ticket.slot e
    subst s
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    exact h.swap i j

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
