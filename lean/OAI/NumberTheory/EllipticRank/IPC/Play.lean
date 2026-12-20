module

public import OAI.NumberTheory.EllipticRank.IPC.Observe
public import OAI.NumberTheory.EllipticRank.Inv.API.Scene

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

section
variable {W : Type*} {α : W → Type} {Q : Flow.Ports}

lemma scene_prod (A B : Block α Q) :
    (A.prod B).c.reveals (A.prod B).s + (A.prod B).t =
      (A.c.reveals A.s + A.t).pull Prod.fst + (B.c.reveals B.s + B.t).pull Prod.snd := by
  simp only [Block.prod,Ctx.reveals_prod,Test.add_pull]; abel

lemma scene_pi {I : Type} [Fintype I] (A : I → Block α Q) :
    (Block.pi A).c.reveals (Block.pi A).s + (Block.pi A).t =
      ∑ i, ((A i).c.reveals (A i).s + (A i).t).pull (· i) := by
  simp only [Test.add_pull,Finset.sum_add_distrib]
  refine congrArg (· + (Block.pi A).t) ?_
  simp only [Ctx.reveals, Test.sum_pull]
  exact Fintype.sum_sigma _

end

namespace Draw

variable {Q : Flow.Ports}

lemma read_pair (c d : Ctx P.W.Sym) (x : D.Draw c.toSlotList)
    (y : D.Draw d.toSlotList) (h) :
    read (c.prod d) (x.pair y h) = fun w => (x.read c w, y.read d w) := by
  apply read_eq
  rintro (i|i)
  · exact x.sym_read c i
  · exact y.sym_read d i

lemma film_pair (A B : Block P.W.Sym Q) (x : D.Draw A.slots)
    (y : D.Draw B.slots) (h) :
    film (A.prod B) (x.pair y h) = x.film A + y.film B := by
  unfold film
  rw [scene_prod,Test.add_pull,Test.pull_pull,Test.pull_pull]

  erw [read_pair A.c B.c]
  rfl

lemma show_pair (v) (A B : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots)
    (y : D.Draw B.slots) (h) :
    showAt v (A.prod B) (x.pair y h) = x.showAt v A + y.showAt v B := by
  rw [showAt, film_pair, test_add]; rfl

lemma show_noop (v) (c : Ctx P.W.Sym) (x : D.Draw c.toSlotList) :
    x.showAt v (.noop c) = widen (tray x.box) := by
  rw [show_starts]; simp [Block.noop]

variable {I : Type} [Fintype I]

lemma read_nth (c : I → Ctx P.W.Sym)
    (x : D.Draw (.pi (fun i => (c i).toSlotList))) (i) :
    (fun w => read (.pi c) x w i) = (x.nth i).read (c i) :=
  ((x.nth i).read_eq (c i) (fun w => read (.pi c) x w i) (fun j => sym_read (.pi c) x ⟨i,j⟩)).symm

lemma film_pi (A : I → Block P.W.Sym Q)
    (x : D.Draw (.pi (fun i => (A i).slots))) :
    film (Block.pi A) x = ∑ i, (x.nth i).film (A i) := by
  rw [film,scene_pi,Test.sum_pull]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Test.pull_pull]
  exact congrArg _ (read_nth (fun i => (A i).c) x i)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
