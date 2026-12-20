module

public import OAI.NumberTheory.EllipticRank.IPC.Through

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

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage}

private lemma fixed {τ : E.Trace} {π : E.Perm} (e : τ.perm π = τ)
    {A B : Exact E.Ω} (h : A.pull π.act = A) :
    (τ.step A B).perm π = τ.step A B := by
  refine Trace.ext (by simpa using congrArg Trace.roots e) ?_ rfl
  have r : τ.rows.map π.row = τ.rows := congrArg Trace.rows e
  simp only [perm,rows_step,List.map_cons,r]
  simp [Perm.row,h]

lemma motion {π : E.Perm} (m : T.Motion π) (e : π.push C.prop = C.prop)
    (f : C.freeze.pull π.act = C.freeze) : (C.post T).Motion π :=
  ⟨m.y,fixed (τ := C.foyer T) (by rw [foyer,perm_enlarge,m.τ,e]) f⟩

lemma Feasible.split (h : C.Feasible T) {s} {x y : D.Tag s}
    (a : x.ticket ∈ (C.post T).box) (b : y.ticket ∈ (C.post T).box) :
    (x.ticket ∈ C.keep T ∧ y.ticket ∈ C.keep T) ∨ (x.ticket ∈ C.give ∧ y.ticket ∈ C.give) :=
  pairs_split (fun _ m => h.sep _ (C.sub T m)) a b

namespace Sound

lemma symmetric (h : C.Sound T) (g : T.Sound) : (C.post T).Symmetric := by
  apply symmetric_of
  intro s x y a b
  rcases h.split a b with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨π,k,e⟩ := g.symm.avoiding g.toSafe (C.sub T a) (C.sub T b) h.dis

    obtain ⟨fix,stay⟩ := h.stable π (fun z m => k.fixed z (h.take m)
      (fun u => Finset.disjoint_left.mp (C.take_dis T) a (u ▸ m))
      (fun u => Finset.disjoint_left.mp (C.take_dis T) b (u ▸ m))) e
    refine ⟨π,motion k.toMotion (π.push_fixed e) fix,k.fst,k.snd,fun z m i j => ?_⟩
    exact (Finset.mem_union.mp m).elim (fun n => k.fixed z (C.sub T n) i j) (stay z)
  · by_cases u : x.ticket = y.ticket
    · cases Tag.ticket_injective u
      exact ⟨1,.refl⟩
    exact h.swaps a b u

lemma post_sound (R : D.Ready) (h : C.Sound T) (g : T.Sound) : (C.post T).Sound where
  toSafe := h.safe g.toSafe
  symm := h.symmetric g
  linear x m := (Finset.mem_union.mp m).elim (h.toFeasible.linear g) (h.linear x)
  absorb k _ _ a b ne := by
    rcases h.split a b with ⟨i,j⟩ | ⟨i,j⟩
    · exact h.toFeasible.absorb R g.toSafe i j (g.absorb k (C.sub T i) (C.sub T j) ne)
    exact h.absorb k i j ne
  ink := g.ink
  earned v := (g.earned v).trans ((h.ready g.toSafe).earned_le v)
  leak := (h.stress g.toSafe).trans g.leak

end Sound
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
