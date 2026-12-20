module

public import OAI.NumberTheory.EllipticRank.IPC.Opens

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

open Function

structure Draw (D : Expedition E P) (l : P.Lot) where
  atSlot (i : l.I) : D.Tag (l.slot i)
  inj : Injective fun i => (atSlot i).ticket

namespace Draw

variable {l m : P.Lot} {S T : D.Stage} {a : D.Box}

abbrev atTicket (x : D.Draw l) (i) := (x.atSlot i).ticket
abbrev sig (x : D.Draw l) (i) := (x.atSlot i).sig

def box (x : D.Draw l) : D.Box :=
  Finset.univ.image x.atTicket

lemma ext {x y : D.Draw l} (e : ∀ i, x.atSlot i = y.atSlot i) : x = y := by
  cases x; cases y; congr; exact funext e

variable (x : D.Draw l)

lemma mem (i) : x.atTicket i ∈ x.box := Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma mem_iff {p} : p ∈ x.box ↔ ∃ i, x.atTicket i = p := by simp [box]

lemma sub_iff : x.box ⊆ a ↔ ∀ i, x.atTicket i ∈ a := by
  refine ⟨fun h i => h (x.mem i),fun h p m => ?_⟩
  obtain ⟨_,rfl⟩ := x.mem_iff.mp m; exact h _

lemma card : x.box.card = l.size := by
  rw [box,Finset.card_image_of_injective _ x.inj,Finset.card_univ]
  rfl

lemma sum_box {G : Type*} [AddCommMonoid G] (f : D.Ticket → G) :
    ∑ p ∈ x.box, f p = ∑ i, f (x.atTicket i) :=
  Finset.sum_image x.inj.injOn

lemma tray_box (d) : tray x.box d = ∑ i, tap (x.sig i) d := x.sum_box _

def pick (f : m.I → l.I) (i : Injective f) (e : ∀ j, l.slot (f j) = m.slot j) :
    D.Draw m where
  atSlot j := e j ▸ x.atSlot (f j)
  inj := fun j k h => i (x.inj ((Tag.cast_ticket (e j) _).symm.trans (h.trans (Tag.cast_ticket (e k) _))))

lemma pick_at (f : m.I → l.I) (i e j) :
    (x.pick f i e).atTicket j = x.atTicket (f j) := Tag.cast_ticket ..

lemma pick_sub (f : m.I → l.I) (i e) : (x.pick f i e).box ⊆ x.box :=
  (sub_iff _).mpr fun _ => by rw [pick_at]; exact x.mem _

lemma pick_box (f : m.I → l.I) (s : Surjective f) (i e) : (x.pick f i e).box = x.box :=
  Finset.Subset.antisymm (x.pick_sub ..) (x.sub_iff.mpr (fun j => by
    obtain ⟨_,rfl⟩ := s j
    exact (mem_iff _).mpr ⟨_,pick_at ..⟩))

def single {s} (p : D.Tag s) : D.Draw (.single s) := ⟨fun _ => p,fun _ _ _ => rfl⟩

@[simp] lemma single_box {s} (p : D.Tag s) : (single p).box = {p.ticket} := by
  ext; rw [mem_iff,Finset.mem_singleton]
  exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨(),e.symm⟩⟩

def nil (D : Expedition E P) : D.Draw (.nil _) := ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩

lemma box_empty (h : IsEmpty l.I) : x.box = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ m =>
    (x.mem_iff.mp m).elim fun i _ => h.false i

lemma dis_iff (y : D.Draw m) : Disjoint x.box y.box ↔
    ∀ i j, x.atTicket i ≠ y.atTicket j := by
  simp [Finset.disjoint_left, x.mem_iff, y.mem_iff, eq_comm]

lemma inj_pair {α β : Type} (p : α ⊕ β → D.Ticket)
    (i : Injective fun a => p (.inl a))
    (j : Injective fun b => p (.inr b))
    (d : ∀ a b, p (.inl a) ≠ p (.inr b)) : Injective p := by
  rintro (_|_) (_|_) e
  · exact congrArg _ (i e)
  · exact (d _ _ e).elim
  · exact (d _ _ e.symm).elim
  · exact congrArg _ (j e)

def pair (y : D.Draw m) (d : Disjoint x.box y.box) : D.Draw (l.prod m) where
  atSlot := Sum.rec x.atSlot y.atSlot
  inj := inj_pair _ x.inj y.inj ((x.dis_iff _).mp d)

@[simp] lemma pair_box (y : D.Draw m) (d) : (x.pair y d).box = x.box ∪ y.box := by
  ext; rw [mem_iff, Finset.mem_union, mem_iff, mem_iff]
  exact Sum.exists

lemma unpair (p : D.Draw (l.prod m)) : ∃ x y d, p = pair x y d := by
  let x : D.Draw l := p.pick .inl Sum.inl_injective (fun _ => rfl)
  let y : D.Draw m := p.pick .inr Sum.inr_injective (fun _ => rfl)
  refine ⟨x,y,(x.dis_iff _).mpr ?_,?_⟩
  · intro i j e; cases p.inj (a₁ := .inl i) (a₂ := .inr j) e
  · apply ext; rintro (_|_) <;> rfl

variable {I : Type} [Fintype I] {ll : I → P.Lot} (z : D.Draw (.pi ll))

def nth (i) : D.Draw (ll i) :=
  z.pick (fun j => ⟨i,j⟩) (by intro _ _ e; exact eq_of_heq (Sigma.mk.inj e).2) (fun _ => rfl)

lemma nth_sub (i) : (z.nth i).box ⊆ z.box := z.pick_sub ..

lemma nth_dis {i j} (n : i ≠ j) : Disjoint (z.nth i).box (z.nth j).box :=
  (dis_iff _ _).mpr fun p q e =>
    n (congrArg Sigma.fst (z.inj (a₁ := ⟨i,p⟩) (a₂ := ⟨j,q⟩) e))

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
