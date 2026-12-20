module

public import OAI.NumberTheory.EllipticRank.IPC.Observe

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

section
variable {g : Grid} {α β : Shape g}

abbrev left (x : E.Ω → (α.prod β).Label) : E.Ω → α.Label := fun w r => (x w r).1
abbrev right (x : E.Ω → (α.prod β).Label) : E.Ω → β.Label := fun w r => (x w r).2
abbrev zip (x : E.Ω → α.Label) (y : E.Ω → β.Label) : E.Ω → (α.prod β).Label :=
  fun w r => (x w r,y w r)

lemma live_left {τ : E.Trace} {A} {x : E.Ω → (α.prod β).Label} (l : τ.Live A x) :
    τ.Live A (left x) := Live.map l (fun z r => (z r).1)

lemma live_right {τ : E.Trace} {A} {x : E.Ω → (α.prod β).Label} (l : τ.Live A x) :
    τ.Live A (right x) := Live.map l (fun z r => (z r).2)

lemma live_zip {τ : E.Trace} {A} {x : E.Ω → α.Label} {y : E.Ω → β.Label}
    (l : τ.Live A x) (m : τ.Live A y) :
    τ.Live A (zip x y) := Live.map₂ l m (fun z q r => (z r,q r))

end

variable {α β : Shape P.g}

lemma typed_left (R : D.Ready) {x} (h : D.machine.Typed (α.prod β) x) :
    D.machine.Typed α (left x) :=
  R.works.typed_map h (LinearMap.fst ..)

lemma typed_right (R : D.Ready) {x} (h : D.machine.Typed (α.prod β) x) :
    D.machine.Typed β (right x) :=
  R.works.typed_map h (LinearMap.snd ..)

namespace Draw

variable (a : Bundle P.W α) (b : Bundle P.W β) {S : D.Stage}

def beam (x : D.Draw a.slots) : E.Ω → α.Label := x.read a.ctx

@[simp] lemma beam_coord (x : D.Draw a.slots) (i w r) :
    a.coords (x.beam a w r) i = x.sig i w r :=
  congrFun (congrFun (x.sym_read a.ctx i) w) r

lemma beam_eq (x : D.Draw a.slots) (f : E.Ω → α.Label)
    (h : ∀ w r i, a.coords (f w r) i = x.sig i w r) :
    x.beam a = f :=
  funext fun w => funext fun r => a.coords.injective <| funext fun i =>
    (x.beam_coord ..).trans (h w r i).symm

lemma live_beam (x : D.Draw a.slots) (m : x.box ⊆ S.box) :
    S.τ.Live S.foot (x.beam a) := x.live a.ctx m

lemma typed_beam (R : D.Ready) (g : S.Safe) (x : D.Draw a.slots) (m : x.box ⊆ S.box) :
    D.machine.Typed α (x.beam a) := by
  have h : D.machine.Typed (a.l.bundle P.W) (fun w r i => x.sig i w r) :=
    R.works.typed_pi (x := x.sig) (fun i => g.type (m (x.mem i)))
  have e : x.beam a = (fun w r => a.coords.symm (fun i => x.sig i w r)) :=
    x.beam_eq a _ (fun _ _ _ => by rw [LinearEquiv.apply_symm_apply])
  rw [e]
  exact R.works.typed_map h a.coords.symm.toLinearMap

lemma sends_beam {x y : D.Draw a.slots} {π} (t : S.Sends x y π) :
    x.beam a ∘ π.act = y.beam a := sends a.ctx t

def duo (x : D.Draw a.slots) (y : D.Draw b.slots) (d : Disjoint x.box y.box) :
    D.Draw (a.prod b).slots where
  atSlot := Sum.rec x.atSlot y.atSlot
  inj := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (x.inj h)
    · exact (((dis_iff x y).mp d) i j h).elim
    · exact (((dis_iff x y).mp d) j i h.symm).elim
    · exact congrArg Sum.inr (y.inj h)

@[simp] lemma duo_box (x : D.Draw a.slots) (y : D.Draw b.slots) (d) :
    (duo a b x y d).box = x.box ∪ y.box := by
  ext; rw [mem_iff, Finset.mem_union, mem_iff, mem_iff]; exact Sum.exists

lemma duo_beam (x : D.Draw a.slots) (y : D.Draw b.slots) (d) :
    (duo a b x y d).beam (a.prod b) = zip (x.beam a) (y.beam b) := by
  apply beam_eq
  rintro w r (i|i)
  · exact x.beam_coord a i w r
  · exact y.beam_coord b i w r

lemma solo_beam {t : P.Port} (p : D.Tag (.key t)) :
    beam (Bundle.single P.W t) (single p) = p.sig :=
  beam_eq _ _ _ (fun _ _ _ => rfl)

lemma beam_to_tray (x : D.Draw a.slots) (d) :
    tray x.box d ≤ tap (x.beam a) d := by
  rw [x.tray_box]
  rw [Test.sum_le]
  intro i _
  exact Test.exact_le.mpr (fun w z t => funext fun r => by
    rw [← x.beam_coord a, ← x.beam_coord a, t.eq le_rfl])

lemma tray_to_beam (x : D.Draw a.slots) (d) :
    tap (x.beam a) d ≤ tray x.box d :=
  Test.exact_le.mpr (fun w z t => funext fun r =>
    a.coords.injective (funext fun i => by
      rw [x.beam_coord,x.beam_coord]; exact congrFun (t.eq (in_tray (x.mem i) d)) r))

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
