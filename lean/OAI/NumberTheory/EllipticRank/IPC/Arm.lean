module

public import OAI.NumberTheory.EllipticRank.IPC.Tab
public import OAI.NumberTheory.EllipticRank.IPC.Peel
public import OAI.NumberTheory.EllipticRank.IPC.Reverse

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

def serial : P.W.Slot → ℕ
  | .key t => t.stamp.id
  | .aux _ => 0

def Stage.serial (T : D.Stage) := T.box.sup (fun x => Expedition.serial x.slot) + 1

lemma newer {T : D.Stage} {x} (m : x ∈ T.box) : serial x.slot < T.serial :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun x => serial x.slot) m)

variable {K I : Shape P.g}

def purse (K I : Shape P.g) := P.s.G * P.s.fee (K.prod I).vol

lemma purse_nn : 0 ≤ purse (P := P) K I := by
  unfold purse; pay [(K.prod I).vol_nonneg]

/-- An armed split execution. -/
structure Arm (D : Expedition E P) (a : Bundle P.W (K.prod I)) where
  serial : ℕ
  x : D.Draw a.slots
  f : E.Seat D.machine.fuel
  p : E.Seat (D.machine.dummy I)

namespace Arm

variable {a : Bundle P.W (K.prod I)} (A : D.Arm a)

def stamp : P.Stamp where
  id := A.serial
  hero := true
  source := none
  rate := wr a
  err := we a + purse (P := P) K I
  nn := add_nonneg (we_nn _) purse_nn

def port : P.Port := ⟨K.prod I, A.stamp⟩

def src := A.x.beam a
def img := right A.src
def y := D.machine.T A.f I A.img
def z := D.machine.T A.f I A.p.sym
def out := zip (left A.src) A.y

def head : D.Tag (.key A.port) := ⟨A.out,D.y,0⟩

def m (D : Expedition E P) := D.machine.delay * (-1)

def cut : D.Cut where
  take := A.x.box
  give := {A.head.ticket}
  prop := {A.f.root, A.p.root}
  freeze := tap A.img + tap A.f.sym (m D) + tap A.p.sym 1 + tap A.z 1

@[simp] lemma tray_give (d) : tray A.cut.give d = tap A.out d := tray_singleton _ _

variable (T : D.Stage)

/-- Additional terms in prices versus reading the image alone. -/
def dues (D : Expedition E P) (I : Shape P.g) := m D * E.rate D.machine.fuel + 2 * I.vol

def deck := T.foot + tap A.f.sym + tap A.p.sym

def spark := T.τ.H T.foot A.img

structure Loaded : Prop where
  R : D.Ready
  g : T.Sound
  sub : A.x.box ⊆ T.box
  fresh : ∀ x ∈ T.box, x.slot ≠ .key A.port
  dis : Disjoint T.τ.roots A.cut.prop
  ne : A.f.root ≠ A.p.root
  size : (K.prod I).vol ≤ P.s.H/4

namespace Loaded

variable {A T}

lemma load (R : D.Ready) (g : T.Sound) (x : D.Draw a.slots) (u : x.box ⊆ T.box)
    (s : (K.prod I).vol ≤ P.s.H/4) :
    ∃ A : D.Arm a, A.Loaded T ∧ A.x = x := by
  obtain ⟨f,j⟩ := Seat.exists_fresh D.machine.fuel T.τ.roots
  obtain ⟨p,k⟩ := Seat.exists_fresh (D.machine.dummy I) (insert f.root T.τ.roots)
  rw [Finset.mem_insert,not_or] at k

  refine ⟨⟨T.serial,x,f,p⟩,⟨R,g,u,?_,by simp [cut,j,k.2],Ne.symm k.1,s⟩,rfl⟩
  exact fun _ n e => (newer n).ne (congrArg Expedition.serial e)

variable (h : A.Loaded T)
include h

lemma type_src : D.machine.Typed _ A.src := A.x.typed_beam a h.R h.g.toSafe h.sub
lemma type_img : D.machine.Typed _ A.img := typed_right h.R h.type_src
lemma type_p : D.machine.Typed I A.p.sym := h.R.works.dummy_typed I _
lemma type_y : D.machine.Typed I A.y := h.R.works.translate _ _ _ h.type_img
lemma type_out : D.machine.Typed _ A.out := h.R.typed_zip (typed_left h.R h.type_src) h.type_y

lemma live_y (τ : E.Trace) : τ.Live (tap A.img + tap A.f.sym) A.y :=
  h.R.works.known _ _ _ h.type_img _
lemma live_z (τ : E.Trace) : τ.Live (tap A.p.sym + tap A.f.sym) A.z :=
  h.R.works.known _ _ _ h.type_p _

lemma props : rootsTest A.cut.prop 0 = tap A.f.root.sym + tap A.p.root.sym := by
  simp only [cut]
  rw [rootsTest_insert (by simpa using h.ne),rootsTest_singleton]

lemma feasible : A.cut.Feasible T where
  take := h.sub
  sep := by
    intro x k _ l
    cases Finset.mem_singleton.mp l
    exact h.fresh x k
  owned := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact Port.not_native_of_source (t := A.port) rfl
  typed := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact h.type_out

  sites := by
    rw [show sites A.cut.give = _ from sites_singleton A.head.ticket,Finset.singleton_subset_iff]
    exact A.cut.roots T h.g.y
  dis := h.dis
  ht := by simp [cut,h.ne,h.R.works.fuel_ht,h.R.works.dummy_ht]
  out := by
    rw [h.props,tray_give]
    suffices k : (A.cut.foyer T).Knows (A.cut.freeze + tap A.out)
        (tap A.src + (tap A.f.sym + tap A.p.sym)) from
      k.up (add_le_add (A.x.tray_to_beam a 0)
        (add_le_add (A.f.from_root _) (A.p.from_root _)))
    let B := tap A.src + (tap A.f.sym + tap A.p.sym)
    have s : (A.cut.foyer T).Live B A.src := .le Test.fst_le
    have l : (A.cut.foyer T).Live B A.f.sym := .le (by unfold B; skim)
    have r : (A.cut.foyer T).Live B A.p.sym := .le (by unfold B; skim)
    exact .add
      (.add (.add (.add (live_right s) (Live.tap l _)) (Live.tap r _))
        (Live.tap ((h.live_z _).trans (.add r l)) _))
      (live_zip (live_left s) ((h.live_y _).trans (.add (live_right s) l)))
  recover := by
    rw [h.props,tray_give]
    apply Knows.blind
    simp only [cut,Test.add_stamp,tap,Test.exact_stamp,tray_stamp]
    exact Test.both ((A.x.beam_to_tray a 0).trans (tap_zip
        (of_zip_left A.y Test.snd_le) (by change tap A.img ≤ _; skim)))
      (Test.both ((A.f.to_root _).trans (by skim)) ((A.p.to_root _).trans (by skim)))

lemma stable (π : E.Perm)
    (fix : ∀ x ∈ A.cut.take, x.sig ∘ π.act = x.sig)
    (e : Set.EqOn π.root id A.cut.prop) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
     (∀ x ∈ A.cut.give, x.sig ∘ π.act = x.sig) := by
  have f := A.f.perm_of_root π A.f (e (by simp [cut]))
  have fs : A.f.sym ∘ π.act = A.f.sym := congrArg Seat.sym f
  have ps : A.p.sym ∘ π.act = A.p.sym :=
    congrArg Seat.sym (A.p.perm_of_root π A.p (e (by simp [cut])))
  have s : A.src ∘ π.act = A.src :=
    Draw.read_pull (c := a.ctx) (fun i => fix _ (A.x.mem i))
  have i : A.img ∘ π.act = A.img := congrArg right s
  have j : A.y ∘ π.act = A.y := by rw [y,← h.R.works.symmetry π _ _ _ h.type_img,f,i]
  have k : A.z ∘ π.act = A.z := by rw [z,← h.R.works.symmetry π _ _ _ h.type_p,f,ps]
  constructor
  · simp [cut,tap,i,fs,ps,k]
  intro x m
  cases Finset.mem_singleton.mp m
  change zip (left (A.src ∘ π.act)) (A.y ∘ π.act) = _
  rw [s,j]; rfl

lemma reload {U} (g : U.Sound) (f : A.cut.Feasible U) : A.Loaded U where
  R := h.R
  g := g
  sub := f.take
  dis := f.dis
  ne := h.ne
  size := h.size
  fresh _ n := f.sep _ n A.head.ticket (Finset.mem_singleton_self _)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
