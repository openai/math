module

public import OAI.NumberTheory.EllipticRank.IPC.Value
public import OAI.NumberTheory.EllipticRank.IPC.TestCast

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

namespace Draw

variable {l : P.Lot} (c : Ctx P.W.Sym) {S : D.Stage}

/-- Joint slot signal in context coordinates. -/
def read (x : D.Draw c.toSlotList) : E.Ω → c.Ω :=
  fun w => c.symbols.symm (fun i => x.sig i w)

@[simp] lemma sym_read (x : D.Draw c.toSlotList) (i) :
    c.sym i ∘ x.read c = x.sig i := by ext; simp [read,Ctx.sym]

lemma read_eq (x : D.Draw c.toSlotList) (f : E.Ω → c.Ω)
    (h : ∀ i, c.sym i ∘ f = x.sig i) : x.read c = f :=
  funext fun _ => c.symbols.injective (funext fun i =>
    congrFun ((x.sym_read c i).trans (h i).symm) _)

lemma live (x : D.Draw c.toSlotList) (a : x.box ⊆ S.box) : S.τ.Live S.foot (x.read c) :=
  Live.map (Live.pi (f := fun w i => x.sig i w)
    (fun i => .le (S.in_foot (a (x.mem i))))) c.symbols.symm

lemma sends {x y : D.Draw c.toSlotList} {π} (t : S.Sends x y π) :
    x.read c ∘ π.act = y.read c :=
  (y.read_eq c _ (fun i => by rw [← Function.comp_assoc, sym_read, t.sig])).symm

def starts (x : D.Draw l) (s : l.I → ℝ) := ∑ i, tap (x.sig i) (s i)

lemma starts_const (x : D.Draw l) (t) : x.starts (fun _ => t) = tray x.box t :=
  (x.tray_box _).symm

@[simp] lemma starts_zero (x : D.Draw l) : x.starts 0 = tray x.box := x.starts_const _

@[simp] lemma starts_stamp (x : D.Draw l) (s t) :
    (x.starts s).stamp t = tray x.box t := by simp [starts,tray_box]

/-- Block, on the tickets of this draw. -/
def film {Q : Flow.Ports} (A : Block P.W.Sym Q) (x : D.Draw A.slots) : Test Q E.Ω :=
  (A.c.reveals A.s + A.t).pull (x.read A.c)

/-- Block in the arena mode. -/
def showAt (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  D.test v (x.film A)

lemma show_pull (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :
    x.showAt v A = (D.test v (A.c.reveals A.s + A.t)).pull (x.read A.c) :=
  test_pull ..

lemma show_starts (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :
    x.showAt v A = widen (x.starts A.s) + (D.test v A.t).pull (x.read A.c) := by
  rw [show_pull,test_add,Test.add_pull,Ctx.reveals,test_sum,Test.sum_pull,starts,map_sum]
  simp [test_exact]
  rfl

lemma film_cold (A : Cold P) (x : D.Draw A.slots) :
    x.film A = x.starts A.s + A.t.pull (x.read A.c) := by
  simp [film,starts,Ctx.reveals]
  rfl

end Draw

namespace Stage

variable (S : D.Stage)

def watch (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  widen (S.base x.box) + x.showAt v A

def price (v) (A : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots) :=
  S.τ.q (D.mode v) (S.watch v A x)

def block (A : Cold P) (x : D.Draw A.slots) : Exact E.Ω :=
  S.base x.box + x.film A

lemma watch_cold (A : Cold P) (x : D.Draw A.slots) :
    S.watch none A x = S.block A x := by
  rw [watch,block]
  exact congrArg (· + x.film A) (by show (widen _ : Exact E.Ω) = _; simp)

variable {S} (v : Option P.K.V) (A : Block P.W.Sym (P.K.ports v)) {l : P.Lot}

lemma opened {x : D.Draw l} (a : x.box ⊆ S.box) (s) :
    (S.base x.box + x.starts s).stamp 0 = S.foot := by
  rw [Test.add_stamp,base_stamp,Draw.starts_stamp,S.restore a]

lemma Safe.start_good (g : S.Safe) {x : D.Draw l} (a : x.box ⊆ S.box) (s) :
    S.τ.Good (S.base x.box + x.starts s) :=
  g.good.transfer (.blind (by rw [opened a,foot_stamp])) (.blind (by rw [opened a,foot_stamp]))

lemma Safe.watch_valid (g : S.Safe) {x : D.Draw A.slots} (a : x.box ⊆ S.box) :
    S.τ.Valid (D.mode v) (S.watch v A x) := by
  rw [watch,Draw.show_starts, ← add_assoc, ← map_add]

  exact (g.start_good a _).valid_pull
    ((x.live A.c a).trans (.blind (by rw [opened a,foot_stamp]))) _

lemma Safe.block_good (g : S.Safe) (A : Cold P) {x : D.Draw A.slots} (a : x.box ⊆ S.box) :
    S.τ.Good (S.block A x) := by
  rw [block,Draw.film_cold, ← add_assoc]
  exact (g.start_good a _).add ((Live.pull (x.live A.c a) _).trans
    (.blind (by rw [opened a,foot_stamp])))

lemma coherent_price (R : D.Ready) :
    Coherent (fun S : D.Stage => S.price v A) where
  stable {S T} g o x a := by
    have U := g.watch_valid v A a
    have W := (g.opens R o).watch_valid v A (a.trans o.sub)
    obtain ⟨c,h,rfl⟩ := o
    have d := g.dis h
    have e : (S.plus c).watch v A x = S.watch v A x + widen (tray c) := by
      rw [watch, base_shift S d (d.mono_left a),map_add, add_right_comm, watch]
    unfold price
    rw [e] at W ⊢
    exact h.q R U ((Test.widen_mono (S.y_base _)).trans Test.fst_le) W
  equal {S} _ x y a b π t := by
    have h := S.τ.q_perm π (S.watch v A x)
    rw [t.τ, watch, Test.add_pull, Draw.show_pull, Test.pull_pull, Draw.sends _ t] at h

    rw [Test.widen_pull,t.base a b, ← Draw.show_pull, ← Draw.show_pull] at h
    exact h.symm

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
