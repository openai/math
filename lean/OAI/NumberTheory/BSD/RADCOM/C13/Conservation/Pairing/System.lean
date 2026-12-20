module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Potential
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Compare
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh

/-!
# Potential with tests

Follows tensoriality argument in `OAI.NumberTheory.BSD.RADCOM.C06.Euler.System`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace Flag

open Eul Sheet OAI.NumberTheory.HeckeWeil.AR
variable {T : Tower} {W : Coh}

def sys (A : Flag T W) (Y : Tests T W.N) (u : Finset ℕ) : PSys :=
  fun S => (A.prod (Y.c S)).potential u

variable {Y : Tests T W.N} {m u : Finset ℕ} {S : Finset Edge} {x y : HMat ℕ}
variable {A B C : Flag T W}

theorem Match.eval (k : Match A B) (r : B.Reads m u)
    (hx : x ∈ A.dom) (hc : clip u x ∈ A.dom) :
    B.potential u x = A.deg x - A.deg (clip u x) := by
  rw [r.eval (k.dom.subset hx), k.deg hx, k.deg hc]

variable [W.Metric] [W.Linear KB] [W.TensorCompat]

theorem test_sound (h : Y.Good) (hs : Batch S) : (Y.c S).Sound W.Bundle :=
  (h.valid_c.fine hs).sound (fun _ _ => (Y.neutral ..).bundle)

variable [W.Strict] [T.Laws]

namespace Good

variable (a : A.Good) (g : Gleam A.F m u) (h : Y.Good)

theorem product_test [Pen.Laws] (a : A.Good) (h : Y.Good)
    (hs : Fresh A.supp S) : (A.prod (Y.c S)).Product A (Y.c S) :=
  a.product (test_sound h hs.batch) (h.valid_c.supp hs.batch ▸ hs.disjoint)


theorem rank_test [Pen.Laws] (a : A.Good) (h : Y.Good)
    (hs : Fresh A.supp S) (hx : x ∈ (A.prod (Y.c S)).dom) :
    A.sub.extSys Y.g Ob.rk S x = len ((A.prod (Y.c S)).X x) := by
  have t := h.tuned_g
  have p := a.product_test h hs
  have k := (t.ready a.sub hs).product
  have f := t.prod_fine a.sub hs
  obtain ⟨hx',e⟩ := a.prod_rank p.right p.disjoint k f hx
  exact (f.ex.ep_rank hx').trans e

variable [ExpansionService] [EnergyService]

include a g h

theorem split {m'} (hs : Batch S)
    (p : C.Product A (Y.c S)) (k : Match C B) (b : B.Reads m' u)
    (hx : x.On A.supp) (hy : y.On (footprint S)) :
    B.potential u (x+y) = A.potential u x * Y.J S y := by
  have r := a.reads g
  refine a.sound.cone.split p.right.cone b.shell.pins.ink r.shell.pins.ink
    (h.test.shell hs.fresh).pins.ink ?_ x y hx (h.valid_c.supp hs ▸ hy)
  intro x y hx hy
  have hd := p.disjoint.symm
  rw [g.supp] at hd
  have ec := clip_eq (p.right.width hy).on (hd.mono_right Finset.subset_union_right)
  rw [k.eval b (p.mem hx hy),clip_add,ec,p.deg hx hy,p.deg (g.clip_mem hx) hy,
    (Y.neutral ..).eq,h.r_c hs hy,r.eval hx]
  · ring
  · rw [clip_add,ec]; exact p.mem (g.clip_mem hx) hy


variable [Pen.Laws]

theorem reads_test (hs : Fresh A.supp S) :
    (A.prod (Y.c S)).Reads (m ∪ (Y.c S).supp) u :=
  let p := a.product_test h hs
  p.both.reads (g.left p.toProduct p.left.sound p.right)

theorem shell (hs : Fresh A.supp S) :
    (A.sys Y u S).Shell (A.supp ∪ footprint S) := by
  rw [← h.valid_c.supp hs.batch]
  change Poly.Shell _ (A.F.supp ∪ _)
  rw [← (a.product_test h hs).supp]
  exact (a.reads_test g h hs).shell

theorem empty : A.sys Y u ∅ = A.potential u := by
  have he := Fresh.empty A.supp
  have hp := (a.shell g h he).pins
  simp only [footprint_empty, Finset.union_empty] at hp
  refine a.sound.cone.ext hp (a.reads g).shell.pins fun x hx => ?_
  simpa [h.test.emp,sys] using a.split g h he.batch (a.product_test h he)
    ⟨rfl,fun _ _ => rfl⟩ (a.reads_test g h he)
    (a.sound.width hx).on (HMat.on_zero _)


theorem tensorial : Tensorial Y.J A.supp (A.sys Y u) where
  shell := a.shell g h
  split {S U _ _} hs hu hx hy := by
    have p := a.product_test h hs
    have supp : (A.prod (Y.c S)).supp = A.supp ∪ footprint S :=
      p.supp.trans (by rw [h.valid_c.supp hs.batch])
    have l := p.both.product_test h (supp ▸ hu)
    have r := a.product_test h (hs.append hu)
    have k := l.assoc_match p r (h.valid_c.product hs.batch hu.batch
      (hu.disjoint.mono_left Finset.subset_union_right))
    exact p.both.split (g.left p.toProduct a.sound p.right) h hu.batch l k
      (a.reads_test g h (hs.append hu)) (supp ▸ hx) hy

end Good
end Flag
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
