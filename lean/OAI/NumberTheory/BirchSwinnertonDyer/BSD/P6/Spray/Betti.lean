module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Etch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Load

/-!
# Betti class of a Scint class

Read any representative on its canopy via Čech-to-Betti comparison.
Agreement on refinements ensures well-definedness.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Plate

noncomputable opaque readout : Readout := Classical.choice exists_readout

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
open Filter Sing

variable {a b : P.net A} {x y : X.B B.emb A}
variable {τ : GalAbs k →* A} {A' : Type} [CommRing A']
variable {c d : Scint B X A}

namespace Canopy

@[expose] def read (P : Canopy B X) (A : Type) [CommRing A] :
    (P.net A).H.Hom (X.B B.emb A) :=
  readout.read P.full A

structure Reads (P : Canopy B X) (a : P.net A) (x : X.B B.emb A) : Prop where
  cycle : (P.net A).Cycle a
  eq : P.read A ((P.net A).cl a cycle) = x

namespace Reads

lemma mk_cycle (ha : (P.net A).Cycle a) :
    P.Reads a (P.read A ((P.net A).cl a ha)) := ⟨ha, rfl⟩

lemma exists_of_cycle (ha : (P.net A).Cycle a) : ∃ x, P.Reads a x := ⟨_, mk_cycle ha⟩

lemma unique (h : P.Reads a x) (k : P.Reads a y) : x = y := h.eq.symm.trans k.eq

lemma deg {i : ℤ} (h : P.Reads a x) (ha : (P.net A).Deg i a) :
    (X.B B.emb A).Deg i x := by
  rw [← h.eq]; exact (P.read A).graded (ha.cl _)

lemma zero : P.Reads (0 : P.net A) 0 :=
  ⟨DG.cycle_zero _, by rw [DG.cl_zero, map_zero]⟩

lemma diff (a : P.net A) : P.Reads ((P.net A).d a) 0 :=
  ⟨DG.cycle_d .., by rw [DG.cl_d, map_zero]⟩

lemma add (h : P.Reads a x) (k : P.Reads b y) : P.Reads (a + b) (x + y) :=
  ⟨h.cycle.add k.cycle, by rw [DG.cl_add h.cycle k.cycle, map_add, h.eq, k.eq]⟩

lemma neg (h : P.Reads a x) : P.Reads (-a) (-x) :=
  ⟨h.cycle.neg, by rw [DG.cl_neg h.cycle, map_neg, h.eq]⟩

lemma sub (h : P.Reads a x) (k : P.Reads b y) : P.Reads (a - b) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma smul (h : P.Reads a x) (r : A) : P.Reads (r • a) (r • x) :=
  ⟨h.cycle.smul _, by
    rw [DG.cl_smul h.cycle]
    conv_rhs => rw [← h.eq]
    exact readout.linear _ A _ _⟩

lemma zsmul (h : P.Reads a x) (i : ℤ) : P.Reads (i • a) (i • x) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul i

lemma sum {I : Type*} (s : Finset I) {a : I → P.net A} {x : I → X.B B.emb A}
    (h : ∀ i, P.Reads (a i) (x i)) : P.Reads (∑ i ∈ s, a i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (P := P) (A := A))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

lemma cup (h : P.Reads a x) (k : P.Reads b y) :
    P.Reads (P.cup A a b) (bCup _ A x y) :=
  ⟨(P.cup A).cycle h.cycle k.cycle, by
    rw [← DG.Pair.H_cl _ _ h.cycle _ k.cycle]
    conv_rhs => rw [← h.eq, ← k.eq]
    exact readout.cup _ _ _ _⟩

lemma coeff (h : P.Reads a x) (φ : A →+* A') :
    P.Reads (Net.coeff P.map φ a) (bCoeff _ φ.toAddMonoidHom x) :=
  ⟨(Net.coeff _ φ).cycle h.cycle, by
    rw [← DG.Hom.H_cl _ _ h.cycle]
    conv_rhs => rw [← h.eq]
    exact readout.coeff ..⟩

lemma pull {a : Q.net A} {x} (h : Q.Reads a x) (u : P.Lift Q f) :
    P.Reads (u.pull A a) (f.B B.emb A x) :=
  ⟨(u.pull A).cycle h.cycle, by
    rw [← DG.Hom.H_cl _ _ h.cycle]
    conv_rhs => rw [← h.eq]
    exact readout.pull ..⟩

lemma refine {P' : Canopy B X} (h : P.Reads a x) (u : P'.To P) : P'.Reads (u.pull A a) x := by
  have t := h.pull u
  rw [QP.Hom.B_id] at t
  exact t

lemma tr {a : (Q.base f).net A} (h : (Q.base f).Reads a x) (hf : f.IsEtCover) :
    Q.Reads (Q.trace hf A a) ((hf.top B.emb).bTransfer A x) :=
  ⟨(Q.trace hf A).cycle h.cycle, by
    rw [← DG.Hom.H_cl _ _ h.cycle]
    conv_rhs => rw [← h.eq]
    exact readout.traceNet ..⟩

lemma bc (s : C.Step k) {P : Canopy s.src X} {a : P.net A} {x} (h : P.Reads a x) :
    (P.bc s).Reads a x :=
  ⟨h.cycle, h.eq⟩

lemma act [Finite A] (h : P.Reads a x) (g) :
    P.Reads (P.act A g a) (B.act X A g x) :=
  ⟨(P.act A g).cycle h.cycle, by
    rw [← DG.Hom.H_cl _ _ h.cycle]
    conv_rhs => rw [← h.eq]
    exact readout.action ..⟩

lemma at_zero (h : P.Reads a x) (ha : (P.net A).Deg 0 a) (u : Tuple P.map 0) :
    bAtPt u.x x = Net.val a 0 u := by
  rw [← h.eq]
  exact readout.at_zero P.full A _ _ ha u

lemma at_loop (h : P.Reads a x) (ha : (P.net A).Deg 1 a)
    {y z : B.pt P.Y} {p : B.pt X} (γ : PathQ y z) (hy : P.map y = p) (hz : P.map z = p) :
    evalLoop ((γ.push P.continuous).cast hy.symm hz.symm) x =
    -Net.val a 1 (.pair y z (hy.trans hz.symm)) := by
  rw [← h.eq]
  exact readout.at_loop P.full A _ _ ha γ hy hz

lemma eq_of_fuse (h : P.Reads a x) (k : P.Reads b y) (e : P.Fuse τ a b) :
    x = y := by
  obtain ⟨d, _, e⟩ := e
  exact sub_eq_zero.mp ((h.sub k).unique (e ▸ diff d))

lemma eq_of_agree {P' : Canopy B X} {b} (h : P.Reads a x) (k : P'.Reads b y)
    (e : P.Agree P' τ a b) : x = y := by
  obtain ⟨S, u, v, e⟩ := e.some
  exact (h.refine u).eq_of_fuse (k.refine v) e

end Reads
end Canopy

namespace Scint

private theorem exists_betti (c : Scint B X A) :
    ∃ x, ∀ P a, c.Mark P a → P.Reads a x := by
  obtain ⟨P, a, ha⟩ := c.exists_mark
  obtain ⟨x, h⟩ := Canopy.Reads.exists_of_cycle ha.cycle
  refine ⟨x, fun P' b hb => ?_⟩
  obtain ⟨y, k⟩ := Canopy.Reads.exists_of_cycle hb.cycle
  rwa [h.eq_of_agree k (ha.agree hb)]

/-- Betti class. Read through any marked representative. -/
def betti (c : Scint B X A) : X.B B.emb A :=
  c.exists_betti.choose

lemma Mark.reads (ha : c.Mark P a) : P.Reads a c.betti :=
  c.exists_betti.choose_spec P a ha

lemma Mark.fixed_cochain (ha : c.Mark P a) (g) :
    c.tw g • P.act A g a = a := ha.respects.fixed g

lemma Ink.betti_at {u : B.pt X → A} (h : c.Ink u) (x) :
    bAtPt x c.betti = u x := by
  have t := h.mark (.bare ..)
  have h := t.reads.at_zero (t.deg.cast (by rw [h.deg]; rfl)) (.pt _ x)
  rw [Net.val_dye] at h
  exact h

lemma Etch.betti_loop {Y : QP k} {p : Y ⟶ X} {w : Nibble B p A}
    (h : c.Etch w)
    {y z : B.pt Y} {x : B.pt X} (γ : PathQ y z) (hy : B.map p y = x) (hz : B.map p z = x) :
    evalLoop ((γ.push (p.hom.continuous_app _)).cast hy.symm hz.symm) c.betti =
    -w.val y z (hy.trans hz.symm) := by
  have t := h.mark
  refine (t.reads.at_loop (t.deg.cast (by rw [h.deg]; rfl)) γ hy hz).trans ?_
  rw [Nibble.val_stroke, Nibble.atTuple_pair]

variable (c d)

lemma deg_betti : (X.B B.emb A).Deg c.deg c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact h.reads.deg h.deg

lemma fixed_betti [Finite A] (g) :
    c.tw g • B.act X A g c.betti = c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  have t := (h.reads.act g).smul (c.tw g)
  rw [h.fixed_cochain] at t
  exact t.unique h.reads

lemma betti_one : (1 : Scint B X A).betti = bOne _ A :=
  bAtPt_ext (deg_betti 1) (deg_bOne ..) (fun x => (ink_one.betti_at x).trans (bAtPt_bOne ..).symm)

lemma betti_mul : (c * d).betti = bCup _ A c.betti d.betti := by
  obtain ⟨_, _, _, h, k⟩ := c.together d
  exact (h.mul k).reads.unique (h.reads.cup k.reads)

lemma betti_smul (r : A) : (r • c).betti = r • c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact (h.smul r).reads.unique (h.reads.smul r)

lemma betti_neg : (-c).betti = -c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact h.neg.reads.unique h.reads.neg

lemma betti_iscale (i : ℤ) : (iscale i c).betti = i • c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact (h.iscale i).reads.unique (h.reads.zsmul i)

lemma betti_coeff (φ : A →+* A') :
    (c.coeff φ).betti = bCoeff _ φ.toAddMonoidHom c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact (h.coeff φ).reads.unique (h.reads.coeff φ)

lemma betti_pull (c : Scint B X' A) (f : X ⟶ X') :
    (c.pull f).betti = f.B B.emb A c.betti := by
  obtain ⟨Q, _, h⟩ := c.exists_mark
  exact (h.pull (Q.up f)).reads.unique (h.reads.pull _)

lemma betti_tr (hf : f.IsEtCover) :
    (c.tr hf).betti = (hf.top B.emb).bTransfer A c.betti := by
  obtain ⟨_, _, h⟩ := (c.eventually_base hf).exists
  exact (h.tr hf).reads.unique (h.reads.tr hf)

lemma betti_bc (s : C.Step k) (c : Scint s.src X A) :
    (c.bc s).betti = c.betti := by
  obtain ⟨_, _, h⟩ := c.exists_mark
  exact (h.bc s).reads.unique (h.reads.bc s)

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
