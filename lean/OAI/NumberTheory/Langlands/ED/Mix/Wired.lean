module

public import OAI.NumberTheory.Langlands.ED.Mix.Transmit
public import OAI.NumberTheory.Langlands.ED.Mix.Pipe
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Transmitting matrices

Wire object P is replaced by its copies and then mapped through an additive
functor to implement a biproduct by a single wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections
open scoped Ac

variable {W C : Ac} {P : W} {I J : Type} [Fintype I] [Fintype J]

abbrev coil (I : Type) [Finite I] (P : W) := bipro (fun _ : I => P)
abbrev readWire (P : W) (i : I) := bipro.proj (fun _ => P) i
abbrev writeWire (P : W) (i : I) := bipro.incl (fun _ => P) i

def pack (I : Type) [Finite I] (A : AF W C) {X : C} (x : IsoA (A P) X) :
    IsoA (A (coil I P)) (coil I X) :=
  (A.biproIso _).trans (bipro.iso fun _ => x)

theorem pack_read (A : AF W C) {X : C} (x : IsoA (A P) X) (i : I) :
    (pack I A x).hom ≫ₐ readWire X i = A.map (readWire P i) ≫ₐ x.hom := by
  simp [pack, readWire]

theorem pack_write (A : AF W C) {X : C} (x : IsoA (A P) X) (i : I) :
    A.map (writeWire P i) ≫ₐ (pack I A x).hom = x.hom ≫ₐ writeWire X i := by
  simp [pack, writeWire]

variable [Abel C]

def wireMatrix (A B : AF W C) (r : I → J → RelA (A P) (B P)) :
    RelA (A (coil J P)) (B (coil I P)) :=
  ∑ i, ∑ j,
    (A.map (readWire P j)).asRel ≫ᵣ r i j ≫ᵣ (B.map (writeWire P i)).asRel

def wireDiag (I : Type) [Fintype I] (A : AF W C) (p : RelA (A P) (A P)) :
    RelA (A (coil I P)) (A (coil I P)) :=
  ∑ i, (A.map (readWire P i)).asRel ≫ᵣ p ≫ᵣ (A.map (writeWire P i)).asRel

variable {R : Arith}

structure Port (F : AF C R.G) (A : AF W C) (P : W) (X : R.B) where
  C' : AF W R.B
  edge : AI (A.seq F) (C'.seq R.gen)
  exit : IsoA (C' P) X

namespace Port

variable {F : AF C R.G} {A B : AF W C} {X Y : R.B} (p : Port F A P X)

def iso : IsoA (F (A P)) (R.gen X) :=
  (p.edge.app P).trans (R.gen.iso p.exit)

def many (I : Type) [Finite I] : IsoA (F (A (coil I P))) (R.gen (coil I X)) :=
  (p.edge.app _).trans (R.gen.iso (pack I p.C' p.exit))

theorem step {U V : W} {X' Y' : R.B} {x : IsoA (p.C' U) X'} {y : IsoA (p.C' V) Y'}
    {f : Mor U V} {g : Mor X' Y'} (e : p.C'.map f ≫ₐ y.hom = x.hom ≫ₐ g) :
    Sends F ((p.edge.app _).trans (R.gen.iso x)) ((p.edge.app _).trans (R.gen.iso y))
      (A.map f).asRel (R.gen.map g).asRel := by
  have nat : F.map (A.map f) ≫ₐ (p.edge.app V).hom =
      (p.edge.app U).hom ≫ₐ R.gen.map (p.C'.map f) := p.edge.natural f
  apply Sends.graph
  simp only [IsoA.trans_hom, AF.iso_hom]
  rw [← Mor.seq_assoc, nat, Mor.seq_assoc, ← AF.map_seq, e, AF.map_seq, Mor.seq_assoc]

theorem read (i : I) : Sends F (p.many I) p.iso (A.map (readWire P i)).asRel
    (R.gen.map (readWire X i)).asRel :=
  p.step (pack_read _ _ _).symm

theorem write (i : I) : Sends F p.iso (p.many I) (A.map (writeWire P i)).asRel
    (R.gen.map (writeWire X i)).asRel :=
  p.step (pack_write _ _ _)

variable (q : Port F B P Y) (hf : F.Exact)
include hf

theorem diag {r : RelA (A P) (A P)} {s : Probe X} (h : Sends F p.iso p.iso r s) :
    Sends F (p.many I) (p.many I) (wireDiag I A r) (relDiag I X s) :=
  Sends.sum hf fun i => (p.read i).seq hf (h.seq hf (p.write i))

theorem matrix {r : I → J → RelA (A P) (B P)} {s : I → J → RelA (R.gen X) (R.gen Y)}
    (h : ∀ i j, Sends F p.iso q.iso (r i j) (s i j)) :
    Sends F (p.many J) (q.many I) (wireMatrix A B r) (relMatrix X Y s) :=
  Sends.sum hf fun i => Sends.sum hf fun j => (p.read j).seq hf ((h i j).seq hf (q.write i))

end Port
end OAI.NumberTheory.Langlands.ED.Mix
