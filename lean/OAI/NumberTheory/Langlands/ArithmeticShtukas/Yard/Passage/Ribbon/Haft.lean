module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Yarn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pad

/-!
# Ribbons for pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

lemma Lines.add {a : q.Ribbon X X'} {b : q.Ribbon Y Y'} {f f' g g'}
    (p : a.Lines b f f') (r : a.Lines b g g') :
    a.Lines b (f+g) (f'+g') := by
  unfold Lines
  rw [AF.map_add,Mor.add_seq,p,r,Mor.seq_add]

lemma Lines.sub {a : q.Ribbon X X'} {b : q.Ribbon Y Y'} {f f' g g'}
    (p : a.Lines b f f') (r : a.Lines b g g') :
    a.Lines b (f-g) (f'-g') := by
  have t : a.Lines b ((f-g)+g) ((f'-g')+g') := by simpa
  unfold Lines at t
  rw [AF.map_add,Mor.add_seq,Mor.seq_add,r] at t
  exact add_right_cancel t

open Vista

structure Holds (p : Pad X Y) (p' : Pad X' Y') : Prop where
  pad : a.Lines a p.pad p'.pad
  read : a.Lines b p.read p'.read

lemma holds_split {π π' σ σ' i i' ρ ρ'}
    (p : a.Lines c π π') (s : c.Lines a σ σ')
    (u : b.Lines c i i') (r : c.Lines b ρ ρ') :
    a.Holds b (splitPad π i σ ρ) (splitPad π' i' σ' ρ') where
  pad := a.lines_id.add ((((p.seq (r.seq u)).sub p)).seq s)
  read := p.seq r


open Pad
variable {ι : Type*} [Fintype ι] {V W : ι → q.N} {V' W' : ι → q.N'}
variable (A : BiproData V) (A' : BiproData V') (v : ∀ i, q.Ribbon (V i) (V' i))
variable (B : BiproData W) (B' : BiproData W') (w : ∀ i, q.Ribbon (W i) (W' i))

lemma lines_diagonal {f : ∀ i, Mor (V i) (W i)} {f' : ∀ i, Mor (V' i) (W' i)}
    (h : ∀ i, (v i).Lines (w i) (f i) (f' i)) :
    (yarn A A' v).Lines (yarn B B' w) (diagonal A B f) (diagonal A' B' f') := by
  apply B'.ext_in
  intro i
  have e := lines_proj B B' w i
  rw [Mor.seq_assoc, ← e, ← Mor.seq_assoc, ← AF.map_seq, diagonal_proj,
    Mor.seq_assoc, diagonal_proj]
  exact (lines_proj A A' v i).seq (h i)

lemma holds_stack {p : ∀ i, Pad (V i) (W i)} {p' : ∀ i, Pad (V' i) (W' i)}
    (h : ∀ i, (v i).Holds (w i) (p i) (p' i)) :
    (yarn A A' v).Holds (yarn B B' w) (stack A B p) (stack A' B' p') where
  pad := lines_diagonal A A' v A A' v (fun i => (h i).pad)
  read := lines_diagonal A A' v B B' w (fun i => (h i).read)

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
