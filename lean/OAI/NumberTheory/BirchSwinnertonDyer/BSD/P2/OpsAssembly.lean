module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Teich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops

universe u v

def Assembly {K : Type} [Fintype K] (pens : K → Pencil) (table : PairTable) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I],
    ∃ (P : Presentation (Coord I K)) (t : Teich P pens),
      t.toArithmetic.Rigid.{u,v} table ∧
      ∃ Q : Probe.{0}, Q.Saturated ∧ Nonempty (Spectrum.Output P Q)

open Pole

def pairTop (x : ℝ) : Pole × Pole := (x • H, x • H)

variable {x : ℝ}

def PairLeaf.poles : PairLeaf x → Pole × Pole
  | (false,p) => (p, x • H)
  | (true,p) => (x • H, p)

lemma PairLeaf.le_top (l : PairLeaf x) : l.poles ≤ pairTop x := by
  rcases l with ⟨_ | _,p,hp⟩
  · exact ⟨hp,le_rfl⟩
  · exact ⟨le_rfl,hp⟩


end BSD.P2.Ops

namespace BSD.P2.PairSheet

open CategoryTheory SharedCat Ops

variable {C : Type*} [Category* C] [Abelian C] (S : PairSheet C)

def cell {x} (l : PairLeaf x) :=
  S.cut l.le_top

def pairTable [Length C] : PairTable :=
  fun _ t => size (t.eval S.cell)

/-- Two-pole rectangles are read by a meet of the two cylinders. -/
lemma cut_eq_cell_inf {x : ℝ} {p q : Pole}
    (h : (p,q) ≤ pairTop x) :
    S.cut h = S.cell (x:=x) (false,⟨p,h.1⟩) ⊓ S.cell (x:=x) (true,⟨q,h.2⟩) := by
  rw [cell,cell,S.meet]
  apply S.cut_congr
  exact Prod.ext (inf_eq_left.mpr h.1).symm (inf_eq_right.mpr h.2).symm

end BSD.P2.PairSheet

end OAI.NumberTheory.BirchSwinnertonDyer
