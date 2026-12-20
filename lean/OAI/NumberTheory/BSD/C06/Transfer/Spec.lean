module
public import OAI.NumberTheory.BSD.C06.Transfer.Model
public import OAI.NumberTheory.BSD.C06.Diagonal.Pass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer
open ShaFiniteness ShaFiniteness.Stage C05 C06.Diagonal
open scoped ShaFiniteness.AddSeed

section

variable {N : Stage} [N.Tensor] (P : Shape N) {C : Stage} (M : P.S.Model C)
  (k : N.Scalars Kalg)
  {α β : Type} [Finite α] [Finite β] {m : MarkAlg} {e : α ↪ β}

def Shape.scalarMap (a : Tile ℚ) (r : Kalg) : (P.gen a ⟶ₚ P.gen a) :=
  P.map a.id (k.map N.unit r)

def eta (A : Herm β ℚ) (r : Kalg) : (P.rep M).atWidth A ⟶ₒ (P.rep M).atWidth A :=
  M.map (P.scalarMap k A.tile r)

abbrev Graphs (m : MarkAlg) (e : α ↪ β) :=
  RawActs m e (P.rep M).atWidth

abbrev defect (g : Graphs P M m e) (t : RawActs.Test m e) : ℝ :=
  g.err ((P.rep M).wall β) (eta P M k) t

variable {P M} {d : P.S.Obj} {l : ℕ}

def Frame.HonestGraphs (s : Frame M d l) (i : Fin l)
    (g : Graphs P (s.grade i) m (InLeft α)) : Prop :=
  ∀ (A A' B : Herm α ℚ) (a : m.Lbl α)
    (h : A.block B + a.wt.pad (.inl) = A'.block B),
    s.HonestRel i (P.genSplit A.tile B.tile) (P.genSplit A'.tile B.tile) (g a h)

end

class ViaFlags : Prop where
  approx {m : MarkAlg} (hm : m.Rich) (hr : Ripe m)
      (A : Env) (hs : Sep.Admissible A.C)
      (P : Shape A.C) (hp : P.Free)
      {C : Stage} [C.Strict] [C.Bounded]
      (M : P.S.Model C) (hg : Good P M 1)
      {n : ℕ} (hn : 2 ≤ n)
      (ts : Finset (RawActs.Test m (InLeft (Fin n)))) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : P.S.Obj) (l : ℕ)
      (s : Frame M d l)
      (c : Fin l → ℝ)
      (g : ∀ i, Graphs P (s.grade i) m (InLeft (Fin n))),
      P.Diagonal d ∧ 0 < (M.obj d).vol ∧
      (∀ i, 0 ≤ c i) ∧ ∑ i, c i = (M.obj d).vol ∧
      (∀ i, Good P (s.grade i) (c i)) ∧
      s.Honest ∧ (∀ i, s.HonestGraphs i (g i)) ∧
      ∀ t ∈ ts, ∑ i, defect P (s.grade i) A.scalars (g i) t < ε * (M.obj d).vol

end OAI.NumberTheory.BSD.Transfer
