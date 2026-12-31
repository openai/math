module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
# Graph and column identities for absolute arrows
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

lemma _root_.OAI.NumberTheory.Langlands.Cloud.Emb.sub_graph_over
    {K : Ac.{0}} {A B : Cloud} [Wires.ExtensionKit.{0,0}]
    (e : A.Emb B) (F : AF K A.N) {d} {X Y}
    (u : Mor (A.W.eval d (F X)) (A.W.eval d (F Y))) :
    e.sub ((F.seq (A.W.eval d)).graphSb u) =
      ((F.seq e.F.toAF).seq (B.W.eval d)).graphSb (e.arr u) :=
  e.extended.sub_graph_seq _ _

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}

namespace Score

variable {O : Orchestra σ G H} {p : s.Score O.motif} {ζ : Tie G H}
    {E : Cloud} {F : TFun K E.N} {w : Weather G H E F} {v : O.motif.Voice E F}

theorem Covered.sings (hc : p.Covered ζ k) (hv : O.Sings w v) :
    O.Sings k.w p.base := by
  obtain ⟨e,he⟩ := hc.rays (fun _ => w) (fun _ => v) (fun _ => hv)
  let i := s.U.bdiag E
  have cut (d) {X} (a : Sb (G.F X)) :
      e.emb.sub (k.w.cut d a) = i.sub (w.cut d a) :=
    (he.cut d a).trans (s.U.bdiag_sub E d (F X) (w.cut d a)).symm
  have m {X Y} (f : O.Arrow X Y) : e.emb.mat (p.base.play f) = i.mat (v.play f) :=
    he.mat (s.root X) (s.root Y) (fun _ => f)
  constructor
  · intro X Y f d
    apply e.emb.sub_injective
    rw [e.emb.sub_graph_over,e.emb.arr_coeff,m,cut, ← hv.graph,i.sub_graph_over,i.arr_coeff]
    rfl
  · intro X a d
    apply e.emb.sub_injective
    rw [e.emb.sub_range,e.emb.arr_coeff,m,cut, ← hv.col,i.sub_range,i.arr_coeff]

end Score
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
