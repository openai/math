module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Scene
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Reading scripts for arbitrary score-stage cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable (p : s.Score O.motif)

def columns (d : ℝ) (X) (f : s.Line O.motif X X) : Sb (s.D.W.eval d X) :=
  (s.D.W.coeff (p.play X X f) d).range

def desc (d : ℝ) (X : s.D.N) (a : Sb (s.D.W.eval d X)) (code : Script s G X) : Prop :=
  ∃ f, a = columns p d X f ∧ code = fun i => G.F.graphSb (O.ink (f i))


theorem coverage (d : ℝ) (X : s.D.N) (a : Sb (s.D.W.eval d X)) :
    ∃ code, desc p d X a code := by
  obtain ⟨k, hk⟩ := s.D.W.column a
  obtain ⟨g, f, hg, he⟩ := p.fraction X X k
  refine ⟨_, f, ?_, rfl⟩
  rw [columns, ← he, Wires.coeff_seq, (s.D.W.coeff_isIso hg d).epic.range_seq, hk]

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew]
variable {B : s.I → Cloud} {F : ∀ i, TFun K (B i).N}
  (v : ∀ i, O.motif.Voice (B i) (F i))

open Stage.Score

local notation "U" => s.U
local notation "D" => s.D
local notation "C" => s.U.brew B
local notation "bF" => far v
local notation "line" => s.Line O.motif
local notation "e" => Cloud.EmbOver.emb (echo p v)

theorem echo_columns (d : ℝ) (X) (f : line X X) :
    (e).sub (columns p d X f) =
      s.U.bsub B d (bF X) (fun i => ((B i).W.coeff ((v i).play (f i)) d).range) := by
  rw [columns, (e).sub_range, (e).arr_coeff, echo_mat]
  refine (congrArg Mor.range (s.U.bedge_coeff B d (bF X) (bF X) (fun i => (v i).play (f i))).symm).trans ?_
  exact (s.U.bsub_range B d d (bF X) (bF X) _).symm

variable {w : ∀ i, Weather G H (B i) (F i)} (sings : ∀ i, O.Sings (w i) (v i))
include sings

theorem echo_cut (d : ℝ) {X} (a : Sb (G.F X)) :
    (e).sub (fixedCut p d a) =
      s.U.bsub B d (bF (s.root X)) (fun i => (w i).cut d a) :=
  (echo_columns p v d (s.root X) (fun _ => O.col a)).trans <|
    congrArg _ (funext fun i => (sings i).col a d)

theorem echo_read {d X a code} (h : desc p d X a code) :
    (e).sub a =
      s.U.bsub B d (bF X) (fun i =>
        (((B i).W.eval d).map ((F i).map bip.snd)).push ((w i).cut d (code i))) := by
  obtain ⟨f, rfl, rfl⟩ := h
  rw [echo_columns]
  apply congrArg
  funext i
  rw [← (sings i).graph, ← AF.seq_map, ← AF.graphOver_top,
    AF.snd_push_graphOver, Mor.push_top]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
