module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Framed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AFBasic

/-!
# From pricing to the proto-tensor input

On realizing the wires in a generic category, the pricing yields a `ProtoTensor`
by means of framed symbols (given the two grid conditions). Paper 1 envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open CategoryTheory.Langlands

open scoped Ac

/-- Measured tensors as the generic part of an arithmetic category. -/
@[instance_reducible]
def Arith.Gen.ofMeasured (D : Ac.{0}) [Tensor D] [Abel D]
    [Measured D] [TensorMeasured D] [QLinear D] : Arith.Gen where
  G := D
  exact_leftG := tLeft_exact
  rank := len D
  rank_exact _ _ _ _ _ h := (len D).add h
  rank_pos {P} h := lt_of_le_of_ne ((len D).nonneg P) fun e => h ((len_faithful D) _ e.symm)
  rank_unit := len_tUnit D
  rank_tensor := len_tObj

namespace Elim.Pricing

open Arith WireSys Symbols

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C} (P : Pricing S W)
  {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
  {F : TFun C D} (e : W.EmbOver F (ofCategory D)) (he : e.FrameOnto)
  {X Y : D}

theorem ofCategory_graph (f : Mor X Y) : (ofCategory D).graph f = f.graph := by
  change (bip.lift (aid X) f).push ⊤ = _
  rw [Mor.push_top, bip.range_graph]

/-- Framed symbols as the additive envelope input. -/
@[instance_reducible]
def protoAdd : ProtoAdd D where
  Sym := S.Framed F
  nil := .nil S F
  plus := Framed.sum
  d x U := P.framedDegree e he x U
  d_ne_top x := (P.framedDegree e he x).ne_top
  d_bot x := (P.framedDegree e he x).bot
  d_top_ne_bot x := (P.framedDegree e he x).top_ne_bot
  d_super x := (P.framedDegree e he x).supermod
  d_plus := framedDegree_prod P e he
  d_swap x y := framedDegree_match P e he (x.match_swap y)
  d_assoc x y z := framedDegree_match P e he (x.match_assoc y z)
  d_diag x := by
    rw [← ofCategory_graph]
    exact (P.framedDegree_graph_match e he x.match_refl).ge

theorem respects_match {x : S.Framed F X} {y : S.Framed F Y} {i}
    (h : x.Match y i) : (P.protoAdd e he).Respects x y i := by
  constructor
  · rw [ProtoAdd.Intg, ← ofCategory_graph]
    exact (P.framedDegree_graph_match e he h).ge
  · rw [ProtoAdd.Intg, ← ofCategory_graph]
    exact (P.framedDegree_graph_match e he h.symm).ge

/-- The two grid conditions on framed symbols. -/
structure FramedGrid : Prop where
  rect {X Y : D} (x : S.Framed F X) (y : S.Framed F Y) (U : Sb X) (V : Sb Y) :
    P.framedDegree e he x U ≠ ⊥ → P.framedDegree e he y V ≠ ⊥ →
    P.framedDegree e he (x.tensor y) (U.tensor V) =
      ↑(len D U.obj) * P.framedDegree e he y V + P.framedDegree e he x U * ↑(len D V.obj)
  strip {X Y : D} (x : S.Framed F X) (y : S.Framed F Y) (U U' : Sb X) (V V' : Sb Y) :
    U ≤ U' → V ≤ V' →
    P.framedDegree e he x U ≠ ⊥ → P.framedDegree e he x U' ≠ ⊥ →
    P.framedDegree e he y V ≠ ⊥ → P.framedDegree e he y V' ≠ ⊥ →
    let d := P.framedDegree e he (x.tensor y)
    d (U.tensor V' ⊔ U'.tensor V) + d (U.tensor V) =
      d (U.tensor V') + d (U'.tensor V)

variable [QLinear D]

/-- Input for the arithmetic envelope. -/
@[instance_reducible]
def proto (h : P.FramedGrid e he) : ProtoTensor (Gen.ofMeasured D) where
  toProtoAdd := P.protoAdd e he
  unit := Framed.unit S F
  tensor := Framed.tensor
  lunit x := respects_match P e he (Framed.match_tLUnit x)
  runit x := respects_match P e he (Framed.match_tRUnit x)
  braid x y := respects_match P e he (Framed.match_tBraid x y)
  assoc x y z := respects_match P e he (Framed.match_tAssoc x y z)
  distrib x y z := respects_match P e he (Framed.match_distrib x y z)
  d_rect := h.rect
  d_strip := h.strip

end Elim.Pricing
end OAI.NumberTheory.Langlands.ArithmeticIntersections
