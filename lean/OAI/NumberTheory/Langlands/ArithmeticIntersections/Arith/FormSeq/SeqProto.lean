module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor

/-! Cauchy symbols inherit the proto-system laws -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq

open Filter Topology
open scoped Ac

variable {R : Arith} {X Y : R.G}

private theorem add_lim {x y : ℕ → EReal} {a b : EReal}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    Tendsto (fun i => x i + y i) atTop (𝓝 (a+b)) :=
  (EReal.continuousAt_add (p := (a,b)) (.inl ha) (.inr hb)).tendsto.comp
    (hx.prodMk_nhds hy)

theorem tendsto_add (s : FormSeq X) (t : FormSeq Y) (U : Sb X) (V : Sb Y) :
    Tendsto (fun i => (s i).d U + (t i).d V) atTop (𝓝 (s.d U + t.d V)) :=
  add_lim (s.tendsto U) (t.tendsto V) (s.d_ne_top U) (t.d_ne_top V)

theorem d_congr {s : FormSeq X} {t : FormSeq Y} {U : Sb X} {V : Sb Y}
    (h : ∀ i, (s i).d U = (t i).d V) : s.d U = t.d V :=
  tendsto_nhds_unique ((s.tendsto U).congr h) (t.tendsto V)

@[instance_reducible]
def protoAdd (R : Arith) : ProtoAdd R.G where
  Sym := FormSeq
  nil := const (0 : R.Bundle).form
  plus := plus
  d := d
  d_ne_top := d_ne_top
  d_bot s := by
    exact tendsto_nhds_unique
      ((s.tendsto ⊥).congr (f₂ := fun _ => 0) (fun i => Form.d_bot _)) tendsto_const_nhds
  d_top_ne_bot s := by
    obtain ⟨_,h⟩ := (s.d_spec ⊤).2.2.exists
    exact h.mp (by simp)
  d_super s U V := by
    exact le_of_tendsto_of_tendsto' (s.tendsto_add s U V) (s.tendsto_add s _ _)
      (fun i => Form.d_add_d_le ..)
  d_plus s t U V := by
    exact tendsto_nhds_unique (((s.plus t).tendsto (U.prod V)).congr (fun i => Form.d_prod (s i) (t i) U V))
      (s.tendsto_add t U V)
  d_swap s t U := by
    exact d_congr fun i => R.protoAdd.d_swap (s i) (t i) U
  d_assoc s t r U := by
    exact d_congr fun i => R.protoAdd.d_assoc (s i) (t i) (r i) U
  d_diag s := by
    exact le_of_tendsto_of_tendsto' (s.tendsto _) ((s.plus s).tendsto _)
      (fun i => R.protoAdd.d_diag (s i))

private theorem respects (s : FormSeq X) (t : FormSeq Y) {e : IsoA X Y}
    (h : ∀ i, R.protoAdd.Respects (s i) (t i) e) :
    (protoAdd R).Respects s t e :=
  ⟨le_of_tendsto_of_tendsto' (s.tendsto _) ((s.plus t).tendsto _) (fun i => (h i).1),
   le_of_tendsto_of_tendsto' (t.tendsto _) ((t.plus s).tendsto _) (fun i => (h i).2)⟩

private theorem tendsto_rect (s : FormSeq X) (t : FormSeq Y) (U : Sb X) (V : Sb Y)
    (hu : s.d U ≠ ⊥) (hv : t.d V ≠ ⊥) (a b : ℝ) :
    Tendsto (fun i => (a : EReal) * (t i).d V + (s i).d U * b)
      atTop (𝓝 (a * t.d V + s.d U * b)) :=
  add_lim
    (EReal.Tendsto.const_mul (t.tendsto V)
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)))
    (EReal.Tendsto.mul_const (s.tendsto U)
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
    (by rw [← EReal.coe_toReal (t.d_ne_top _) hv, ← EReal.coe_mul]; exact EReal.coe_ne_top _)
    (by rw [← EReal.coe_toReal (s.d_ne_top _) hu, ← EReal.coe_mul]; exact EReal.coe_ne_top _)

@[instance_reducible]
def proto (R : Arith) : ProtoTensor R.toGen where
  toProtoAdd := protoAdd R
  unit := const R.unit.form
  tensor := tensor
  lunit s := by exact respects _ _ (fun i => R.protoTensor.lunit (atSeq s i))
  runit s := by exact respects _ _ (fun i => R.protoTensor.runit (atSeq s i))
  braid s t := by exact respects _ _ (fun i => R.protoTensor.braid (atSeq s i) (atSeq t i))
  assoc s t r := by exact respects _ _ (fun i => R.protoTensor.assoc (atSeq s i) (atSeq t i) (atSeq r i))
  distrib s t r := by exact respects _ _ (fun i => R.protoTensor.distrib (atSeq s i) (atSeq t i) (atSeq r i))
  d_rect s t U V hu hv := by
    refine tendsto_nhds_unique ((tendsto (tensor s t) _).congr' ?_)
      (tendsto_rect s t U V hu hv _ _)
    filter_upwards [d_eventually s U hu, d_eventually t V hv]
    exact fun i => R.protoTensor.d_rect (atSeq s i) (atSeq t i) U V
  d_strip s t U U' V V' a b hu hu' hv hv' := by
    refine tendsto_nhds_unique ((tendsto_add (tensor s t) (tensor s t) _ _).congr' ?_)
      (tendsto_add (tensor s t) (tensor s t) _ _)
    filter_upwards [d_eventually s U hu, d_eventually s U' hu',
      d_eventually t V hv, d_eventually t V' hv']
    exact fun i => R.protoTensor.d_strip (atSeq s i) (atSeq t i) U U' V V' a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq
