module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WrapperProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI

/-!
# Unpacking the realization

Once framed symbols lift to forms as in the arithmetic envelope, we restrict
them to the original symbols and reify the resulting functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

open Arith WireSys Symbols

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C} {R : Arith}

/-- Basic form properties needed for the unpacking. -/
structure FormTests (R : Arith) : Prop where
  graph {X Y : R.G} (L : Form X) (M : Form Y) (f : Mor X Y) :
    (L.bip M).d f.graph = L.d ⊤ → L.Integral M f
  bundle (A : R.Bundle) (p : A.Cut) : A.form.d p = A.d p

/-- Intermediate data: forms for all framed symbols. -/
structure Stamped (P : Pricing S W) {F : TFun C R.G}
    (e : W.EmbOver F R.wireSys) (he : e.FrameOnto) where
  form {X} : S.Framed F X → Form X
  unit : form (.unit S F) = R.unit.form
  plus {X Y} (x : S.Framed F X) (y : S.Framed F Y) :
    form (x.sum y) = (form x).bip (form y)
  tensor {X Y} (x : S.Framed F X) (y : S.Framed F Y) :
    form (x.tensor y) = (form x).tensor (form y)
  d {X} (x : S.Framed F X) (p : Sb X) :
    (form x).d p = P.framedDegree e he x p

namespace Stamped

variable {P : Pricing S W}

/-- The arithmetical envelope supplies `Stamped`. -/
def ofEnvelope {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [QLinear D]
    {F : TFun C D} {e : W.EmbOver F (ofCategory D)} {he : e.FrameOnto} {h : P.FramedGrid e he}
    (E : Envelope (P.proto e he h)) : P.Stamped (R := E.R) e he where
  form := E.form
  unit := E.form_unit
  plus := E.form_plus
  tensor := E.form_tensor
  d := E.d_eq

variable {F : TFun C R.G} {e : W.EmbOver F R.wireSys} {he : e.FrameOnto}
    (K : P.Stamped e he) (t : FormTests R)

include t

theorem integral_match {X Y} {x : S.Framed F X} {y : S.Framed F Y} {i} (h : x.Match y i) :
    (K.form x).Integral (K.form y) i.hom :=
  t.graph _ _ _ (by
    rw [← K.plus, K.d, K.d, ← ofCategory_graph]
    exact P.framedDegree_graph_match _ _ h)

theorem reframe_match {X Y} {x : S.Framed F X} {y : S.Framed F Y} {i} (h : x.Match y i) :
    (K.form x).reframe i = K.form y :=
  (Form.reframe_eq_iff ..).mpr ⟨K.integral_match t h, K.integral_match t h.symm⟩

theorem sum_of {A B} (x : S.sym A) (y : S.sym B) :
    K.form (.of F (S.sum x y)) =
      ((K.form (.of F x)).bip (K.form (.of F y))).reframe (F.bipIso A B).symm := by
  rw [← K.plus]; exact (K.reframe_match t (Framed.match_of_sum ..)).symm

theorem tensor_of {A B} (x : S.sym A) (y : S.sym B) :
    K.form (.of F (S.tensor x y)) =
      ((K.form (.of F x)).tensor (K.form (.of F y))).reframe (F.mul A B) := by
  rw [← K.tensor]; exact (K.reframe_match t (Framed.match_of_tensor ..)).symm

/-- Forms on the base symbols are compatible with the category. -/
def base : Reform F where
  form A := K.form (.of F (S.base A))
  integral f := t.graph _ _ _ (by
    rw [← K.plus, K.d, K.d, ← ofCategory_graph]
    exact P.framedDegree_graph_base ..)
  tensor A B := by
    rw [← K.tensor_of t, S.tensor_base]
  unit := by
    rw [← K.unit]; exact K.reframe_match t (Framed.match_unit _)

omit t

/-- Unpacking. -/
theorem realization (K : P.Stamped e he) (t : FormTests R) (g : F.SubquotDense) :
    Nonempty (Realization P R) := by
  suffices ∀ B : Reform F, K.base t = B → Nonempty (Realization P R) from this _ rfl
  intro B
  induction F, B using Reform.induction with
  | _ G =>
    intro h
    let F := G.seq R.genT
    have hb (X : C) : K.form (.of F (S.base X)) = R.genForm (G X) :=
      congrArg (fun z => z.form X) h
    have hd {X} (x : S.sym X) (p : W.pred X) :
        (K.form (.of F x)).d (e p) = P.degree x p := by
      rw [K.d]
      exact P.framedDegree_of ..
    exact ⟨{
      F := G
      gen := g
      e := e.toEmb
      surj := fun {X} => he X
      form := fun x => K.form (.of F x)
      d_base := fun X p => by
        have d := hd (S.base X) p
        rw [hb] at d
        exact (t.bundle _ _).symm.trans d
      d_form := hd
      form_base := hb
      form_sum := K.sum_of t
      form_tensor := K.tensor_of t
      form_match := fun h => K.reframe_match t (Framed.match_of _ h) }⟩

end Stamped
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
