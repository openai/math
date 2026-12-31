module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Cast.Both
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.CellPad
public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMSPull

/-!
# Sampled bare ramp is padded to a powered one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands
open Arith
open scoped Ac

open Beta

variable [GenericKit.{0}] {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N]
  [LengthComplete N] [LocalCore N] [SemTensor N] [TailTensor N]

lemma pads_sample [LMS.CompletionTheory.{0}]
    {D : Ac.{0}} [Tensor D] [Rows D] {S : LMS D} {r : RowFun D (FB N)}
    (f : S.Embedding ((FB.system N).pull r))
    {Ω : Type} {A Z : Row D} {x : Ω → S A} {y : Ω → S (Z * A)}
    (hd : Z.dim = 1) (h : ∀ i, S.mul 0 (x i) = y i) :
    Pads (fun i => (r.row A).asCell (f (x i))) (fun i => (r.row (Z * A)).asCell (f (y i))) := by
  apply pads_of_rows ((Row.Iso.mulComm ..).trans (r.mulIso Z A))
  · rwa [r.row_dim]
  · intro i
    rw [← h, f.map_mul, f.map_zero]
    rw [LMS.act_trans, LMS.act_mulComm]
    rfl

namespace Cast

variable [HaveSun] {B : Base} [Full B.R] {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p}
  {x : Hub B.R} {s : Spindle B.R} {w : ℝ} {K : Set GField}
  (c : Cast B.pal K w x s) {L : Belt p (still x)} (h : Ready a K w L)
  (D : Chamber a) {v : B.R.Place} {r : RowFun B.R.B (FB N)}

lemma sample (e : v.Eval) (f : e.system.Embedding ((FB.system N).pull r))
    (hx : 0 < L.X.rank) (hy : 0 < (c.belt h).X.rank) :
    Pads
      (fun i => (r.row (L.X.row hx)).asCell (f (D.frozen (L.static e hx) i)))
      (fun i => (r.row ((c.belt h).X.row hy)).asCell
        (f (D.frozen ((c.belt h).static e hy) i))) :=
  pads_sample f (Z := c.Z.row c.unit_pos) c.one (c.evaluated h D v e)

lemma sample_ordinary (f : v.system.Embedding ((FB.system N).pull r))
    (hx : 0 < L.X.rank) (hy : 0 < (c.belt h).X.rank) :
    Pads
      (fun i => (r.row (L.X.row hx)).asCell (f (D.frozen (L.atPlace v hx) i)))
      (fun i => (r.row ((c.belt h).X.row hy)).asCell
        (f (D.frozen ((c.belt h).atPlace v hy) i))) :=
  pads_sample f (Z := c.Z.row c.unit_pos) c.one (c.ordinary h D v)

end Cast

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
