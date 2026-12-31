module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.StripeRamp

/-!
# Ramps pin their levels

Site version. The criterion applies directly to restriction in `Square.LocalBlade`
and `Iced` and similar rules.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands Geometry.Langlands
open scoped Ac
open Arith LForm Mixed

variable [GenericKit.{0}]
  {p : Nat.Primes} {a : Params p} (D : Chamber a)
  {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
  {P Q R : FG M} {L : LForm P}

/-- Ramp prescribed by specialization of levels at each jump. -/
def Pins (u : ℤ → ℝ → Sb P) (x : D.Site → Cell L) : Prop :=
  ∀ i, Stripes (u (D.jump i)) (D.height i) (Finish.mk L) (x i).val

lemma Pins.criterion {D : Chamber a} {u : ℤ → ℝ → Sb P} {x : D.Site → Cell L}
    (b : Pins D u x) {j : Mor Q P} {q : Mor P R}
    (s : ShortExactA j q) (h : ∀ k, a.Allowed k → u k 0 ≤ j.range) :
    (∀ i, 0 ≤ x i) ∧
      (∀ i, Cell.project s.epic (x i) = 0) ∧
      Pins D (fun k z => j.pull (u k z)) (fun i => Cell.restrict s.monic (x i)) :=
  have t i := (b i).criterion s (h _ (D.jump_allowed i))
  ⟨fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2⟩

variable [HaveSun] [IsAlgClosed (C p)] {B : Base} [Full B.R]
  {s : Spindle B.R} (b : Belt p s)
  (hb : ∀ k, a.Allowed k → (b.profile k).Good)
  (hx : 0 < b.X.rank)

omit [GenericKit] [IsAlgClosed (C p)] [Full B.R] in
lemma Belt.rep_frozen {v : B.R.Place} (e : v.Eval) :
    (fun i => v.sections.rep (D.frozen (b.atPlace v hx) i) e) =
      D.frozen (b.static e hx) :=
  funext fun i => by rw [D.frozen_eq, D.frozen_eq, b.rep_atPlace]

variable [SlopeTensor B.R] (v : B.R.Place) [v.Central] [LengthComplete v.Tors]
include hb

lemma Belt.pins :
    Pins D (fun k z => localize v.canSpec b.X (b.level k z)) (fun i =>
      (v.formalRows.row (b.X.row hx)).asCell
        (v.formalEmbedding (D.frozen (b.atPlace v hx) i))) := by
  intro i
  dsimp only
  rw [D.frozen_eq]
  exact stripes_ordinary v (hb _ (D.jump_allowed i)) (D.height_mem i).1 hx

variable {v} [LocalCore M] [SemTensor M] [TailTensor M] [Subsingleton (Eval M)]

lemma Belt.pins_sample {F : STFun v.Tors M} (h : F.LocalTensor) (e : v.Eval)
    (l : ∀ Y, len M (F Y) = e.length Y) :
    Pins D (fun k z => v.canSpec.spGen h.toLocalExact b.X (b.level k z)) (fun i =>
      ((h.rows e l).row (b.X.row hx)).asCell (h.emb e l (D.frozen (b.static e hx) i))) := by
  intro i
  dsimp only
  rw [D.frozen_eq]
  exact stripes_sample h e l (hb _ (D.jump_allowed i)) (D.height_mem i).1 hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
