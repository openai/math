module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Funded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Float.Pay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.SimpleUnit

/-!
# Application in the descent scope
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Float

open scoped Ac

open ArithmeticGeometry.Langlands.DenomCat Arith
variable {R : Arith}

private theorem cancel {u P Q : R.B} (hu : Bundle.rank u = 1) (f g : Mor P Q)
    (e : f ▷ₐ u = g ▷ₐ u) : f = g := by
  have pos : ¬ IsZeroA (R.gen u) := by
    rw [← R.rank_eq_zero]
    exact (show 0 < Bundle.rank u from hu ▸ zero_lt_one).ne'
  apply R.faithful_gen
  apply faithful_tRight pos
  have eq := congrArg R.gen.map e
  rw [gen_map_tMap, gen_map_tMap, AF.map_aid] at eq
  exact eq

private def admissible [Full R] (g : R.SlideLaw) : Admits R.B where
  good u := Bundle.Neutral u ∧ Bundle.rank u = 1
  unit := ⟨NeutralTensor.unit, R.rank_unit⟩
  mul {u v} x y :=
    ⟨x.1.tensor y.1, calc
      _ = Bundle.rank u * Bundle.rank v := R.rank_tensor ..
      _ = 1 := by rw [x.2, y.2, one_mul]⟩
  cancel x := cancel x.2
  fill x := g x.1 x.2

theorem finish [DescentAPI] [HaveTiltTrick] [ChargeTensorAPI] [WireLiftAPI] [Elim.WrapAPI]
    (h : R.DescentScope) (g : R.SlideLaw) : R.Funded := by
  obtain ⟨κ,hec⟩ := h.1
  have := hec.full
  have := hec.trimmed
  obtain ⟨v,hv⟩ := h.2.1
  have := HaveTiltTrick.ambient v hv
  have : Mirror.Input R := Render.input
  exact funded (r := admissible g) (DescentAPI.cuts h) (fun _ => Iff.rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Float
