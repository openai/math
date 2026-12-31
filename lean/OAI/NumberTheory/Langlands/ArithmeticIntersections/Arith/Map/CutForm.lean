module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Form consequences of preserving cut degrees
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} {m : Map R S} {X Y : R.G}

theorem cutExact_of_spans
    (h : Form.Spans fun _ L => ∀ U, (m.form L).d (m.g.sub U) = L.d U) :
    m.CutExact := by
  refine m.cutExact_of_reflects fun A p hp => ?_
  obtain ⟨Z,L,hL,q,hq⟩ := h A.form
  rw [← A.rational_form, ← hq.rational_pull, ← Form.d_ne_bot, ← hL, Form.d_ne_bot,
    m.exactG.sub_sq_pull, (m.segment hq).rational_pull, m.form_bundle, Bundle.rational_form]
  exact hp

namespace CutExact

theorem preserves_d (h : m.CutExact) (L : Form X) (U : Sb X) :
    (m.form L).d (m.g.sub U) = L.d U := by
  rw [AddMap.form, Bundle.d_form, h]
  rfl

theorem form_integral_iff (h : m.CutExact) (L : Form X) (M : Form Y) (f : Mor X Y) :
    (m.form L).Integral (m.form M) (m.g.map f) ↔ L.Integral M f := by
  rw [AddMap.form, AddMap.form, Bundle.integral_form, h.integral_iff _ _ m.faithfulC]
  rfl

theorem le_form (h : m.CutExact) (L M : Form X) :
    m.form L ≤ m.form M ↔ L ≤ M := by
  rw [Form.le_iff, Form.le_iff, ← AF.map_aid, h.form_integral_iff]

theorem injective_form (h : m.CutExact) :
    ∀ ⦃L M : Form X⦄, m.form L = m.form M → L = M :=
  fun _ _ e => le_antisymm ((h.le_form ..).mp e.le) ((h.le_form ..).mp e.ge)

end CutExact
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
