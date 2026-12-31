module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Distance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Visits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic

/-!
Cross presentations. Δ-star on lattices (`Gauge`) is form metric in
the common tensor target for any isogenies with these lattice images.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

public theorem isogeny_iff (A B : R.Bundle) (i : Mor A.obj B.obj) :
    (A.map B i).IsIso ↔ i.Monic ∧ IsTorsion i.range.quot := by
  rw [Mor.isIso_iff, Bundle.monic_map_iff, Mor.epic_iff_range,
    ← Bundle.fiber_range, Bundle.fiber_eq_top]

private theorem upper (A : R.Bundle) {L M : Form A.gen}
    (hl : L ≤ A.form) (hm : M ≤ A.form) :
    edist L M ≠ ⊤ ∧ (edist L M).toReal =
      R.deg (A.shadow L ⊔ A.shadow M).obj - R.deg (A.shadow L ⊓ A.shadow M).obj := by
  obtain ⟨S, s, h, e⟩ := A.exists_lub_shadow hl hm
  obtain ⟨I, i, k, d⟩ := A.exists_glb_shadow hl hm
  have l : L ≤ S := h.1 (by simp)
  have m : M ≤ S := h.1 (by simp)
  rw [Form.edist_lub h, Form.edist_of_le l, Form.edist_of_le m]
  refine ⟨by finiteness, ?_⟩
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Form.deg_mono l)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Form.deg_mono m)),
    ← e, ← d, A.deg_shadow s, A.deg_shadow i]
  linear_combination Form.deg_lub_add_deg_glb h k

public theorem delta_edist (f g : Gauge R)
    (A B : R.Bundle) (i : Mor A.obj f.B.obj) (j : Mor B.obj g.B.obj)
    (e : IsoA A.gen f.B.gen) (d : IsoA B.gen g.B.gen)
    (m : A.map f.B i = e.hom) (n : B.map g.B j = d.hom)
    (r : i.range = f.U) (s : j.range = g.U) :
    let z := edist ((A.form.reframe e).tensor g.B.form) (f.B.form.tensor (B.form.reframe d))
    z ≠ ⊤ ∧ f.delta g = z.toReal / (f.B.rank * g.B.rank) := by
  obtain ⟨p, t⟩ := f.B.shadow_reframe A e i m
  obtain ⟨q, u⟩ := g.B.shadow_reframe B d j n
  obtain ⟨k, h⟩ := upper (f.B.tensor g.B)
    (show (A.form.reframe e).tensor g.B.form ≤ _ by
      rw [← Bundle.tensor_form]
      exact Form.tensor_mono p le_rfl)
    (show f.B.form.tensor (B.form.reframe d) ≤ _ by
      rw [← Bundle.tensor_form]
      exact Form.tensor_mono le_rfl q)
  rw [Bundle.shadow_tensor _ _ p le_rfl,
    Bundle.shadow_tensor _ _ le_rfl q, t, r, u, s,
    Bundle.shadow_self, Bundle.shadow_self] at h
  exact ⟨k, congrArg (· / _) h.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

open ArithmeticIntersections Arith _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  {D : Venue L} {S : Arith} {ι : Map L.H S}

public theorem Ideals.edist_form (h : D.Ideals ι) {P Q : L.Pt → ℝ}
    (p : InCone (eta L) P) (q : InCone (eta L) Q) :
    edist (D.ideal ι P).form (D.ideal ι Q).form =
      ENNReal.ofReal (∫ x, |P x - Q x| ∂eta L) := by
  obtain ⟨a,i⟩ := h.sup p q
  obtain ⟨b,j⟩ := h.inf p q
  obtain ⟨f,e⟩ := Gauge.upper S.unit (D.ideal ι P).le_unit (D.ideal ι Q).le_unit
  rw [Ideal.shadow, Ideal.shadow, ← i, ← j] at e
  have k (I : S.Ideal) : S.deg I.sub.obj = S.deg S.unit.obj - I.mass := by
    rw [Ideal.mass, Ideal.quot, S.deg_quot]
    exact (sub_sub_cancel ..).symm
  rw [k, k, sub_sub_sub_cancel_left, h.mass a, h.mass b,
    ← integral_sub a.integrable b.integrable] at e
  rw [← ENNReal.ofReal_toReal f, e]
  exact congrArg _ (integral_congr_ae (.of_forall fun x =>
    (max_sub_min_eq_abs (P x) (Q x)).trans (abs_sub_comm ..)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
