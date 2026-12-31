module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Exact profile transport

The slightly broader relation of transporting on every compact
vertical band suffices for exact profile movement of any element.
Also gives tail bounds (MS, after Vertical projections).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

def Across (a : Apt N) (x : M.A w s) (y : M.A w t) : Prop :=
  ∀ C : Cell Plane, C.CompactVert →
    M.rel ((M.cuts w s a).proj C x) ((M.cuts w t a).proj C y)

variable [SpectrumLaw M]

lemma across (a : Apt N) (h : M.rel x y) : Across a x y :=
  fun _ _ => SpectrumLaw.rel_proj _ _ h

lemma Across.symm (h : Across a x y) : Across a y x :=
  fun _ hc => SpectrumLaw.rel_symm (h _ hc)

private lemma tilt (h : Across a x y) (q : Plane) :
    level a x q ≤ level a y q + (↑((t-s)*q.im) : WithTop ℝ) := by
  refine firm fun b hb => ?_
  obtain ⟨b',hbb,hb'⟩ := WithTop.lt_iff_exists_coe_btwn.mp hb
  obtain ⟨C,hq,g⟩ := level_open hb'
  let b₁ := b - (t-s)*q.im
  have o : IsOpen {z : Plane | b₁ < b' - (t-s)*z.im} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨D,hD,k⟩ := Cell.exists_mem_subset
    (o.mem_nhds (sub_lt_sub_right (WithTop.coe_lt_coe.mp hbb) _))

  obtain ⟨R,hR⟩ := exists_gt |q.im|
  have nr := ((abs_nonneg _).trans_lt hR).ne'
  let E := (C ⊓ D) ⊓ stripe (neg_ne_zero.mpr nr) nr
  have qE : q ∈ E := ⟨⟨hq,hD⟩,mem_stripe.mpr (abs_lt.mp hR)⟩
  have cv : E.CompactVert := ⟨R,fun _ hz =>
    (abs_lt.mpr (mem_stripe.mp hz.2)).le⟩
  have G := SpectrumLaw.secant (h E cv) a cv
    (fun _ hz => (show b₁ < _ from k hz.1.2).le)
  simp only [CellCuts.proj_proj, inf_idem] at G
  have l := level_ge qE (G (grade_proj_mono g (inf_le_left.trans inf_le_left)))
  exact le_trans (by rw [← WithTop.coe_add,sub_add_cancel]) (add_le_add_left l _)

/-- Origin-s to origin-t profile formula. -/
theorem level_tilt (h : Across a x y) (q : Plane) :
    level a y q + (↑((t-s)*q.im) : WithTop ℝ) = level a x q := by
  refine le_antisymm ((add_le_add_left (tilt h.symm q) _).trans ?_) (tilt h q)
  rw [add_assoc,← WithTop.coe_add,← add_mul]
  simp

theorem tail_grade (h : Across a x y) (hx : Grade x b) {b' : ℝ}
    (hc : ∀ q ∈ C, b' ≤ b - (t-s)*q.im) : Grade ((M.cuts w t a).proj C y) b' := by
  rw [grade_proj_iff]
  refine .of_forall fun q hq => ?_
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := (t-s)*q.im))).mp
  rw [level_tilt h, ← WithTop.coe_add]
  exact (WithTop.coe_le_coe.mpr (le_sub_iff_add_le.mp (hc q hq))).trans (level_base hx ..)

theorem tail_low (h : Across a x y) (hx : Grade x b) (hst : s ≤ t)
    {c : ℝ} (hc : c ≠ 0) :
    Grade ((M.cuts w t a).proj (below hc) y) (b - (t-s)*c) :=
  tail_grade h hx fun _ hq =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (mem_below.mp hq).le (sub_nonneg.mpr hst)) _

theorem tail_high (h : Across a x y) (hx : Grade x b) (hts : t ≤ s)
    {c : ℝ} (hc : c ≠ 0) :
    Grade ((M.cuts w t a).proj (above hc) y) (b - (t-s)*c) :=
  tail_grade h hx fun _ hq =>
    sub_le_sub_left (mul_le_mul_of_nonpos_left (mem_above.mp hq).le (sub_nonpos.mpr hts)) _

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
