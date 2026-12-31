module

public import OAI.NumberTheory.Langlands.Station
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormRestrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Degree envelope for a mixed slice
-/

namespace OAI.NumberTheory.Langlands

open ED Mix
open scoped Ac

namespace ArithmeticIntersections.Arith

variable {R : Arith}

namespace Bundle

public lemma slice {A B : R.Bundle} {i : Mor A.gen B.gen}
    (hi : i.Monic) (hr : A.Rat B i) :
    ∃ M : A.Chart, B.d i.range = M.deg ∧
      ∀ L : A.Chart, L ≤ M ↔ L.val.Integral B.form i := by
  obtain ⟨K,hK⟩ := Form.exists_domain (pole_lt_top.mpr hr)
  have hr' : B.Rational i.range := by
    have h : K.rep.Integral B i := by
      rw [← integral_form, Form.form_rep]
      exact hK.integral
    obtain ⟨f,hf⟩ := h
    rw [← hf]
    exact rational_range ..
  obtain ⟨L,hL⟩ := Form.exists_isSub (M := B.form) hi (by simpa using hr')
  have e : edist L A.form < ⊤ := by
    refine (edist_triangle _ K _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, Form.edist_lt_of_le hK.le⟩)
    rw [edist_comm]
    exact Form.edist_lt_of_le ((hL.le_iff K).mpr hK.integral)
  refine ⟨⟨L,e⟩, ?_, fun _ => hL.le_iff _⟩
  simpa using! hL.d_range

end Bundle

lemma Bundle.rat_sum {A B : R.Bundle} {I : Type} {f : I → Mor A.gen B.gen}
    (h : ∀ i, A.Rat B (f i)) (s : Finset I) : A.Rat B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact A.rat_zero _
  | insert _ _ h' ih => rw [Finset.sum_insert h']; exact (h _).add ih

lemma Form.integral_sum {X Y : R.G} {A : Form X} {B : Form Y}
    {I : Type} {f : I → Mor X Y}
    (h : ∀ i, A.Integral B (f i)) (s : Finset I) : A.Integral B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact A.integral_zero _
  | insert _ _ h' ih => rw [Finset.sum_insert h']; exact (h _).add ih

namespace Signal.Station

open FundamentalCurve Edifice

variable {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}
  {x : Signal s A} (S T U : Station x) {I : Type} [Fintype I]

lemma rat_col (hx : x.Good) (a : I → A) :
    x.carrier.Rat (copies I T.B) (T.col a) :=
  Bundle.rat_sum (fun i => ((hx.rational (a i)).seq T.rat.inv).seq
    (T.B.rat_map _ (bipro.incl (fun _ => T.B.inB) i))) _

lemma reach_col (hx : x.Good) (a : I → A) (L : x.carrier.Chart) :
    L.val.Integral (copies I T.B).form (T.col a) ↔
      ∀ i, a i ∈ hx.dais.reach L T.chart := by
  have eq (i) : a i ∈ hx.dais.reach L T.chart ↔
      L.val.Integral T.B.form (x.hom (a i) ≫ₐ T.e.inv) := by
    have e := hx.pin_dais (Y := L.val.rep) (.refl _) T.e (chart_rat L) T.rat (a i)
    rw [pin_chart] at e
    simpa [← Bundle.integral_form] using e
  simp_rw [eq]
  constructor
  · intro h i
    rw [← proj_col]
    refine h.seq ?_
    rw [Bundle.integral_form]
    exact Bundle.integral_map _ _ (bipro.proj (fun _ => T.B.inB) i)
  · intro h
    refine Form.integral_sum (fun i => (h i).seq ?_) _
    rw [Bundle.integral_form]
    exact Bundle.integral_map _ _ (bipro.incl (fun _ => T.B.inB) i)

public lemma envelope (hx : x.Good) (h : Wide k A)
    {v w u : Bool → A} {m n t : ℝ}
    (hv : hx.dais.Pair v m) (hw : hx.dais.Pair w n) (hu : hx.dais.Pair u t)
    (f : I → Bool → A) (g : Bool → I → A)
    (factor : ∀ j i, ∑ a, f a i * g j a = tilt v i * w j)
    (rows : ∀ i j, ∃ a, ∀ i', f a i' = if i = i' then u j else 0)
    (hf : ∀ a i, f a i ∈ hx.dais.reach S.chart T.chart)
    (hg : ∀ j a, g j a ∈ hx.dais.reach T.chart U.chart)
    (K : (copies I T.B).Cut) (hk : K = (S.mat T f).range ⊓ (T.mat U g).ker) :
    R.rank K.obj = x.rank ∧
      ∃ d : ℝ, (copies I T.B).d K = ↑(x.rank*d) ∧
        2 * hx.dais.d S.chart - (hx.dais.d U.chart - n) ≤ d ∧
        d ≤ hx.dais.d T.chart - t - m := by
  rw [hk,S.inter T U hv.cop hw.cop f g factor]
  have mono := T.col_monic hv.cop hu.cop f rows
  obtain ⟨M,e,hM⟩ := Bundle.slice mono (T.rat_col hx (spike v f))
  refine ⟨R.rank_iso ((Sb.incl_monic _).iso mono (Sb.range_incl _)),
    hx.dais.d M, ?_, fork_matrix h hv hw hu f g factor rows hf hg M ?_⟩
  · change _ = (↑(x.rank * (M.deg/x.rank)) : EReal)
    rw [mul_div_cancel₀ _ hx.pos.ne', e]
  · intro L
    exact (hM L).trans (T.reach_col hx _ _)

end Signal.Station
