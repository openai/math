module
import Mathlib.MeasureTheory.Order.Group.Lattice
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Extend matrix score certificate from primitive integer squares to all PSD tests.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored
open MeasureTheory Energy Filter

variable {α : Type} [MeasurableSpace α]
section closure

variable {B : Blocks} {v : Dims B} {s : α → Form v} {μ : Measure α} [IsFiniteMeasure μ]

theorem call_continuous (hs : Integrable s μ) (t : ℝ) :
    Continuous (fun X => ∫ x, (Form.dot X (s x) - t)⁺ ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun X => ?_
  refine continuousAt_of_dominated
    (bound := fun x => Fintype.card B.idx * ((‖X‖ + 1) * ‖s x‖) + ‖t‖)
    (.of_forall fun Y => ?_) ?_ ?_ (.of_forall fun x => ?_)
  · exact ((Y.dot.continuous_of_finiteDimensional.comp_aestronglyMeasurable
      hs.aestronglyMeasurable).sub aestronglyMeasurable_const).posPart

  · refine (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖X‖))).mono fun Y hy => .of_forall fun x => ?_
    calc
      _ ≤ ‖Y.dot (s x) - t‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
      _ ≤ _ := by
        apply (norm_sub_le ..).trans
        apply add_le_add_left
        apply (Y.abs_dot_le (s x)).trans
        gcongr
  · exact ((hs.norm.const_mul _).const_mul _).add (integrable_const _)
  · fun_prop

variable {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob}

theorem closed (D : Deg C.Cut (Form v)) (L : Label W.End α)
    (hm : ∀ X, Measurable (fun x => Form.dot X (s x)))
    (hi : Integrable s L.law) :
    IsClosed {X | L.Scored (D.test X) (fun x => X.dot (s x))} := by
  refine IsSeqClosed.isClosed ?_
  intro f X hf hx
  change ∀ n, L.Scored (D.test (f n)) _ at hf
  refine ⟨hm X, X.dot.toContinuousLinearMap.integrable_comp hi, (hf 0).reg, ?_, ?_⟩
  · intro E hE
    have eqn (Y : Form v) : (∫ x in E, Y.dot (s x) ∂L.law) =
        Y.dot (∫ x in E, s x ∂L.law) :=
      Y.dot.toContinuousLinearMap.integral_comp_comm hi.integrableOn
    rw [eqn]
    apply tendsto_nhds_unique_of_eventuallyEq
      ((Form.continuous_dot continuous_id' continuous_const).continuousAt.tendsto.comp hx)
      ((Form.continuous_dot continuous_id' continuous_const).continuousAt.tendsto.comp hx)
    exact .of_forall fun n => ((hf n).eq hE).trans (eqn _)
  · intro U hu t
    exact le_of_tendsto_of_tendsto'
      (((Form.continuous_dot continuous_id' continuous_const).tendsto X).comp hx |>.sub_const _)
      (((call_continuous hi t).tendsto X).comp hx)
      (fun n => (hf n).bound hu t)

end closure
variable {β : Beta}

theorem integer_dense {p : (Fin 2 → ℝ) → Prop} (hc : IsClosed {z | p z})
    (hs : ∀ (c : ℝ) z, p z → p (c • z))
    (hi : ∀ z : Fin 2 → ℤ, IsCoprime (z 0) (z 1) → p (fun i => z i)) (x) : p x := by
  have line (t : ℝ) : p ![t,1] := by
    refine Rat.denseRange_cast.induction_on t ?_ (fun q => ?_)
    · exact hc.preimage (show Continuous (fun u : ℝ => ![u,1]) from
        continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
    convert hs (q.den : ℝ)⁻¹ _ (hi ![q.num,q.den] q.isCoprime_num_den) using 1
    ext i
    fin_cases i
    · simp [Rat.cast_def, div_eq_inv_mul]
    · simp [q.den_ne_zero]
  by_cases h : x 1 = 0
  · convert hs (x 0) _ (hi ![1,0] ⟨1,0,by simp⟩) using 1
    ext i; fin_cases i <;> simp [h]
  · convert hs (x 1) _ (line (x 0 / x 1)) using 1
    ext i; fin_cases i <;> simp; field_simp

public theorem of_integer_squares [API] {C : Sheet}
    [C.Ab] [C.Length] [C.Complete] {W : C.Ob}
    {D : Deg C.Cut (β.Form (Fin 2))} (hd : ∀ X, 0 ≤ X → (D.test X).Law)
    [Nonempty α] {s : α → β.Form (Fin 2)} {L : Label W.End α}
    (hm : ∀ X, Measurable (fun x => Form.dot X (s x)))
    (hi : Integrable s L.law)
    (hs : ∀ z : Fin 2 → ℤ, IsCoprime (z 0) (z 1) →
      let X := β.sq (fun i => z i)
      L.Scored (D.test X) (fun x => X.dot (s x)))
    (X) (hX : 0 ≤ X) :
    L.Scored (D.test X) (fun x => X.dot (s x)) := by
  induction X, hX using Form.psd_induction with
  | probe p =>
    refine integer_dense
      (p := fun z => L.Scored (D.test (β.sq z)) (fun x => (β.sq z).dot (s x)))
      ?_  ?_ hs p.vec
    · change IsClosed ((fun z => β.sq z) ⁻¹' {X | L.Scored (D.test X) (fun x => X.dot (s x))})
      apply IsClosed.preimage (show Continuous (fun z => β.sq (z : Fin 2 → ℝ)) from
        Form.continuous_sq (β.dims (Fin 2)) ())
      exact closed D L hm hi
    intro c z hz
    rw [show β.sq (c • z) = c^2 • β.sq z from
        Form.sq_smul (v := β.dims (Fin 2)) c () z, Deg.test_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hz.mul (sq_nonneg _)
  | add X Y hx hy ihx ihy =>
    rw [Deg.test_add]
    simp only [map_add, LinearMap.add_apply]
    exact ihx.add ihy (hd X hx) (hd Y hy)

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
