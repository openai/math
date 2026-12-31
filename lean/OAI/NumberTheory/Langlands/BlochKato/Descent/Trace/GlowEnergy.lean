module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Glow
public import OAI.NumberTheory.Langlands.BlochKato.Descent.EulerPaste
public import OAI.NumberTheory.Langlands.BlochKato.Descent.FinGrid
import OAI.Probability.Langlands.CallSquare

/-!
# Energy identity on external thermal glows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section ArithmeticIntersections.Packet Set _root_.MeasureTheory EulerLaw

variable {D : DivSys} {F : Fam D}

namespace Trace

open Probability.Langlands

variable [Fam.BasicAPI] [Fam.AxisAPI] [F.Sound]
abbrev χ (m : F.Model) := m.chi.toReal
variable {q : D → ℝ} (T : ∀ d, χ (F.line d) = q d)

variable [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E] [CutOK E]
variable {Ω : Type} [PartialOrder Ω] [Fintype Ω] [MeasurableSpace Ω]
variable [MeasurableSingletonClass Ω]
variable {X : External F E} {d e : D} {x y : Score E} {m n : F.Model}
variable (H : Crisp X) (hd : 0 ≤ d)
variable {G : Grid Ω E} {f g : Ω → ℝ}
include T H hd
lemma price (hf : G.Realizes x f) (hx : Glow X d x m) (e) :
    χ (twist e m) = ∫ a, q (f a • d + e) ∂G.law := by
  unfold χ
  rw [(hx.trace H hd hf e).chi (fun _ => F.ax.finiteChi_line _), EReal.toReal_coe]
  simp_rw [show ∀ d, (F.line d).chi.toReal = q d from T]
  rw [integral_fintype]
  · simp
  · exact .of_finite

lemma solo (fx : x.FiniteStep) (hx : Glow X d x m)
    (quad : ∀ t : ℝ, q (t • d) = t ^ 2 * q d) :
    χ m = x.d2 0 ^ 2 * q d := by
  obtain ⟨_,_,_,_,_,G,f,_,hf,-⟩ := finite_pair fx fx
  rw [hf.d2 G.realizes_zero, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simpa [quad,integral_mul_const] using price T H hd hf hx 0

variable {I : ℝ} (pol : ∀ t : ℝ, q (t • d + e) = q (t • d) + q e + I*t)
include pol

lemma inc_price (hf : G.Realizes x f) (hx : Glow X d x m) :
    inc χ e m = ∫ a, q e + I*f a ∂G.law := by
  have a := price T H hd hf hx 0
  simp only [twist_zero,add_zero] at a
  rw [inc,price T H hd hf hx,a, ← integral_sub .of_finite .of_finite]
  simp_rw [pol, add_assoc, add_sub_cancel_left]

private lemma call_eq (hf : G.Realizes x f) (hg : G.Realizes y g)
    (hx : Glow X d x m) (hy : Glow X d y n) :
    call χ d e m n = fun t => I * callPayoff (G.law.map (fun a => g a - f a)) t := by
  ext t
  rw [call,inc_price T H hd pol hg hy,
    inc_price T H hd pol (hg.inf (hf.addConst t)) (hy.inf_grid H.toStandard (hx.shift t) hd hg (hf.addConst t)),
    callPayoff, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    ← integral_const_mul, ← integral_sub .of_finite .of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp
  rw [add_sub_add_left_eq_sub,←mul_sub,sub_inf,sub_self,max_comm,sub_add_eq_sub_sub]

lemma energy_eq (fx : x.FiniteStep) (fy : y.FiniteStep)
    (hx : Glow X d x m) (hy : Glow X d y n) :
    2 * energy χ d e m n = I * x.d2 y ^ 2 := by
  obtain ⟨_,_,_,_,_,G,f,g,hf,hg⟩ := finite_pair fx fy
  have neg : G.law.map (fun a => g a - f a) = (G.law.map (fun a => f a - g a)).map Neg.neg := by
    rw [Measure.map_map measurable_neg (measurable_of_finite _)]
    simp [Function.comp_def]
  have two : MemLp id 2 (G.law.map (fun a => f a - g a)) :=
    (memLp_map_measure_iff (by fun_prop) (measurable_of_finite _).aemeasurable).mpr .of_discrete
  rw [energy,call_eq T H hd pol hf hg hx hy,call_eq T H hd pol hg hf hy hx,neg,
    hf.d2 hg, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    integral_const_mul, integral_const_mul, add_comm,← mul_add,mul_left_comm,
    ← integral_sq_eq_callPayoff two,
    integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]

lemma radius_eq (fx : x.FiniteStep) (fy : y.FiniteStep)
    (hx : Glow X d x m) (hy : Glow X d y n) :
    radius χ d e m n = Real.sqrt I * x.d2 y := by
  rw [radius,energy_eq T H hd pol fx fy hx hy, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ x.d2 y from Real.sqrt_nonneg _)]

end Trace
end Descent
end OAI.NumberTheory.Langlands.BlochKato
