module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Trace.GlowEnergy
import OAI.Probability.Langlands.CallSquare

/-!
# Sensitivity of external thermal price to slot profile

A change of scale `d → d+e` is supported on `e`. The exact energy at
resolution e depends only on that change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section ArithmeticIntersections.Packet Set _root_.MeasureTheory EulerLaw

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
variable {Ω : Type} [PartialOrder Ω] [Fintype Ω] [MeasurableSpace Ω]

structure Curve (X : External F E) (G : Grid Ω E) (f : Ω → ℝ) (u : ℝ → D) (m : F.Model) : Prop where
  fmono : Monotone f
  mono : Monotone u
  eqn (e) : (twist e m).val = F.bd (X.stair G (fun a => u (f a) + e))

variable [MeasurableSingletonClass Ω] [CutOK E]
variable {X : External F E} {d e : D} {x : Score E} {m n : F.Model}
variable {G : Grid Ω E} {f : Ω → ℝ} {u v : ℝ → D}
variable (H : External.Standard E)
include H

lemma Glow.curve (hx : Glow X d x m) (hd : 0 ≤ d) (hf : G.Realizes x f) :
    Curve X G f (fun r => r • d) m :=
  ⟨hf.mono, fun _ _ h => smul_le_smul_of_nonneg_right h hd, (glow_grid H hd hf).mp hx⟩

namespace Curve

open Probability.Langlands

omit H
variable (p : Curve X G f u m) (q : Curve X G f v n)
include p

omit [MeasurableSingletonClass Ω] [CutOK E] in
lemma tw (e) : Curve X G f (fun t => u t + e) (twist e m) := by
  refine ⟨p.fmono, p.mono.add_const e, fun c => ?_⟩
  rw [← twist_add,p.eqn]
  simp only [add_assoc,add_comm c e]

omit [MeasurableSingletonClass Ω] [CutOK E] in
lemma val : m.val = F.bd (X.stair G (u ∘ f)) := by
  simpa [Function.comp_def] using p.eqn 0

include q
omit [MeasurableSingletonClass Ω] [CutOK E] in
lemma le (h : ∀ a, u (f a) ≤ v (f a)) : m ≤ n := by
  change m.val ≤ n.val
  rw [p.val,q.val]
  exact F.bd.monotone (X.stair_mono G h)

omit [MeasurableSingletonClass Ω] [CutOK E] in
lemma near (g : Ω → ℝ) (hd : 0 ≤ d) (h : ∀ a, v (f a) = u (f a) + g a • d) :
    Near d m n := by
  obtain ⟨r,hr⟩ := (finite_range (fun a => |g a|)).bddAbove
  have b a : |g a| ≤ max r 0 := (hr (mem_range_self a)).trans (le_max_left _ _)
  refine Near.of_bound (le_max_right r 0) (p.le (q.tw _) (fun a => ?_)) (q.le (p.tw _) (fun a => ?_))
  · rw [h,add_assoc,←add_smul]
    exact le_add_of_nonneg_right (smul_nonneg (by linarith [(abs_le.mp (b a)).1]) hd)
  · rw [h]
    gcongr
    exact (abs_le.mp (b a)).2

include H in
lemma inf (h : ∀ a, u (f a) ≤ v (f a) ∨ v (f a) ≤ u (f a)) :
    Curve X G f (u ⊓ v) (m ⊓ n) := by
  refine ⟨p.fmono, p.mono.inf q.mono, fun e => ?_⟩
  rw [OrderIso.map_inf,Fam.Model.val_inf,p.eqn,q.eqn, ←F.bd_inf]
  simp only [Pi.inf_apply,inf_add]
  apply congrArg
  exact (X.stair_inf H G ((p.mono.comp p.fmono).add_const e) ((q.mono.comp q.fmono).add_const e)
    (fun a => (h a).imp (add_le_add_left · e) (add_le_add_left · e))).symm

omit q
variable (k : Crisp X)
include k
lemma trace :
    m.TraceClear (X.stair G (u ∘ f))
      (fun a => G.law.real {a}) (fun a => F.line (u (f a))) := by
  refine ⟨p.val.symm,clear_stair k p.fmono p.mono, ?_, by simp [G.total,k.top], ?_⟩
  · obtain ⟨r,hr⟩ := (Set.finite_range f).bddBelow
    rw [X.stair_ge k.toStandard _ p.fmono p.mono]
    refine (F.line (u r)).large.mono (le_iSup_of_le r ?_)
    simp [show {a | r ≤ f a} = univ from eq_univ_of_forall (fun a => hr (mem_range_self _)),
      External.block]
  · exact fun w => X.bulk_stair k.toStandard G w (p.mono.comp p.fmono)

open Trace
variable [Fam.BasicAPI] [Fam.AxisAPI] [F.Sound]
variable {Q : D → ℝ} (T : ∀ d, χ (F.line d) = Q d)
include T

lemma price : χ m = ∫ a, Q (u (f a)) ∂G.law := by
  unfold χ
  rw [(p.trace k).chi (fun _ => F.ax.finiteChi_line _), EReal.toReal_coe]
  simp_rw [show ∀ d, (F.line d).chi.toReal = Q d from T]
  rw [integral_fintype]
  · simp
  · exact .of_finite

lemma inc_price (e : D) :
    inc χ e m = ∫ a, Q (u (f a) + e) - Q (u (f a)) ∂G.law := by
  rw [inc,(p.tw e).price k T,p.price k T,integral_sub .of_finite .of_finite]

include q
variable (hd : 0 ≤ d) {I : ℝ}
variable (pol : ∀ (y : D) (t : ℝ),
    Q (y + t • d + e) - Q (y + t • d) - (Q (y + e) - Q y) = I*t)
include hd pol

private lemma call_eq (g : Ω → ℝ) (h : ∀ a, v (f a) = u (f a) + g a • d) :
    call χ d e m n = fun t => I * callPayoff (G.law.map g) t := by
  ext t
  have mono (y : D) : Monotone (fun t : ℝ => y + t • d) :=
    fun _ _ h => add_le_add_right (smul_le_smul_of_nonneg_right h hd) y
  have c := q.inf k.toStandard (p.tw (t • d)) (fun a => by
    rw [h]; exact (le_total (g a) t).imp (fun r => mono _ r) (fun r => mono _ r))
  rw [call,q.inc_price k T,c.inc_price k T,
    callPayoff, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    ← integral_const_mul, ← integral_sub .of_finite .of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp
  rw [h, ← (mono _).map_inf]
  rw [← sub_sub_sub_cancel_right _ _ (Q (u (f a) + e) - Q (u (f a))), pol, pol, ← mul_sub,
    sub_inf, sub_self,max_comm]

lemma energy_eq (g : Ω → ℝ) (h : ∀ a, v (f a) = u (f a) + g a • d) :
    2 * energy χ d e m n = I * ∫ a, g a ^ 2 ∂G.law := by
  have h' : ∀ a, u (f a) = v (f a) + (-g a) • d := fun a => by rw [h,neg_smul,add_neg_cancel_right]
  have neg : G.law.map (fun a => -g a) = (G.law.map g).map Neg.neg :=
    (Measure.map_map measurable_neg (measurable_of_finite _)).symm
  have two : MemLp id 2 (G.law.map g) :=
    (memLp_map_measure_iff (by fun_prop) (measurable_of_finite _).aemeasurable).mpr .of_discrete
  rw [energy,p.call_eq q k T hd pol g h,q.call_eq p k T hd pol _ h',neg,
    integral_const_mul, integral_const_mul, ← mul_add,mul_left_comm,
    ← integral_sq_eq_callPayoff two,
    integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]

end Curve

namespace Glow

variable {c : D} (hc : 0 ≤ c) (hd : 0 ≤ d)
include hc hd

lemma near_add (fx : x.FiniteStep) (hm : Glow X c x m) (hn : Glow X (c+d) x n) :
    Near d m n := by
  obtain ⟨_,_,_,_,_,G,f,_,hf,-⟩ := finite_pair fx fx
  exact (hm.curve H hc hf).near (hn.curve H (add_nonneg hc hd) hf) f hd (fun a => smul_add ..)

omit H
open Trace
variable [Fam.BasicAPI] [Fam.AxisAPI] [F.Sound]
variable (k : Crisp X)
variable {Q : D → ℝ} (T : ∀ d, χ (F.line d) = Q d)
include k T

lemma radius_add (fx : x.FiniteStep) (hm : Glow X c x m) (hn : Glow X (c+d) x n)
    {I : ℝ} (pol : ∀ (y : D) (t : ℝ),
      Q (y + t • d + e) - Q (y + t • d) - (Q (y + e) - Q y) = I*t) :
    radius χ d e m n = Real.sqrt I * x.d2 0 := by
  obtain ⟨_,_,_,_,_,G,f,_,hf,-⟩ := finite_pair fx fx
  rw [radius,(hm.curve k.toStandard hc hf).energy_eq (hn.curve k.toStandard (add_nonneg hc hd) hf)
    k T hd pol f (fun a => smul_add ..),hf.d2 G.realizes_zero]
  simp only [sub_zero]
  exact Real.sqrt_mul' _ (integral_nonneg fun _ => sq_nonneg _)

end Glow

end Descent
end OAI.NumberTheory.Langlands.BlochKato
