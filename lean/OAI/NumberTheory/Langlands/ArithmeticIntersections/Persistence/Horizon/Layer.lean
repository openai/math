module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Integrated states a.e. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
open _root_.Filter _root_.Topology Arith EN

variable {K : LabelKit} {R : Arith} [HaveSys]
    {v : R.Place} {F : Regs K.groupoid R} (D : Horizon v F)
    {A B C : Lab K}

/-- Pointwise evaluation for general integrated states. Only meaningful
almost everywhere (but agrees with `eval` everywhere for regular states). -/
def layer (e : v.Eval) (x : State D.loc A) : State (D.fiber e) A :=
  Classical.epsilon fun y => v.sections.rep (D.rep x) e = D.image e y

namespace Valid
variable {D} (h : D.Valid)
include h

lemma layer {x : State D.loc A} (hx : D.reg x) (e) :
    D.layer e x = D.eval e x :=
  (D.image e).inj .. |>.mp ((Classical.epsilon_spec
    (p := fun y => v.sections.rep (D.rep x) e = D.image e y) ⟨_,h.eval e _ hx⟩).symm.trans
    (h.eval e _ hx))

lemma layer_rep (x : State D.loc A) :
    ∀ᵐ e ∂v.law, v.sections.rep (D.rep x) e = D.image e (D.layer e x) := by
  obtain ⟨u,hu,hux⟩ := mem_closure_iff_seq_limit.mp (h.good.dense_reg A x)
  obtain ⟨f,-,hf⟩ := v.sections.subseq_tendsto
    ((D.rep.continuous A).continuousAt.tendsto.comp hux)
  filter_upwards [hf] with e he
  apply Classical.epsilon_spec
    (p := fun y => v.sections.rep (D.rep x) e = D.image e y)
  obtain ⟨y,hy⟩ := ((D.image e).closed A).mem_of_tendsto he
    (Eventually.of_forall fun n => ⟨_,(h.eval e _ (hu (f n))).symm⟩)
  exact ⟨y,hy.symm⟩

lemma layer_tendsto {u : ℕ → State D.loc A} {x : State D.loc A}
    (hu : Tendsto u atTop (𝓝 x)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ᵐ e ∂v.law, Tendsto (fun n => D.layer e (u (f n))) atTop (𝓝 (D.layer e x)) := by
  obtain ⟨f,hf,a⟩ := v.sections.subseq_tendsto
    ((D.rep.continuous A).continuousAt.tendsto.comp hu)
  refine ⟨f,hf.tendsto_atTop, ?_⟩
  filter_upwards [a, h.layer_rep x, MeasureTheory.ae_all_iff.mpr (fun n => h.layer_rep (u n))]
    with e he hx ha
  rw [tendsto_iff_dist_tendsto_zero] at he ⊢
  simpa [Function.comp_def, hx, ha, (D.image e).dist_eq] using he

private theorem operation
    (op : State D.loc A → State D.loc B → State D.loc C)
    (atOp : ∀ e, State (D.fiber e) A → State (D.fiber e) B → State (D.fiber e) C)
    (hreg : ∀ x y, D.reg x → D.reg y →
      D.reg (op x y) ∧ ∀ e, D.eval e (op x y) = atOp e (D.eval e x) (D.eval e y))
    (x : State D.loc A) (y : State D.loc B)
    (ct : Continuous (fun z : _ × _ => op z.1 z.2) := by fun_prop)
    (ce : ∀ e, Continuous (fun z : _ × _ => atOp e z.1 z.2) := by fun_prop) :
    ∀ᵐ e ∂v.law, D.layer e (op x y) = atOp e (D.layer e x) (D.layer e y) := by
  obtain ⟨u,hu,hux⟩ := mem_closure_iff_seq_limit.mp (h.good.dense_reg A x)
  obtain ⟨w,hw,hwy⟩ := mem_closure_iff_seq_limit.mp (h.good.dense_reg B y)
  obtain ⟨f,hf,ax⟩ := h.layer_tendsto hux
  obtain ⟨g,hg,ay⟩ := h.layer_tendsto (hwy.comp hf)
  obtain ⟨i,hi,az⟩ := h.layer_tendsto ((ct.continuousAt.tendsto.comp
    (hux.prodMk_nhds hwy)).comp (hf.comp hg))
  filter_upwards [ax,ay,az] with e hx hy hz
  refine tendsto_nhds_unique hz ?_
  refine ((ce e).continuousAt.tendsto.comp ((hx.comp (hg.comp hi)).prodMk_nhds
    (hy.comp hi))).congr (fun n => ?_)
  simp only [Function.comp_apply]
  have b := hreg _ _ (hu (f (g (i n)))) (hw (f (g (i n))))
  rw [h.layer (hu _), h.layer (hw _), h.layer b.1, b.2]

theorem layer_split (x : State D.loc (A.prod B)) :
    ∀ᵐ e ∂v.law, split (D.layer e x) = (D.layer e (split x).1, D.layer e (split x).2) := by
  have l := h.operation (fun x _ => (split x).1) (fun _ x _ => (split x).1)
    (fun x _ hx _ => ⟨(h.good.reg_split hx).1, fun e => by rw [h.good.eval_split e hx]⟩) x x
  have r := h.operation (fun x _ => (split x).2) (fun _ x _ => (split x).2)
    (fun x _ hx _ => ⟨(h.good.reg_split hx).2, fun e => by rw [h.good.eval_split e hx]⟩) x x
  filter_upwards [l,r] with e a b
  rw [a,b]

theorem layer_push (g : Lab.Gate A B) (x : State D.loc A) :
    ∀ᵐ e ∂v.law, D.layer e (push g x) = push g (D.layer e x) :=
  h.operation (fun x _ => push g x) (fun _ x _ => push g x)
    (fun _ _ hx _ => ⟨h.good.reg_push _ hx, fun e => h.good.eval_push e _ hx⟩) x x

theorem layer_tens (x : State D.loc A) (y : State D.loc B) :
    ∀ᵐ e ∂v.law, D.layer e (x ⊗ₑ y) = D.layer e x ⊗ₑ D.layer e y :=
  h.operation (fun x y => x ⊗ₑ y) (fun _ x y => x ⊗ₑ y)
    (fun _ _ hx hy => ⟨h.good.reg_tens hx hy, fun e => h.good.eval_tens e hx hy⟩) x y

attribute [local fun_prop] Continuous.interp

theorem layer_interp (x y : State D.loc A) (t) :
    ∀ᵐ e ∂v.law, D.layer e (interp x y t) = interp (D.layer e x) (D.layer e y) t :=
  h.operation (fun x y => interp x y t) (fun _ x y => interp x y t)
    (fun _ _ hx hy => ⟨h.good.reg_interp _ hx hy, fun e => h.good.eval_interp e _ hx hy⟩) x y

theorem layer_warm (x : State D.loc A) (t) :
    ∀ᵐ e ∂v.law, D.layer e (warm x t) = warm (D.layer e x) t :=
  h.operation (fun x _ => warm x t) (fun _ x _ => warm x t)
    (fun _ _ hx _ => ⟨h.good.reg_warm _ hx, fun e => h.good.eval_warm e _ hx⟩) x x

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
