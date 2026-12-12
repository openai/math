module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic

/-!
# Continuous extension of piecewise linear profiles to momentum space
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Momentum Filter

private lemma cont_add (c : ℝ) : Continuous (fun x : EReal => x + c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x,c)) (by simp) (by simp)).tendsto.comp
    (continuousAt_id.prodMk_nhds tendsto_const_nhds)

private lemma exists_extension (f : PL) :
    ∃ g : Momentum → EReal, Continuous g ∧ ∀ x, g (of x) = f x := by
  induction f using PL.induction with
  | pair a =>
    refine ⟨fun P => P.coord a.site + a.b,
      (cont_add _).comp (continuous_coord _), fun x => ?_⟩
    simp [Pair.apply_def]
  | sup f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.sup cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_max]⟩
  | inf f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.inf cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_min]⟩

/-- Extension to momentum space. -/
def eval (f : PL) : Momentum → EReal := (exists_extension f).choose

@[fun_prop] lemma continuous_eval (f : PL) : Continuous f.eval :=
  (exists_extension f).choose_spec.1


@[simp high] lemma eval_of (f : PL) (x : Plane) : f.eval (of x) = f x :=
  (exists_extension f).choose_spec.2 x

lemma eval_origin (f : PL) : f.eval 0 = f 0 := eval_of _ _

lemma eval_eq (f : PL) {g : Momentum → EReal} (cg : Continuous g) (h : ∀ x, (f x : EReal) = g (of x))
    (P : Momentum) : f.eval P = g P :=
  denseRange_of.induction_on P (isClosed_eq f.continuous_eval cg) fun x => (eval_of f x).trans (h x)

@[simp] lemma eval_pair (a : Pair) (P : Momentum) :
    a.pl.eval P = P.coord a.site + a.b :=
  eval_eq _ ((cont_add _).comp (continuous_coord _)) (by simp [Pair.apply_def]) P

@[simp] lemma eval_const (c : ℝ) (P : Momentum) : (PL.const c).eval P = c :=
  eval_eq _ continuous_const (by simp) P

@[simp] lemma eval_zero (P : Momentum) : (0 : PL).eval P = 0 := eval_const 0 P

lemma eval_mono {f g : PL} (h : f ≤ g) (P : Momentum) : f.eval P ≤ g.eval P := by
  refine denseRange_of.induction_on P (isClosed_le f.continuous_eval g.continuous_eval) ?_
  simpa only [eval_of, EReal.coe_le_coe_iff]

@[simp] lemma eval_sup (f g : PL) (P : Momentum) :
    (f ⊔ g).eval P = max (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.sup g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_max]) P

@[simp] lemma eval_inf (f g : PL) (P : Momentum) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.inf g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_min]) P

@[simp] lemma eval_neg (f : PL) (P : Momentum) : (-f).eval P = - f.eval P :=
  eval_eq _ f.continuous_eval.neg (by simp) P

@[simp] lemma eval_smul (f : PL) (c : ℝ) (P : Momentum) :
    (c • f).eval P = c * f.eval P := by
  have hc : Continuous fun X => (c : EReal) * f.eval X :=
    continuous_iff_continuousAt.mpr fun X =>
      EReal.Tendsto.const_mul (f.continuous_eval.tendsto X) (by simp) (by simp)
  exact eval_eq _ hc (by simp) P

lemma eval_add_const (f : PL) (c : ℝ) (P : Momentum) :
    (f + PL.const c).eval P = f.eval P + c :=
  eval_eq _ ((cont_add _).comp f.continuous_eval) (by simp) P

end OAI.NumberTheory.ExtendedRiemannHypothesis.PL
