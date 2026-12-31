module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Jet lemmas useful for treating phases

This file supplements `CPU.Cb.Jet`.

Suppose `φ` is typed `p` at cost `a` (typically negative).
If we switch to a finer scale `q ≥ p`, the cost improves to
`a + (q - p)` for the **centered** phase. Thus
at scale `q ≥ p - a`, both the centered phase and
`Micro.cis ∘ φ` are typed at zero cost.

We also give rules to help with circumstances in which some
low derivatives are smaller than the given type alone would indicate
(e.g. small phase gradient). See Ch5–8.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Param Ultra
open scoped ContDiff FastInstances FastInstances.Normed

variable [Scale]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
variable {p q a d : Hy ℝ} {x : Hy E} {f : Hy (E → F)} {k : Hy ℕ}

/-! ## Refined bounds -/

lemma Jet.of_val_iter (cf : Ev (ContDiffAt ℝ k f x)) (v : ‖f x‖ ≲[sub] hh ^ a)
    (h : ∀ j : Hy ℕ, Ev (j + 1 ≤ k) →
      ‖iteratedFDeriv ℝ (j + 1) f x‖ ≲[sub] hh ^ (a - ↑(j + 1) * p)) :
    Jet k p a f x := by
  refine ⟨cf, fun j hj => ?_⟩
  by_cases e : Ev (j = 0)
  · refine .trans (.of_ev_eq ?_) (v.trans (.of_ev_eq ?_))
    · exact e.mono fun hz => by rw [hz, norm_iteratedFDeriv_zero]
    · exact e.mono fun hz => by rw [hz, Nat.cast_zero, zero_mul, sub_zero]
  have e' : Ev (j - 1 + 1 = j) := (ev_not.mpr e).mono fun hz => by omega
  have h' := h (j - 1) ((e'.and hj).mono fun ⟨h1, h2⟩ => h1.le.trans h2)
  refine .trans (.of_ev_eq ?_) (h'.trans (.of_ev_eq ?_))
  · exact e'.mono fun e => by rw [e]
  · exact e'.mono fun e => by rw [e]

lemma Jet.of_val_fderiv (cf : Ev (ContDiffAt ℝ k f x)) (v : ‖f x‖ ≲[sub] hh ^ a)
    (h : Jet (k - 1) p (a - p) (fderiv ℝ f) x) :
    Jet k p a f x := by
  refine .of_val_iter cf v fun j hj => ?_
  have hj' : Ev (j ≤ k - 1) := hj.mono fun e => by omega
  have t := h.iter hj'
  simp only [norm_iteratedFDeriv_fderiv] at t
  exact t.trans (.of_ev_eq (.of_forall (by
    intro; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _), sub_add_eq_sub_sub])))

lemma Typed.of_val_fderiv (cf : ∀ k : Hy ℕ, Std YY k → Ev (ContDiffAt ℝ k f x))
    (v : ‖f x‖ ≲[sub] hh ^ a) (h : Typed p (a - p) (fderiv ℝ f) x) :
    Typed p a f x :=
  fun _ hk => .of_val_fderiv (cf _ hk) v (h _ (hk.map (· - 1)))

lemma Typed.center_of_fderiv (cf : ∀ k : Hy ℕ, Std YY k → Ev (ContDiffAt ℝ k f x))
    (h : Typed p (a - p) (fderiv ℝ f) x) :
    Typed p a (fun y => f y - f x) x := by
  apply Typed.of_val_fderiv
  · exact fun _ hk => (cf _ hk).mono fun c => c.sub contDiffAt_const
  · simp only [sub_self, norm_zero]; exact .zero
  · exact h.congr (.of_forall (Filter.Eventually.of_forall fun _ => fderiv_sub_const _))

variable [Fact Scale.Ok]

lemma Jet.finer (h : Jet k p a f x) (hp : Ev (p ≤ q))
    (hd : Ev (d ≤ a + (q - p))) (v : ‖f x‖ ≲[sub] hh ^ d) :
    Jet k q d f x := by
  refine .of_val_iter h.cd v fun j hj =>
    (h.iter hj).trans (scaleOk.rpow_le ?_)
  filter_upwards [hp, hd] with i l m
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [m, mul_le_mul_of_nonneg_left l (show 0 ≤ (j : ℝ) by positivity)]

lemma Typed.finer (h : Typed p a f x) (hp : Ev (p ≤ q))
    (hd : Ev (d ≤ a + (q - p))) (v : ‖f x‖ ≲[sub] hh ^ d) :
    Typed q d f x :=
  fun _ hk => (h.jet hk).finer hp hd v

lemma Jet.center_finer (h : Jet k p a f x) (hp : Ev (p ≤ q))
    (hd : Ev (d ≤ a + (q - p))) :
    Jet k q d (fun y => f y - f x) x :=
  h.center.finer hp hd (by simp only [sub_self, norm_zero]; exact .zero)

lemma Typed.center_finer (h : Typed p a f x) (hp : Ev (p ≤ q))
    (hd : Ev (d ≤ a + (q - p))) :
    Typed q d (fun y => f y - f x) x :=
  fun _ hk => (h.jet hk).center_finer hp hd

/-- Precomposition with a type-zero map, without a size constraint
on the constant term. -/
lemma Typed.precomp_zero {g : Hy (F → G)} (hg : Typed p a g (f x))
    (hp : Ev (0 ≤ p)) (hf : Typed 0 0 (fun y => f y - f x) x) :
    Typed p a (fun y => g (f y)) x :=
  hg.comp_centered (hf.finer hp (.of_forall (by intro; rw [sub_zero, zero_add]))
    (by simp only [sub_self, norm_zero]; exact .zero))

namespace Mic
variable {y : Hy E}

lemma typed_of_fderiv (h : Mic q x y)
    (hf : ∀ z : Hy E, Mic q x z → Typed p a f z)
    (hd : ∀ z : Hy E, Mic q x z → Typed q (d - q) (fderiv ℝ f) z)
    (v : ‖f x‖ ≲[sub] hh ^ d) :
    Typed q d f y := by
  have hm := h.mean_value fun z hz =>
    show Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[sub] hh ^ (d - q) from
      ⟨((hf z hz).jet (.const 1)).cd.mono (fun c => c.differentiableAt (by simp)),
        (hd z hz).val⟩
  have hv : ‖f y - f x‖ ≲[sub] hh ^ d :=
    hm.trans (((Budget.Bound.refl _).mul h.bound).trans
      (.of_ev_eq (scaleOk.pos.mono fun hp => by rw [← Real.rpow_add hp, sub_add_cancel])))
  refine .of_val_fderiv (fun _ hk => ((hf y h).jet hk).cd) ?_ (hd y h)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hv.add v)
  exact .of_forall (norm_le_norm_sub_add _ _)

lemma typed_finer (h : Mic q x y)
    (hf : ∀ z : Hy E, Mic q x z → Typed p a f z)
    (hp : Ev (p ≤ q)) (e : Ev (d ≤ a + (q - p))) (v : ‖f x‖ ≲[sub] hh ^ d) :
    Typed q d f y :=
  h.typed_of_fderiv hf (fun z hz => (hf z hz).fderiv.mono hp (e.mono fun _ => by linarith)) v

lemma typed_finer₂ (h : Mic q x y)
    (hf : ∀ z : Hy E, Mic q x z → Typed p a f z)
    (hp : Ev (p ≤ q)) (e : Ev (d ≤ a + 2 * (q - p)))
    (v : ‖f x‖ ≲[sub] hh ^ d)
    (v' : ‖fderiv ℝ f x‖ ≲[sub] hh ^ (d - q)) :
    Typed q d f y :=
  h.typed_of_fderiv hf (fun _ hz =>
    hz.typed_finer (fun z hz => (hf z hz).fderiv) hp (e.mono fun _ => by linarith) v') v

lemma typed_center_finer (h : Mic q x y)
    (hf : ∀ z : Hy E, Mic q x z → Typed p a f z)
    (hp : Ev (p ≤ q)) (e : Ev (d ≤ a + (q - p))) :
    Typed q d (fun z => f z - f x) y :=
  h.typed_finer (fun z hz => (hf z hz).sub (.const (hf x (.refl x)).val))
    hp e (by simp only [sub_self, norm_zero]; exact .zero)

end Mic

/-! ## Complex operations -/

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {g : Hy (E → ℂ)}

lemma Jet.csmul (hg : Jet k p d g x) (hf : Jet k p a f x) (hk : Std YY k) :
    Jet k p (d + a) (fun y => g y • f y) x :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hf hk

lemma Typed.csmul (hg : Typed p d g x) (hf : Typed p a f x) :
    Typed p (d + a) (fun y => g y • f y) x :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hf
end

section
variable [StarAddMonoid F] [StarModule ℝ F] [ContinuousStar F]

protected lemma Jet.star (hf : Jet k p a f x) :
    Jet k p a (fun y => star (f y)) x :=
  hf.map (starL' ℝ).toContinuousLinearMap

protected lemma Typed.star (hf : Typed p a f x) :
    Typed p a (fun y => star (f y)) x :=
  hf.map (starL' ℝ).toContinuousLinearMap
end

/-! ## Oscillations -/

lemma cis_typed (t : Hy ℝ) : Typed 0 0 Micro.cis t := by
  have at₀ : Typed 0 0 Micro.cis 0 :=
    (Warm.of_std (P := fun _ => True) (.const 0) (.of_forall trivial)).typed (.const _) <|
      .of_forall (fun _ _ => Micro.contDiff_cis.contDiffAt)
  have at_t : Typed 0 0 (fun y => Micro.cis (-t + y)) t :=
    Typed.shift (by simpa only [neg_add_cancel] using at₀)
  have c : Typed 0 0 (fun _ => Micro.cis t) t :=
    .const (by simp only [Micro.norm_cis, Real.rpow_zero]; rfl)
  simpa only [add_zero, ← Micro.cis_add, add_neg_cancel_left] using c.mul at_t

variable {φ : Hy (E → ℝ)}

protected lemma Jet.cis (h : Jet k p 0 (fun y => φ y - φ x) x) (hk : Std YY k) :
    Jet k p 0 (fun y => Micro.cis (φ y)) x :=
  ((cis_typed _).jet hk).comp_centered h hk

protected lemma Typed.cis (h : Typed p 0 (fun y => φ y - φ x) x) :
    Typed p 0 (fun y => Micro.cis (φ y)) x :=
  (cis_typed _).comp_centered h

lemma Jet.cis_finer (h : Jet k p a φ x) (hp : Ev (p ≤ q))
    (e : Ev (0 ≤ a + (q - p))) (hk : Std YY k) :
    Jet k q 0 (fun y => Micro.cis (φ y)) x :=
  (h.center_finer hp e).cis hk

lemma Typed.cis_finer (h : Typed p a φ x) (hp : Ev (p ≤ q))
    (e : Ev (0 ≤ a + (q - p))) :
    Typed q 0 (fun y => Micro.cis (φ y)) x :=
  (h.center_finer hp e).cis

lemma Typed.cis_of_fderiv (cf : ∀ k : Hy ℕ, Std YY k → Ev (ContDiffAt ℝ k φ x))
    (h : Typed p (-p) (fderiv ℝ φ) x) :
    Typed p 0 (fun y => Micro.cis (φ y)) x :=
  (Typed.center_of_fderiv cf (h.congr_cost (.of_forall (zero_sub _).symm))).cis

/-! ## Using coordinate derivatives -/

variable {I : Type} [Fintype I] [DecidableEq I] {x : Hy (I → ℝ)}
  {f : Hy ((I → ℝ) → F)} {φ : Hy ((I → ℝ) → ℝ)}

lemma Jet.fderiv_of_pd (h : ∀ i : I, Jet k p a (pd i f) x) :
    Jet k p a (fderiv ℝ f) x := by
  let m : (I → F) →L[ℝ] (I → ℝ) →L[ℝ] F :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ (I → ℝ) F (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.proj i)
  refine ((Jet.pi (f := fun y i => pd i f y) h).map m).congr ?_
  refine .of_forall (Filter.Eventually.of_forall fun y => ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [m, sum_apply, fderiv_apply_eq_sum_pd]
  rfl

lemma Typed.fderiv_of_pd (h : ∀ i : I, Typed p a (pd i f) x) :
    Typed p a (fderiv ℝ f) x :=
  fun _ hk => .fderiv_of_pd fun i => (h i).jet hk

lemma Typed.cis_of_pd (cf : ∀ k : Hy ℕ, Std YY k → Ev (ContDiffAt ℝ k φ x))
    (h : ∀ i : I, Typed p (-p) (pd i φ) x) :
    Typed p 0 (fun y => Micro.cis (φ y)) x :=
  Typed.cis_of_fderiv cf (.fderiv_of_pd h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
