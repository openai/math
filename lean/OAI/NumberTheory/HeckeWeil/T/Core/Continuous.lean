module
public import OAI.NumberTheory.HeckeWeil.T.Core.Compact

/-!
# Power seminorm continuity

A soft triangle inequality amounts to subadditivity after a suitable
power-exponential. An upper bound then gives continuity.
Apply to operator costs and prices of tensors under entry variation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open Filter Topology
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Exponential at temperature w. -/
def normOut (w : ℝ) (x : WithBot ℝ) : ℝ :=
  expBot (scaleBot w⁻¹ x)

lemma normOut_add (w : ℝ) (x y : WithBot ℝ) :
    normOut w (x + y) = normOut w x * normOut w y := by
  simp [normOut, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add]

lemma normOut_nonneg (w) (x) : 0 ≤ normOut w x := OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _

lemma normOut_pos (w) (x) : 0 < normOut w x ↔ x ≠ ⊥ := by simp [normOut]

lemma normOut_strictMono {w} (h : 0 < w) : StrictMono (normOut w) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.comp (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono (inv_pos.mpr h))

lemma normOut_soft {w} (h : 0 < w) {I : Type*} [Fintype I] (f : I → WithBot ℝ) :
    normOut w (soft w f) = ∑ i, normOut w (f i) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h.ne' _

lemma continuous_normOut {w} (h : 0 < w) : Continuous (normOut w) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_expBot.comp (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot (inv_pos.mpr h))

lemma log_normOut {w} (h : w ≠ 0) (x) :
    scaleBot w (logBot (normOut w x)) = x := by
  rw [normOut, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel₀ h, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma continuous_of_soft {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    {f g : A → WithBot ℝ} {w} (hw : 0 ≤ w)
    (hf : ∀ x : Bool → A, f (∑ i, x i) ≤ soft w (fun i => f (x i)))
    (hg : Continuous g) (hg0 : g 0 = ⊥) (h : ∀ x, f x ≤ g x) :
    Continuous f := by
  obtain ⟨v, hv⟩ := exists_gt w
  have hv0 := hw.trans_lt hv
  suffices hc : Continuous (fun x => normOut v (f x)) from
    ((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot hv0).comp (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot.comp hc)).congr
      (fun x => log_normOut hv0.ne' _)
  have hsub (x y) : normOut v (f x) - normOut v (f y) ≤ normOut v (g (x - y)) := by
    let b : Bool → A := fun i => if i then x - y else y
    have H := (normOut_strictMono hv0).monotone ((hf b).trans (soft_mono_width hw hv.le _))
    rw [normOut_soft hv0] at H
    refine le_trans (sub_le_iff_le_add.mpr ?_) ((normOut_strictMono hv0).monotone (h _))
    simpa [b] using H
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have e (u : A → A) (hu : Continuous u) (he : u x = 0) :
      Tendsto (fun y => normOut v (g (u y))) (𝓝 x) (𝓝 0) := by
    change Tendsto ((normOut v ∘ g) ∘ u) _ _
    simpa [Function.comp, he, hg0, show normOut v ⊥ = 0 from rfl] using
      (((continuous_normOut hv0).comp hg).comp hu).tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hmax := (e (· - x) (by fun_prop) (sub_self x)).max
    (e (x - ·) (by fun_prop) (sub_self x))
  rw [max_self] at hmax
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hmax
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨le_max_of_le_left (hsub ..), le_max_of_le_right (hsub ..)⟩

variable {K X Y : Type} [Field K]

lemma Tariff.continuous_charge (C : Tariff K) : Continuous C.charge :=
  (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot C.pos).comp OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot

variable [Finite X] [Finite Y]

lemma Tariff.feeOp_sum {I : Type} [Fintype I] (C : Tariff K) (A : I → Matrix Y X K) :
    C.feeOp (∑ i, A i) ≤ soft (C.c + C.c) (fun i => C.feeOp (A i)) := by
  let := Fintype.ofFinite X
  refine (C.feeOp_le ..).mpr fun T => ?_
  have e : mv (∑ i, A i) T = ∑ i, mv (A i) T := by
    ext
    simp only [mv_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e, ← soft_const_add]
  exact (C.mass_sum _).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono (add_nonneg C.c_nonneg C.c_nonneg)
    fun i => C.mass_mv ..)

variable [TopologicalSpace K]

variable {C : Tariff K}

lemma Tariff.continuous_mass (hc : Continuous C.scalar) :
    Continuous (C.mass (X := X)) := by
  let := Fintype.ofFinite X
  rw [funext (C.mass_eq (X := X))]
  exact (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft C.c_nonneg).comp (continuous_pi fun x =>
    hc.comp (continuous_apply x))

variable [IsTopologicalAddGroup K]

lemma Tariff.continuous_feeOp (hc : Continuous C.scalar) :
    Continuous (C.feeOp (X := X) (Y := Y)) := by
  apply continuous_of_soft (add_nonneg C.c_nonneg C.c_nonneg) C.feeOp_sum _ _ C.feeOp_bound
  · exact (Tariff.continuous_mass hc).comp (by fun_prop)
  · exact C.mass_zero

lemma continuous_of_sum_rule {f : (X → K) → WithBot ℝ}
    (hc : Continuous C.scalar) {w} (hw : 0 ≤ w)
    (hf : ∀ {I : Type} [Fintype I] (x : I → X → K),
      f (∑ i, x i) ≤ soft w (fun i => f (x i)))
    (hs : ∀ a T, f (a • T) ≤ C.scalar a + f T) : Continuous f := by
  let := Fintype.ofFinite X
  let e (x : X) : X → K := Pi.single x 1
  apply continuous_of_soft (g := fun T => soft w (fun x => C.scalar (T x) + f (e x)))
    hw hf
  · exact (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw).comp (continuous_pi fun x =>
      (hc.comp (continuous_apply x)).add continuous_const)
  · simp
  · intro T
    have h1 : ∑ x, T x • e x = T := by
      ext; simp [Finset.sum_apply, e, Pi.single_apply]
    exact (congrArg f h1).symm.le.trans
      ((hf _).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun x => hs ..))

lemma Price.continuous_tensor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Price E C) (hc : Continuous C.scalar) (L : Layout E X) :
    Continuous (P.val L) := by
  have hv : L.supp ⊆ insert (0 : E) L.finite_supp.toFinset :=
    fun x hx => Or.inr (L.finite_supp.mem_toFinset.mpr hx)
  have h := P.fold (Finset.insert_nonempty 0 L.finite_supp.toFinset)
  exact continuous_of_sum_rule hc h.nonneg
    (fun _ => h.bound (by rw [Finset.coe_insert]; exact hv) _) fun a T => (P.val_smul ..).le

end OAI.NumberTheory.HeckeWeil.T
