import OAI.RepresentationTheory.Graded.SemidirectProduct

/-!
Commutativity simplifies the gauge action in the Chevalley–Eilenberg complex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Classical TensorProduct

namespace JetCharts.AbelianGauge
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

lemma tau_inv {N : Type} [Group N] (R : DilationGroup N) (f : R.O) :
    R.tau True (R.regular.reg_inv.pull f) = -R.tau True f := by
  let i := R.regular.reg_inv.pull
  obtain ⟨_, _, a, b, h⟩ := R.regular.coproductExpansion f
  have eps (v) : ev 1 (i v) = ev 1 v := by
    change ev (1⁻¹) v = _
    rw [inv_one]
  have e : ∑ j, a j * i (b j) = ev 1 f • 1 := ev_ext fun x => by
    simp only [map_sum, map_mul, map_smul, map_one, smul_eq_mul, mul_one]
    have k := h x x⁻¹
    rw [inv_mul_cancel] at k
    exact k.symm
  have z := congrArg (R.tau True) e
  rw [map_sum, map_smul, DilationGroup.tau_one, smul_zero] at z
  simp only [R.tau_mul True trivial, eps, Finset.sum_add_distrib] at z
  rw [←add_eq_zero_iff_eq_neg]
  convert z using 1
  congr 1
  · rw [←h.counit_l]
    simp only [map_sum, map_smul]; rfl
  · rw [←h.counit_r]
    simp only [map_sum, map_smul]

variable {N P G : Type} [CommGroup N] [CommGroup P] [Group G]

lemma form_d (R : DilationGroup N) (x : R.Form True) : (R.form True).d x = 0 := by
  induction x using (R.tau_gen True).induction with
  | scalar => exact (derives_d _).scalar _
  | add => simp [*]
  | mul => rw [d_mul]; simp [*]
  | gen f =>
    obtain ⟨_, _, a, b, h⟩ := R.regular.coproductExpansion f
    have h' : CoproductExpansion f b a := fun x y => by rw [mul_comm,h]; simp_rw [mul_comm _ (ev x _)]
    apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
    dsimp only
    rw [smul_zero, two_smul]
    nth_rw 1 [R.d_tau True h]
    rw [R.d_tau True h', ←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => add_eq_zero_iff_eq_neg.mpr (R.tau_skew True trivial _ _)

variable {R : DilationGroup N} {S : DilationGroup P} {O : CoordinateRing G}
variable (B : SemidirectProduct S R O)

lemma forms_ad (g : G) (x : R.Form True) : B.reductiveAction.forms True g x = x := by
  have e : (B.reductiveAction.arrow g⁻¹).formMap (p := True) id = AlgHom.id ℂ _ := by
    apply (R.tau_gen True).ext
    intro f
    rw [←B.reductiveAction.forms_eq, B.reductiveAction.forms_tau, AlgHom.id_apply]
    refine congrArg (R.tau True) (ev_ext fun n => ?_)
    rw [B.reductiveAction.ev_coords, show B.reductiveAction.ad g⁻¹ n = n from
      B.inc_inj (by rw [B.inc_reductiveAction_ad,mul_comm _ (B.inc n),mul_inv_cancel_right])]
  exact DFunLike.congr_fun e x

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Complex ℂ V} {ρ : RationalRep S.O V}

lemma swapMatrix (g : G) : B.diagonalAction ρ g = (ρ (B.con g)).lTensor _ := by
  refine LinearMap.ext fun t => ?_
  induction t with
  | add => simp [*]
  | tmul => simp [forms_ad]

lemma invariantHomogeneous (tr : ∀ g v, ρ (B.con g) v = v) (t) : t ∈ B.sections ρ := by
  intro g
  rw [swapMatrix, show ρ (B.con g) = LinearMap.id from LinearMap.ext (tr g)]
  simp

lemma ce_d (h : S.CompatibleAction D ρ) (tr : ∀ n v, ρ (B.inc n) v = v) (hz : ∀ v, D.d v = 0)
    (x : B.sections ρ) : (B.ce h).d x = 0 := by
  refine Subtype.ext ?_
  rw [B.ce_d]
  change _ = 0
  induction x.val with
  | add => simp [*]
  | tmul a v =>
    have hv : v ∈ (B.onN ρ).invariants := fun n => tr n v
    have e := (R.twistingCochain_tau True).d_tmul_inv (B.compatibleAction h) a hv
    rw [form_d, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero] at e
    exact e

end JetCharts.AbelianGauge

end

end OAI.Geometry.ExoticSphere
