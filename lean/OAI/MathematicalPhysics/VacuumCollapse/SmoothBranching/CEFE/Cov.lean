module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# CEFE gauge covariance

Formulae for the Lorentz adjoint and the full gauge group action.
In particular we allow improper transformations (parity will be useful).
Completes the proof of `TransformAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cov

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

open SmoothBranching.Extensions
open scoped PolyFamily VRing

/-! ## Lorentz covariance -/

lemma lor_det_sq {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) : Q.det * Q.det = 1 := by
  apply mul_left_cancel₀ (sliced_eta 4).det_ne
  rw [mul_one, ← mul_assoc, mul_comm (det _)]
  simpa only [pull, det_mul, det_transpose] using congrArg det hQ

lemma lor_det {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) : Q.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [lor_det_sq hQ]; exact one_ne_zero)

lemma mdot_map {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) (v w : V 4) :
    mdot (Q *ᵥ v) (Q *ᵥ w) = mdot v w := by
  rw [mdot_eq_bil, mdot_eq_bil, ← bil_pull, hQ]

lemma skew_act (v w x : V 4) :
    (skew v w).act x = mdot w x • v - mdot v x • w := by vring

lemma smul_act (r : ℝ) (a : LorAlg) (v : V 4) : (r • a).act v = r • a.act v := by vring

lemma mdot_dual_skew (u v x y : V 4) :
    mdot ((skew u v).dual.act x) y = (legsMat (row4 u v x y)).det := by
  rw [det_succ_row_zero]
  simp only [det_fin_three, ← sum4_eq]
  vring

lemma mat_lorAd {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) (a : LorAlg) :
    (lorAd Q a).mat = Q * a.mat * Q⁻¹ := by
  apply LorAlg.mat_ofMat
  have h : eta 4 * Q = Q⁻¹ᵀ * eta 4 := by
    calc
      _ = Q⁻¹ᵀ * (Qᵀ * eta 4 * Q) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
          mat_mul_inv (lor_det hQ), transpose_one, one_mul]
      _ = _ := congrArg _ hQ
  rw [LorSkew, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ _ a.mat,
    transpose_mul, transpose_mul, a.lorSkew_mat, transpose_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc]

section
variable {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4)
include hQ

lemma act_lorAd (a : LorAlg) (v : V 4) :
    (lorAd Q a).act (Q *ᵥ v) = Q *ᵥ a.act v := by
  rw [← LorAlg.mat_mulVec, mat_lorAd hQ, ← mulVec_mulVec,
    inv_mulVec_mulVec₀ (lor_det hQ), ← mulVec_mulVec, LorAlg.mat_mulVec]

private lemma act_ext {a b : LorAlg} (h : ∀ v, a.act (Q *ᵥ v) = b.act (Q *ᵥ v)) : a = b := by
  refine LorAlg.mat_injective (Matrix.ext_of_mulVec_single fun i => ?_)
  rw [LorAlg.mat_mulVec, LorAlg.mat_mulVec, ← mulVec_inv_mulVec₀ (lor_det hQ) (Pi.single i 1), h]

lemma lorAd_skew (u v : V 4) : lorAd Q (skew u v) = skew (Q *ᵥ u) (Q *ᵥ v) := by
  refine act_ext hQ fun x => ?_
  rw [act_lorAd hQ, skew_act, skew_act, mdot_map hQ, mdot_map hQ,
    mulVec_sub, mulVec_smul, mulVec_smul]

private lemma dual_skew (u v : V 4) :
    (lorAd Q (skew u v)).dual = Q.det • lorAd Q (skew u v).dual := by
  refine act_ext hQ fun x => ext_bil_left (sliced_eta 4).det_ne fun y' => ?_
  rw [← mulVec_inv_mulVec₀ (lor_det hQ) y']
  generalize Q⁻¹ *ᵥ y' = y
  rw [lorAd_skew hQ, smul_act, act_lorAd hQ, bil_smul_left, ← mdot_eq_bil,
    ← mdot_eq_bil, mdot_map hQ, mdot_dual_skew, mdot_dual_skew, ← det_mul]
  congr 1
  ext i j
  fin_cases j <;> rfl

lemma dual_lorAd (a : LorAlg) : (lorAd Q a).dual = Q.det • lorAd Q a.dual := by
  have l := plin% (fun a => (lorAd Q a).dual)
  have r := plin% (fun a : LorAlg => Q.det • lorAd Q a.dual)
  have span : a = skew (row4 1 0 0 0) (join 0 a.1) +
      skew (row4 0 1 0 0) (row4 0 0 (-a.2 2) (a.2 1)) +
      skew (row4 0 0 1 0) (row4 0 0 0 (-a.2 0)) := by vring
  rw [span]
  simp only [l.map_add, r.map_add, dual_skew hQ]

end

/-! ## The connection-slot action -/

private lemma slots {h dh : Mat 6 6} {a v : TAlg} {d : ℝ} (hg : IsGauge h)
    (hm : v.mat * h = h * a.mat - dh)
    (hx : v.mat *ᵥ X = factor h • (h *ᵥ a.mat *ᵥ X) + d • (h *ᵥ X)) :
    v.e = gaugeM h *ᵥ a.e ∧
    v.lam = a.lam + mdot (shift h) a.e - d / factor h ∧
    v.γ.mat * quotientMap h =
      quotientMap h * (a.γ + skew a.e (shift h)).mat - quotientMap dh := by
  rw [hg.map_X] at hx
  have hz := a.skew_mat.mulVec_X_zero
  have he : v.e = factor h • (quotientMap h *ᵥ a.e) := by
    rw [← TAlg.middle_mulVec_X, hx, middle_add, middle_smul, middle_smul,
      middle_smul, middle_X, smul_zero, smul_zero, add_zero, hg.middle_map hz,
      TAlg.middle_mulVec_X]
  refine ⟨by rw [he, gaugeM, smul_mulVec], ?_, ?_⟩
  · apply neg_injective
    have bottom (u : TAlg) : (u.mat *ᵥ X) 1 = -u.lam := by rw [u.mulVec_X]; rfl
    rw [← bottom, hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg.bottom, bottom, hz,
      mul_zero, sub_zero, mul_inv_cancel_left₀ hg.factor_ne, TAlg.middle_mulVec_X,
      ← mdot_eq_bil, Pi.smul_apply, Pi.smul_apply, X_one, smul_eq_mul, smul_eq_mul]
    ring
  · refine ext_of_mulVec_single fun i => ?_
    generalize (Pi.single i 1 : V 4) = u
    have H := congrArg (fun m => middle (m *ᵥ ofMiddle u)) hm
    rw [← mulVec_mulVec, TAlg.middle_mulVec, hg.top, ofMiddle_zero,
      mul_zero, zero_smul, zero_add, ← quotientMap_mulVec, hg.bottom, ofMiddle_zero,
      ofMiddle_one, middle_ofMiddle, mul_zero, sub_zero, zero_sub, ← mdot_eq_bil, he,
      smul_smul, mul_right_comm, inv_mul_cancel₀ hg.factor_ne, one_mul,
      sub_mulVec, middle_sub, ← mulVec_mulVec, hg.middle_image,
      TAlg.middle_mulVec_ofMiddle, TAlg.mulVec_top, ofMiddle_zero, mul_zero, zero_sub,
      middle_ofMiddle, ← quotientMap_mulVec, mulVec_add, mulVec_smul] at H
    rw [← mulVec_mulVec, LorAlg.mat_mulVec, eq_sub_iff_add_eq.mpr H,
      sub_mulVec, ← mulVec_mulVec, LorAlg.mat_add, add_mulVec, LorAlg.mat_mulVec,
      LorAlg.mat_mulVec, skew_act, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul]
    simp only [neg_smul]
    abel

lemma gaugeA_slots {n : ℕ} {H : V n → Mat 6 6} {x : V n}
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (a : TAlg) (i : Fin n) :
    let h := H x
    let Q := quotientMap h
    let b := shift h
    let v := gaugeA h (pd i H x) a
    v.mat * h = h * a.mat - pd i H x ∧
    v.e = gaugeM h *ᵥ a.e ∧
    v.lam = a.lam + mdot b a.e - pd i (factor ∘ H) x / factor h ∧
    v.γ.mat * Q = Q * (a.γ + skew a.e b).mat - pd i (quotientMap ∘ H) x := by
  have dq : pd i (quotientMap ∘ H) x = quotientMap (pd i H x) := by
    let L := (plin% quotientMap).mk'.toContinuousLinearMap
    exact pd_clm_comp L hh
  rw [dq]
  -- Restrict along a line to apply four-dimensional formulae.
  let y (z : V 4) := x + z 0 • (Pi.single i 1 : V n)
  have p : DifferentiableAt ℝ (fun z : V 4 => z 0) 0 := differentiableAt_apply _ _
  have dy : DifferentiableAt ℝ y 0 := (differentiableAt_const _).add (p.smul (differentiableAt_const _))
  have y₀ : y 0 = x := by simp [y]
  have y₁ : pd 0 y 0 = Pi.single i 1 := by
    rw [pd_const_add, pd_smul_const p, pd_proj]
    simp
  have g := hg.self_of_nhds
  let K := H ∘ y
  have dk : DifferentiableAt ℝ K 0 := (show DifferentiableAt ℝ H (y 0) from y₀.symm ▸ hh).comp _ dy
  have kg : ∀ᶠ z in 𝓝 0, IsGauge (K z) := dy.continuousAt.eventually (by rw [y₀]; exact hg)
  have k₀ : K 0 = H x := congrArg H y₀
  have k₁ : pd 0 K 0 = pd i H x := by
    rw [pd_comp (by rwa [y₀]) dy, y₁, y₀]
    rfl
  have f₁ : pd 0 (factor ∘ K) 0 = pd i (factor ∘ H) x := by
    have ht : ContDiffAt ℝ 1 factor (H x) := cd_factor contDiffAt_id g.factor_ne
    change pd _ ((factor ∘ H) ∘ y) _ = _
    rw [pd_comp _ dy, y₁, y₀]
    · rfl
    · rw [y₀]
      exact (ht.differentiableAt one_ne_zero).comp x hh
  rw [← k₀, ← k₁, ← f₁]
  let A : Conn := fun _ _ => a.mat
  have eq : (gaugeA (K 0) (pd 0 K 0) a).mat = changeGauge A K 0 0 :=
    TAlg.mat_ofMat (skew_changeGauge (A := A) dk (kg.mono fun _ h => h.ortho) _ a.skew_mat)
  have m : (gaugeA (K 0) (pd 0 K 0) a).mat * K 0 = K 0 * a.mat - pd 0 K 0 := by
    rw [eq]
    exact changeGauge_mul kg.self_of_nhds.det_ne _
  refine ⟨m, slots kg.self_of_nhds m ?_⟩
  have t := e_changeGauge (A := A) dk kg 0
  rw [mulVec_add, mulVec_smul, mulVec_smul] at t
  rw [eq]
  exact t

private lemma ext_alg {a b : TAlg} (ht : ∀ u, (a.mat *ᵥ u) 0 = (b.mat *ᵥ u) 0)
    (hm : ∀ u, middle (a.mat *ᵥ u) = middle (b.mat *ᵥ u)) : a = b := by
  have t := ht Y₀
  rw [TAlg.mulVec_Y₀, TAlg.mulVec_Y₀] at t
  refine Prod.ext t (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa only [TAlg.middle_mulVec_X] using! hm X
  · simpa only [TAlg.middle_mulVec_Y₀] using! hm Y₀
  · change a.γ = b.γ
    refine LorAlg.mat_injective (ext_of_mulVec_single fun j => ?_)
    rw [LorAlg.mat_mulVec, LorAlg.mat_mulVec, ← a.middle_mulVec_ofMiddle, hm,
      TAlg.middle_mulVec_ofMiddle]

private lemma insert_top (i : Tcr) (a : LorAlg) (v : V 6) :
    ((insertJ i a).mat *ᵥ v) 0 = 0 := by
  rw [TAlg.mulVec_top]; vring

private lemma insert_mid (i : Tcr) (a : LorAlg) (v : V 6) :
    middle ((insertJ i a).mat *ᵥ v) = a.act (i.Ω • middle v - v 0 • i.n) := by
  rw [TAlg.middle_mulVec]; vring

lemma mat_gaugeA_zero {h : Mat 6 6} (hg : IsGauge h) (a : TAlg) :
    (gaugeA h 0 a).mat = h * a.mat * h⁻¹ := by
  rw [gaugeA, sub_zero, TAlg.mat_ofMat (hg.ortho.skew_conj a.skew_mat)]

lemma act_gaugeR {h : Mat 6 6} (hg : IsGauge h) (a : LorAlg) (v : V 4) :
    (gaugeR h a).act (factor h • (quotientMap h *ᵥ v)) =
      quotientMap h *ᵥ a.act v := by
  rw [gaugeR, smul_act, (plin% (lorAd (quotientMap h) a).act).map_smul,
    inv_smul_smul₀ hg.factor_ne, act_lorAd hg.quotientMap_pull]

lemma gauge_insertJ {h : Mat 6 6} (hg : IsGauge h) (i : Tcr) (a : LorAlg) :
    insertJ (gaugeI h i) (gaugeR h a) = gaugeA h 0 (insertJ i a) := by
  apply ext_alg
  · intro u
    rw [insert_top, mat_gaugeA_zero hg, ← mulVec_mulVec, ← mulVec_mulVec,
      hg.top, insert_top, mul_zero]
  · intro u
    rw [mat_gaugeA_zero hg, ← mulVec_mulVec, ← mulVec_mulVec,
      hg.middle_map (insert_top ..), insert_mid, insert_mid, ← act_gaugeR hg]
    have aux (v : V 6) :
        (gaugeI h i).Ω • middle (h *ᵥ v) - (h *ᵥ v) 0 • (gaugeI h i).n =
          factor h • (quotientMap h *ᵥ (i.Ω • middle v - v 0 • i.n)) := by
      rw [hg.middle_image, hg.top, gaugeI_Ω _ hg, gaugeI_n _ hg,
        mulVec_add, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul,
        mulVec_smul, mulVec_smul]
      rw [mul_smul, mul_smul, ← smul_sub, smul_add, smul_add (v 0),
        smul_comm i.Ω (v 0), add_sub_add_right_eq_sub]
    rw [← aux, mulVec_inv_mulVec₀ hg.det_ne]

/-! ## Current and divided curvature -/

lemma current_gauge (m : Mat 4 4) {h : Mat 6 6} (hg : IsGauge h) (s : Mat 4 4) :
    current (gaugeM h * m) ((factor h)⁻¹ ^ 2 • s) =
      gaugeCurrent h (current m s) := by
  have Y (y : Current) : legsMat (gaugeCurrent h y) =
      ((factor h)⁻¹ * (quotientMap h).det) • (quotientMap h * legsMat y) := rfl
  apply legsMat_injective
  rw [Y, legsMat_current, legsMat_current, pull_mul, gaugeM_pull hg, smul_pull,
    det_mul, gaugeM, det_smul, Fintype.card_fin, mat_inv_real_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  field_simp [hg.factor_ne]

lemma gaugeRaw_d {u : V 4 → Raw} {H : V 4 → Mat 6 6} {x : V 4}
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    (gaugeRaw u H x).d = factor (H x) • (u x).d := by
  have he i := (gaugeA_slots hh hg ((u x).A i) i).2.1
  have g := hg.self_of_nhds
  funext l k i j
  change _ = factor _ * (u x).d l k i j
  rw [Raw.d_mdot, Raw.d_mdot, gaugeRaw_r, map₂_get (lin_gaugeR _),
    gaugeRaw_A, gaugeRaw_A, he, he, gaugeM, smul_mulVec, smul_mulVec, act_gaugeR g,
    mdot_eq_bil, bil_smul_left, ← mdot_eq_bil, mdot_map g.quotientMap_pull]

/-! ## Composition -/

lemma gaugeI_one (i : Tcr) : gaugeI 1 i = i := by
  apply Tcr.vec_injective
  rw [gaugeI_vec, one_mulVec]

lemma gaugeI_mul (g h : Mat 6 6) (i : Tcr) :
    gaugeI (g*h) i = gaugeI g (gaugeI h i) := by
  apply Tcr.vec_injective
  rw [gaugeI_vec, gaugeI_vec, gaugeI_vec, mulVec_mulVec]

lemma gaugeA_one (a : TAlg) : gaugeA 1 0 a = a := by
  rw [gaugeA, one_mul, sub_zero, inv_one, mul_one, TAlg.ofMat_mat]

lemma gaugeA_comp {n : ℕ} {H G : V n → Mat 6 6} {x : V n}
    (hh : DifferentiableAt ℝ H x) (hg : DifferentiableAt ℝ G x)
    (hh' : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (i : Fin n) (a : TAlg) :
    gaugeA (G x) (pd i G x) (gaugeA (H x) (pd i H x) a) =
      gaugeA (G x * H x) (pd i (fun z => G z * H z) x) a := by
  have e := (gaugeA_slots hh hh' a i).1
  conv_rhs => rw [gaugeA]
  rw [gaugeA, pd_matrix_mul hg hh, Matrix.mul_inv_rev,
    show (G x * H x * a.mat - (pd i G x * H x + G x * pd i H x)) =
      (G x * (gaugeA (H x) (pd i H x) a).mat - pd i G x) * H x from by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_sub]; abel,
    Matrix.mul_assoc, ← Matrix.mul_assoc (H x), mat_mul_inv hh'.self_of_nhds.det_ne, one_mul]

lemma gaugeR_one (a : LorAlg) : gaugeR 1 a = a := by
  rw [gaugeR, factor_one, inv_one, one_smul, quotientMap_one, lorAd,
    inv_one, one_mul, mul_one, LorAlg.ofMat_mat]

lemma gaugeR_mul {g h : Mat 6 6} (hg : IsGauge g) (hh : IsGauge h) (a : LorAlg) :
    gaugeR (g*h) a = gaugeR g (gaugeR h a) := by
  apply LorAlg.mat_injective
  simp only [gaugeR, LorAlg.mat_smul, mat_lorAd (hg.mul hh).quotientMap_pull,
    mat_lorAd hg.quotientMap_pull, mat_lorAd hh.quotientMap_pull]
  rw [hg.quotientMap_mul hh, hg.factor_mul hh, mul_inv, Matrix.mul_inv_rev,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

lemma gaugeRaw_one (u : V 4 → Raw) : gaugeRaw u (fun _ => 1) = u := by
  funext z
  simp only [gaugeRaw, gaugeRawAt, parts, pd_const, gaugeA_one, gaugeI_one, map₂, gaugeR_one]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma gaugeRaw_comp (u : V 4 → Raw) {H G : V 4 → Mat 6 6} {x : V 4}
    (hh : DifferentiableAt ℝ H x) (hg : DifferentiableAt ℝ G x)
    (hh' : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (hg' : ∀ᶠ z in 𝓝 x, IsGauge (G z)) :
    gaugeRaw (gaugeRaw u H) G x = gaugeRaw u (fun z => G z * H z) x := by
  simp only [gaugeRaw, gaugeRawAt, parts, Raw.I, Raw.A, Raw.r, map₂,
    gaugeA_comp hh hg hh', gaugeI_mul, gaugeR_mul hg'.self_of_nhds hh'.self_of_nhds]

lemma linear_gaugeRes (h : Mat 6 6) : IsLinearMap ℝ (gaugeRes h) := by poly_fam

lemma cd_gaugeRes {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
    {h : S → Mat 6 6} {r : S → Res} (hh : ContDiffAt ℝ k h x) (hg : IsGauge (h x))
    (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun z => gaugeRes (h z) (r z)) x := by
  poly_fam [factor]
  all_goals first | assumption | exact hg.factor_ne | exact hg.det_ne |
    exact hg.det_quotientMap | exact cd_factor hh hg.factor_ne

/-! ## Action on the rescaled-curvature equations

For the G equation view r as a map from the leg representation
(with connection γ+λ) to weight-zero vectors (with connection γ).
Under gauge the nilpotent shift perturbs the two connections, producing
the triangular term mixing in H.
-/

private lemma mixed_conn
    {M Q r s : V 4 → Mat 4 4} {x : V 4} {i : Fin 4} {A B C D : Mat 4 4}
    (hm : DifferentiableAt ℝ M x) (hq : DifferentiableAt ℝ Q x)
    (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ s x)
    (he : (fun z => s z * M z) =ᶠ[𝓝 x] (fun z => Q z * r z))
    (hM : pd i M x = M x * C - D * M x)
    (hQ : pd i Q x = Q x * A - B * Q x) :
    (pd i s x + (B * s x - s x * D)) * M x =
      Q x * (pd i r x + (A * r x - r x * C)) := by
  have h := he.pd_eq (i := i)
  have e : s x * M x = Q x * r x := he.eq_of_nhds
  rw [pd_matrix_mul hs hm, pd_matrix_mul hq hr, hM, hQ,
    Matrix.mul_sub, ← Matrix.mul_assoc, e] at h
  rw [Matrix.add_mul, eq_sub_of_add_eq h]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, e]
  abel

private lemma weight_conn {f : V 4 → ℝ} {Q : V 4 → Mat 4 4}
    {x : V 4} {i : Fin 4} {A B : Mat 4 4} {l m : ℝ}
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ Q x)
    (hne : f x ≠ 0)
    (hQ : pd i Q x = Q x * A - B * Q x) (hm : m = l - pd i f x / f x) :
    pd i (fun z => f z • Q z) x =
      (f x • Q x) * (A + l • 1) - (B + m • 1) * (f x • Q x) := by
  rw [pd_fun_smul hf hq, hQ, smul_sub, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [smul_comm (f x) m, hm, sub_smul, smul_smul (_ / f x), div_mul_cancel₀ _ hne]
  abel

private def hdPair (a : TAlg) (r : LorAlg) : HP := (r.act a.e, r.dual.act a.e)

private lemma gaugeG_op (h : Mat 6 6) (a : TAlg) (r d : LorAlg) :
    gaugeG h (d + a.op r) (hdPair a r) =
      gaugeR h (d + ((a.γ + skew a.e (shift h)).br r -
        (a.lam + mdot (shift h) a.e) • r)) := by
  rw [gaugeG]
  refine congrArg _ ?_
  generalize shift h = b
  vring

private lemma gaugeR_mat {h : Mat 6 6} (hg : IsGauge h) (r : LorAlg) :
    (gaugeR h r).mat * gaugeM h = quotientMap h * r.mat := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, LorAlg.mat_mulVec, gaugeM, smul_mulVec,
    act_gaugeR hg, ← mulVec_mulVec, LorAlg.mat_mulVec]

private lemma mat_op (a r : LorAlg) (l : ℝ) :
    (a.br r - l • r).mat = a.mat * r.mat - r.mat * (a.mat + l • 1) := by
  rw [LorAlg.mat_sub, LorAlg.mat_br, LorAlg.mat_smul, Matrix.mul_add,
    Matrix.mul_smul, mul_one, sub_add_eq_sub_sub]

private lemma gaugeG_step {r s : V 4 → LorAlg} {H : V 4 → Mat 6 6} {x : V 4}
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ s x)
    (he : ∀ z, s z = gaugeR (H z) (r z)) (a : TAlg) (i : Fin 4) :
    pd i s x + (gaugeA (H x) (pd i H x) a).op (s x) =
      gaugeG (H x) (pd i r x + a.op (r x)) (hdPair a (r x)) := by
  let g := hg.self_of_nhds
  obtain ⟨hl,hQ⟩ := (gaugeA_slots hh hg a i).2.2
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at hQ
  let Q := quotientMap ∘ H
  have hf := diff_factor hh g.factor_ne
  have hq : DifferentiableAt ℝ Q x :=
    (plin% quotientMap).mk'.toContinuousLinearMap.differentiableAt.comp x hh
  have hM := weight_conn hf hq g.factor_ne hQ hl
  have mr : pd i (fun z => (r z).mat) x = (pd i r x).mat := pd_clm_comp LorAlg.matCL hr
  have ms : pd i (fun z => (s z).mat) x = (pd i s x).mat := pd_clm_comp LorAlg.matCL hs
  apply LorAlg.mat_injective
  have u := isUnit_iff_ne_zero.mpr (gaugeM_det g)
  apply (show Function.Injective (fun t : Mat 4 4 => t * gaugeM (H x)) from
    Function.LeftInverse.injective (g := fun t => t * (gaugeM (H x))⁻¹)
      (fun _ => Matrix.mul_nonsing_inv_cancel_right _ _ u))
  beta_reduce
  rw [gaugeG_op, gaugeR_mat g, TAlg.op, LorAlg.mat_add, mat_op, LorAlg.mat_add, mat_op,
    ← mr, ← ms]
  exact mixed_conn (hf.fun_smul hq) hq
    (LorAlg.matCL.differentiableAt.comp x hr) (LorAlg.matCL.differentiableAt.comp x hs)
    (hg.mono fun z hz => by beta_reduce; rw [he]; exact gaugeR_mat hz _) hM hQ

private lemma gaugeH_pair {h : Mat 6 6} (hg : IsGauge h)
    {a a' : TAlg} (he : a'.e = gaugeM h *ᵥ a.e) (r : LorAlg) :
    hdPair a' (gaugeR h r) = gaugeH h (hdPair a r) := by
  have hd : (gaugeR h r).dual = (quotientMap h).det • gaugeR h r.dual := by
    rw [gaugeR, gaugeR, (plin% LorAlg.dual).map_smul, dual_lorAd hg.quotientMap_pull,
      smul_comm]
  rw [hdPair, he, gaugeM, smul_mulVec, act_gaugeR hg, hd, smul_act, act_gaugeR hg]
  rfl

private def ghMap (h : Mat 6 6) (v : LorAlg × HP) : LorAlg × HP :=
  (gaugeG h v.1 v.2, gaugeH h v.2)

private def forcing (i : Tcr) (y : V 4) : LorAlg × HP :=
  ((skew i.n y).dual, (0, -(i.Ω • y)))

private lemma forcing_map {h : Mat 6 6} (hg : IsGauge h) (i : Tcr) (y : V 4) :
    forcing (gaugeI h i) (gaugeY h y) = ghMap h (forcing i y) := by
  have aux (b : V 4) :
      (skew i.n y).dual + skew b 0 - (skew b (-(i.Ω • y))).dual =
        (skew (i.n + i.Ω • b) y).dual := by vring
  simp only [forcing, ghMap, gaugeG, gaugeH, gaugeY, gaugeI_n _ hg, gaugeI_Ω _ hg,
    mulVec_zero, mulVec_neg, mulVec_smul, aux]
  have hs (v : V 4) := (plin% (skew v))
  rw [(hs _).map_smul, (plin% LorAlg.dual).map_smul, ← lorAd_skew hg.quotientMap_pull,
    dual_lorAd hg.quotientMap_pull, smul_smul, mul_assoc,
    lor_det_sq hg.quotientMap_pull, mul_one, gaugeR,
    smul_neg, smul_smul (factor h * _), smul_smul,
    mul_mul_mul_comm, mul_inv_cancel₀ hg.factor_ne, one_mul, mul_comm i.Ω]

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]

private lemma cyc_pair (f : Fin 4 → Fin 4 → Fin 4 → E)
    (g : Fin 4 → Fin 4 → Fin 4 → F) (p : Fin 4) :
    cyc (fun i j k => (f i j k, g i j k)) p = (cyc f p, cyc g p) := by
  fin_cases p <;> rfl

private lemma cyc_sum (f g : Fin 4 → Fin 4 → Fin 4 → E) (p : Fin 4) :
    cyc (fun i j k => f i j k + g i j k) p = cyc f p + cyc g p := by
  have t (i j k) : (f i j k + g i j k) + (f j k i + g j k i) + (f k i j + g k i j) =
      (f i j k + f j k i + f k i j) + (g i j k + g j k i + g k i j) := by abel
  simp only [cyc, t]
  fin_cases p <;> rfl

private lemma cyc_shift (f : Fin 4 → Fin 4 → Fin 4 → E) :
    cyc (fun i j k => f j k i) = cyc f := by
  unfold cyc
  refine congrArg tri ?_
  funext i j k
  abel

private lemma cyc_map [Module ℝ E] [Module ℝ F] {L : E → F} (hL : IsLinearMap ℝ L)
    (f : Fin 4 → Fin 4 → Fin 4 → E) (p : Fin 4) :
    cyc (fun i j k => L (f i j k)) p = L (cyc f p) := by
  simp only [cyc, ← hL.map_add]
  fin_cases p <;> rfl

end

private def ghTerm (u : V 4 → Raw) (x : V 4) (i j k : Fin 4) : LorAlg × HP :=
  ((pd i (fun z => (u z).r) x).get j k + ((u x).A i).op ((u x).r.get j k),
    hdPair ((u x).A i) ((u x).r.get j k))

private lemma gh_eq (u : V 4 → Raw) (x : V 4) (Y : Current) (p : Fin 4) :
    ((unsplitAt u x Y).G p, (unsplitAt u x Y).H p) =
      cyc (ghTerm u x) p + forcing (u x).I (Y p) := by
  unfold ghTerm
  rw [cyc_pair, cyc_sum, cyc_shift (fun i j k => hdPair ((u x).A k) ((u x).r.get i j))]
  have f : forcing (u x).I (Y p) = (gSource (u x).I Y p, -(hTarget (u x).I.Ω Y p)) := by
    simp only [forcing, gSource, hTarget, Prod.neg_mk, neg_zero]
  rw [f]
  refine Prod.ext rfl ?_
  exact sub_eq_add_neg _ _

section
variable {u : V 4 → Raw} {H : V 4 → Mat 6 6} {x : V 4}
    (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
include hu hh hg

lemma diff_gaugeRaw : DifferentiableAt ℝ (gaugeRaw u H) x := by
  have hc : ContDiffAt ℝ 1 (fun z => gaugeRawAt (H z.1) (parts H z.1) z.2) (x, u x) := by
    have hp : ContDiffAt ℝ 1 (parts H) x :=
      contDiffAt_pi.mpr fun i => hh.pd i le_rfl
    exact cd_gaugeRawAt ((hh.of_le (by decide)).comp (x, u x) contDiffAt_id.fst)
      hg.self_of_nhds (hp.comp (x, u x) contDiffAt_id.fst) contDiffAt_id.snd
  exact (hc.differentiableAt one_ne_zero).comp (f := fun z => (z, u z)) x (differentiableAt_id.prodMk hu)

private lemma term_map (i j k : Fin 4) :
    ghTerm (gaugeRaw u H) x i j k = ghMap (H x) (ghTerm u x i j k) := by
  have hd := hh.differentiableAt (by decide)
  have dr : DifferentiableAt ℝ (fun z => (u z).r) x := hu.snd.snd
  have ds : DifferentiableAt ℝ (fun z => (gaugeRaw u H z).r) x :=
    (diff_gaugeRaw hu hh hg).snd.snd
  have e (z) : (gaugeRaw u H z).r.get j k = gaugeR (H z) ((u z).r.get j k) := by
    rw [gaugeRaw_r, map₂_get (lin_gaugeR _)]
  rw [ghTerm, ghTerm, ← pd_get dr, ← pd_get ds, gaugeRaw_A]
  refine Prod.ext (gaugeG_step hd hg (diff_get dr j k) (diff_get ds j k) e ((u x).A i) i) ?_
  simp only [ghMap]
  rw [e]
  exact gaugeH_pair hg.self_of_nhds (gaugeA_slots hd hg ((u x).A i) i).2.1 _

private lemma gh_map (Y : Current) (p : Fin 4) :
    let z := unsplitAt (gaugeRaw u H) x (gaugeCurrent (H x) Y)
    let w := unsplitAt u x Y
    (z.G p, z.H p) = ghMap (H x) (w.G p, w.H p) := by
  have e : ghTerm (gaugeRaw u H) x = fun i j k => ghMap (H x) (ghTerm u x i j k) := by
    funext i j k
    exact term_map hu hh hg i j k
  have l := plin% (ghMap (H x))
  dsimp only
  rw [gh_eq, gh_eq, gaugeRaw_I, gaugeCurrent, forcing_map hg.self_of_nhds,
    e, cyc_map l, ← l.map_add]

lemma unsplit_gaugeRaw [GaugeAPI] (Y : Current) :
    unsplitAt (gaugeRaw u H) x (gaugeCurrent (H x) Y) =
      gaugeRes (H x) (unsplitAt u x Y) := by
  have dg := diff_gaugeRaw hu hh hg
  have g := hg.self_of_nhds
  have da : DifferentiableAt ℝ (rawConn u) x :=
    differentiableAt_pi.mpr fun i => TAlg.matCL.differentiableAt.comp x
      (differentiableAt_pi.mp hu.snd.fst i)
  have dt : DifferentiableAt ℝ (rawTr u) x := Tcr.vecCL.differentiableAt.comp x hu.fst
  have ca : rawConn (gaugeRaw u H) =ᶠ[𝓝 x] changeGauge (rawConn u) H := by
    filter_upwards [hh.eventually (by decide), eventually_eventually_nhds.mpr hg] with z h k
      using gaugeRaw_conn u (h.differentiableAt (by decide)) k
  have ct : rawTr (gaugeRaw u H) = fun z => H z *ᵥ rawTr u z := funext fun z => gaugeI_vec ..
  have gh := gh_map hu hh hg Y
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_
    (Prod.ext (funext fun p => congrArg Prod.fst (gh p)) (funext fun p => congrArg Prod.snd (gh p))))
  · change (unsplitAt _ _ _).E i = gaugeI _ ((unsplitAt _ _ _).E i)
    apply Tcr.vec_injective
    rw [E_vec dg, gaugeI_vec, E_vec hu, ct, D_congr ca.eq_of_nhds (EventuallyEq.refl _ _),
      D_changeGauge g.det_ne (hh.differentiableAt (by decide)) dt]
  · change (unsplitAt _ _ _).F = map₂ (gaugeA (H x) 0) (unsplitAt u x Y).F
    refine Two.ext fun i j => TAlg.mat_injective ?_
    rw [F_mat dg, F_congr ca, F_changeGauge da hh g.det_ne, gaugeRaw_I, gaugeRaw_r,
      map₂_get (lin_gaugeR _), gauge_insertJ g, map₂_get (plin% (gaugeA (H x) 0)),
      mat_gaugeA_zero g, mat_gaugeA_zero g, F_mat hu, Matrix.mul_sub, Matrix.sub_mul]

end

theorem provider [GaugeAPI] : TransformAPI where
  dual_lorAd := dual_lorAd
  mat_lorAd := mat_lorAd
  gauge_insertJ := gauge_insertJ
  gaugeA_slots := gaugeA_slots
  current_gauge _ := current_gauge _
  pullRawAt_d := pullRawAt_d
  gaugeRaw_d := gaugeRaw_d
  gaugeRaw_one := gaugeRaw_one
  gaugeRaw_comp := gaugeRaw_comp
  pullRaw_gaugeRaw u _ _ _ hy hh _ := pullRaw_gaugeRaw u hy hh
  linear_gaugeRes := linear_gaugeRes
  linear_pullRes := linear_pullRes
  cd_gaugeRes := cd_gaugeRes
  cd_pullRes := cd_pullRes
  unsplit_gaugeRaw hu hh hg := unsplit_gaugeRaw hu hh hg
  unsplit_pullRaw := unsplit_pullRaw
  d₁_pull := d₁_pull
  d₂_pull := d₂_pull

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.Cov.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cov
