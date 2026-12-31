module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Second form and the Gauss-Codazzi constraint identities

Proofs, assembled into `makeSecondAPI`.

The Gauss-Codazzi proof is pointwise at the regularity given in that file.
We use the curvature commutator for the connection along a map. Its mixed
pairings against vector fields along the map can be written in terms of
*scalar* derivatives and pairings of covariant derivatives. For Gauss we
compare to the same formula intrinsically (along the identity for the
induced metric); by Koszul's formula the quantities being differentiated
agree locally. Splitting off the normal components gives the second-form
terms. For Codazzi take the mixed pairing against the normal, so the
derivatives are already derivatives of the second form. Finally contract
by writing traces in the adapted frame of coordinate tangents and unit
normal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

section
open SmoothBranching.Extensions
open scoped TensorRing.Gen
open _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Second form: evaluation and naturality -/

namespace Second

open Coord
variable {l m n : ℕ} {g : V n → Mat n n} {f : V m → V n} {x : V m}

lemma bil_second (g : V n → Mat n n) (hf : ContDiffAt ℝ 2 f x)
    (ν : V n) (u v : V m) :
    bil (second g f x ν) u v = -bil (g (f x)) ν
      (fderiv ℝ (fderiv ℝ f) x u v +
        christApply g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) := by
  rw [← sum_smul_single_one u]
  simp only [bil_sum_left, bil_smul_left, map_sum, map_smul, sum_apply, smul_apply,
    christApply_sum_left, christApply_smul_left,
    ← Finset.sum_add_distrib, ← smul_add, bil_sum_right, bil_smul_right,
    ← Finset.sum_neg_distrib, ← mul_neg]
  refine Finset.sum_congr rfl fun i _ => congrArg (u i * ·) ?_
  rw [← sum_smul_single_one v]
  simp only [map_sum, map_smul, christApply_sum_right, christApply_smul_right,
    ← Finset.sum_add_distrib, ← smul_add, bil_sum_right, bil_smul_right,
    ← Finset.sum_neg_distrib, ← mul_neg]
  refine Finset.sum_congr rfl fun j _ => congrArg (v j * ·) ?_
  rw [bil_single, ← pd_pd_eq hf]
  rfl

lemma second_precomp {e : V l → V m} {x : V l} {ν : V n}
    (hg : IsMetricAt 1 g (f (e x))) (hf : ContDiffAt ℝ 2 f (e x))
    (he : ContDiffAt ℝ 2 e x)
    (hn : (jacmat f (e x))ᵀ *ᵥ (g (f (e x)) *ᵥ ν) = 0) :
    second g (f ∘ e) x ν = pull (second g f (e x) ν) (jacmat e x) := by
  have hzero (w : V m) : bil (g (f (e x))) ν (fderiv ℝ f (e x) w) = 0 := by
    rw [bil_eq_dot hg.isSymm, ← jacmat_mulVec, ← transpose_mulVec_dot, hn, zero_dotProduct]
  refine bil_ext fun u v => ?_
  rw [bil_second g (hf.comp x he), bil_pull, bil_second g hf,
    fderiv_fderiv_comp hf he, Function.comp_apply, add_assoc, bil_add_right, hzero, zero_add]
  rw [fderiv_comp x (hf.differentiableAt (by decide)) (he.differentiableAt (by decide)),
      jacmat_mulVec, jacmat_mulVec]
  rfl

lemma second_congr {g' : V n → Mat n n} {f' : V m → V n}
    (hg : g =ᶠ[𝓝 (f x)] g') (hf : f =ᶠ[𝓝 x] f') :
    second g f x = second g' f' x := by
  funext ν
  ext i j
  unfold second acc along christApply
  rw [hg.eq_of_nhds, christ_congr hg, hf.eq_of_nhds]
  simp only [Matrix.of_apply, (hf.pd j).pd_eq, hf.pd_eq]

lemma second_postcomp [CurvatureAPI] {g' : V n → Mat n n} {Φ : V n → V n}
    (hg' : IsMetricAt 1 g' (Φ (f x))) (hf : ContDiffAt ℝ 2 f x)
    (hΦ : ContDiffAt ℝ 2 Φ (f x)) (hd : (jacmat Φ (f x)).det ≠ 0)
    (h : g =ᶠ[𝓝 (f x)] pullback Φ g') (ν : V n) :
    second g' (Φ ∘ f) x (jacmat Φ (f x) *ᵥ ν) = second g f x ν := by
  rw [second_congr h .rfl]
  refine bil_ext fun u v => ?_
  rw [bil_second g' (hΦ.comp x hf), bil_second _ hf,
    fderiv_fderiv_comp hΦ hf, Function.comp_apply]
  rw [pullback, bil_pull, Matrix.mulVec_add, hg'.christApply_pullback hΦ hd,
    fderiv_jacmat_mulVec]
  simp only [jacmat_mulVec, fderiv_comp x (hΦ.differentiableAt (by decide))
    (hf.differentiableAt (by decide)), ContinuousLinearMap.comp_apply]
  rw [add_assoc, add_comm _ (christApply _ _ _ _)]

/-! ### Curvature commutator -/

noncomputable def act (t : T3 n) (a b : V n) : V n :=
  fun i => ∑ j, ∑ k, t i j k * a j * b k

lemma pd_act {t : V m → T3 n} {a b : V m → V n}
    (dt : DifferentiableAt ℝ t x)
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) (l : Fin m) :
    DifferentiableAt ℝ (fun y => act (t y) (a y) (b y)) x ∧
    pd l (fun y => act (t y) (a y) (b y)) x =
      act (pd l t x) (a x) (b x) + act (t x) (pd l a x) (b x) + act (t x) (a x) (pd l b x) := by
  have dt1 := differentiableAt_pi.mp dt
  have dt2 i := differentiableAt_pi.mp (dt1 i)
  have dt3 i j := differentiableAt_pi.mp (dt2 i j)
  have da1 := differentiableAt_pi.mp da
  have db1 := differentiableAt_pi.mp db
  have hx i j k := ((dt3 i j k).mul (da1 j)).mul (db1 k)
  have hs i j : DifferentiableAt ℝ (fun y => ∑ k, t y i j k * a y j * b y k) x :=
    .fun_sum (fun k _ => hx i j k)
  have h : DifferentiableAt ℝ (fun y => act (t y) (a y) (b y)) x :=
    differentiableAt_pi.mpr fun i => .fun_sum fun j _ => hs i j
  refine ⟨h, ?_⟩
  funext i
  rw [← pd_apply h]
  simp only [act, Pi.add_apply, ← Finset.sum_add_distrib]
  rw [pd_fun_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_fun_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pd_fun_mul _ (db1 k), pd_fun_mul (dt3 i j k) (da1 j),
        pd_apply (dt2 i j), pd_apply (dt1 i), pd_apply dt, pd_apply da, pd_apply db, add_mul]
      exact (dt3 i j k).mul (da1 j)
    · exact fun k _ => hx i j k
  · exact fun j _ => hs i j

/-- Ordered terms whose antisymmetric part is curvature. -/
noncomputable def principal (g : V n → Mat n n) (z u v w : V n) : V n :=
  act (fderiv ℝ (christ g) z u) v w + christApply g z u (christApply g z v w)

lemma principal_sub (g : V n → Mat n n) (z u v w : V n) :
    principal g z u v w - principal g z v u w = riemannOp g z w u v := by
  funext i
  simp only [principal, fderiv_apply_eq_sum_pd, Pi.sub_apply, Pi.add_apply, act,
    Finset.sum_apply, Pi.smul_apply, christApply, riemannOp, riemannUp]
  tensor_ring!

lemma act_christ (g : V n → Mat n n) (y : V n) :
    act (christ g y) = christApply g y := rfl

lemma along_along {v : V m → V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (hv : ContDiffAt ℝ 2 v x)
    (i j : Fin m) :
    along g f (fun y => along g f v y j) x i =
    pd i (pd j v) x + christApply g (f x) (pd i (pd j f) x) (v x) +
      christApply g (f x) (pd j f x) (pd i v x) +
      christApply g (f x) (pd i f x) (pd j v x) +
      principal g (f x) (pd i f x) (pd j f x) (v x) := by
  have dΓ := (hg.christ_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero
  have df := hf.differentiableAt (by decide)
  have dv := hv.differentiableAt (by decide)
  have dF := (hf.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have dV := (hv.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  obtain ⟨d, h⟩ := pd_act (dΓ.comp x df) dF dv i
  rw [pd_comp dΓ df] at h
  simp only [Function.comp_apply, act_christ] at d h
  unfold along principal
  rw [pd_fun_add dV d, h, christApply_add_right]
  abel

lemma along_comm {v : V m → V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (hv : ContDiffAt ℝ 2 v x)
    (i j : Fin m) :
    along g f (fun y => along g f v y j) x i -
      along g f (fun y => along g f v y i) x j =
    riemannOp g (f x) (v x) (pd i f x) (pd j f x) := by
  rw [along_along hg hf hv, along_along hg hf hv,
      pd_comm hf i j, pd_comm hv i j, ← principal_sub]
  abel

/-! ### Compatibility, symmetry and regularity -/

section
variable [CurvatureAPI]

lemma acc_symm
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (i j : Fin m) :
    acc g f x i j = acc g f x j i := by
  unfold acc along
  rw [pd_comm hf i j, hg.christApply_symm]

lemma second_symm
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (ν : V n) :
    (second g f x ν).IsSymm := by
  ext i j
  unfold second
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, acc_symm hg hf]

lemma pd_bil_along {u v : V m → V n}
    (hg : IsMetricAt 1 g (f x)) (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin m) :
    pd i (fun y => bil (g (f y)) (u y) (v y)) x =
      bil (g (f x)) (along g f u x i) (v x) +
      bil (g (f x)) (u x) (along g f v x i) := by
  have dg := hg.contDiffAt.differentiableAt one_ne_zero
  change pd i (fun y => bil ((g ∘ f) y) (u y) (v y)) x = _
  rw [pd_bil (dg.comp x hf) hu hv, pd_comp dg hf, hg.bil_fderiv]
  simp only [along, Function.comp_apply, bil_add_left, bil_add_right]
  ac_rfl

end

lemma contDiffAt_acc {k : ℕ∞ω}
    (hg : IsMetricAt (k + 1) g (f x)) (hf : ContDiffAt ℝ (k + 1 + 1) f x)
    (i j : Fin m) :
    ContDiffAt ℝ k (fun y => acc g f y i j) x := by
  exact ((hf.pd j le_rfl).pd i le_rfl).add
    (hg.christApply_contDiffAt le_rfl (hf.of_le (le_self_add.trans le_self_add))
      (hf.pd i le_self_add) (hf.pd j le_self_add))

lemma contDiffAt_second {k : ℕ∞ω} {ν : V m → V n}
    (hg : IsMetricAt (k + 1) g (f x)) (hf : ContDiffAt ℝ (k + 1 + 1) f x)
    (hn : ContDiffAt ℝ k ν x) :
    ContDiffAt ℝ k (fun y => second g f y (ν y)) x := by
  have hgf := (hg.contDiffAt.comp x (hf.of_le le_self_add)).of_le (m := k) le_self_add
  exact contDiffAt_matrix.mpr fun i j => (hgf.bil hn (contDiffAt_acc hg hf i j)).neg

lemma along_pd (i j : Fin m) : along g f (pd j f) x i = acc g f x i j := rfl

variable [CurvatureAPI]

lemma koszul
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (a i j : Fin m) :
    2 * bil (g (f x)) (pd a f x) (acc g f x i j) =
      pd i (fun y => bil (g (f y)) (pd a f y) (pd j f y)) x +
      pd j (fun y => bil (g (f y)) (pd a f y) (pd i f y)) x -
      pd a (fun y => bil (g (f y)) (pd i f y) (pd j f y)) x := by
  have df := hf.differentiableAt (by decide)
  have d k := (hf.pd k (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [pd_bil_along hg df (d a) (d j), pd_bil_along hg df (d a) (d i),
    pd_bil_along hg df (d i) (d j)]
  simp only [along_pd]
  rw [acc_symm hg hf j i, acc_symm hg hf i a, acc_symm hg hf j a,
    hg.isSymm.bil_comm (pd i f x), two_mul]
  abel

/-- Expand a mixed curvature component by differentiating scalar pairings. -/
lemma mixed {v : V m → V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x)
    (hv : DifferentiableAt ℝ v x) (j a b : Fin m) :
    riemannApply g (f x) (v x) (pd j f x) (pd a f x) (pd b f x) =
      pd a (fun y => bil (g (f y)) (v y) (acc g f y b j)) x -
        bil (g (f x)) (along g f v x a) (acc g f x b j) -
      (pd b (fun y => bil (g (f y)) (v y) (acc g f y a j)) x -
        bil (g (f x)) (along g f v x b) (acc g f x a j)) := by
  have h₁ := hg.of_le (s := 1) (by decide)
  have df := hf.differentiableAt (by decide)
  have dacc i := (contDiffAt_acc (k := 1) hg hf i j).differentiableAt one_ne_zero
  rw [pd_bil_along h₁ df hv (dacc b), pd_bil_along h₁ df hv (dacc a),
    add_sub_cancel_left, add_sub_cancel_left,
    ← bil_riemannOp, ← along_comm hg (hf.of_le (by decide)) (hf.pd j le_rfl), bil_sub_right]
  rfl

end Second

/-! ### Gauss and Codazzi for a spacelike slice -/

namespace Coord.SpacelikeAt

variable {m : ℕ}
    {g : V (m + 1) → Mat (m + 1) (m + 1)}
    {f ν : V m → V (m + 1)} {h k : V m → Mat m m} {x : V m}
    (s : SpacelikeAt g f ν h k x)
include s

lemma metric₁ : IsMetricAt 1 g (f x) :=
  s.metric.of_le (by decide)

lemma cd₂ : ContDiffAt ℝ 2 f x :=
  s.cd.of_le (by decide)

lemma unit_eq : bil (g (f x)) (ν x) (ν x) = -1 :=
  s.unit.self_of_nhds

lemma first_eq : h x = pull (g (f x)) (jacmat f x) :=
  s.first.eq_of_nhds

lemma metric_first : IsMetricAt 2 h x := by
  refine ⟨(contDiffAt_pullback s.metric.contDiffAt s.cd).congr_of_eventuallyEq s.first,
    ?_, s.pos.det_ne⟩
  filter_upwards [s.first, s.cd.continuousAt.eventually s.metric.eventually_isSymm]
    with y hy hg
  rw [hy]
  exact hg.pull _

lemma cd_second : ContDiffAt ℝ 1 k x :=
  (Second.contDiffAt_second (k := 1) s.metric s.cd s.cd_normal).congr_of_eventuallyEq s.second_eq

lemma eventually : ∀ᶠ y in 𝓝 x, SpacelikeAt g f ν h k y := by
  have hp := s.metric_first.contDiffAt.continuousAt.tendsto.eventually_posDef s.pos
    s.metric_first.eventually_isSymm
  have hg := s.cd.continuousAt.eventually (s.metric.eventually (by decide))
  filter_upwards [hg, s.cd.eventually (by decide), s.cd_normal.eventually (by decide),
    s.unit.eventually_nhds, s.orth.eventually_nhds, s.first.eventuallyEq_nhds,
    s.second_eq.eventuallyEq_nhds, hp] with y g' f' n' u o h' k' p
  exact ⟨g', f', n', u, o, h', k', p⟩

lemma tan_tan (u v : V m) :
    bil (g (f x)) (jacmat f x *ᵥ u) (jacmat f x *ᵥ v) = bil (h x) u v := by
  rw [s.first_eq, bil_pull]

lemma tan_normal (u : V m) :
    bil (g (f x)) (jacmat f x *ᵥ u) (ν x) = 0 := by
  rw [bil, ← dot_transpose_mulVec, s.orth.self_of_nhds, dotProduct_zero]

lemma normal_tan (u : V m) :
    bil (g (f x)) (ν x) (jacmat f x *ᵥ u) = 0 := by
  rw [s.metric.isSymm.bil_comm, s.tan_normal]

omit s in
lemma jac_single (i : Fin m) : jacmat f x *ᵥ Pi.single i 1 = pd i f x := by
  rw [Matrix.mulVec_single_one]
  rfl

lemma normal_pd (i : Fin m) : bil (g (f x)) (ν x) (pd i f x) = 0 := by
  rw [← jac_single, s.normal_tan]

lemma normal_acc (i j : Fin m) :
    bil (g (f x)) (ν x) (acc g f x i j) = -k x i j := by
  rw [s.second_eq.eq_of_nhds, second, Matrix.of_apply, neg_neg]

variable [CurvatureAPI]

lemma symm : (k x).IsSymm := by
  rw [s.second_eq.eq_of_nhds]
  exact Second.second_symm s.metric₁ s.cd₂ _

/-- Tangential component of the acceleration is the intrinsic connection.
Compare metric compatibility along the immersion and along the identity. -/
lemma pd_acc (a i j : Fin m) :
    bil (g (f x)) (pd a f x) (acc g f x i j) =
      bil (h x) (pd a id x) (acc h id x i j) := by
  have ht (u v : Fin m) :
      (fun y => bil (g (f y)) (pd u f y) (pd v f y)) =ᶠ[𝓝 x]
      fun y => bil (h (id y)) (pd u id y) (pd v id y) := by
    filter_upwards [s.eventually] with y t
    rw [pd_id, pd_id, ← jac_single, ← jac_single (f := f), t.tan_tan]
    rfl
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  rw [Second.koszul s.metric₁ s.cd₂, (ht a j).pd_eq, (ht a i).pd_eq, (ht i j).pd_eq]
  exact (Second.koszul (f := id) (s.metric_first.of_le (by decide)) contDiffAt_id a i j).symm

omit [CurvatureAPI] in
lemma split (v : V (m + 1)) :
    v = jacmat f x *ᵥ ((h x)⁻¹ *ᵥ (jacmat f x)ᵀ *ᵥ g (f x) *ᵥ v) -
      bil (g (f x)) (ν x) v • ν x := by
  have hn : IsUnitNormal (g (f x)) (jacmat f x) (ν x) :=
    ⟨s.metric.isSymm, by rw [← s.first_eq]; exact s.pos.det_ne, s.unit_eq, s.normal_tan⟩
  rw [s.first_eq, ← proj_mulVec]
  exact (hn.decomp v).symm

lemma split_acc (i j : Fin m) :
    acc g f x i j = jacmat f x *ᵥ acc h id x i j + k x i j • ν x := by
  have ht :
      (jacmat f x)ᵀ *ᵥ g (f x) *ᵥ acc g f x i j =
      h x *ᵥ acc h id x i j := by
    funext a
    have e := s.pd_acc a i j
    rw [pd_id, ← jac_single, bil_single_left, bil, ← dot_transpose_mulVec] at e
    simpa only [single_dotProduct, one_mul] using e
  conv_lhs => rw [s.split (acc g f x i j)]
  rw [ht, inv_mulVec_mulVec₀ s.pos.det_ne, s.normal_acc, neg_smul, sub_neg_eq_add]

lemma acc_acc (a i b j : Fin m) :
    bil (g (f x)) (acc g f x a i) (acc g f x b j) =
      bil (h x) (acc h id x a i) (acc h id x b j) - k x a i * k x b j := by
  rw [s.split_acc a i, s.split_acc b j]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, s.unit_eq,
    s.tan_tan, s.normal_tan, s.tan_normal]
  ring

lemma gauss (i j a b : Fin m) :
    riemannApply g (f x) (pd i f x) (pd j f x) (pd a f x) (pd b f x) =
      riemann h x i j a b + k x a i * k x b j - k x b i * k x a j := by
  have ambient := Second.mixed s.metric s.cd
    ((s.cd₂.pd i (m := 1) le_rfl).differentiableAt one_ne_zero) j a b
  have did : ContDiffAt ℝ 2 id x := contDiffAt_id
  have intrinsic := Second.mixed (f := id) s.metric_first contDiffAt_id
    ((did.pd i (m := 1) le_rfl).differentiableAt one_ne_zero) j a b
  have ht (c : Fin m) :
      (fun y => bil (g (f y)) (pd i f y) (acc g f y c j)) =ᶠ[𝓝 x]
      fun y => bil (h (id y)) (pd i id y) (acc h id y c j) :=
    s.eventually.mono fun _ t => t.pd_acc i c j
  simp only [Second.along_pd] at ambient intrinsic
  rw [ambient, (ht b).pd_eq, (ht a).pd_eq, s.acc_acc, s.acc_acc]
  have e : riemann h x i j a b =
      riemannApply h (id x) (pd i id x) (pd j id x) (pd a id x) (pd b id x) := by
    simp only [id_eq, pd_id, riemannApply_single]
  rw [e, intrinsic]
  simp only [id_eq]
  abel

lemma along_normal_normal (a : Fin m) :
    bil (g (f x)) (along g f ν x a) (ν x) = 0 := by
  have df := s.cd.differentiableAt (by decide)
  have dn := s.cd_normal.differentiableAt one_ne_zero
  have e := Second.pd_bil_along s.metric₁ df dn dn a
  have he : (fun y => bil (g (f y)) (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => -1 := s.unit
  rw [he.pd_eq, pd_const, s.metric.isSymm.bil_comm (ν x), ← two_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left two_ne_zero

lemma along_normal_pd (a i : Fin m) :
    bil (g (f x)) (along g f ν x a) (pd i f x) = k x a i := by
  have df := s.cd.differentiableAt (by decide)
  have dn := s.cd_normal.differentiableAt one_ne_zero
  have di := (s.cd₂.pd i (m := 1) le_rfl).differentiableAt one_ne_zero
  have e := Second.pd_bil_along s.metric₁ df dn di a
  have he : (fun y => bil (g (f y)) (ν y) (pd i f y)) =ᶠ[𝓝 x] fun _ => 0 :=
    s.eventually.mono fun _ t => t.normal_pd i
  rw [he.pd_eq, pd_const, Second.along_pd, s.normal_acc, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e.symm

omit s [CurvatureAPI] in
lemma acc_id (i j d : Fin m) : acc h id x i j d = christ h x d i j := by
  have hpd : pd j (id : V m → V m) = fun _ => Pi.single j 1 := funext fun _ => pd_id
  unfold acc along
  rw [hpd, pd_const, zero_add, pd_id, christApply_single]
  rfl

lemma along_normal_acc (a i j : Fin m) :
    bil (g (f x)) (along g f ν x a) (acc g f x i j) =
      ∑ d, christ h x d i j * k x a d := by
  rw [s.split_acc i j, bil_add_right, bil_smul_right, s.along_normal_normal, mul_zero, add_zero,
    ← sum_smul_single_one (acc h id x i j), Matrix.mulVec_sum, bil_sum_right]
  simp only [Matrix.mulVec_smul, bil_smul_right, jac_single, s.along_normal_pd, acc_id]

lemma codazzi (j a b : Fin m) :
    riemannApply g (f x) (ν x) (pd j f x) (pd a f x) (pd b f x) =
      -nabla h k x a j b + nabla h k x b j a := by
  have dn := s.cd_normal.differentiableAt one_ne_zero
  have dk := s.cd_second.differentiableAt one_ne_zero
  have ht (c : Fin m) :
      (fun y => bil (g (f y)) (ν y) (acc g f y c j)) =ᶠ[𝓝 x] fun y => -k y j c := by
    filter_upwards [s.eventually] with y t
    rw [t.normal_acc, t.symm.apply]
  rw [Second.mixed s.metric s.cd dn, (ht b).pd_eq, (ht a).pd_eq,
    pd_fun_neg, pd_fun_neg, pd_matrix_elem dk, pd_matrix_elem dk,
    s.along_normal_acc, s.along_normal_acc]
  -- Reorder contracted terms and cancel.
  simp only [nabla, Finset.sum_add_distrib]
  have h₁ := s.metric_first.of_le (s := 1) (by decide)
  simp only [s.symm.apply a, s.symm.apply b, fun d => h₁.christ_symm d a b]
  abel

/-! ### Contraction -/

section

omit [CurvatureAPI]

lemma coeff (v : V (m + 1)) (i : Fin (m + 1)) :
    v i =
    (∑ a, ∑ b, (h x)⁻¹ a b * (pd a f x i * bil (g (f x)) (pd b f x) v)) -
      ν x i * bil (g (f x)) (ν x) v := by
  conv_lhs => rw [s.split v]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm _ (ν x i)]
  apply congrArg (· - _)
  -- Rearrange the projection term.
  change (∑ a, pd a f x i * ∑ b, (h x)⁻¹ a b * bil (g (f x)) (pd b f x) v) = _
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm ..

/-- Compute a trace in the adapted frame. -/
lemma trace_split (L : V (m + 1) → V (m + 1)) (hlin : IsLinearMap ℝ L) :
    ∑ i, L (Pi.single i 1) i =
    (∑ a, ∑ b, (h x)⁻¹ a b * bil (g (f x)) (pd b f x) (L (pd a f x))) -
      bil (g (f x)) (ν x) (L (ν x)) := by
  have hL (v) : L v = ∑ i, v i • L (Pi.single i 1) := by
    conv_lhs => rw [← sum_smul_single_one v, hlin.map_sum]
    simp only [hlin.map_smul]
  conv_lhs =>
    arg 2
    ext i
    rw [s.coeff (L _)]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hL (pd a f x), bil_sum_right, Finset.mul_sum]
    simp only [bil_smul_right]
  · rw [hL (ν x), bil_sum_right]
    simp only [bil_smul_right]

end

lemma scalar_split :
    scalar g (f x) =
    (∑ a, ∑ b, (h x)⁻¹ a b * bil (ricci g (f x)) (pd b f x) (pd a f x)) -
      bil (ricci g (f x)) (ν x) (ν x) := by
  let L (v : V (m + 1)) := (g (f x))⁻¹ *ᵥ ricci g (f x) *ᵥ v
  have hL : IsLinearMap ℝ L := IsLinearMap.mulVec.comp .mulVec
  have htrace : scalar g (f x) = ∑ i, L (Pi.single i 1) i := by
    unfold scalar L
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_single_one]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (s.metric.isSymm_ricci.apply j i)
  have hb (u v) : bil (g (f x)) u (L v) = bil (ricci g (f x)) u v := by
    unfold L bil
    rw [mulVec_inv_mulVec₀ s.metric.det_ne]
  rw [htrace, s.trace_split L hL]
  simp only [hb]

lemma ham_eq :
    ham h k x =
      ∑ i, ∑ j, (h x)⁻¹ i j * (ricci h x j i +
        ∑ a, ∑ b, (h x)⁻¹ a b * (k x a b * k x i j - k x i b * k x a j)) := by
  simp only [ham, scalar, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  tensor_ring [s.symm.apply, s.metric_first.isSymm_ricci.apply]

omit [CurvatureAPI] in
lemma ricci_split (v w : V (m + 1)) :
    bil (ricci g (f x)) v w =
    (∑ a, ∑ b, (h x)⁻¹ a b * riemannApply g (f x) (pd b f x) v (pd a f x) w) -
      riemannApply g (f x) (ν x) v (ν x) w := by
  rw [bil_ricci]
  simpa only [bil_riemannOp] using
    s.trace_split (fun u => riemannOp g (f x) v u w) riemannOp_linear2

lemma ricci_normal (v : V (m + 1)) :
    bil (ricci g (f x)) (ν x) v =
    ∑ a, ∑ b, (h x)⁻¹ a b * riemannApply g (f x) (pd b f x) (ν x) (pd a f x) v := by
  rw [s.ricci_split, neg_eq_self.mp (s.metric.riemannApply_skew_left _ _ _ _).symm, sub_zero]

lemma gc_mom (i : Fin m) :
    mom h k x i = bil (einstein g (f x)) (ν x) (pd i f x) := by
  rw [einstein, sub_bil, smul_bil, s.normal_pd, mul_zero, sub_zero, s.ricci_normal]
  have hcod (a b : Fin m) :
      riemannApply g (f x) (pd b f x) (ν x) (pd a f x) (pd i f x) =
        nabla h k x a b i - nabla h k x i b a := by
    rw [s.metric.riemannApply_skew_left, s.codazzi]
    abel
  simp only [hcod, mom]
  tensor_ring! [s.metric_first.isSymm.inv.apply]

lemma gc_ham :
    ham h k x = 2 * bil (einstein g (f x)) (ν x) (ν x) := by
  symm
  rw [einstein, sub_bil, smul_bil, s.unit_eq, s.scalar_split]
  rw [show ∀ a b : ℝ, 2 * (b - 2⁻¹ * (a - b) * -1) = a + b from fun _ _ => by ring]
  rw [s.ricci_normal, s.ham_eq]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) ?_
  rw [s.metric.riemannApply_skew_left, s.metric.riemannApply_skew_right,
    neg_neg, s.ricci_split, sub_add_cancel, ricci_eq s.metric_first.det_ne]
  simp only [s.gauss, add_sub_assoc, ← Finset.sum_add_distrib, ← mul_add]

lemma gcΛ (Λ : ℝ) :
    ham h k x - 2 * Λ = 2 * bil (einstein g (f x) + Λ • g (f x)) (ν x) (ν x) ∧
    ∀ i, mom h k x i = bil (einstein g (f x) + Λ • g (f x)) (ν x) (pd i f x) := by
  constructor
  · rw [add_bil, smul_bil, s.unit_eq, mul_neg_one, ← sub_eq_add_neg, mul_sub, s.gc_ham]
  · intro i
    rw [add_bil, smul_bil, s.normal_pd, mul_zero, add_zero, s.gc_mom]

lemma vac_iffΛ (Λ : ℝ) :
    ham h k x = 2 * Λ ∧ mom h k x = 0 ↔
    (einstein g (f x) + Λ • g (f x)) *ᵥ ν x = 0 := by
  have he : (einstein g (f x) + Λ • g (f x)).IsSymm :=
    (s.metric.isSymm_ricci.sub (s.metric.isSymm.smul _)).add (s.metric.isSymm.smul _)
  rw [← sub_eq_zero, (s.gcΛ Λ).1, mul_eq_zero, or_iff_right two_ne_zero, funext_iff]
  simp only [(s.gcΛ Λ).2, Pi.zero_apply]
  constructor
  · rintro ⟨hn, ht⟩
    have ht' (u : V m) :
        bil (einstein g (f x) + Λ • g (f x)) (ν x) (jacmat f x *ᵥ u) = 0 := by
      rw [← sum_smul_single_one u]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, bil_sum_right, bil_smul_right,
        jac_single, ht, mul_zero, Finset.sum_const_zero]
    funext i
    rw [← bil_single_left, he.bil_comm, s.split (Pi.single i 1),
      bil_sub_right, bil_smul_right, ht', hn, mul_zero, sub_zero]
    rfl
  · intro h0
    simp only [bil_eq_dot he, h0, zero_dotProduct, implies_true, and_self]

end Coord.SpacelikeAt

/-! ### Horizontal slices -/

namespace Second
open Coord

variable {m : ℕ}

lemma acc_tx (g : V (m + 1) → Mat (m + 1) (m + 1)) (t : ℝ) (x : V m) (i j : Fin m) :
    acc g (tx t) x i j = fun a => christ g (tx t x) a i.succ j.succ := by
  have h : pd j (tx t) = fun _ => Pi.single j.succ 1 :=
    funext fun y => pd_tx_right' t y j
  unfold acc along
  rw [h, pd_const, zero_add, pd_tx_right']
  exact funext fun a => christApply_single ..

lemma slice_pullback (g : V (m + 1) → Mat (m + 1) (m + 1)) (t : ℝ) (x : V m) :
    pullback (tx t) g x = sliceMetric (g (tx t x)) := by
  rw [pullback, jacmat_tx_eq_sliceIncl, pull_sliceIncl]

lemma slice_spacelike {g : V (m + 1) → Mat (m + 1) (m + 1)} {t : ℝ}
    {h k : V m → Mat m m} {x : V m}
    (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
    (hh : ∀ᶠ y in 𝓝 x, h y = sliceMetric (g (tx t y)))
    (hk : ∀ᶠ y in 𝓝 x, k y = second g (tx t) y (sliceNormal (g (tx t y)))) :
    SpacelikeAt g (tx t) (fun y => sliceNormal (g (tx t y))) h k x := by
  have hf : ContDiffAt ℝ 3 (tx t) x := contDiffAt_const.tx contDiffAt_id
  have hcd := hg.contDiffAt.comp x (hf.of_le (by decide))
  have hev : ∀ᶠ y in 𝓝 x, Sliced (g (tx t y)) :=
    hcd.continuousAt.tendsto.eventually_sliced hs
      (hf.continuousAt.eventually hg.eventually_isSymm)
  refine ⟨hg, hf, (hcd.sliceNormal hs).of_le (by decide),
    hev.mono fun y hy => hy.sliceNormal_unit, ?_, ?_, hk, ?_⟩
  · filter_upwards [hev] with y hy
    rw [jacmat_tx_eq_sliceIncl]
    exact hy.isUnitNormal.perp_zero
  · exact hh.mono fun y hy => hy.trans (slice_pullback ..).symm
  · rw [hh.self_of_nhds]
    exact hs.sliceMetric_posDef

end Second

end

section
namespace Coord

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

variable [CurvatureAPI] {m : ℕ}
    {g : V (m + 1) → Mat (m + 1) (m + 1)} {t : ℝ}
    {h k : V m → Mat m m} {x : V m}
    (Λ : ℝ)
    (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
    (hh : ∀ᶠ y in 𝓝 x, h y = sliceMetric (g (tx t y)))
    (hk : ∀ᶠ y in 𝓝 x, k y = second g (tx t) y (sliceNormal (g (tx t y))))

include hg hs hh hk

public lemma slice_gcΛ :
    let G := einstein g (tx t x) + Λ • g (tx t x)
    let ν := sliceNormal (g (tx t x))
    ham h k x - 2 * Λ = 2 * bil G ν ν ∧
    ∀ i, mom h k x i = bil G ν (Pi.single i.succ 1) := by
  simpa only [pd_tx_right'] using (Second.slice_spacelike hg hs hh hk).gcΛ Λ

public lemma slice_vac_iffΛ :
    ham h k x = 2 * Λ ∧ mom h k x = 0 ↔
    (einstein g (tx t x) + Λ • g (tx t x)) *ᵥ sliceNormal (g (tx t x)) = 0 :=
  (Second.slice_spacelike hg hs hh hk).vac_iffΛ Λ

end Coord
end

section

/-! ### Assembly -/

open Coord
public theorem makeSecondAPI [CurvatureAPI] : SecondAPI where
  ham_congr hh hk := by
    unfold ham
    rw [hh.eq_of_nhds, hk.eq_of_nhds, scalar_congr hh]
  mom_congr hh hk := by
    unfold mom
    rw [hh.eq_of_nhds, nabla_congr hh hk]
  ham_comp_add_right h k a x := by
    unfold ham
    rw [scalar_comp_add_right]
  mom_comp_add_right h k a x := by
    unfold mom
    rw [nabla_comp_add_right]
  acc_symm := Second.acc_symm
  along_comm := Second.along_comm
  pd_bil_along := Second.pd_bil_along
  second_congr := Second.second_congr
  second_symm := Second.second_symm
  contDiffAt_second := Second.contDiffAt_second
  bil_second g := Second.bil_second g
  second_precomp := Second.second_precomp
  second_postcomp := Second.second_postcomp
  gc s := ⟨s.gc_ham, s.gc_mom⟩
  acc_tx := Second.acc_tx
  slice_pullback := Second.slice_pullback
  slice_gc hg hs hh hk := by
    have s := Second.slice_spacelike hg hs hh hk
    exact ⟨s.gc_ham, fun i => (pd_tx_right' _ _ i) ▸ s.gc_mom i⟩
  slice_vac_iff hg hs hh hk := by
    simpa only [mul_zero, zero_smul, add_zero] using slice_vac_iffΛ 0 hg hs hh hk

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeSecondAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
