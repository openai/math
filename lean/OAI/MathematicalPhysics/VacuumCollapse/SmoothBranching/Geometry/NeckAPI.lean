module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval

/-!
# Neck models: calculus and results interface

* basic algebra, regularity, convergence
* linking the tilted and untilted descriptions
* results on pin statuses, strict edge regimes and tangency of the model

See Xc, Ac3 for the model geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Clock

variable (ν : ℝ) (φ : V 3 → ℝ)

lemma read_sp (z) : sp (read ν φ z) = sp z := sp_tx ..

lemma read_zero (z) : read ν φ z 0 = ν * z 0 + φ (sp z) := tx_zero ..

lemma read_shift (a : ℝ) (z) :
    read ν φ (z + tx a 0) = read ν φ z + tx (ν*a) 0 := by
  rw [read, read, ← tx_add, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, mul_add]
  rw [add_right_comm]

lemma back_steady {g : Met} (hg : SteadyMetric g) : SteadyMetric (back ν φ g) := by
  intro a
  funext z
  unfold shift back Coord.pullback
  have hj : jacmat (read ν φ) (z + tx a 0) = jacmat (read ν φ) z := by
    ext i j
    rw [jacmat_apply, jacmat_apply, pd, pd, ← fderiv_comp_add_right,
      show (fun x => read ν φ (x + tx a 0)) = _ from funext (read_shift ν φ a),
      fderiv_add_const]
  have h := congrFun (hg (ν*a)) (read ν φ z)
  rw [shift] at h
  rw [hj, read_shift, h]

variable {φ} {z : V 4}

lemma cd_read {k : ℕ∞ω} (hφ : ContDiffAt ℝ k φ (sp z)) :
    ContDiffAt ℝ k (read ν φ) z :=
  ((contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).add
    (hφ.comp z contDiff_sp.contDiffAt)).tx contDiff_sp.contDiffAt

lemma diff_read (hφ : DifferentiableAt ℝ φ (sp z)) :
    DifferentiableAt ℝ (read ν φ) z :=
  (((differentiableAt_const ν).mul (differentiable_apply 0 z)).add
    (hφ.comp z (differentiable_sp z))).tx (differentiable_sp z)

lemma fderiv_read (hφ : DifferentiableAt ℝ φ (sp z)) (v) :
    fderiv ℝ (read ν φ) z v =
      tx (ν * v 0 + fderiv ℝ φ (sp z) (sp v)) (sp v) := by
  have hz := ((hasFDerivAt_apply 0 z).const_mul ν).add
    (hφ.hasFDerivAt.comp z (spCLM 3).hasFDerivAt)
  exact congrArg (fun L => L v) ((txCLE 3).hasFDerivAt.comp z
    (hz.prodMk (spCLM 3).hasFDerivAt)).fderiv

lemma bil_back (g : Met) (v w) :
    bil (back ν φ g z) v w = bil (g (read ν φ z))
      (fderiv ℝ (read ν φ) z v) (fderiv ℝ (read ν φ) z w) := by
  rw [back, Coord.pullback, bil_pull, jacmat_mulVec, jacmat_mulVec]

variable {ν}

/-- Composition of pullbacks; use an arbitrary formula for the
composed clock. -/
lemma back_comp {ν' : ℝ} {φ' : V 3 → ℝ} {F : V 4 → V 4}
    (hφ : DifferentiableAt ℝ φ (sp z))
    (hφ' : DifferentiableAt ℝ φ' (sp z))
    (he : read ν' φ' ∘ read ν φ = F) (g : Met) :
    back ν φ (back ν' φ' g) z = Coord.pullback F g z := by
  have hd : DifferentiableAt ℝ (read ν' φ') (read ν φ z) :=
    diff_read ν' (by rw [read_sp]; exact hφ')
  rw [← he, Coord.pullback, jacmat_comp hd (diff_read ν hφ), pull_mul]
  rfl

lemma back_scale {g h : Met} {c : ℝ}
    (he : g (read ν φ z) = c • h (read ν φ z)) :
    back ν φ g z = c • back ν φ h z := by
  unfold back Coord.pullback
  rw [he, smul_pull]

lemma read_inv_left (hν : ν ≠ 0) (φ : V 3 → ℝ) :
    Function.LeftInverse (read ν⁻¹ (fun x => -ν⁻¹ * φ x)) (read ν φ) := by
  intro w
  rw [read, read_sp, read_zero, mul_add, inv_mul_cancel_left₀ hν, neg_mul,
    add_neg_cancel_right, tx_sp]

lemma read_inv_right (hν : ν ≠ 0) (φ : V 3 → ℝ) :
    Function.RightInverse (read ν⁻¹ (fun x => -ν⁻¹ * φ x)) (read ν φ) := by
  intro w
  rw [read, read_sp, read_zero, mul_add, neg_mul, mul_neg, mul_inv_cancel_left₀ hν,
    mul_inv_cancel_left₀ hν, neg_add_cancel_right, tx_sp]

lemma Link.symm {g g' : Met} {a b : ℝ} (hl : Link ν φ g g' a b) :
    Link ν⁻¹ (fun x => -ν⁻¹ * φ x) g' g a b where
  pos := inv_pos.mpr hl.pos
  cd x hx := contDiffAt_const.mul (hl.cd x hx)
  steady := hl.steady'
  steady' := hl.steady
  setup := hl.setup'
  setup' := hl.setup
  metric y hy := by
    let ψ := fun x => -ν⁻¹ * φ x
    have hc := hl.cd _ hy
    have hd : ContDiffAt ℝ 3 ψ (sp y) := contDiffAt_const.mul hc
    have hh : read ν⁻¹ ψ y ∈ shell a b := by simpa only [shell, mem_ofPred, read_sp]
    filter_upwards [(cd_read ν⁻¹ hd).continuousAt.eventually (hl.metric _ hh),
      continuous_sp.continuousAt.eventually (hc.eventually (by simp))]
      with w ⟨c, hc, he⟩ hw
    have he' := back_scale he
    have hφ := hw.differentiableAt (by norm_num)
    have hψ : DifferentiableAt ℝ ψ (sp w) := hφ.const_mul _
    have hi : read ν φ ∘ read ν⁻¹ ψ = id := funext (read_inv_right hl.pos.ne' _)
    rw [back_comp hψ hφ hi, Coord.pullback, jacmat_id, pull_one] at he'
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    rw [he', inv_smul_smul₀ hc.ne']
    rfl

end Clock

namespace Neck

section
variable (C ε : ℝ) {x : V 3}

lemma tilt_steady {g : Met} (hg : SteadyMetric g) :
    SteadyMetric (tilt C ε g) :=
  Clock.back_steady _ _ hg

lemma steady (n : Neck) (s w : ℝ) : SteadyMetric (n.metric C s w) := by
  intro t
  funext z
  unfold shift metric
  rw [sp_add, sp_tx, add_zero]

lemma cd_X {k : ℕ∞ω} (hx : x ≠ 0) : ContDiffAt ℝ k (X C) x :=
  contDiffAt_const.mul ((contDiffAt_rad hx).sub contDiffAt_const)

lemma diff_X (hx : x ≠ 0) : DifferentiableAt ℝ (X C) x :=
  (cd_X C (k := 1) hx).differentiableAt one_ne_zero

lemma fderiv_X (hx : x ≠ 0) (v) :
    fderiv ℝ (X C) x v = dX C x v := by
  unfold X
  rw [fderiv_const_mul ((differentiableAt_rad hx).sub_const _), fderiv_sub_const,
    smul_apply, fderiv_rad hx, dX, angle_eq_dir hx, smul_eq_mul]

def tiltRead : V 4 → V 4 := Clock.read (-1) (fun x => -ε * X C x)

lemma cd_tiltRead {z : V 4} {k : ℕ∞ω} (hz : sp z ≠ 0) :
    ContDiffAt ℝ k (tiltRead C ε) z :=
  Clock.cd_read _ (contDiffAt_const.mul (cd_X C hz))

lemma fderiv_tiltRead {z : V 4} (hz : sp z ≠ 0) (v) :
    fderiv ℝ (tiltRead C ε) z v = tx (-v 0 - ε*dX C (sp z) (sp v)) (sp v) := by
  rw [tiltRead, Clock.fderiv_read _ ((diff_X C hz).const_mul _),
    fderiv_const_mul (diff_X C hz), smul_apply, fderiv_X C hz, smul_eq_mul,
    neg_one_mul, neg_mul, ← sub_eq_add_neg]

lemma bil_tilt {z : V 4} (hz : sp z ≠ 0) (g : Met) (v w) :
    bil (tilt C ε g z) v w = bil (g (tiltRead C ε z))
      (tx (-v 0 - ε*dX C (sp z) (sp v)) (sp v))
      (tx (-w 0 - ε*dX C (sp z) (sp w)) (sp w)) := by
  rw [← fderiv_tiltRead C ε hz, ← fderiv_tiltRead C ε hz]
  exact Clock.bil_back (-1) g v w

lemma tilt_link {g g' : Met} {μ a b : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hg : SteadyMetric g) (hg' : SteadyMetric g')
    (hs : Setup (tilt C ε g) a b) (hs' : Setup g' a b)
    (h : ∀ z ∈ shell a b, ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧
      g y = c • Clock.back (-1/μ) 0 g' y) :
    Clock.Link (1/μ) (fun x => ε * X C x / μ) (tilt C ε g) g' a b where
  pos := one_div_pos.mpr hμ
  cd x hx :=
    (contDiffAt_const.mul (cd_X C (rad_pos_iff.mp (ha.trans_le hx.1)))).div_const _
  steady := tilt_steady C ε hg
  steady' := hg'
  setup := hs
  setup' := hs'
  metric z hz := by
    have hz' := rad_pos_iff.mp (ha.trans_le hz.1)
    have hm : tiltRead C ε z ∈ shell a b := by
      simpa only [tiltRead, shell, mem_ofPred, Clock.read_sp]
    have hc := (cd_tiltRead C ε (k := 0) hz').continuousAt
    filter_upwards [hc.eventually (h _ hm),
      continuous_sp.continuousAt.eventually (eventually_ne_nhds hz')]
      with y ⟨c, hc', he⟩ hy
    refine ⟨c, hc', ?_⟩
    unfold tiltRead at he
    have he' := Clock.back_scale he
    have hcomp : Clock.read (-1/μ) 0 ∘ Clock.read (-1) (fun x => -ε * X C x) =
        Clock.read (1/μ) (fun x => ε * X C x / μ) := by
      funext x
      simp only [Function.comp_apply, Clock.read, sp_tx, tx_zero, Pi.zero_apply]
      congr 1
      ring
    rw [Clock.back_comp (φ' := 0) ((diff_X C hy).const_mul _) (differentiableAt_const _) hcomp] at he'
    exact he'

section
variable (n : Neck) (s w : ℝ) (y : V 3)

lemma form_symm (v v') : n.form C s w y v v' = n.form C s w y v' v := by
  rw [form, dotProduct_comm, form]
  rw [mul_right_comm, add_comm (v 0 * _)]

private lemma linear_form (v : V 4) : IsLinearMap ℝ (n.form C s w y v) := by
  have hX : IsLinearMap ℝ (fun u => dX C y (sp u)) :=
    .const_mul (.sum (fun _ => .const_mul .proj))
  have hθ : IsLinearMap ℝ (fun u => dθ y (sp u)) :=
    (fderiv ℝ angle y).isLinear.comp (spCLM 3).isLinear
  exact .add
    (.add (.const_mul .proj) (.neg (.add (.const_mul hX) (.mul_const .proj))))
    (.sum (fun i => .const_mul (.add (hθ.eval i) (.mul_const (.const_mul .proj)))))

lemma symm (z : V 4) : (n.metric C s w z).IsSymm := by
  ext i j
  exact n.form_symm C s w _ _ _

lemma bil_metric (z v v') :
    bil (n.metric C s w z) v v' = n.form C s w (sp z) v v' := by
  refine bil_linear2.ext_single (linear_form C n ..) ?_ v'
  intro i
  rw [(n.symm C s w z).bil_comm, form_symm]
  refine bil_linear2.ext_single (linear_form C n ..) ?_ v
  intro j
  rw [bil_single]
  rfl

end

end

/-! ## Parameter-dependent convergence -/

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {l : Filter ι}

private lemma tends_matrix {x : E} {g : ι → E → Mat 4 4} {g₀ : E → Mat 4 4}
    (h : ∀ i j, TendsCAt k l (fun t y => g t y i j) (fun y => g₀ y i j) x) :
    TendsCAt k l g g₀ x :=
  TendsCAt.pi (fun i => .pi (h i))

private lemma tends_cell {x : E} {g : ι → E → Mat 4 4} {g₀ : E → Mat 4 4}
    (h : TendsCAt k l g g₀ x) (i j) :
    TendsCAt k l (fun t y => g t y i j) (fun y => g₀ y i j) x :=
  (h.apply i).apply j

private lemma tends_dot {x : E} {d : ℕ} {u v : ι → E → V d} {u₀ v₀ : E → V d}
    (hu : TendsCAt k l u u₀ x) (hv : TendsCAt k l v v₀ x) :
    TendsCAt k l (fun t y => u t y ⬝ᵥ v t y) (fun y => u₀ y ⬝ᵥ v₀ y) x :=
  .sum (fun i _ => (hu.apply i).mul (hv.apply i))

variable {n : ι → E → Neck} {n₀ : E → Neck}
  {C s w ε : ι → E → ℝ} {C₀ s₀ w₀ ε₀ : E → ℝ} {x : E}

lemma tends_dX {y : ι → E → V 3} {y₀ : E → V 3}
    (hC : TendsCAt k l C C₀ x) (hy : TendsCAt k l y y₀ x) (hy0 : y₀ x ≠ 0) (v) :
    TendsCAt k l (fun t a => dX (C t a) (y t a) v)
      (fun a => dX (C₀ a) (y₀ a) v) x :=
  hC.neg.mul (tends_dot (hy.post (contDiffAt_angle hy0)) tendsCAt_fixed)

lemma tends_dθ {y : ι → E → V 3} {y₀ : E → V 3}
    (hy : TendsCAt k l y y₀ x) (hy0 : y₀ x ≠ 0) (v) :
    TendsCAt k l (fun t a => dθ (y t a) v) (fun a => dθ (y₀ a) v) x :=
  (hy.post ((contDiffAt_angle hy0).fderiv_right (le_refl (k+1)))).clm_apply tendsCAt_fixed

lemma tends_X {y : ι → E → V 3} {y₀ : E → V 3}
    (hC : TendsCAt k l C C₀ x) (hy : TendsCAt k l y y₀ x) (hy0 : y₀ x ≠ 0) :
    TendsCAt k l (fun t a => X (C t a) (y t a)) (fun a => X (C₀ a) (y₀ a)) x :=
  hC.neg.mul ((hy.post (contDiffAt_rad hy0)).sub tendsCAt_fixed)

lemma tends_potential {θ : ι → E → V 3} {θ₀ : E → V 3} {r : ι → E → ℝ} {r₀ : E → ℝ}
    (hc : TendsCAt k l (fun t a => (n t a).c) (fun a => (n₀ a).c) x) (hc0 : 0 < (n₀ x).c)
    (hs : TendsCAt k l s s₀ x) (hw : TendsCAt k l w w₀ x) (hr : TendsCAt k l r r₀ x)
    (hk : TendsCAt k l (fun t a => (n t a).k (θ t a)) (fun a => (n₀ a).k (θ₀ a)) x)
    (hF : TendsCAt k l (fun t a => (n t a).F (θ t a)) (fun a => (n₀ a).F (θ₀ a)) x) :
    TendsCAt k l (fun t a => (n t a).potential (s t a) (w t a) (r t a) (θ t a))
      (fun a => (n₀ a).potential (s₀ a) (w₀ a) (r₀ a) (θ₀ a)) x := by
  have hd := hc.post (Real.contDiffAt_sqrt hc0.ne')
  have hm := (tendsCAt_fixed (c := (1:ℝ))).sub hs
  have hK := (hs.mul hk).add (((tendsCAt_fixed (c := (2:ℝ))).mul hm).mul hd)
  have hdiff := hr.sub (hm.div hd (Real.sqrt_pos.mpr hc0).ne')
  exact (((hc.mul (hdiff.pow 2)).add (hK.mul hdiff)).add (hs.mul hF)).add (hs.mul hw)

lemma tends_form {y : ι → E → V 3} {y₀ : E → V 3}
    (hc : TendsCAt k l (fun t a => (n t a).c) (fun a => (n₀ a).c) x) (hc0 : 0 < (n₀ x).c)
    (hC : TendsCAt k l C C₀ x) (hs : TendsCAt k l s s₀ x) (hw : TendsCAt k l w w₀ x)
    (hy : TendsCAt k l y y₀ x) (hy0 : y₀ x ≠ 0)
    (hk : TendsCAt k l (fun t a => (n t a).k (angle (y t a)))
      (fun a => (n₀ a).k (angle (y₀ a))) x)
    (hF : TendsCAt k l (fun t a => (n t a).F (angle (y t a)))
      (fun a => (n₀ a).F (angle (y₀ a))) x)
    (hB : TendsCAt k l (fun t a => (n t a).B (angle (y t a)))
      (fun a => (n₀ a).B (angle (y₀ a))) x) (v v') :
    TendsCAt k l (fun t a => (n t a).form (C t a) (s t a) (w t a) (y t a) v v')
      (fun a => (n₀ a).form (C₀ a) (s₀ a) (w₀ a) (y₀ a) v v') x := by
  have hV := tends_potential hc hc0 hs hw (tends_X hC hy hy0) hk hF
  exact ((((tendsCAt_fixed.mul hV).mul tendsCAt_fixed).mul tendsCAt_fixed).sub
    ((tendsCAt_fixed.mul (tends_dX hC hy hy0 _)).add
      (tendsCAt_fixed.mul (tends_dX hC hy hy0 _)))) |>.add
      (tends_dot ((tends_dθ hy hy0 _).add ((hs.mul tendsCAt_fixed).smul hB))
        ((tends_dθ hy hy0 _).add ((hs.mul tendsCAt_fixed).smul hB)))

lemma tends_metric {z : V 4}
    (hc : TendsCAt k l (fun t a => (n t a).c) (fun a => (n₀ a).c) x) (hc0 : 0 < (n₀ x).c)
    (hC : TendsCAt k l C C₀ x) (hs : TendsCAt k l s s₀ x) (hw : TendsCAt k l w w₀ x)
    (hz : sp z ≠ 0)
    (hk : TendsCAt k l (fun t q => (n t q.1).k q.2)
      (fun q => (n₀ q.1).k q.2) (x, angle (sp z)))
    (hF : TendsCAt k l (fun t q => (n t q.1).F q.2)
      (fun q => (n₀ q.1).F q.2) (x, angle (sp z)))
    (hB : TendsCAt k l (fun t q => (n t q.1).B q.2)
      (fun q => (n₀ q.1).B q.2) (x, angle (sp z))) :
    TendsCAt k l (fun t q => (n t q.1).metric (C t q.1) (s t q.1) (w t q.1) q.2)
      (fun q => (n₀ q.1).metric (C₀ q.1) (s₀ q.1) (w₀ q.1) q.2) (x,z) := by
  have hx := tendsCAt_fst (n := k) (l := l) (p := (x,z))
  have hy := (tendsCAt_snd (n := k) (l := l) (p := (x,z))).clm (spCLM 3)
  have he := hx.prodMk (hy.post (contDiffAt_angle hz))
  exact tends_matrix (fun _ _ =>
    tends_form (E := E × V 4) (n := fun t q => n t q.1) (n₀ := fun q => n₀ q.1)
      (hx.andThen hc) hc0 (hx.andThen hC) (hx.andThen hs) (hx.andThen hw) hy hz
      (he.andThen hk) (he.andThen hF) (he.andThen hB) _ _)

lemma cd_metric {z : V 4}
    (hc : ContDiffAt ℝ k (fun a => (n₀ a).c) x) (hc0 : 0 < (n₀ x).c)
    (hC : ContDiffAt ℝ k C₀ x) (hs : ContDiffAt ℝ k s₀ x) (hw : ContDiffAt ℝ k w₀ x)
    (hz : sp z ≠ 0)
    (hk : ContDiffAt ℝ k (fun q => (n₀ q.1).k q.2) (x, angle (sp z)))
    (hF : ContDiffAt ℝ k (fun q => (n₀ q.1).F q.2) (x, angle (sp z)))
    (hB : ContDiffAt ℝ k (fun q => (n₀ q.1).B q.2) (x, angle (sp z))) :
    ContDiffAt ℝ k (fun q => (n₀ q.1).metric (C₀ q.1) (s₀ q.1) (w₀ q.1) q.2) (x,z) :=
  (tends_metric (n := fun _ => n₀) (l := pure ()) hc.tendsCAt hc0 hC.tendsCAt
    hs.tendsCAt hw.tendsCAt hz hk.tendsCAt hF.tendsCAt hB.tendsCAt).contDiffAt

private lemma tends_tx {t : ι → E → ℝ} {t₀ : E → ℝ} {v : ι → E → V 3} {v₀ : E → V 3}
    (ht : TendsCAt k l t t₀ x) (hv : TendsCAt k l v v₀ x) :
    TendsCAt k l (fun i y => tx (t i y) (v i y)) (fun y => tx (t₀ y) (v₀ y)) x :=
  (ht.prodMk hv).post (txCLE 3).contDiff.contDiffAt

private lemma tends_bil {m : ι → E → Mat 4 4} {m₀ : E → Mat 4 4}
    {u v : ι → E → V 4} {u₀ v₀ : E → V 4}
    (hm : TendsCAt k l m m₀ x) (hu : TendsCAt k l u u₀ x) (hv : TendsCAt k l v v₀ x) :
    TendsCAt k l (fun t y => bil (m t y) (u t y) (v t y))
      (fun y => bil (m₀ y) (u₀ y) (v₀ y)) x :=
  tends_dot hu (.pi fun i => .sum (s := Finset.univ) fun j _ => (tends_cell hm i j).mul (hv.apply j))

lemma tends_tiltRead {z : ι → E → V 4} {z₀ : E → V 4}
    (hC : TendsCAt k l C C₀ x) (hε : TendsCAt k l ε ε₀ x)
    (hz : TendsCAt k l z z₀ x) (hne : sp (z₀ x) ≠ 0) :
    TendsCAt k l (fun t y => tiltRead (C t y) (ε t y) (z t y))
      (fun y => tiltRead (C₀ y) (ε₀ y) (z₀ y)) x :=
  let hs := hz.clm (spCLM 3)
  tends_tx ((tendsCAt_fixed.mul (hz.apply 0)).add (hε.neg.mul (tends_X hC hs hne))) hs

variable {g : ι → E → Met} {g₀ : E → Met} {z : V 4}

lemma tends_tilt (hC : TendsCAt k l C C₀ x) (hε : TendsCAt k l ε ε₀ x) (hz : sp z ≠ 0)
    (hg : TendsCAt k l (fun t q => g t q.1 q.2) (fun q => g₀ q.1 q.2)
      (x, tiltRead (C₀ x) (ε₀ x) z)) :
    TendsCAt k l (fun t q => tilt (C t q.1) (ε t q.1) (g t q.1) q.2)
      (fun q => tilt (C₀ q.1) (ε₀ q.1) (g₀ q.1) q.2) (x,z) := by
  have hx := tendsCAt_fst (n := k) (l := l) (p := (x,z))
  have hy := tendsCAt_snd (n := k) (l := l) (p := (x,z))
  have he := hx.andThen hε
  have hc := hx.andThen hC
  have hr := (hx.prodMk (tends_tiltRead hc he hy hz)).andThen hg
  have hv (v : V 4) := tends_tx ((tendsCAt_fixed (c := -v 0)).sub
    (he.mul (tends_dX hc (hy.clm (spCLM 3)) hz (sp v)))) (tendsCAt_fixed (c := sp v))
  have hn : ∀ᶠ q in 𝓝 (x,z), sp q.2 ≠ 0 :=
    continuous_snd.sp.continuousAt.eventually (eventually_ne_nhds hz)
  apply tends_matrix
  intro i j
  refine (tends_bil hr (hv (Pi.single i 1)) (hv (Pi.single j 1))).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hn] with q hq
    exact (bil_tilt _ _ hq _ _ _).symm.trans (bil_single ..)
  · filter_upwards [hn] with q hq
    exact (bil_tilt _ _ hq _ _ _).symm.trans (bil_single ..)

lemma cd_tilt (hC : ContDiffAt ℝ k C₀ x) (hε : ContDiffAt ℝ k ε₀ x) (hz : sp z ≠ 0)
    (hg : ContDiffAt ℝ k (fun q => g₀ q.1 q.2) (x, tiltRead (C₀ x) (ε₀ x) z)) :
    ContDiffAt ℝ k (fun q => tilt (C₀ q.1) (ε₀ q.1) (g₀ q.1) q.2) (x,z) :=
  (tends_tilt (g := fun _ => g₀) (g₀ := g₀) (l := pure ())
    hC.tendsCAt hε.tendsCAt hz hg.tendsCAt).contDiffAt

end Neck
namespace Neck

variable (n : Neck) (C ε s w : ℝ)

/-- The tilted model metric in expanding clock. -/
def model : Met := tilt C ε (n.metric C s w)

def center : V 3 := (0.17:ℝ) • north

def radius : ℝ := 0.17 - n.u s / C

/-- Axis equilibrium in the model at w=0. -/
def pin : Phase := (n.radius C s • north, north)

lemma model_steady : SteadyMetric (n.model C ε s w) :=
  tilt_steady C ε (n.steady C s w)

variable {n} {H δ : ℝ} {creased : Bool}

lemma Valid.c_pos (hn : n.Valid H δ creased) : 0 < n.c :=
  lt_of_lt_of_le (by norm_num) hn.c.1

lemma Valid.cd (hn : n.Valid H δ creased) {z : V 4} (hz : sp z ≠ 0) :
    ContDiffAt ℝ ∞ (n.metric C s w) z :=
  let x := (0:ℝ)
  (cd_metric (n₀ := fun _ => n) (x := x) contDiffAt_const hn.c_pos
    (contDiffAt_const (c := C)) (contDiffAt_const (c := s)) (contDiffAt_const (c := w))
    hz ((hn.k_cd _ (rad_angle _)).comp (f := Prod.snd) (x, angle (sp z)) contDiffAt_snd)
    ((hn.F_cd _ (rad_angle _)).comp (f := Prod.snd) (x, angle (sp z)) contDiffAt_snd)
    ((hn.B_cd _ (rad_angle _)).comp (f := Prod.snd) (x, angle (sp z)) contDiffAt_snd)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)

lemma Valid.cd_model (hn : n.Valid H δ creased) {z : V 4} (hz : sp z ≠ 0) :
    ContDiffAt ℝ ∞ (n.model C ε s w) z := by
  have hz' : sp (tiltRead C ε z) ≠ 0 := by simpa only [tiltRead, Clock.read_sp]
  exact (cd_tilt (g₀ := fun _ => n.metric C s w) (x := (0:ℝ))
    (contDiffAt_const (c := C)) (contDiffAt_const (c := ε)) hz
    ((hn.cd C s w hz').comp (f := Prod.snd) ((0:ℝ), tiltRead C ε z) contDiffAt_snd)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)

lemma rad_north : rad north = 1 := by simp [north, rad_eq_one]

lemma rad_center : rad center = 0.17 := by
  rw [center, rad_smul, rad_north, mul_one, abs_of_pos (by norm_num)]

lemma angle_center : angle center = north :=
  (angle_smul (by norm_num) _).trans (angle_eq rad_north)

variable {x : V 3}

lemma locus_radius (hx : x ∈ locus δ) : rad x ∈ Icc 0.169 0.171 := by
  have h := abs_le.mp hx.1
  constructor <;> linarith only [h.1, h.2]

lemma locus_shell (hx : x ∈ locus δ) : rad x ∈ Icc 0.16 0.18 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (locus_radius hx)

lemma locus_mono {δ' : ℝ} (h : δ ≤ δ') : locus δ ⊆ locus δ' :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

private lemma continuous_cap (hx : |rad x - 0.17| ≤ 0.001) :
    ContinuousAt (fun y => rad (angle y - north)) x :=
  have hx0 : x ≠ 0 := rad_pos_iff.mp (by linarith only [(abs_le.mp hx).1])
  continuous_rad.continuousAt.comp
    (((contDiffAt_angle (k := 0) hx0).continuousAt).sub continuousAt_const)

lemma isCompact_locus (δ : ℝ) : IsCompact (locus δ) := by
  have hc : ContinuousOn (fun x => rad (angle x - north)) {x | |rad x - 0.17| ≤ 0.001} :=
    fun _ hx => (continuous_cap hx).continuousWithinAt
  exact (isCompact_rad_le 0.18).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed
      (isClosed_le ((continuous_rad.sub continuous_const).abs) continuous_const)
      isClosed_Iic)
    (fun _ hx => (locus_shell hx).2)

lemma mem_interior_locus (hx : |rad x - 0.17| < 0.001) (hθ : rad (angle x - north) < δ) :
    x ∈ interior (locus δ) :=
  mem_interior_iff_mem_nhds.mpr (inter_mem
    (((continuous_rad.sub continuous_const).abs.continuousAt).eventually (ge_mem_nhds hx))
    ((continuous_cap hx.le).eventually (ge_mem_nhds hθ)))

lemma center_mem_interior_locus (hδ : 0 < δ) : center ∈ interior (locus δ) :=
  mem_interior_locus (by rw [rad_center]; norm_num) (by rw [angle_center]; simpa)

end Neck

/-! ## Slicing independence -/

namespace Clock

/-- Stationary projective ray (to be used together with a trapping hypothesis). -/
def Fixed (g : Met) (e : Phase) : Prop :=
  ∀ t, pRay g 0 e t = e

structure Laws (ν : ℝ) (φ : V 3 → ℝ) (g g' : Met) (a b : ℝ) : Prop where
  chron {x y} : (Lor.ofSlice g).Chron (shell a b) x y →
    (Lor.ofSlice g').Chron (shell a b) (read ν φ x) (read ν φ y)
  time {x : V 3} : rad x ∈ Icc a b →
    (∀ t, (Lor.ofSlice g).time (tx t x) (tx 1 0)) →
    ∀ t, (Lor.ofSlice g').time (tx t x) (tx 1 0)
  /-- Period for reading the multiplier in the new clock is ν times as large. -/
  up {P K e} : (∀ x ∈ K, rad x ∈ Icc a b) →
    Fixed g e → Pin.Up g P K e →
    Fixed g' e ∧ Pin.Up g' (ν*P) K e ∧
      mult g' 0 e (ν*P) = mult g 0 e P ∧
      (Pin.HyperSide g P e → Pin.HyperSide g' (ν*P) e) ∧
      (Pin.Trapped g (interior K) e → Pin.Trapped g' (interior K) e)
  tangency {P K e} : (∀ x ∈ K, rad x ∈ Icc a b) →
    Fixed g e → Pin.Tangency g P K e →
    Fixed g' e ∧ Pin.Tangency g' (ν*P) K e
  not_trapped {K} : (∀ x ∈ K, rad x ∈ Icc a b) →
    (∀ e, ¬Pin.Trapped g K e) → ∀ e, ¬Pin.Trapped g' K e
  strict {J} : StrictEdge g a b J → StrictEdge g' a b J
  north {J e} : NorthEdge g a b J e → NorthEdge g' a b J e

class API : Prop where
  laws {ν φ g g' a b} : Link ν φ g g' a b → Laws ν φ g g' a b

namespace Link
export API (laws)
end Link
end Clock

namespace Neck

def region (δ : ℝ) (creased : Bool) : Set (V 3) :=
  if creased then {x | rad x ∈ Icc 0.16 0.18} else locus δ

lemma pin_one (n : Neck) (C : ℝ) :
    n.pin C 1 = (center, north) := by simp [pin, radius, u, center]

/-- Conclusions for the tilted model, at one homotopy parameter s.
Only the local metric tests require nonzero tuning w. -/
structure Laws (n : Neck) (δ : ℝ) (creased : Bool) (J : ℕ) (C ε s : ℝ) : Prop where
  setup {w} : |w| ≤ 1 → Setup (n.model C ε s w) 0.16 0.18
  regular {w} : |w| ≤ 1 → ∀ z, sp z ≠ 0 → Regular (n.model C ε s w) z
  axis (w : ℝ) : bil (n.model C ε s w (tx 0 center)) (tx 1 0) (tx 1 0) =
    2*s*w - 2*(1-s)^2
  vertical : s < 1 →
    ∀ t, (Lor.ofSlice (n.model C ε s 0)).time (tx t center) (tx 1 0)
  fixed : Clock.Fixed (n.model C ε s 0) (n.pin C s)
  up {P} : 0 < P → Pin.Up (n.model C ε s 0) P (region δ creased) (n.pin C s)
  enclosed : Pin.Trapped (n.model C ε s 0) (interior (region δ creased)) (n.pin C s)
  mult_lt : s < 1 → ∀ P, 0 < P → mult (n.model C ε s 0) 0 (n.pin C s) P < 1
  sends : s < 1 → ∃ t, (Lor.ofSlice (n.model C ε s 0)).Chron
    (interior (shell 0.16 0.18)) (tx 0 (n.pin C s).1) (tx t center)
  strict : s < 1 → creased = false →
    StrictEdge (n.model C ε s 0) 0.16 0.18 J
  tangency {P} : s = 1 → 0 < P →
    Pin.Tangency (n.model C ε s 0) P (region δ creased) (n.pin C s)
  north : s = 1 → creased = false →
    NorthEdge (n.model C ε s 0) 0.16 0.18 J (n.pin C s)

class API : Prop where
  laws {n : Neck} {H δ : ℝ} {creased : Bool} {J : ℕ} {C ε s : ℝ} :
    n.Tuned H δ creased J →
    10000 * H ≤ C →
    ε ∈ Ioc 0 (0.001 / H^2) →
    s ∈ Icc 0 1 →
    n.Laws δ creased J C ε s

namespace Tuned
export API (laws)
end Tuned

end Neck

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
