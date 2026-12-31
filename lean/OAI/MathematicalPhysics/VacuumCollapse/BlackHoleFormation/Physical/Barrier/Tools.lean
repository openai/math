module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Tools: Hessians, duality, transport
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances
open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

open SmoothBranching

/-!
## Coordinate Hessians

Second derivatives along a path; add and scalar chain rules;
a convenient squared distance test.
-/

section

open SmoothBranching.Coord

variable {n : ℕ} {g : V n → Mat n n} {f : V n → ℝ} {x : V n}

private theorem along [ConnectAPI] {c : ℝ → V n} {v : ℝ → V n} {a : V n} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (c t))
    (hc : (flat n).HasCovAt g c v (v t) a t)
    (hv : ∀ᶠ s in 𝓝 t, HasDerivAt c (v s) s) :
    HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (v t)) t ∧
      HasDerivAt (deriv (f ∘ c))
        (bil (hessian g f (c t)) (v t) (v t) + fderiv ℝ f (c t) a) t := by
  have ct := hv.self_of_nhds
  have h : ∀ᶠ s in 𝓝 t, HasDerivAt (f ∘ c) (fderiv ℝ f (c s) (v s)) s := by
    filter_upwards [hv, ct.continuousAt.eventually (hf.eventually (by decide))] with s vs fs
    exact (fs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ vs
  refine ⟨h.self_of_nhds, ?_⟩
  have hd := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hd' := (hd.comp_hasDerivAt _ ct).clm_apply
    (hasDerivWithinAt_univ.mp (Mfd.hasCov_flat_iff.mp hc).2)
  refine (hd'.congr_deriv ?_).congr_of_eventuallyEq (h.mono fun _ h => h.deriv)
  rw [bil_hessian hf, Function.comp_apply, map_sub]
  abel

private theorem vel_near {M : Mfd n} {c : ℝ → M} {t : ℝ} (hc : CdAt line M 2 c t) :
    ∀ᶠ s in 𝓝 t, HasVelAt M c (vel M c s) s :=
  ((hc.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).eventually line.reg_one M.reg_one (by decide)).mono
    fun _ h => h.hasVelAt le_rfl

public theorem along_flat [ConnectAPI] {c : ℝ → V n} {t : ℝ}
    (hc : CdAt line (flat n) 2 c t) (hf : ContDiffAt ℝ 2 f (c t)) :
    HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (vel (flat n) c t)) t ∧
      HasDerivAt (deriv (f ∘ c))
        (bil (hessian g f (c t)) (vel (flat n) c t) (vel (flat n) c t) +
          fderiv ℝ f (c t) ((flat n).accel g c t)) t :=
  along hf (hc.hasCovAt_accel g) ((vel_near hc).mono fun _ => hasVelAt_flat_iff.mp)

public theorem along_chart [ConnectAPI] {M : Mfd n} {g : M → Mat n n}
    {c : ℝ → M} {t : ℝ} {e : OpenPartialHomeomorph M (V n)} (hc : CdAt line M 2 c t)
    (hg : M.IsMetricAt 1 g (c t)) (he : IsChart M 2 e) (ht : c t ∈ e.source)
    (hf : ContDiffAt ℝ 2 f (e (c t))) :
    let x := e (c t)
    let J := jac M (flat n) e (c t)
    let v := J *ᵥ vel M c t
    HasDerivAt (deriv ((f ∘ e) ∘ c))
      (bil (hessian (M.inChart g e) f x) v v + fderiv ℝ f x (J *ᵥ M.accel g c t)) t := by
  have ha := ((Mfd.hasCov_chart_iff hg he ht).mp (hc.hasCovAt_accel g)).2
  refine (along (c := e ∘ c) hf ha ?_).2
  filter_upwards [vel_near hc, hc.continuousAt (e.open_source.mem_nhds ht)] with s vs hs
  exact hasVelAt_flat_iff.mp (((he.cdAt hs).hasJacAt (by decide)).comp_hasVelAt _ vs)

public section
open SmoothBranching.Extensions

/-- The dot product. -/
def dot : V n →L[ℝ] V n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

lemma dot_apply (v w : V n) : dot v w = v ⬝ᵥ w := by exact rfl

lemma norm_sq_le (v : V n) : ‖v‖ ^ 2 ≤ dot v v := by
  have hi (i) (_ : i ∈ Finset.univ) : 0 ≤ v i * v i := mul_self_nonneg _
  have hn : 0 ≤ dot v v := Finset.sum_nonneg hi
  rw [← Real.le_sqrt (norm_nonneg _) hn, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum hi (Finset.mem_univ i)

lemma dot_pos (hx : x ≠ 0) : 0 < dot x x :=
  (pow_pos (norm_pos_iff.mpr hx) 2).trans_le (norm_sq_le _)

/-- Half squared distance. -/
@[expose] def cost (x y : V n) : ℝ := (1 / 2 : ℝ) * dot (y - x) (y - x)

lemma cost_pos {y : V n} (hy : y ≠ x) : 0 < cost x y :=
  mul_pos (by norm_num) (dot_pos (sub_ne_zero.mpr hy))

lemma cost_self : cost x x = 0 := by simp [cost]

lemma cost_comm (x y : V n) : cost x y = cost y x := by
  simp only [cost, ← neg_sub x y, map_neg, neg_apply, neg_neg]

lemma cd_cost : ContDiff ℝ 2 (cost x) :=
  let h := contDiff_id.sub (contDiff_const (c := x))
  contDiff_const.mul ((dot.contDiff.comp h).clm_apply h)

lemma d_cost (x y : V n) : fderiv ℝ (cost x) y = dot (y - x) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have h' := ((dot.hasFDerivAt.comp y h).clm_apply h).const_mul (1 / 2 : ℝ)
  refine h'.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
  change (1 / 2 : ℝ) * (dot (y - x) v + dot v (y - x)) = _
  simp only [dot_apply, dotProduct_comm v]
  ring

lemma d_cost_self : fderiv ℝ (cost x) x = 0 := by rw [d_cost, sub_self, map_zero]

lemma hess_cost (v : V n) : bil (hessian g (cost x) x) v v = dot v v := by
  have h : HasFDerivAt (fun y => dot (y - x)) dot x :=
    dot.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)
  rw [bil_hessian cd_cost.contDiffAt, d_cost_self, zero_apply, sub_zero,
    show _ = _ from funext (d_cost x), h.fderiv]

variable {u : V n → ℝ}

lemma hess_add (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (v : V n) :
    bil (hessian g (f + u) x) v v = bil (hessian g f x) v v + bil (hessian g u x) v v := by
  have e : fderiv ℝ (f + u) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ u := by
    filter_upwards [hf.eventually (by decide), hu.eventually (by decide)] with y fy uy
    exact fderiv_add (fy.differentiableAt (by decide)) (uy.differentiableAt (by decide))
  have h : ContDiffAt ℝ 2 (f + u) x := hf.add hu
  rw [bil_hessian h, bil_hessian hf, bil_hessian hu, e.eq_of_nhds, e.fderiv_eq,
    fderiv_add ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  simp only [add_apply, Pi.add_apply]
  abel

lemma hess_smul (hf : ContDiffAt ℝ 2 f x) (a : ℝ) (v : V n) :
    bil (hessian g (a • f) x) v v = a * bil (hessian g f x) v v := by
  let F (t : ℝ) := a * t
  have d : deriv F = fun _ => a := funext fun y => by simp [F]
  have cd : ContDiffAt ℝ 2 F (f x) := contDiffAt_const.mul contDiffAt_id
  change bil (hessian g (F ∘ f) x) v v = _
  simp [bil_hessian_comp cd hf, d]

/-- Squared difference penalty. -/
@[expose] def penalty (u : V n → ℝ) (a : ℝ) : V n → ℝ := fun y => (u y - a) ^ 2

lemma cd_penalty (hu : ContDiffAt ℝ 2 u x) (a : ℝ) : ContDiffAt ℝ 2 (penalty u a) x :=
  (hu.sub contDiffAt_const).pow 2

lemma d_penalty (hu : ContDiffAt ℝ 2 u x) (a : ℝ) :
    fderiv ℝ (penalty u a) x = (2 * (u x - a)) • fderiv ℝ u x := by
  have h := (hu.differentiableAt (by decide)).hasFDerivAt.sub_const a
  unfold penalty
  simp only [sq, two_mul, add_smul]
  exact (h.mul h).fderiv

lemma hess_penalty (hu : ContDiffAt ℝ 2 u x) (a : ℝ) (v : V n) :
    bil (hessian g (penalty u a) x) v v =
      2 * (u x - a) * bil (hessian g u x) v v + 2 * fderiv ℝ u x v ^ 2 := by
  let F (t : ℝ) := (t - a) ^ 2
  have cd : ContDiffAt ℝ 2 F (u x) := (contDiffAt_id.sub contDiffAt_const).pow 2
  have d : deriv F = fun t => 2 * (t - a) := funext fun t => by simp [F, sq, two_mul]
  change bil (hessian g (F ∘ u) x) v v = _
  rw [bil_hessian_comp cd hu, d]
  simp [sq, mul_assoc]

lemma cd_combo (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (a : ℝ) :
    ContDiffAt ℝ 2 (f + a • u) x :=
  hf.add (hu.const_smul a)

lemma d_combo (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (a : ℝ) :
    fderiv ℝ (f + a • u) x = fderiv ℝ f x + a • fderiv ℝ u x := by
  have h : ContDiffAt ℝ 2 (a • u) x := hu.const_smul a
  rw [fderiv_add (hf.differentiableAt (by decide)) (h.differentiableAt (by decide)),
    fderiv_const_smul (hu.differentiableAt (by decide))]

lemma hess_combo (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (a : ℝ) (v : V n) :
    bil (hessian g (f + a • u) x) v v =
      bil (hessian g f x) v v + a * bil (hessian g u x) v v := by
  have h : ContDiffAt ℝ 2 (a • u) x := hu.const_smul a
  rw [hess_add hf h, hess_smul hu]

theorem tendsto_hess {ι : Type} {l : Filter ι} {y : ι → V n} {G : ι → V n → Mat n n}
    (hy : Tendsto y l (𝓝 x)) (hf : ContDiffAt ℝ 2 f x)
    (hg : Tendsto (fun i => christ (G i) (y i)) l (𝓝 (christ g x))) :
    Tendsto (fun i => hessian (G i) f (y i)) l (𝓝 (hessian g f x)) := by
  simp only [tendsto_pi_nhds] at hg
  have d (a) : ContDiffAt ℝ 1 (pd a f) x := hf.pd a le_rfl
  change Tendsto (fun i a b => hessian (G i) f (y i) a b) _ (𝓝 fun a b => hessian g f x a b)
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  simp only [hessian, Matrix.of_apply]
  refine (((d b).pd a (m := 0) (by decide)).continuousAt.tendsto.comp hy).sub ?_
  exact tendsto_finsetSum _ fun c _ => (hg c a b).mul ((d c).continuousAt.tendsto.comp hy)

end

end

/-!
## Dual cone helpers
-/

public section

variable {n : ℕ}

@[expose] def row : (V n →L[ℝ] ℝ) →L[ℝ] V n :=
  .pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

lemma row_dot (d : V n →L[ℝ] ℝ) (v : V n) : row d ⬝ᵥ v = d v := by
  rw [dotProduct_comm]
  calc
    _ = d (∑ i, v i • Pi.single i (1 : ℝ)) := by
      simp only [map_sum, map_smul]
      rfl
    _ = d v := by rw [sum_smul_single_one]

lemma row_ext {d : V n →L[ℝ] ℝ} {p : V n} (h : ∀ v, p ⬝ᵥ v = d v) : row d = p := by
  funext i
  exact (h (Pi.single i 1)).symm.trans (by rw [dotProduct_single, mul_one])

lemma grad_eq (g : V n → Mat n n) (f : V n → ℝ) (x : V n) :
    Coord.gradUp g f x = (g x)⁻¹ *ᵥ row (fderiv ℝ f x) := rfl

variable {p q : V n}

lemma dual_negative {g : Mat n n} (hg : Lorentz g) (hp : bil g⁻¹ p p = 0)
    (hq : bil g⁻¹ q p < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, bil g⁻¹ (p + t • q) (p + t • q) < 0 := by
  let a := bil g⁻¹ q p
  let b := bil g⁻¹ q q
  have h : ContinuousAt (fun t => a + a + t * b) 0 := by fun_prop
  have h₀ := h.eventually (gt_mem_nhds (a := 0) (by
    simpa only [zero_mul, add_zero] using add_neg hq hq))
  filter_upwards [h₀.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have h' : t * (a + a + t * b) < 0 := mul_neg_of_pos_of_neg ht0 ht
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hp, hg.inv.bil_comm p q]
  dsimp [a, b] at h'
  linarith only [h']

lemma dual_temporal {c : Cone n} (hc : c.Good) (hp : bil c.g⁻¹ p p = 0)
    (hm : c.mono p) (hq : bil c.g⁻¹ q p < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, c.temporal (p + t • q) := by
  filter_upwards [dual_negative hc.toLorentz hp hq, self_mem_nhdsWithin] with t ht ht0
  refine (hc.temporal_or_neg ht).resolve_right fun hn => ?_
  have h := hc.mono_bil hn.mono hm
  rw [bil_neg_left, bil_add_left, bil_smul_left, hp] at h
  linarith [mul_neg_of_pos_of_neg ht0 hq]

lemma dual_pos {g : Mat n n} (hg : Lorentz g) (hp : bil g⁻¹ p p = 0)
    (hq : bil g⁻¹ q p < 0) {v : V n} (pv : p ⬝ᵥ v = 0) (qv : q ⬝ᵥ v = 0) (hv : v ≠ 0) :
    0 < bil g v v := by
  obtain ⟨_, ht⟩ := (dual_negative hg hp hq).exists
  exact hg.spacelikeKer_iff.mpr ht (by simp [add_dotProduct, smul_dotProduct, pv, qv]) hv

/-- Trapping inequality tested against future null normals implies the same
inequality against a future timelike normal: extend along a spacelike normal
to both null endpoints. -/
lemma time_test {c : Cone 4} {k a : V 4} {e : Fin 2 → V 4}
    (hc : c.Good) (hk : c.time k) (he : ∀ i, bil c.g k (e i) = 0)
    (ht : ∀ l, c.causal l → l ≠ 0 → bil c.g l l = 0 →
      (∀ i, bil c.g l (e i) = 0) → 0 ≤ bil c.g l a) :
    0 ≤ bil c.g k a := by
  let L (z : V 4) : V 4 →ₗ[ℝ] ℝ :=
    { toFun := fun w => bil c.g w z
      map_add' := fun _ _ => bil_add_left ..
      map_smul' := fun _ _ => bil_smul_left .. }
  let R := (L k).prod (LinearMap.pi fun i => L (e i))
  have h : R.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [V, Module.finrank_prod])
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have wk : bil c.g w k = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hw)
  have we (i) : bil c.g w (e i) = 0 := congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hw)) i
  have kw := (hc.bil_comm _ _).trans wk
  have kk := hc.neg hk
  have ww := hc.perp_pos kk kw hw0
  let b := -bil c.g k k / bil c.g w w
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr kk.le) ww.le
  have aux (r : ℝ) (hr : r ^ 2 = b) : 0 ≤ bil c.g k a + r * bil c.g w a := by
    rw [← bil_smul_left, ← bil_add_left]
    have neg : bil c.g k (k + r • w) < 0 := by
      simpa only [bil_add_right, bil_smul_right, kw, mul_zero, add_zero] using kk
    have null : bil c.g (k + r • w) (k + r • w) = 0 := by
      simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, kw, wk]
      linarith only [(eq_div_iff ww.ne').mp hr]
    refine ht _ ((hc.causal_iff hk).mpr ⟨null.le, neg.le⟩) (fun h₀ => neg.ne ?_) null ?_
    · rw [h₀, bil_zero_right]
    · intro i
      rw [bil_add_left, bil_smul_left, he, we, mul_zero, add_zero]
  linarith only [aux √b (Real.sq_sqrt hb), aux (-√b) ((neg_sq _).trans (Real.sq_sqrt hb))]

end

/-!
## Compact selection at an ultrafilter
-/

public section

variable {ι X : Type*} [TopologicalSpace X] {l : Ultrafilter ι} {K : Set X}

lemma compact_limit (hc : IsCompact K) {y : ι → X} (hy : ∀ᶠ i in l, y i ∈ K) :
    ∃ x ∈ K, Tendsto y l (𝓝 x) :=
  hc.ultrafilter_le_nhds' (l.map y) hy

lemma compact_select (hc : IsCompact K) {P : ι → X → Prop}
    (h : ∀ᶠ i in l, ∃ x ∈ K, P i x) :
    ∃ x ∈ K, ∃ y : ι → X, Tendsto y l (𝓝 x) ∧ ∀ᶠ i in l, P i (y i) := by
  obtain ⟨_, x, _⟩ := h.exists
  have : Nonempty X := ⟨x⟩
  choose! y hy using (show ∀ i, (∃ x ∈ K, P i x) → ∃ x ∈ K, P i x from fun _ => id)
  obtain ⟨z, hz, ht⟩ := compact_limit hc (h.mono fun i hi => (hy i hi).1)
  exact ⟨z, hz, y, ht, h.mono fun i hi => (hy i hi).2⟩

end

/-!
## Transport of trap conditions

Acceleration is natural, so the single-point trap path condition transports
through local isometries, with reparametrization for rescaling by a constant.
-/

section

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {U S : Set M} {W T : Set N}
  {x : M} {f : M → N}

private lemma to_accel [ConnectAPI] {c : ℝ → M} {v : ℝ → V 4} {u w : V 4} {t : ℝ}
    (hc : M.HasCovAt g.mat c v u w t) (hv : vel M c =ᶠ[𝓝 t] v) :
    vel M c t = u ∧ M.accel g.mat c t = w :=
  ⟨HasVelAt.vel hc.hasVel, ConnectAPI.eq_covAlong <| hc.congr_of_eventuallyEq
    (EventuallyEq.refl _ _) (hv.filter_mono nhdsWithin_le_nhds) rfl hv.eq_of_nhds⟩

private lemma map_accel [ConnectAPI] {c : ℝ → M} {t : ℝ}
    (hc : CdAt line M 2 c t) (hh : h.Regular 1 W)
    (hf : g.LocalIso h 1 U W f) (ht : c t ∈ U) :
    vel N (f ∘ c) t = jac M N f (c t) *ᵥ vel M c t ∧
      N.accel h.mat (f ∘ c) t = jac M N f (c t) *ᵥ M.accel g.mat c t := by
  apply to_accel ((hc.hasCovAt_accel _).map (hf.cdAt ht) (hf.det _ ht)
    (hh.isMetricAt (hf.mapsTo ht)) (hf.eventuallyEq_mat ht).symm)
  filter_upwards [vel_near hc, hc.continuousAt (hf.isOpen.mem_nhds ht)] with s hv hs
  exact (((hf.cdAt_one hs).hasJacAt le_rfl).comp_hasVelAt s hv).vel

private lemma paths_map [ConnectAPI] {c : Fin 2 → ℝ → M}
    (hh : h.Regular 1 W) (hf : g.LocalIso h 1 U W f) (hx : x ∈ U)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ T) (hc : g.TrapPaths S x c) :
    h.TrapPaths T (f x) (fun i => f ∘ c i) := by
  have hc0 (i) : c i 0 ∈ U := (hc.base i).symm ▸ hx
  have ma (i) := map_accel (hc.cd i) hh hf (hc0 i)
  simp only [hc.base] at ma
  refine ⟨fun i => (hf.cdAt (hc0 i)).comp _ (hc.cd i),
    fun i => congrArg f (hc.base i), ?_, ?_, ?_⟩
  · intro i
    filter_upwards [(hc.cd i).continuousAt.eventually (by rw [hc.base]; exact hm), hc.mem i]
      with t ht hs
    exact ht hs
  · simpa only [(ma _).1, hf.bil hx] using hc.orth
  · intro k
    have hs : Function.Surjective (jac M N f x).mulVec :=
      Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
        ⟨_, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hf.det _ hx))⟩
    obtain ⟨k, rfl⟩ := hs k
    simp only [(ma _).1, (ma _).2, hf.causal_iff hx, hf.bil hx]
    exact fun h₁ h₂ => hc.trap k h₁ (by rintro rfl; exact h₂ (Matrix.mulVec_zero _))

private lemma trap_image [ConnectAPI] {U' : Set M}
    (hh : h.Regular 1 W) (hf : g.LocalIso h 1 U W f)
    (hs : S ⊆ U) (ht : g.TrapSet U' S) : h.TrapSet W (f '' S) where
  compact := ht.compact.image_of_continuousOn (hf.continuousOn.mono hs)
  nonempty := ht.nonempty.image _
  subset := (hf.mapsTo.mono_left hs).image_subset
  paths _ := by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨_, hc⟩ := ht.paths x hx
    exact ⟨_, paths_map hh hf (hs hx) (.of_forall fun _ => mem_image_of_mem _) hc⟩

public lemma trap_pull [ConnectAPI] (hg : g.Regular 1 U)
    (hf : g.IsoEmb h 1 U W f) (hs : T ⊆ f '' U) (ht : h.TrapSet W T) :
    g.TrapSet U (U ∩ f ⁻¹' T) := by
  have : Nonempty M := by
    obtain ⟨x, _⟩ := hs ht.nonempty.some_mem
    exact ⟨x⟩
  have e := hf.injOn.leftInvOn_invFunOn
  have him : Function.invFunOn f U '' T = U ∩ f ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hs hy
      rw [e hx]
      exact ⟨hx, hy⟩
    · exact fun h => ⟨_, h.2, e h.1⟩
  rw [← him]
  exact trap_image hg hf.invFunOn.toLocalIso hs ht

private lemma accel_scale (g : Lor M) {r : ℝ} (hr : r ≠ 0) (c : ℝ → M) (t : ℝ) :
    M.accel (g.scale r).mat c t = M.accel g.mat c t := by
  simp only [Lor.scale_mat, Mfd.accel, Mfd.covAlong, Mfd.pchrist, Mfd.inChart_smul,
    Coord.christApply_smul hr]

private lemma dilate_accel [ConnectAPI] (g : Lor M) (a : ℝ) {t : ℝ} {c : ℝ → M}
    (hc : CdAt line M 2 c (a * t)) :
    vel M (c ∘ (a * ·)) t = a • vel M c (a * t) ∧
    M.accel g.mat (c ∘ (a * ·)) t = a ^ 2 • M.accel g.mat c (a * t) := by
  rw [sq, mul_smul]
  have hd (s) := hasDerivAt_const_mul (x := s) a
  apply to_accel (((hc.hasCovAt_accel _).comp (hd t).hasDerivWithinAt
    (mapsTo_univ _ _)).const_smul a)
  exact ((hd t).continuousAt.eventually (vel_near hc)).mono fun s hv =>
    (hv.scomp s (hd s)).vel

private lemma weak_scale [ConnectAPI] {r : ℝ} (hr : 0 < r)
    (h : WeakAt g S x) : WeakAt (g.scale r) S x := by
  rcases h with ⟨c, hc⟩ | h
  · left
    let a := Real.sqrt r⁻¹
    have ha : 0 < a := Real.sqrt_pos.2 (inv_pos.2 hr)
    have e : r * a ^ 2 = 1 := by
      rw [Real.sq_sqrt (inv_nonneg.2 hr.le), mul_inv_cancel₀ hr.ne']
    have bi (v w) : bil ((g.scale r).mat x) v w = r * bil (g.mat x) v w := smul_bil ..
    have cd : CdAt line line 2 (a * ·) 0 :=
      (cdAt_iff_contDiffAt line line).2 (contDiffAt_const.mul contDiffAt_id)
    have ci (i) : CdAt line M 2 (c i) (a * 0) := by rw [mul_zero]; exact hc.cd i
    have da (i) := dilate_accel g a (ci i)
    simp only [mul_zero] at da
    refine ⟨fun i => c i ∘ (a * ·), fun i => (ci i).comp _ cd,
      fun i => by simp only [Function.comp_apply, mul_zero, hc.base], ?_, ?_, ?_⟩
    · intro i
      have hct : Tendsto (a * ·) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero] using cd.continuousAt.tendsto
      exact hct.eventually (hc.mem i)
    · simp only [bi]
      simp only [(da _).1, bil_smul_smul, ← mul_assoc, e, one_mul]
      exact hc.orth
    · intro k
      simp only [Lor.scale_causal _ hr, bi, accel_scale _ hr.ne']
      simp only [(da _).1, (da _).2, bil_smul_right,
        mul_eq_zero_iff_left hr.ne', mul_eq_zero_iff_left ha.ne']
      intro h₁ h₂ h₃ h₄
      simp only [← mul_assoc, e, one_mul]
      exact hc.trap k h₁ h₂ h₃ h₄
  · right
    have he : (g.scale r).SameCones g :=
      ⟨rfl, funext fun _ => funext fun _ => propext (g.scale_causal hr)⟩
    rw [he.causal_rel]
    exact h

private lemma weak_image [ConnectAPI] [Lor.PathCalc]
    (hh : h.Regular 1 W) (hf : g.IsoEmb h 1 U W f) (hx : x ∈ U)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ T)
    (hs : WeakAt g S x) : WeakAt h T (f x) := by
  rcases hs with ⟨c, hc⟩ | hs
  · exact .inl ⟨_, paths_map hh hf.toLocalIso hx hm hc⟩
  refine .inr fun B hB => ?_
  obtain ⟨y, hy, hn, hc⟩ := hs _ (inter_mem (hf.isOpen.mem_nhds hx) (inter_mem hm
    ((hf.cdAt_one hx).continuousAt hB)))
  obtain ⟨hyU, hm', _⟩ := hc.left_mem
  exact ⟨_, hm' hy, fun e => hn (hf.injOn hyU hx e),
    hf.map_causal' inter_subset_left (fun _ h => h.2.2) hc⟩

public lemma weak_pull [ConnectAPI] [Lor.PathCalc] {r : ℝ}
    (hg : g.Regular 1 U) (hr : 0 < r)
    (hf : g.LocalIso (h.scale r) 1 U W f) (hx : x ∈ U)
    (ht : WeakAt h T (f x)) (hm : ∀ᶠ y in 𝓝 x, f y ∈ T → y ∈ S) :
    WeakAt g S x := by
  obtain ⟨A, hxA, sub, e⟩ := hf.exists_isoEmb hx
  have : Nonempty M := ⟨x⟩
  have hi := e.injOn.leftInvOn_invFunOn
  rw [← hi hxA]
  refine weak_image (hg.mono e.isOpen sub) e.invFunOn (mem_image_of_mem _ hxA)
    ?_ (weak_scale hr ht)
  rw [← e.map_nhds hxA, eventually_map]
  filter_upwards [e.isOpen.mem_nhds hxA, hm] with y hy using by rw [hi hy]; exact id

private lemma weak_mono (h : WeakAt g S x) (hst : S ⊆ U) : WeakAt g U x := by
  rcases h with ⟨c, hc⟩ | h
  · exact .inl ⟨c, { hc with mem := fun i => (hc.mem i).mono fun _ h => hst h }⟩
  refine .inr fun B hB => ?_
  obtain ⟨y, hy, hc⟩ := h B hB
  exact ⟨y, hst hy, hc⟩

public lemma enlarge [Lor.PathCalc] (hs : Weak g S) (hsu : S ⊆ U)
    (h : ∀ x ∈ U, ∃ y ∈ S, g.Causal U y x) : Weak g U := by
  intro x hx
  obtain ⟨y, hy, hc⟩ := h x hx
  rcases eq_or_ne x y with rfl | hne
  · exact weak_mono (hs x hy) hsu
  refine .inr fun B hB => ?_
  obtain ⟨A, hxA, hA, sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hB (compl_singleton_mem_nhds hne))
  have hx' := mem_interior_iff_mem_nhds.mpr hxA
  obtain ⟨z, hz, _, hc'⟩ := hc.enter isOpen_interior
    (fun hy => (sub (interior_subset hy)).2 rfl) hx'
  rw [isOpen_interior.frontier_eq] at hz
  exact ⟨z, hc'.left_mem.1, by rintro rfl; exact hz.2 hx',
    hc'.mono fun _ hw => (sub (closure_minimal interior_subset hA hw.2)).1⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
