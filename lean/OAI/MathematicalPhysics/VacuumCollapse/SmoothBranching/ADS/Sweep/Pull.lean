module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI

/-!
# Spatial pullback for PEC

Under change of spatial coordinates (also allowing slow partials), PEC
fields transform tensorially in the spatial 1-form slots. Internal
indices (including on Spin) do not transform. This makes it possible to
use angular patches in the layer sweep of ADh–i for PEC posed in global
Cartesian coordinates.

Here: the action on states, boundary shadows and boundary projections
for a spatial matrix `J` (a spacetime Jacobian fixing dt and ∂ₜ).
In the differential operator calculation we reduce the transport row
to CEFE exterior residuals and invoke their covariance.

* `Spatial`, `Align` and `state`: algebraic action. `Align` states that
  tangential projectors intertwine; e.g. for changes mapping normals
  and conormals to each other.
* `Change` maps new to old spacetime points; `Regular` asks `j` is
  spatial invertible Jacobian on the scaled partials; `Boundary` asks
  wall matches with alignment.
* `Change.field` and `Change.problem` pull back states and PDEs from
  old coordinates (note `force` must transform tensorially).
* `Change.Regular`: `resid`, `nice`, `sol`, `of_sol`, using
  `CEFE.TransformAPI`. No invertibility of the state coframe is
  needed to pull back the residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Pull

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open CEFE _root_.Set _root_.Filter
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Spatial matrices -/

structure Spatial (J : Mat 4 4) : Prop where
  row : ∀ i, J 0 i = if i = 0 then 1 else 0
  col : ∀ i, J i 0 = if i = 0 then 1 else 0

variable {J : Mat 4 4}

lemma Spatial.row_mul (h : Spatial J) (A : Mat 4 4) : (J * A) 0 = A 0 := by
  funext i
  simp [Matrix.mul_apply, h.row]

lemma Spatial.col_mul (h : Spatial J) (A : Mat 4 4) (i : Fin 4) :
    (A * J) i 0 = A i 0 := by simp [Matrix.mul_apply, h.col]

lemma Spatial.inv (h : Spatial J) (hd : J.det ≠ 0) : Spatial J⁻¹ where
  row i := by
    rw [← h.row_mul J⁻¹, mat_mul_inv hd, Matrix.one_apply]
    simp only [eq_comm (a := (0 : Fin 4))]
  col i := by rw [← h.col_mul J⁻¹, mat_inv_mul hd, Matrix.one_apply]

lemma Spatial.vec (h : Spatial J) : J *ᵥ join 1 0 = join 1 0 := by
  have e : (join 1 0 : V 4) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e, Matrix.mulVec_single]
  funext i
  simp [Pi.single_apply, h.col]

lemma Spatial.thread_iff (h : Spatial J) (hd : J.det ≠ 0) (m : Mat 4 4) :
    Thread (m * J) 0 ↔ Thread m 0 := by
  have d : (m * J).det ≠ 0 ↔ m.det ≠ 0 := by simp [Matrix.det_mul, hd]
  have t : (m * J)⁻¹ 0 = m⁻¹ 0 := by
    rw [Matrix.mul_inv_rev, (h.inv hd).row_mul]
  have v : (m * J) *ᵥ join 1 0 = m *ᵥ join 1 0 := by
    rw [← Matrix.mulVec_mulVec, h.vec]
  constructor
  · intro ht
    exact ⟨⟨d.mp ht.det, t ▸ ht.dt⟩, v ▸ ht.time⟩
  · intro ht
    exact ⟨⟨d.mpr ht.det, t.symm ▸ ht.dt⟩, v.symm ▸ ht.time⟩

/-! ## Covectors -/

section
variable {E : Type}

lemma join_succ (t : E) (x : Sp3 E) (i : Fin 3) : join t x i.succ = x i := by fin_cases i <;> rfl

variable [AddCommGroup E] [Module ℝ E]

def cov (J : Mat 4 4) (x : Sp3 E) : Sp3 E :=
  fun i => ∑ j, J j.succ i.succ • x j

lemma linear_cov (J : Mat 4 4) : IsLinearMap ℝ (cov (E := E) J) where
  map_add x y := by funext i; simp [cov, smul_add, Finset.sum_add_distrib]
  map_smul c x := by funext i; simp [cov, Finset.smul_sum, smul_comm c]

lemma Spatial.time_pull (h : Spatial J) (a : Frm E) :
    pull₁ J a 0 = a 0 := by
  simp [pull₁, push, sum4_eq, h.col]

lemma Spatial.tail_pull (h : Spatial J) (a : Frm E) :
    tail (pull₁ J a) = cov J (tail a) := by
  funext i
  simp only [tail, pull₁, push, sum4_eq, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ, h.row, ite_eq_right i.succ_ne_zero, zero_smul, zero_add]
  rfl

lemma Spatial.pull_join (h : Spatial J) (t : E) (x : Sp3 E) :
    pull₁ J (join t x) = join t (cov J x) := by
  funext i
  refine Fin.cases (h.time_pull _) (fun j => ?_) i
  rw [join_succ]
  change tail (pull₁ J (CEFE.join t x)) j = _
  rw [h.tail_pull, show tail (join t x) = x from funext (join_succ t x)]

lemma cov_one (x : Sp3 E) : cov 1 x = x := by
  funext i
  simp [cov, Matrix.one_apply]

lemma cov_mul (A : Mat 4 4) (h : Spatial J) (x : Sp3 E) :
    cov (A * J) x = cov J (cov A x) := by
  have e (j i : Fin 3) : (A * J) j.succ i.succ = ∑ k : Fin 3, J k.succ i.succ * A j.succ k.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, h.row, ite_eq_right i.succ_ne_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ => mul_comm ..
  funext i
  simp only [cov, e, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma Spatial.mixed (h : Spatial J) (r : Two E) :
    (pull₂ J r).1 = cov J r.1 := by
  have e (k : Fin 3) : r.get 0 k.succ = r.1 k := by fin_cases k <;> rfl
  funext i
  change sum4 (fun a => sum4 (fun b => J a 0 • J b i.succ • r.get a b)) = _
  simp only [sum4_eq, ← Finset.smul_sum]
  simp only [h.col, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_succ, h.row, ite_eq_right i.succ_ne_zero, zero_smul, zero_add]
  simp only [e, cov]

end

/-! ## Pointwise action -/

def tr (J : Mat 4 4) (t : Tr) : Tr := (t.1, cov J t.2)

def state (J : Mat 4 4) (s : State) : State := (tr J s.tr, s.spin)

def shadow (J : Mat 4 4) (z : Shadow) : Shadow := (z.I, pull₁ J z.A)

lemma linear_tr (J : Mat 4 4) : IsLinearMap ℝ (tr J) where
  map_add x y := Prod.ext rfl ((linear_cov J).map_add x.2 y.2)
  map_smul c x := Prod.ext rfl ((linear_cov J).map_smul c x.2)

lemma linear_state (J : Mat 4 4) : IsLinearMap ℝ (state J) where
  map_add x y := Prod.ext ((linear_tr J).map_add x.tr y.tr) rfl
  map_smul c x := Prod.ext ((linear_tr J).map_smul c x.tr) rfl

lemma state_one (s : State) : state 1 s = s :=
  Prod.ext (Prod.ext rfl (cov_one s.tr.2)) rfl

lemma tr_mul (A : Mat 4 4) (h : Spatial J) (t : Tr) :
    tr (A * J) t = tr J (tr A t) :=
  Prod.ext rfl (cov_mul A h t.2)

lemma state_mul (A : Mat 4 4) (h : Spatial J) (s : State) :
    state (A * J) s = state J (state A s) :=
  Prod.ext (tr_mul A h s.tr) rfl

lemma Spatial.inv_state (h : Spatial J) (hd : J.det ≠ 0) (s : State) :
    state J⁻¹ (state J s) = s := by
  rw [← state_mul J (h.inv hd), mat_mul_inv hd, state_one]

lemma Spatial.state_inv (h : Spatial J) (hd : J.det ≠ 0) (s : State) :
    state J (state J⁻¹ s) = s := by
  rw [← state_mul _ h, mat_inv_mul hd, state_one]

lemma Spatial.injective (h : Spatial J) (hd : J.det ≠ 0) : Function.Injective (state J) :=
  Function.LeftInverse.injective (h.inv_state hd)

lemma Spatial.A (h : Spatial J) (a : TAlg) (s : State) :
    (state J s).A a = pull₁ J (s.A a) :=
  (h.pull_join a s.tr.2).symm

lemma Spatial.cof (h : Spatial J) (a : TAlg) (s : State) :
    (state J s).cof a = s.cof a * J := by
  rw [State.cof, h.A, legs_pull, legsMat_pull]
  rfl

lemma pull₂_smul {E : Type} [AddCommGroup E] [Module ℝ E] (P : Mat 4 4) (c : ℝ) (r : Two E) :
    pull₂ P (c • r) = c • pull₂ P r :=
  pull₂_map₂_linear (LinearMap.lsmul ℝ E c) r P

lemma pull₂_zero {E : Type} [AddCommGroup E] [Module ℝ E] (P : Mat 4 4) :
    pull₂ P (0 : Two E) = 0 := by simpa only [zero_smul] using pull₂_smul P 0 (0 : Two E)

lemma Spatial.r (h : Spatial J) (c : ℝ) (a : TAlg) (s : State) :
    (state J s).r c a = pull₂ J (s.r c a) := by
  have : (state J s).spin = s.spin := rfl
  rw [State.r, State.r, pull₂_smul, h.cof, this, curvature, curvature, pull₂_mul]

lemma Spatial.raw (h : Spatial J) (c : ℝ) (a : TAlg) (s : State) :
    (state J s).raw c a = pullRawAt J (s.raw c a) :=
  Prod.ext rfl (Prod.ext (h.A ..) (h.r ..))

lemma Spatial.shadow_tr (h : Spatial J) (z : Shadow) :
    (shadow J z).tr = tr J z.tr :=
  Prod.ext rfl (h.tail_pull z.A)

/-! ## Boundary projection -/

/-- Tangential projections intertwine. -/
def Align (d e : Drum) (q p : V 4) (J : Mat 4 4) : Prop :=
  d.tang q * J = J * e.tang p

variable {d e : Drum} {q p : V 4}

lemma Align.of_normal
    (h : J *ᵥ e.conormal p = d.conormal q)
    (ht : Jᵀ *ᵥ d.conormal q = e.conormal p) :
    Align d e q p J := by
  unfold Align Drum.tang
  change (1 - Matrix.vecMulVec _ _) * J = J * (1 - Matrix.vecMulVec _ _)
  rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
    h, ← Matrix.mulVec_transpose, ht]

lemma spatial_tang (d : Drum) (q : V 4) : Spatial (d.tang q) := by
  have h : d.conormal q 0 = 0 := rfl
  constructor
  · intro i
    simp [Drum.tang, h, Matrix.one_apply, eq_comm (a := (0 : Fin 4))]
  · intro i
    simp [Drum.tang, h, Matrix.one_apply]

lemma tangTr_eq (d : Drum) (q : V 4) (t : Tr) :
    tangTr d (sp q) t = tr (d.tang q) t := by
  let n := d.normal (sp q)
  refine Prod.ext rfl (funext fun i => ?_)
  have e (j : Fin 3) : d.tang q j.succ i.succ = (if j = i then 1 else 0) - n i * n j := by
    rw [mul_comm]
    simp [Drum.tang, Drum.conormal, join_succ, Matrix.one_apply, n]
  change t.2 i - n i • sum3 (fun j => n j • t.2 j) = cov _ _ _
  simp [cov, sum3_eq, e, sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]

lemma Align.tangTr_eq (h : Align d e q p J) (hs : Spatial J) (t : Tr) :
    tangTr e (sp p) (tr J t) = tr J (tangTr d (sp q) t) := by
  rw [Pull.tangTr_eq, Pull.tangTr_eq, ← tr_mul J (spatial_tang ..), ← h, tr_mul _ hs]

lemma Align.traceGap_eq (h : Align d e q p J) (hs : Spatial J) (z : Shadow) (s : State) :
    traceGap e (sp p) (shadow J z) (state J s) = state J (traceGap d (sp q) z s) := by
  refine Prod.ext ?_ rfl
  change tangTr _ _ (tr J s.tr - (shadow J z).tr) = tr J (tangTr _ _ _)
  rw [hs.shadow_tr, ← (linear_tr J).map_sub, h.tangTr_eq hs]

/-! ## Regularity -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞ω} {x : E} {M : E → Mat 4 4}

lemma cd_cov {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → Sp3 F}
    (h : ContDiffAt ℝ k M x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => cov (M y) (v y)) x := by
  refine contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ => ?_
  exact (h.matrix_elem ..).smul (contDiffAt_pi.mp hv j)

lemma cd_tr {t : E → Tr}
    (h : ContDiffAt ℝ k M x) (ht : ContDiffAt ℝ k t x) :
    ContDiffAt ℝ k (fun y => tr (M y) (t y)) x :=
  ht.fst.prodMk (cd_cov h ht.snd)

lemma cd_state {s : E → State}
    (h : ContDiffAt ℝ k M x) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun y => state (M y) (s y)) x :=
  (cd_tr h hs.fst).prodMk hs.snd

lemma cd_shadow {z : E → Shadow}
    (h : ContDiffAt ℝ k M x) (hz : ContDiffAt ℝ k z x) :
    ContDiffAt ℝ k (fun y => shadow (M y) (z y)) x :=
  hz.fst.prodMk (slotCd_push h.matrix_transpose hz.snd)

end

/-! ## Spatial changes of variables -/

/-- `x` maps new coordinates `p` to old `q`. `β` is the new angular rate,
`j` the Jacobian between scaled bases. -/
structure Change where
  x : V 4 → V 4
  β : ℝ
  j : V 4 → Mat 4 4

namespace Change

variable (C : Change)

def field (u : V 4 → State) (p : V 4) : State :=
  state (C.j p) (u (C.x p))

def traceField (z : V 4 → Shadow) (p : V 4) : Shadow :=
  shadow (C.j p) (z (C.x p))

def problem (P : Problem) : Problem where
  a := P.a ∘ C.x
  α := C.β
  c := P.c
  shadow := C.traceField P.shadow
  force := fun (p, τ) => state (C.j p) (P.force (C.x p, τ))

structure Good (α : ℝ) (p : V 4) : Prop where
  α_ne : α ≠ 0
  β_ne : C.β ≠ 0
  cd_x : ContDiffAt ℝ ∞ C.x p
  cd_j : ContDiffAt ℝ ∞ C.j p
  spatial : Spatial (C.j p)
  det : (C.j p).det ≠ 0
  jac : ∀ i k, slowParts C.β C.x p i k = C.j p k i * slow α k

def Regular (α : ℝ) (p : V 4) : Prop := ∀ᶠ p' in 𝓝 p, C.Good α p'

structure Boundary (d e : Drum) (p : V 4) : Prop where
  allows : e.Allows C.β
  wall : p ∈ e.wall ↔ C.x p ∈ d.wall
  align : p ∈ e.wall → Align d e (C.x p) p (C.j p)

variable {C} {α : ℝ}

lemma Regular.good (h : C.Regular α p) : C.Good α p := h.self_of_nhds

lemma Regular.near (h : C.Regular α p) : ∀ᶠ p' in 𝓝 p, C.Regular α p' :=
  eventually_eventually_nhds.mpr h

lemma Good.diff_x (h : C.Good α p) : DifferentiableAt ℝ C.x p :=
  h.cd_x.differentiableAt (by simp)

variable {u : V 4 → State} {z : V 4 → Shadow} {P : Problem}

lemma Good.cof (h : C.Good α p) :
    (C.problem P).cof (C.field u) p = P.cof u (C.x p) * C.j p :=
  h.spatial.cof ..

lemma Good.gap (h : C.Good α p) (ha : Align d e (C.x p) p (C.j p)) :
    (C.problem P).gap e (C.field u) p = C.field (P.gap d u) p :=
  ha.traceGap_eq h.spatial ..

lemma source (C : Change) (P : Problem) (u : V 4 → State) :
    (C.problem P).source (C.field u) = C.field (P.source u) := rfl

section
variable {k : ℕ∞ω}

lemma Good.cd_field (h : C.Good α p) (hk : k ≤ ∞) (hu : ContDiffAt ℝ k u (C.x p)) :
    ContDiffAt ℝ k (C.field u) p :=
  cd_state (h.cd_j.of_le hk) (hu.comp p (h.cd_x.of_le hk))

lemma Good.cd_a (h : C.Good α p) (hk : k ≤ ∞) (ha : ContDiffAt ℝ k P.a (C.x p)) :
    ContDiffAt ℝ k (C.problem P).a p :=
  ha.comp p (h.cd_x.of_le hk)

lemma Good.cd_trace (h : C.Good α p) (hk : k ≤ ∞) (hz : ContDiffAt ℝ k z (C.x p)) :
    ContDiffAt ℝ k (C.traceField z) p :=
  cd_shadow (h.cd_j.of_le hk) (hz.comp p (h.cd_x.of_le hk))

lemma Good.cd_force (h : C.Good α p) (hk : k ≤ ∞) {τ : ℝ}
    (hf : ContDiffAt ℝ k P.force (C.x p, τ)) :
    ContDiffAt ℝ k (C.problem P).force (p, τ) :=
  cd_state ((h.cd_j.of_le hk).comp _ contDiffAt_fst)
    (ContDiffAt.comp (p, τ) (f := fun r => (C.x r.1, r.2)) hf
      (((h.cd_x.of_le hk).comp (p, τ) contDiffAt_fst).prodMk contDiffAt_snd))

end

lemma Regular.smooth_a (h : C.Regular α p) (ha : SmoothNear P.a (C.x p)) :
    SmoothNear (C.problem P).a p := by
  filter_upwards [h, h.good.cd_x.continuousAt.eventually ha] with y hy hy'
  exact hy.cd_a le_rfl hy'

lemma Regular.smooth_field (h : C.Regular α p) (hu : SmoothNear u (C.x p)) :
    SmoothNear (C.field u) p := by
  filter_upwards [h, h.good.cd_x.continuousAt.eventually hu] with y hy hy'
  exact hy.cd_field le_rfl hy'

/-! ## Slow and ordinary partials -/

def stretch (α : ℝ) : V 4 →L[ℝ] V 4 :=
  ContinuousLinearMap.pi fun i => slow α i • ContinuousLinearMap.proj i

lemma stretch_apply (α : ℝ) (p : V 4) (i : Fin 4) :
    stretch α p i = slow α i * p i := rfl

lemma stretch_inverse (ha : α ≠ 0) (p : V 4) :
    stretch α (stretch α⁻¹ p) = p := by
  funext i
  rw [stretch_apply, stretch_apply, ← mul_assoc]
  have : slow α i * slow α⁻¹ i = 1 := by
    fin_cases i
    · exact one_mul _
    · exact one_mul _
    · exact mul_inv_cancel₀ ha
    · exact mul_inv_cancel₀ ha
  rw [this, one_mul]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma parts_stretch (hf : DifferentiableAt ℝ f (stretch α p)) :
    parts (f ∘ stretch α) p = slowParts α f (stretch α p) := by
  funext i
  change pd i _ _ = _
  have e : stretch α (Pi.single i 1) = slow α i • (Pi.single i 1 : V 4) := by
    funext j; by_cases h : j = i <;> simp [stretch_apply, h]
  rw [pd_comp hf (stretch α).differentiableAt, pd_clm, e, map_smul]
  rfl

lemma Good.slow_comp (h : C.Good α p) (hf : DifferentiableAt ℝ f (C.x p)) :
    slowParts C.β (f ∘ C.x) p = pull₁ (C.j p) (slowParts α f (C.x p)) := by
  funext i
  change slow C.β i • pd i _ _ = _
  rw [pd_comp hf h.diff_x, ← map_smul, fderiv_apply_eq_sum_pd]
  change ∑ k, slowParts C.β C.x p i k • pd k _ _ = _
  simp only [h.jac, mul_smul, pull₁, push, sum4_eq]
  rfl

end

/-- Change of variables in coordinates where partials are unscaled. -/
def ordinary (C : Change) (α : ℝ) : V 4 → V 4 :=
  stretch α⁻¹ ∘ (C.x ∘ stretch C.β)

lemma stretch_ordinary (C : Change) (ha : α ≠ 0) (p : V 4) :
    stretch α (C.ordinary α p) = C.x (stretch C.β p) :=
  stretch_inverse ha _

lemma Good.jacmat (h : C.Good α (stretch C.β p)) :
    jacmat (C.ordinary α) p = C.j (stretch C.β p) := by
  funext k i
  rw [ordinary, jacmat_apply, pd_comp (stretch _).differentiableAt
    (h.diff_x.comp _ (stretch _).differentiableAt), ContinuousLinearMap.fderiv]
  change stretch _ (parts (C.x ∘ _) p i) k = _
  rw [parts_stretch h.diff_x]
  have e : slowParts C.β C.x (stretch C.β p) i = stretch α (fun l => C.j (stretch C.β p) l i) :=
    funext fun l => (h.jac i l).trans (mul_comm ..)
  have ei (v) : stretch α⁻¹ (stretch α v) = v := by
    simpa only [inv_inv] using stretch_inverse (inv_ne_zero h.α_ne) v
  rw [e, ei]

/-! ## Covariance of the E,F residual forms -/

def forms (α : ℝ) (z : V 4 → Shadow) (p : V 4) (r : Two LorAlg) :
    Frm Tcr × Two TAlg :=
  (par (z p).I (z p).A (slowParts α (fun q => (z q).I) p),
   resF (z p).I (z p).A r (d₁ (slowParts α (fun q => (z q).A) p)))

lemma forms_unsplit (hz : DifferentiableAt ℝ z (stretch α p)) {X : V 4 → Raw}
    (h : shadowOf ∘ X =ᶠ[𝓝 p] z ∘ stretch α) (Y : Current) :
    forms α z (stretch α p) (X p).r = ((unsplitAt X p Y).E, (unsplitAt X p Y).F) := by
  have i : (fun q => (X q).I) =ᶠ[𝓝 p] (fun q => (z q).I) ∘ stretch α := h.fun_comp Shadow.I
  have a : (fun q => (X q).A) =ᶠ[𝓝 p] (fun q => (z q).A) ∘ stretch α := h.fun_comp Shadow.A
  have ip : parts (fun q => (X q).I) p = slowParts α (fun q => (z q).I) (stretch α p) :=
    (show parts (fun q => (X q).I) p = parts ((fun q => (z q).I) ∘ _) p from
      funext fun _ => i.pd_eq).trans (parts_stretch hz.fst)
  have ap : parts (fun q => (X q).A) p = slowParts α (fun q => (z q).A) (stretch α p) :=
    (show parts (fun q => (X q).A) p = parts ((fun q => (z q).A) ∘ _) p from
      funext fun _ => a.pd_eq).trans (parts_stretch hz.snd)
  change _ = (par (X p).I (X p).A (parts (fun q => (X q).I) p),
    resF (X p).I (X p).A (X p).r (d₁ (parts (fun q => (X q).A) p)))
  rw [ip, ap, i.eq_of_nhds, a.eq_of_nhds]
  rfl

lemma Regular.forms_eq [TransformAPI] (h : C.Regular α p) {z' : V 4 → Shadow}
    (hz : DifferentiableAt ℝ z (C.x p)) (hz' : DifferentiableAt ℝ z' p)
    (he : C.traceField z =ᶠ[𝓝 p] z') (r : Two LorAlg) :
    forms C.β z' p (pull₂ (C.j p) r) =
      (pull₁ (C.j p) (forms α z (C.x p) r).1, pull₂ (C.j p) (forms α z (C.x p) r).2) := by
  obtain ⟨w, rfl⟩ : ∃ w, stretch C.β w = p := ⟨_, stretch_inverse h.good.β_ne _⟩
  let Y := C.ordinary α
  have hY : ContDiffAt ℝ 2 Y w := (stretch _).contDiff.contDiffAt.comp _
    ((h.good.cd_x.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).comp _ (stretch _).contDiff.contDiffAt)
  have stretchY (v) : stretch α (Y v) = C.x (stretch C.β v) :=
    C.stretch_ordinary h.good.α_ne _
  rw [← stretchY] at hz ⊢
  let X : V 4 → Raw := fun q => ((z (stretch α q)).I, (z (stretch α q)).A, r)
  have hX : DifferentiableAt ℝ X (Y w) := by
    have hz₁ := hz.comp _ (stretch _).differentiableAt
    exact hz₁.fst.prodMk (hz₁.snd.prodMk (differentiableAt_const r))
  have rhs : forms α z (stretch α (Y w)) r =
      ((unsplitAt X (Y w) 0).E, (unsplitAt X (Y w) 0).F) :=
    forms_unsplit hz (X := X) EventuallyEq.rfl 0
  have hX' : shadowOf ∘ pullRaw X Y =ᶠ[𝓝 w] z' ∘ stretch C.β := by
    have t : ContinuousAt (stretch C.β) w := (stretch _).continuous.continuousAt
    filter_upwards [t.eventually h, t.eventually he] with v hv he'
    change shadow (jacmat (C.ordinary α) v) (z (stretch α (Y v))) = z' _
    rw [stretchY, hv.jacmat]
    exact he'
  have lhs := forms_unsplit hz' hX' (pull₃ (jacmat Y w) 0)
  rw [unsplit_pullRaw hX hY] at lhs
  rw [rhs, ← h.good.jacmat]
  exact lhs

/-! ## Boundary law -/

lemma forms_snd_zero (α : ℝ) (z : V 4 → Shadow) (p : V 4) :
    (forms α z p 0).2 = curv (z p).A (d₁ (slowParts α (fun q => (z q).A) p)) := by
  have e : insertJ (z p).I 0 = 0 := by
    rw [insertJ, ← LorAlg.mat_mulVec, LorAlg.mat_zero, Matrix.zero_mulVec, neg_zero, smul_zero]
    rfl
  have e₂ : CEFE.map₂ (insertJ (z p).I) 0 = 0 :=
    Prod.ext (funext fun _ => e) (funext fun _ => e)
  simp only [forms, resF, e₂, sub_zero]

lemma pull₁_zero {E : Type} [AddCommGroup E] [Module ℝ E] (m : Mat 4 4) :
    pull₁ m (0 : Frm E) = 0 := by
  funext i; simp [pull₁, push, sum4_eq]

lemma Regular.law [TransformAPI] (h : C.Regular α p)
    (ha : Align d e (C.x p) p (C.j p))
    (hz : ContDiffAt ℝ 1 z (C.x p)) (hl : Law d α z (C.x p)) :
    Law e C.β (C.traceField z) p := by
  have f := h.forms_eq (hz.differentiableAt one_ne_zero)
    ((h.good.cd_trace (by simp) hz).differentiableAt one_ne_zero) EventuallyEq.rfl 0
  rw [pull₂_zero] at f
  refine ⟨hl.adap, ?_, ?_⟩
  · change pull₁ _ (forms C.β (C.traceField z) p 0).1 = _
    rw [congrArg Prod.fst f, ← pull₁_mul, ← ha, pull₁_mul,
      show pull₁ _ (forms α z (C.x p) 0).1 = 0 from hl.par_eq, pull₁_zero]
  · rw [← forms_snd_zero, congrArg Prod.snd f, ← pull₂_mul, ← ha, pull₂_mul,
      forms_snd_zero, hl.flat, pull₂_zero]

lemma Regular.wallLaw [TransformAPI] (h : C.Regular P.α p)
    (ha : Align d e (C.x p) p (C.j p))
    (hz : ContDiffAt ℝ 1 P.shadow (C.x p)) (hl : P.WallLaw d (C.x p)) :
    (C.problem P).WallLaw e p where
  law := h.law ha hz hl.law
  time := (h.good.spatial.time_pull _).trans hl.time
  tang_zero := by
    change tangTr _ _ (tr _ (P.force _).tr) = _
    rw [ha.tangTr_eq h.good.spatial, hl.tang_zero, (linear_tr _).map_zero]

lemma Regular.valid [TransformAPI] (h : C.Regular P.α p) (b : C.Boundary d e p)
    (hv : P.Valid d (C.x p)) :
    (C.problem P).Valid e p where
  allows := b.allows
  cd_a := h.good.cd_a (by decide) hv.cd_a
  cd_force τ := h.good.cd_force (by decide) (hv.cd_force τ)
  cd_shadow hp := h.good.cd_trace (by simp) (hv.cd_shadow (b.wall.mp hp))
  wallLaw hp :=
    h.wallLaw (b.align hp) (hv.cd_shadow (b.wall.mp hp)) (hv.wallLaw (b.wall.mp hp))

lemma Regular.nice [TransformAPI] (h : C.Regular P.α p) (b : C.Boundary d e p)
    (hv : P.Nice d (C.x p)) :
    (C.problem P).Nice e p where
  toValid := h.valid b hv.toValid
  smooth_force τ := by
    have t : ContinuousAt (fun r => (C.x r.1, r.2)) (p, τ) :=
      (ContinuousAt.comp (f := Prod.fst) h.good.cd_x.continuousAt continuousAt_fst).prodMk_nhds
        continuousAt_snd
    have s : ContinuousAt Prod.fst (p, τ) := continuousAt_fst
    filter_upwards [s.eventually h, t.eventually (hv.smooth_force τ)] with r hr hr'
    exact hr.cd_force le_rfl hr'
  smooth_wall hp := by
    have hz := hv.smooth_wall (b.wall.mp hp)
    filter_upwards [h, h.good.cd_x.continuousAt.eventually hz] with y hy hy'
    exact hy.cd_trace le_rfl hy'

/-! ## The transport row via the exterior system -/

def op (P : Problem) (u : V 4 → State) (p : V 4) : State :=
  principal (P.cof u p) (slowParts P.α u p) +
    lower P.c (P.a p) (slowParts P.α P.a p) (u p)

def connection (P : Problem) (u : V 4 → State) (p : V 4) : Shadow :=
  ((u p).I, (u p).A (P.a p))

def connectionR (P : Problem) (u : V 4 → State) (p : V 4) : Two LorAlg :=
  (u p).r P.c (P.a p)

def connectionA : State × TAlg →L[ℝ] Frm TAlg :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => v.1.A v.2
    map_add' := by intros; funext i; fin_cases i <;> rfl
    map_smul' := by intros; funext i; fin_cases i <;> rfl
  }

lemma diff_connection (hu : DifferentiableAt ℝ u p) (ha : DifferentiableAt ℝ P.a p) :
    DifferentiableAt ℝ (connection P u) p :=
  hu.fst.fst.prodMk (connectionA.differentiableAt.comp p (hu.prodMk ha))

lemma slow_I (hu : DifferentiableAt ℝ u p) (P : Problem) (i : Fin 4) :
    slowParts P.α (fun q => (connection P u q).I) p i = (slowParts P.α u p i).I := by
  change _ • pd i (fun q => (u q).1.1) _ = _
  rw [pd_fst hu.fst, pd_fst hu]
  rfl

lemma slow_A (hu : DifferentiableAt ℝ u p) (ha : DifferentiableAt ℝ P.a p) (i : Fin 4) :
    slowParts P.α (fun q => (connection P u q).A) p i =
      (slowParts P.α u p i).A (slowParts P.α P.a p i) := by
  change _ • pd i (fun q => connectionA (u q, P.a q)) _ = _
  rw [pd_clm_comp connectionA (hu.prodMk ha), pd_prodMk hu ha, ← map_smul]
  rfl

def observe (r : Frm Tcr × Two TAlg) : Tr := (r.1 0, r.2.1)

lemma observe_pull (h : Spatial J) (r : Frm Tcr × Two TAlg) :
    observe (pull₁ J r.1, pull₂ J r.2) = tr J (observe r) :=
  Prod.ext (h.time_pull _) (h.mixed _)

lemma A_succ (s : State) (a : TAlg) (i : Fin 3) : s.A a i.succ = s.tr.2 i := join_succ ..

lemma op_tr (hu : DifferentiableAt ℝ u p) (ha : DifferentiableAt ℝ P.a p) :
    (op P u p).tr = observe (forms P.α (connection P u) p (connectionR P u p)) := by
  let z := connection P u
  let r := connectionR P u p
  let du := slowParts P.α u p
  let da := slowParts P.α P.a p
  let dA := slowParts P.α (fun q => (z q).A) p
  refine Prod.ext ?_ (funext fun i => ?_)
  · change (du 0).I + (P.a p).act (u p).I =
      slowParts P.α (fun q => (connection P u q).I) p 0 + (P.a p).act (u p).I
    rw [slow_I hu]
  · change (du 0).tr.2 i +
      (-da i.succ + (P.a p).br ((u p).tr.2 i) - insertJ (u p).I (r.1 i)) =
      (dA 0 i.succ - dA i.succ 0) +
        (P.a p).br ((u p).A (P.a p) i.succ) - insertJ (u p).I (r.1 i)
    have e (j) : dA j = (du j).A (da j) := slow_A hu ha j
    rw [e 0, e i.succ, A_succ, A_succ,
      sub_eq_add_neg _ ((du _).A _ 0), add_assoc _ _ ((P.a p).br _), add_sub_assoc ((du 0).tr.2 i)]
    rfl

lemma Regular.transport [TransformAPI] (h : C.Regular P.α p)
    (hu : ContDiffAt ℝ 1 u (C.x p)) (ha : ContDiffAt ℝ 1 P.a (C.x p)) :
    (op (C.problem P) (C.field u) p).tr = tr (C.j p) (op P u (C.x p)).tr := by
  have du := hu.differentiableAt one_ne_zero
  have da := ha.differentiableAt one_ne_zero
  have du' := (h.good.cd_field (by simp) hu).differentiableAt one_ne_zero
  have da' := (h.good.cd_a (by simp) ha).differentiableAt one_ne_zero
  have he : C.traceField (connection P u) =ᶠ[𝓝 p] connection (C.problem P) (C.field u) := by
    filter_upwards [h] with y hy
    exact Prod.ext rfl (hy.spatial.A ..).symm
  have hr : connectionR (C.problem P) (C.field u) p =
      pull₂ (C.j p) (connectionR P u (C.x p)) := h.good.spatial.r ..
  rw [op_tr du da, op_tr du' da', hr]
  exact (congrArg observe (h.forms_eq (diff_connection du da) (diff_connection du' da') he _)).trans
    (observe_pull h.good.spatial _)

/-! ## The spin row, invariant -/

lemma slow_spin (α : ℝ) (hu : DifferentiableAt ℝ u p) :
    slowParts α (fun q => (u q).spin) p = fun i => (slowParts α u p i).spin := by
  funext i
  change _ • pd i (fun q => (u q).2) _ = _
  rw [pd_snd hu]
  rfl

lemma op_spin (P : Problem) (hu : DifferentiableAt ℝ u p) :
    (op P u p).spin =
      dirac (pull₁ (P.cof u p)⁻¹ (slowParts P.α (fun q => (u q).spin) p)) +
      lowerSpin (pull₁ (P.cof u p)⁻¹ ((u p).A (P.a p))) (u p).spin := by
  rw [slow_spin _ hu]
  rfl

lemma Good.spin (h : C.Good P.α p) (hu : ContDiffAt ℝ 1 u (C.x p)) :
    (op (C.problem P) (C.field u) p).spin = (op P u (C.x p)).spin := by
  have du := hu.differentiableAt one_ne_zero
  have du' := (h.cd_field (by simp) hu).differentiableAt one_ne_zero
  have ds : slowParts (C.problem P).α (fun q => (C.field u q).spin) p =
      pull₁ (C.j p) (slowParts P.α (fun q => (u q).spin) (C.x p)) :=
    h.slow_comp (f := fun q => (u q).spin) du.snd
  have a : (C.field u p).A ((C.problem P).a p) =
      pull₁ (C.j p) ((u (C.x p)).A (P.a (C.x p))) := h.spatial.A ..
  rw [op_spin _ du', op_spin _ du, ds, a, ← pull₁_mul, ← pull₁_mul, h.cof,
      Matrix.mul_inv_rev, ← mul_assoc, mat_mul_inv h.det, one_mul]
  rfl

/-! ## Covariance -/

theorem Regular.resid [TransformAPI] (h : C.Regular P.α p)
    (hu : ContDiffAt ℝ 1 u (C.x p)) (ha : ContDiffAt ℝ 1 P.a (C.x p)) :
    (C.problem P).resid (C.field u) p = C.field (P.resid u) p := by
  have hop : op (C.problem P) (C.field u) p = state (C.j p) (op P u (C.x p)) :=
    Prod.ext (h.transport hu ha) (h.good.spin hu)
  change op (C.problem P) (C.field u) p - _ = state _ (op P _ _ - _)
  rw [hop, (linear_state _).map_sub]
  rfl

theorem Regular.sol [TransformAPI] (h : C.Regular P.α p) (b : C.Boundary d e p)
    (hs : P.Sol d u (C.x p)) :
    (C.problem P).Sol e (C.field u) p where
  valid := h.valid b hs.valid
  cd := h.good.cd_field (by decide) hs.cd
  thread := by
    rw [h.good.cof, h.good.spatial.thread_iff h.good.det]
    exact hs.thread
  eqn := by
    rw [h.resid (hs.cd.of_le (by decide)) (hs.valid.cd_a.of_le (by decide)), field,
      hs.eqn, (linear_state _).map_zero]
  bc hp := by
    rw [h.good.gap (b.align hp), field, hs.bc (b.wall.mp hp), (linear_state _).map_zero]

/-- Converse with a-priori regularity in old coordinates. -/
theorem Regular.of_sol [TransformAPI] (h : C.Regular P.α p) (b : C.Boundary d e p)
    (hv : P.Valid d (C.x p)) (hu : ContDiffAt ℝ 2 u (C.x p))
    (hs : (C.problem P).Sol e (C.field u) p) :
    P.Sol d u (C.x p) where
  valid := hv
  cd := hu
  thread := by
    rw [← h.good.spatial.thread_iff h.good.det, ← h.good.cof]
    exact hs.thread
  eqn := by
    apply h.good.spatial.injective h.good.det
    rw [(linear_state _).map_zero]
    change C.field _ p = _
    rw [← h.resid (hu.of_le (by decide)) (hv.cd_a.of_le (by decide))]
    exact hs.eqn
  bc hp := by
    have he := b.wall.mpr hp
    apply h.good.spatial.injective h.good.det
    rw [(linear_state _).map_zero]
    change C.field _ p = _
    rw [← h.good.gap (b.align he)]
    exact hs.bc he

end Change

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Pull
