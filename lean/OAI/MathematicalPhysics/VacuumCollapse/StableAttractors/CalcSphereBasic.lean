module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Elementary sphere geometry

Compactness, angular projection, tangent derivatives via ambient extensions,
and stereographic charts.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology

section Elementary

variable {d : ℕ} {x y : X d} {k : WithTop ℕ∞}

/-! ## The unit sphere -/

lemma mem_shell : x ∈ shell d ↔ len x = 1 := Iff.rfl

lemma len_of_mem_shell (hx : x ∈ shell d) : len x = 1 := hx

@[simp] lemma zero_notMem_shell : (0 : X d) ∉ shell d := by simp [mem_shell]

lemma ne_zero_of_mem_shell (hx : x ∈ shell d) : x ≠ 0 :=
  ne_of_mem_of_not_mem hx zero_notMem_shell

lemma mem_shell_iff_dot : x ∈ shell d ↔ x ⬝ᵥ x = 1 := by
  rw [← len_sq_dot, sq_eq_one_iff, mem_shell]
  exact (or_iff_left ((neg_neg_of_pos one_pos).trans_le (len_nonneg x)).ne').symm

lemma dot_of_mem_shell (hx : x ∈ shell d) : x ⬝ᵥ x = 1 := mem_shell_iff_dot.mp hx

lemma norm_le_one_of_mem_shell (hx : x ∈ shell d) : ‖x‖ ≤ 1 :=
  (norm_le_len x).trans_eq hx

lemma abs_le_one_of_mem_shell (hx : x ∈ shell d) (i : Fin d) : |x i| ≤ 1 :=
  (abs_apply_le_len x i).trans_eq hx

@[simp] lemma neg_mem_shell : -x ∈ shell d ↔ x ∈ shell d := by
  rw [mem_shell, len_neg, mem_shell]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[simp] lemma axis_dot (i : ι) (v : ι → ℝ) : axis (ι → ℝ) i ⬝ᵥ v = v i := by
  change (Pi.single i 1 : ι → ℝ) ⬝ᵥ _ = _
  simp

@[simp] lemma dot_axis (v : ι → ℝ) (i : ι) : v ⬝ᵥ axis (ι → ℝ) i = v i := by
  rw [dotProduct_comm, axis_dot]

@[simp] lemma len_axis (i : ι) : len (axis (ι → ℝ) i) = 1 := by
  change len (Pi.single i 1 : ι → ℝ) = _
  rw [len_single, abs_one]

end

@[simp] lemma axis_mem_shell (i : Fin d) : axis (X d) i ∈ shell d := len_axis i

lemma nonempty_shell (hd : 0 < d) : (shell d).Nonempty := ⟨_, axis_mem_shell ⟨0, hd⟩⟩

lemma shell_eq_image : shell d = toEuclid.symm '' Metric.sphere 0 1 := by
  ext x
  rw [toEuclid.image_symm_eq_preimage, mem_preimage, mem_shell, len_eq,
    mem_sphere_zero_iff_norm]

lemma isCompact_shell (d : ℕ) : IsCompact (shell d) := by
  rw [shell_eq_image]
  exact (isCompact_sphere _ _).image toEuclid.symm.continuous

lemma isClosed_shell (d : ℕ) : IsClosed (shell d) := (isCompact_shell d).isClosed

lemma measurableSet_shell (d : ℕ) : MeasurableSet (shell d) := (isClosed_shell d).measurableSet

lemma isPathConnected_shell (hd : 2 ≤ d) : IsPathConnected (shell d) := by
  rw [shell_eq_image]
  refine (isPathConnected_sphere ?_ _ zero_le_one).image toEuclid.symm.continuous
  apply Module.one_lt_rank_of_one_lt_finrank
  rwa [finrank_euclideanSpace_fin]

lemma isCompact_len_le (d : ℕ) (r : ℝ) : IsCompact {x : X d | len x ≤ r} := by
  apply (isCompact_closedBall (0 : X d) r).of_isClosed_subset
    (isClosed_le continuous_len continuous_const)
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx)

lemma mem_shellT {z : X (d+1)} : z ∈ shellT d ↔ X.tail z ∈ shell d := Iff.rfl

@[simp] lemma cons_mem_shellT {t : ℝ} : X.cons t x ∈ shellT d ↔ x ∈ shell d := by
  rw [mem_shellT, X.tail_cons]

lemma isClosed_shellT (d : ℕ) : IsClosed (shellT d) :=
  (isClosed_shell d).preimage X.continuous_tail

lemma measurableSet_shellT (d : ℕ) : MeasurableSet (shellT d) :=
  (isClosed_shellT d).measurableSet

lemma isCompact_shellT (d : ℕ) {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {x ∈ shellT d | x 0 ∈ s} := by
  have : {x ∈ shellT d | x 0 ∈ s} = (X.consEquiv d).symm ⁻¹' (s ×ˢ shell d) := by
    ext x
    exact and_comm
  rw [this]
  exact (X.consEquiv d).symm.toHomeomorph.isCompact_preimage.mpr (hs.prod (isCompact_shell d))

/-! ## Angular projection -/

@[simp] lemma ang_zero : ang (0 : X d) = 0 := by simp [ang]

@[simp] lemma ang_neg (x : X d) : ang (-x) = -ang x := by
  rw [ang, len_neg, smul_neg, ang]

lemma ang_mem (hx : x ≠ 0) : ang x ∈ shell d := by
  rw [mem_shell, ang, len_smul, abs_inv, abs_len, inv_mul_cancel₀ (len_ne_zero.mpr hx)]

lemma len_ang (hx : x ≠ 0) : len (ang x) = 1 := ang_mem hx

lemma ang_of_mem (hx : x ∈ shell d) : ang x = x := by
  rw [ang, len_of_mem_shell hx, inv_one, one_smul]

@[simp] lemma len_smul_ang (x : X d) : len x • ang x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ (len_ne_zero.mpr hx) x

lemma ang_smul {r : ℝ} (hr : 0 < r) (x : X d) : ang (r • x) = ang x := by
  rw [ang, len_smul, abs_of_pos hr, mul_inv_rev, smul_smul,
    inv_mul_cancel_right₀ hr.ne', ang]

@[simp] lemma ang_ang (x : X d) : ang (ang x) = ang x := by
  by_cases hx : x = 0
  · simp [hx]
  exact ang_of_mem (ang_mem hx)

@[fun_prop] lemma contDiffAt_ang (hx : x ≠ 0) : ContDiffAt ℝ k ang x :=
  ((contDiffAt_len hx).inv (len_ne_zero.mpr hx)).smul contDiffAt_id

@[fun_prop] lemma differentiableAt_ang (hx : x ≠ 0) : DifferentiableAt ℝ ang x :=
  (contDiffAt_ang (k := 1) hx).differentiableAt (by trivial)

@[fun_prop] lemma continuousAt_ang (hx : x ≠ 0) : ContinuousAt ang x :=
  (differentiableAt_ang hx).continuousAt

@[fun_prop] lemma measurable_ang : Measurable (ang : X d → X d) :=
  continuous_len.measurable.inv.smul measurable_id

lemma tendsto_ang (hx : x ≠ 0) : Tendsto ang (𝓝 x) (𝓝[shell d] (ang x)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨continuousAt_ang hx, ?_⟩
  exact (eventually_ne_nhds hx).mono (fun _ hy => ang_mem hy)

lemma tendsto_ang_of_mem (hx : x ∈ shell d) : Tendsto ang (𝓝 x) (𝓝[shell d] x) := by
  simpa only [ang_of_mem hx] using tendsto_ang (ne_zero_of_mem_shell hx)

/-! ## Tangent derivatives -/

variable {v : X d}

lemma dot_tanPart (hx : x ∈ shell d) (v : X d) : x ⬝ᵥ tanPart x v = 0 := by
  rw [tanPart, dotProduct_sub, dotProduct_smul, dot_of_mem_shell hx, smul_eq_mul,
    mul_one, sub_self]

lemma tanPart_of_dot (h : x ⬝ᵥ v = 0) : tanPart x v = v := by
  rw [tanPart, h, zero_smul, sub_zero]

lemma fderiv_len_ang (hx : x ≠ 0) (v : X d) : fderiv ℝ len x v = ang x ⬝ᵥ v := by
  rw [fderiv_len hx, ang, smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul]

lemma pd_len (i : Fin d) (hx : x ≠ 0) : pd i len x = ang x i := by
  rw [pd, fderiv_len_ang hx, dot_axis]

lemma fderiv_ang (hx : x ≠ 0) (v : X d) :
    fderiv ℝ ang x v = (len x)⁻¹ • tanPart (ang x) v := by
  have h := DFunLike.congr_fun
    (fderiv_fun_smul (differentiableAt_len hx) (differentiableAt_ang hx)) v
  rw [show (fun y : X d => len y • ang y) = id from funext len_smul_ang,
    fderiv_id, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_len_ang hx] at h
  rw [tanPart, sub_eq_of_eq_add h, inv_smul_smul₀ (len_ne_zero.mpr hx)]

lemma fderiv_ang_of_mem (hx : x ∈ shell d) (v : X d) :
    fderiv ℝ ang x v = tanPart x v := by
  rw [fderiv_ang (ne_zero_of_mem_shell hx), ang_of_mem hx, len_of_mem_shell hx,
    inv_one, one_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : X d → E}

lemma fderiv_comp_ang (hx : x ∈ shell d) (hf : DifferentiableAt ℝ f x)
    (hv : x ⬝ᵥ v = 0) : fderiv ℝ (f ∘ ang) x v = fderiv ℝ f x v := by
  have hf' : DifferentiableAt ℝ f (ang x) := by rwa [ang_of_mem hx]
  rw [fderiv_comp x hf' (differentiableAt_ang (ne_zero_of_mem_shell hx)),
    ContinuousLinearMap.comp_apply, ang_of_mem hx, fderiv_ang_of_mem hx,
    tanPart_of_dot hv]

lemma shell_fderiv_congr (hx : x ∈ shell d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : f =ᶠ[𝓝[shell d] x] g) (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  rw [← fderiv_comp_ang hx hf hv, ← fderiv_comp_ang hx hg hv,
    (h.comp_tendsto (tendsto_ang_of_mem hx)).fderiv_eq]

lemma shell_fderiv_tan {f : E → X d} {x : E} (hf : DifferentiableAt ℝ f x)
    (hs : ∀ᶠ y in 𝓝 x, f y ∈ shell d) (v : E) :
    f x ⬝ᵥ (fderiv ℝ f x v) = 0 := by
  have hx := hs.self_of_nhds
  have h : (fun y => len (f y)) =ᶠ[𝓝 x] fun _ => 1 := hs
  have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) v
  rwa [fderiv_len_comp hf (ne_zero_of_mem_shell hx), len_of_mem_shell hx,
    div_one, fderiv_const_apply, zero_apply] at he

lemma shell_fderiv_maps_tan {e : ℕ} {f : X d → X e} (hx : x ∈ shell d)
    (hf : DifferentiableAt ℝ f x) (hs : ∀ᶠ y in 𝓝[shell d] x, f y ∈ shell e)
    (hv : x ⬝ᵥ v = 0) : f x ⬝ᵥ (fderiv ℝ f x v) = 0 := by
  have hd : DifferentiableAt ℝ (f ∘ ang) x :=
    (show DifferentiableAt ℝ f (ang x) by rwa [ang_of_mem hx]).comp x
      (differentiableAt_ang (ne_zero_of_mem_shell hx))
  have h := shell_fderiv_tan hd ((tendsto_ang_of_mem hx).eventually hs) v
  rwa [fderiv_comp_ang hx hf hv, Function.comp_apply, ang_of_mem hx] at h

lemma rot_eq (i j : Fin d) (f : X d → E) (x : X d) :
    rot i j f x = fderiv ℝ f x (rotVec i j x) := by
  rw [rotVec, map_sub, map_smul, map_smul]; rfl

lemma dot_rotVec (i j : Fin d) (x : X d) : x ⬝ᵥ rotVec i j x = 0 := by
  rw [rotVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, dot_axis, dot_axis,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

lemma rot_congr (i j : Fin d) (hx : x ∈ shell d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : f =ᶠ[𝓝[shell d] x] g) :
    rot i j f x = rot i j g x := by
  rw [rot_eq, rot_eq]
  exact shell_fderiv_congr hx hf hg h (dot_rotVec ..)

end Elementary

/-! ## Stereographic charts -/

variable {d : ℕ} {k : WithTop ℕ∞} (b : Bool) (x : X (d+1)) (y : X d)

@[simp] lemma poleSign_true : poleSign true = 1 := rfl
@[simp] lemma poleSign_false : poleSign false = -1 := rfl

@[simp] lemma abs_poleSign : |poleSign b| = 1 := by cases b <;> simp
@[simp] lemma sq_poleSign : poleSign b ^ 2 = 1 := by cases b <;> simp
@[simp] lemma poleSign_not : poleSign (!b) = -poleSign b := by cases b <;> simp

@[simp] lemma stereoPole_head : (stereoPole b : X (d+1)) 0 = poleSign b :=
  X.cons_zero _ _
@[simp] lemma stereoPole_tail : X.tail (stereoPole b : X (d+1)) = 0 :=
  X.tail_cons _ _

lemma dot_stereoPole : x ⬝ᵥ stereoPole b = poleSign b * x 0 := by
  rw [X.dot_tail, stereoPole_head, stereoPole_tail, dotProduct_zero, add_zero, mul_comm]

@[simp] lemma stereoPole_mem : stereoPole b ∈ shell (d+1) := by
  rw [mem_shell_iff_dot, dot_stereoPole, stereoPole_head, ← sq, sq_poleSign]

lemma len_sub_stereoPole {x : X (d+1)} (hx : x ∈ shell (d+1)) :
    len (x - stereoPole b)^2 = 2 * (1 - poleSign b * x 0) := by
  rw [len_sub_sq, dot_stereoPole, len_of_mem_shell hx,
    len_of_mem_shell (stereoPole_mem _)]
  ring

lemma stereoDom_pos {b} {x : X (d+1)} (hx : x ∈ stereoDom b) :
    0 < 1 - poleSign b * x 0 := by
  rw [← mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2),
    ← len_sub_stereoPole _ hx.1]
  exact pow_pos (len_pos.mpr (sub_ne_zero.mpr hx.2)) _

lemma mem_stereoDom {b} {x : X (d+1)} :
    x ∈ stereoDom b ↔ x ∈ shell (d+1) ∧ 0 < 1 - poleSign b * x 0 := by
  refine ⟨fun h => ⟨h.1, stereoDom_pos h⟩, fun h => ⟨h.1, ?_⟩⟩
  rintro (rfl : x = _)
  have := h.2
  rw [stereoPole_head, ← sq, sq_poleSign, sub_self] at this
  exact lt_irrefl _ this

lemma stereoBest_nonpos : poleSign (stereoBest x) * x 0 ≤ 0 := by
  unfold stereoBest
  by_cases h : x 0 ≤ 0
  · rwa [decide_eq_true h, poleSign_true, one_mul]
  · rw [decide_eq_false h, poleSign_false, neg_one_mul]
    exact neg_nonpos.mpr (le_of_not_ge h)

lemma stereoBest_mem {x : X (d+1)} (hx : x ∈ shell (d+1)) :
    x ∈ stereoDom (stereoBest x) :=
  mem_stereoDom.mpr ⟨hx, sub_pos.mpr ((stereoBest_nonpos x).trans_lt zero_lt_one)⟩

lemma stereoDom_mem_nhds {b} {x : X (d+1)} (hx : x ∈ stereoDom b) :
    stereoDom b ∈ 𝓝[shell (d+1)] x :=
  inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx.2))

lemma stereoFac_pos : 0 < stereoFac y := by unfold stereoFac; positivity

lemma stereoFac_mul : stereoFac y * (1 + len y ^ 2) = 2 :=
  div_mul_cancel₀ _ (by positivity)

lemma unstereo_eq :
    unstereo b y = X.cons (poleSign b * (1 - stereoFac y)) (stereoFac y • y) := rfl

@[simp] lemma unstereo_head :
    unstereo b y 0 = poleSign b * (1 - stereoFac y) := X.cons_zero _ _

@[simp] lemma unstereo_tail : X.tail (unstereo b y) = stereoFac y • y := X.tail_cons _ _

lemma unstereo_denom : 1 - poleSign b * unstereo b y 0 = stereoFac y := by
  rw [unstereo_head, ← mul_assoc, ← sq, sq_poleSign, one_mul, sub_sub_cancel]

lemma unstereo_mem : unstereo b y ∈ stereoDom b := by
  rw [mem_stereoDom, unstereo_denom]
  refine ⟨?_, stereoFac_pos y⟩
  rw [mem_shell, ← sq_eq_sq₀ (len_nonneg _) zero_le_one, X.len_sq_tail, unstereo_head,
    unstereo_tail, len_smul, mul_pow, sq_poleSign, one_mul, mul_pow, sq_abs]
  linear_combination stereoFac y * stereoFac_mul y

@[simp] lemma stereo_unstereo : stereo b (unstereo b y) = y := by
  rw [stereo, unstereo_denom, unstereo_tail, inv_smul_smul₀ (stereoFac_pos y).ne']

variable {b x}

lemma stereoFac_stereo (hx : x ∈ stereoDom b) :
    stereoFac (stereo b x) = 1 - poleSign b * x 0 := by
  have hn := (stereoDom_pos hx).ne'
  have he : (poleSign b * x 0)^2 + len (X.tail x)^2 = 1 := by
    rw [mul_pow, sq_poleSign, one_mul, ← X.len_sq_tail, len_of_mem_shell hx.1, one_pow]
  rw [stereoFac, div_eq_iff (by positivity), stereo, len_smul, mul_pow, sq_abs]
  generalize poleSign b * x 0 = a at *
  field_simp
  linear_combination -he

lemma unstereo_stereo (hx : x ∈ stereoDom b) : unstereo b (stereo b x) = x := by
  rw [unstereo_eq, stereoFac_stereo hx, sub_sub_cancel, ← mul_assoc, ← sq, sq_poleSign,
    one_mul, stereo, smul_inv_smul₀ (stereoDom_pos hx).ne', X.cons_tail]

lemma len_stereo_best (hx : x ∈ shell (d+1)) : len (stereo (stereoBest x) x) ≤ 1 := by
  have h : 1 ≤ stereoFac (stereo (stereoBest x) x) := by
    rw [stereoFac_stereo (stereoBest_mem hx)]
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_right (neg_nonneg.mpr (stereoBest_nonpos x))
  rw [stereoFac, le_div_iff₀ (by positivity), one_mul] at h
  rw [← sq_le_sq₀ (len_nonneg _) zero_le_one, one_pow, ← add_le_add_iff_right 1,
    add_comm _ 1, one_add_one_eq_two]
  exact h

/-! ## Smoothness -/

@[fun_prop] lemma contDiff_stereoFac :
    ContDiff ℝ k (stereoFac : X d → ℝ) :=
  contDiff_const.div (contDiff_const.add contDiff_len_sq) fun _ => by dsimp; positivity

@[fun_prop] lemma contDiff_unstereo (b : Bool) :
    ContDiff ℝ k (unstereo b : X d → X (d+1)) := by
  rw [funext (unstereo_eq b)]
  fun_prop

@[fun_prop] lemma differentiable_unstereo (b : Bool) :
    Differentiable ℝ (unstereo b : X d → X (d+1)) :=
  (contDiff_unstereo (k := 1) b).differentiable (by trivial)

@[fun_prop] lemma continuous_unstereo (b : Bool) :
    Continuous (unstereo b : X d → X (d+1)) := (differentiable_unstereo b).continuous

lemma contDiffAt_stereo_of_ne (hx : 1 - poleSign b * x 0 ≠ 0) :
    ContDiffAt ℝ k (stereo b) x := by
  unfold stereo
  fun_prop (disch := assumption)

@[fun_prop] lemma contDiffAt_stereo (hx : x ∈ stereoDom b) :
    ContDiffAt ℝ k (stereo b) x :=
  contDiffAt_stereo_of_ne (stereoDom_pos hx).ne'

@[fun_prop] lemma differentiableAt_stereo (hx : x ∈ stereoDom b) :
    DifferentiableAt ℝ (stereo b) x :=
  (contDiffAt_stereo (k := 1) hx).differentiableAt (by trivial)

@[fun_prop] lemma continuousAt_stereo (hx : x ∈ stereoDom b) :
    ContinuousAt (stereo b) x := (differentiableAt_stereo hx).continuousAt

@[fun_prop] lemma measurable_stereo (b : Bool) :
    Measurable (stereo b : X (d+1) → X d) := by
  unfold stereo
  fun_prop

/-! ## Tangent maps of stereographic charts -/

lemma fderiv_unstereo_tan (b : Bool) (y : X d) (v : X d) :
    unstereo b y ⬝ᵥ (fderiv ℝ (unstereo b) y v) = 0 :=
  shell_fderiv_tan (differentiable_unstereo b y)
    (Eventually.of_forall fun _ => (unstereo_mem _ _).1) v

lemma fderiv_stereo_unstereo (b : Bool) (y : X d) (v : X d) :
    fderiv ℝ (stereo b) (unstereo b y) (fderiv ℝ (unstereo b) y v) = v := by
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (differentiableAt_stereo (unstereo_mem _ _)) (differentiable_unstereo _ _),
    show stereo b ∘ unstereo b = @id (X d) from funext (stereo_unstereo b),
    fderiv_id, ContinuousLinearMap.id_apply]

lemma fderiv_unstereo_stereo (hx : x ∈ stereoDom b) {v : X (d+1)} (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ (unstereo b) (stereo b x) (fderiv ℝ (stereo b) x v) = v := by
  have hf := differentiableAt_stereo hx
  have hg := differentiable_unstereo b (stereo b x)
  have he : unstereo b ∘ stereo b =ᶠ[𝓝[shell (d+1)] x] id :=
    mem_of_superset (stereoDom_mem_nhds hx) fun _ hy => unstereo_stereo hy
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hg hf,
    shell_fderiv_congr hx.1 (hg.comp x hf) differentiableAt_id he hv,
    fderiv_id, ContinuousLinearMap.id_apply]

@[fun_prop] lemma differentiable_stereoFac :
    Differentiable ℝ (stereoFac : X d → ℝ) :=
  (contDiff_stereoFac (k := 1)).differentiable (by trivial)

lemma fderiv_len_sq (v : X d) :
    fderiv ℝ (fun z => len z ^ 2) y v = 2 * (y ⬝ᵥ v) := by
  simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
    fderiv_len_sq_comp (differentiableAt_id (x := y)) v

lemma fderiv_stereoFac (v : X d) :
    fderiv ℝ stereoFac y v = -(stereoFac y ^ 2 * (y ⬝ᵥ v)) := by
  have hg : DifferentiableAt ℝ (fun z => 1 + len z ^ 2) y :=
    (differentiableAt_const _).add ((contDiff_len_sq (n := 1)).differentiable (by trivial) y)
  have h := DFunLike.congr_fun (fderiv_fun_mul (differentiable_stereoFac y) hg) v
  rw [funext stereoFac_mul, fderiv_const_apply, zero_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, fderiv_const_add, fderiv_len_sq] at h
  apply mul_left_cancel₀ (show 1 + len y ^ 2 ≠ 0 by positivity)
  linear_combination -h + stereoFac y * (y ⬝ᵥ v) * stereoFac_mul y

lemma unstereo_pole (b : Bool) (y : X d) :
    unstereo b y = stereoPole b + stereoFac y • X.cons (-poleSign b) y := by
  apply X.ext_tail
  · rw [unstereo_head, Pi.add_apply, stereoPole_head, Pi.smul_apply, smul_eq_mul, X.cons_zero]
    ring
  · rw [unstereo_tail, X.tail_add, stereoPole_tail, X.tail_smul, X.tail_cons, zero_add]

lemma fderiv_unstereo (b : Bool) (y v : X d) :
    fderiv ℝ (unstereo b) y v =
      stereoFac y • X.cons 0 v -
      (stereoFac y ^ 2 * (y ⬝ᵥ v)) • X.cons (-poleSign b) y := by
  have hf : DifferentiableAt ℝ (X.cons (-poleSign b)) y := by fun_prop
  have h : fderiv ℝ (X.cons (-poleSign b)) y v = X.cons 0 v := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, fderiv_const_apply, zero_apply]
      using X.fderiv_cons (differentiableAt_const (-poleSign b)) (differentiableAt_id (x := y)) v
  rw [funext (unstereo_pole b), fderiv_const_add,
    fderiv_fun_smul (differentiable_stereoFac y) hf,
    add_apply, smul_apply, h, ContinuousLinearMap.smulRight_apply,
    fderiv_stereoFac, neg_smul, ← sub_eq_add_neg]

lemma dot_fderiv_unstereo (b : Bool) (y v w : X d) :
    fderiv ℝ (unstereo b) y v ⬝ᵥ fderiv ℝ (unstereo b) y w =
      stereoFac y ^ 2 * (v ⬝ᵥ w) := by
  simp only [fderiv_unstereo, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, X.dot_cons, zero_mul, mul_zero, zero_add,
    neg_mul_neg, dotProduct_comm v y]
  rw [← sq, sq_poleSign, ← len_sq_dot y]
  linear_combination stereoFac y ^ 3 * (y ⬝ᵥ v) * (y ⬝ᵥ w) * stereoFac_mul y

lemma len_fderiv_unstereo (b : Bool) (y v : X d) :
    len (fderiv ℝ (unstereo b) y v) = stereoFac y * len v := by
  apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (stereoFac_pos _).le (len_nonneg _))).mp
  rw [len_sq_dot, dot_fderiv_unstereo, mul_pow, len_sq_dot]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
