module

public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.VectorCalculus.FrechetDerivative
public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
import OAI.Analysis.Fourier.RectangularTorus.Lattice


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.VortexLayer

/-! ## Horizontal and vertical coordinates -/

lemma coord_ext {x y : R3} (h : hor x = hor y) (v : x 2 = y 2) : x = y :=
  (put_hor x).symm.trans ((congrArg₂ put h v).trans (put_hor y))

@[simp] lemma hor_ez : hor ez = 0 := by
  ext i; fin_cases i <;> simp

@[simp] lemma norm_ez : ‖ez‖ = 1 := norm_unitVec ..

lemma put_zero (z : ℝ) : put 0 z = z • ez := by
  apply coord_ext <;> simp

@[simp] lemma put_zero_zero : put 0 0 = 0 := by rw [put_zero, zero_smul]

lemma put_add (X Y : R2) (z w : ℝ) :
    put (X + Y) (z + w) = put X z + put Y w :=
  putCLM.map_add (X, z) (Y, w)

lemma put_sub (X Y : R2) (z w : ℝ) :
    put (X - Y) (z - w) = put X z - put Y w :=
  putCLM.map_sub (X, z) (Y, w)

lemma put_smul (d : ℝ) (X : R2) (z : ℝ) :
    put (d • X) (d * z) = d • put X z :=
  putCLM.map_smul d (X, z)

lemma put_add_right (X : R2) (z w : ℝ) :
    put X (z + w) = put X z + w • ez := by
  simpa only [add_zero, put_zero] using put_add X 0 z w

lemma dot_put (X Y : R2) (z w : ℝ) :
    dot (put X z) (put Y w) = dot X Y + z * w := by
  simp [dot, Fin.sum_univ_succ, add_assoc]

lemma norm_put_sq (X : R2) (z : ℝ) : ‖put X z‖ ^ 2 = ‖X‖ ^ 2 + z ^ 2 := by
  rw [← dot_self, dot_put, dot_self, sq z]

lemma norm_hor_add (x : R3) : ‖hor x‖ ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_put_sq, put_hor]

@[simp] lemma norm_put_zero (X : R2) : ‖put X 0‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_put_sq]; ring

lemma norm_put_le (X : R2) (z : ℝ) : ‖put X z‖ ≤ ‖X‖ + |z| := by
  simpa only [← put_add_right, zero_add, norm_put_zero, norm_smul, norm_ez, mul_one,
    Real.norm_eq_abs] using norm_add_le (put X 0) (z • ez)

lemma norm_hor_le (x : R3) : ‖hor x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_hor_add]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma norm_hor_le_one : ‖hor‖ ≤ 1 := by
  exact hor.opNorm_le_bound zero_le_one (by simpa only [one_mul] using norm_hor_le)

lemma norm_putCLM_le : ‖putCLM‖ ≤ 2 := by
  apply putCLM.opNorm_le_bound (by norm_num)
  intro v
  rw [putCLM_apply, two_mul]
  refine (norm_put_le ..).trans (add_le_add (norm_fst_le _) ?_)
  rw [← Real.norm_eq_abs]
  exact norm_snd_le v

@[simp] lemma vertScale_0 (d : ℝ) (x : R3) : vertScale d x 0 = x 0 := rfl
@[simp] lemma vertScale_1 (d : ℝ) (x : R3) : vertScale d x 1 = x 1 := rfl
@[simp] lemma vertScale_2 (d : ℝ) (x : R3) : vertScale d x 2 = d * x 2 := rfl

@[simp] lemma hor_vertScale (d : ℝ) (x : R3) : hor (vertScale d x) = hor x := hor_put ..

@[simp] lemma vertScale_put (d : ℝ) (X : R2) (z : ℝ) :
    vertScale d (put X z) = put X (d * z) := by
  rw [vertScale_apply, hor_put, put_2]

@[simp] lemma vertScale_ez (d : ℝ) : vertScale d ez = d • ez := by
  rw [vertScale_apply, hor_ez, ez_2, mul_one, put_zero]

@[simp] lemma vertScale_one : vertScale 1 = 1 := by
  ext x : 1
  rw [vertScale_apply, one_mul, put_hor]
  rfl

lemma vertScale_comp_apply (d e : ℝ) (x : R3) :
    vertScale d (vertScale e x) = vertScale (d * e) x := by
  rw [vertScale_apply, hor_vertScale, vertScale_2, vertScale_apply, mul_assoc]

lemma vertScale_comp (d e : ℝ) : (vertScale d).comp (vertScale e) = vertScale (d * e) := by
  ext x : 1
  rw [ContinuousLinearMap.comp_apply, vertScale_comp_apply]

lemma vertScale_mul (d e : ℝ) : vertScale (d * e) = vertScale d * vertScale e :=
  (vertScale_comp d e).symm

lemma vertScale_inv_cancel {d : ℝ} (hd : d ≠ 0) (x : R3) :
    vertScale d⁻¹ (vertScale d x) = x := by
  rw [vertScale_comp_apply, inv_mul_cancel₀ hd, vertScale_one]
  rfl

lemma vertScale_cancel_inv {d : ℝ} (hd : d ≠ 0) (x : R3) :
    vertScale d (vertScale d⁻¹ x) = x := by
  rw [vertScale_comp_apply, mul_inv_cancel₀ hd, vertScale_one]
  rfl

lemma vertScale_eq_matDiag (d : ℝ) : vertScale d = matDiag ![1, 1, d] := by
  ext x : 1
  rw [matDiag_three, vertScale_apply, put]
  simp

lemma norm_vertScale_le (d : ℝ) : ‖vertScale d‖ ≤ max 1 |d| := by
  rw [vertScale_eq_matDiag]
  exact norm_matDiag_le (by intro i; fin_cases i <;> simp)

lemma norm_vertScale_apply_le (d : ℝ) (x : R3) :
    ‖vertScale d x‖ ≤ max 1 |d| * ‖x‖ :=
  (vertScale d).le_of_opNorm_le (norm_vertScale_le _) x

lemma norm_vertScale_mono {d e : ℝ} (h : |d| ≤ |e|) (x : R3) :
    ‖vertScale d x‖ ≤ ‖vertScale e x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [vertScale_apply, norm_put_sq, vertScale_apply, norm_put_sq, mul_pow, mul_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (sq_le_sq.mpr h) (sq_nonneg _)) _

lemma inverse_vertScale {d : ℝ} (hd : d ≠ 0) : (vertScale d).inverse = vertScale d⁻¹ := by
  apply ContinuousLinearMap.inverse_eq
  · ext x : 1; exact vertScale_cancel_inv hd x
  · ext x : 1; exact vertScale_inv_cancel hd x

@[simp] lemma det_vertScale (d : ℝ) : (vertScale d).det = d := by
  simp [vertScale_eq_matDiag, det_matDiag, Fin.prod_univ_succ]

lemma vertScale_eq (d : ℝ) :
    vertScale d = 1 + (d - 1) • (EuclideanSpace.proj 2).smulRight ez := by
  ext x : 1
  change vertScale d x = x + (d - 1) • (x 2 • ez)
  apply coord_ext
  · simp
  simp
  ring

@[fun_prop] lemma contDiff_vertScale {n : ℕ∞ω} : ContDiff ℝ n vertScale := by
  rw [show vertScale = _ from funext vertScale_eq]
  fun_prop

@[fun_prop] lemma continuous_vertScale : Continuous vertScale :=
  (contDiff_vertScale (n := 0)).continuous

@[fun_prop] lemma continuous_put :
    Continuous (fun p : R2 × ℝ => put p.1 p.2) :=
  putCLM.continuous

@[fun_prop] lemma contDiff_put {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : R2 × ℝ => put p.1 p.2) :=
  putCLM.contDiff

@[fun_prop] lemma differentiable_put :
    Differentiable ℝ (fun p : R2 × ℝ => put p.1 p.2) :=
  putCLM.differentiable

@[fun_prop] lemma differentiable_vertScale : Differentiable ℝ vertScale :=
  (contDiff_vertScale (n := 1)).differentiable one_ne_zero

section Box
variable {x y w : R3} {B b r s : ℝ}

lemma mem_box : x ∈ box w B r ↔ ‖vertScale B⁻¹ (x - w)‖ ≤ r := Iff.rfl

@[simp] lemma center_mem_box : w ∈ box w B r ↔ 0 ≤ r := by simp [mem_box]

lemma box_mono (h : r ≤ s) : box w B r ⊆ box w B s :=
  fun _ hx => mem_box.mpr ((mem_box.mp hx).trans h)

lemma box_mono_left (hb : 0 < b) (h : b ≤ B) : box w b r ⊆ box w B r := by
  intro x hx
  have hb' : 0 < B := hb.trans_le h
  refine mem_box.mpr ((norm_vertScale_mono ?_ _).trans (mem_box.mp hx))
  rw [abs_of_pos (inv_pos.mpr hb'), abs_of_pos (inv_pos.mpr hb)]
  simpa only [one_div] using one_div_le_one_div_of_le hb h

lemma box_trans (hx : x ∈ box w B r) (hy : y ∈ box x B s) : y ∈ box w B (r + s) := by
  rw [mem_box, show y - w = (x - w) + (y - x) by abel, map_add]
  exact (norm_add_le ..).trans (add_le_add (mem_box.mp hx) (mem_box.mp hy))

lemma box_symm (hx : x ∈ box w B r) : w ∈ box x B r := by
  rwa [mem_box, ← neg_sub, map_neg, norm_neg]

lemma box_one : box w 1 r = Metric.closedBall w r := by
  ext x
  simp [mem_box, Metric.mem_closedBall, dist_eq_norm]

lemma box_apply (hb : B ≠ 0) (u : R3) : w + vertScale B u ∈ box w B r ↔ ‖u‖ ≤ r := by
  rw [mem_box, add_sub_cancel_left, vertScale_inv_cancel hb]

lemma box_image (hb : B ≠ 0) : box w B r =
    (fun u => w + vertScale B u) '' Metric.closedBall 0 r := by
  ext x
  constructor
  · intro hx
    refine ⟨vertScale B⁻¹ (x - w), mem_closedBall_zero_iff.mpr hx, ?_⟩
    change w + _ = x
    rw [vertScale_cancel_inv hb, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    exact (box_apply hb u).mpr (mem_closedBall_zero_iff.mp hu)

lemma isCompact_box (hb : B ≠ 0) : IsCompact (box w B r) := by
  rw [box_image hb]
  exact (isCompact_closedBall ..).image (by fun_prop)

lemma box_nhds (hx : x ∈ box w B r) (h : r < s) : box w B s ∈ 𝓝 x := by
  have hc : Continuous (fun x => ‖vertScale B⁻¹ (x - w)‖) := by fun_prop
  exact hc.continuousAt (Iic_mem_nhds ((mem_box.mp hx).trans_lt h))

lemma isClosed_box : IsClosed (box w B r) :=
  isClosed_le (by fun_prop) continuous_const

lemma box_eq_preimage : box w B r =
    (vertScale B⁻¹) ⁻¹' Metric.closedBall (vertScale B⁻¹ w) r := by
  ext x
  rw [mem_box, mem_preimage, Metric.mem_closedBall, dist_eq_norm, map_sub]

lemma convex_box : Convex ℝ (box w B r) := by
  rw [box_eq_preimage]
  exact (convex_closedBall ..).linear_preimage _

lemma hor_le_of_mem_box (h : x ∈ box w B r) : ‖hor (x - w)‖ ≤ r := by
  rw [← hor_vertScale B⁻¹]
  exact (norm_hor_le _).trans h

lemma vert_le_of_mem_box (hb : 0 < B) (h : x ∈ box w B r) : |x 2 - w 2| ≤ B * r := by
  have h' : |vertScale B⁻¹ (x - w) 2| ≤ r := (PiLp.norm_apply_le _ 2).trans h
  rw [vertScale_2, abs_mul, abs_of_pos (inv_pos.mpr hb)] at h'
  exact (inv_mul_le_iff₀ hb).mp h'

lemma box_add (hb : 0 < b) (hb' : b ≤ B)
    (hx : x ∈ box w B r) (hy : ‖y‖ ≤ s) : x + vertScale b y ∈ box w B (r + s) :=
  box_trans hx (box_mono_left hb hb' ((box_apply hb.ne' _).mpr hy))

lemma box_shift (hb : 0 < b) (hb' : b ≤ B)
    (hx : x ∈ box w B r) {z : ℝ} (hz : |z| ≤ s) :
    x + (b * z) • ez ∈ box w B (r + s) := by
  simpa [map_smul, smul_smul, mul_comm] using
    box_add hb hb' hx (y := z • ez) (s := s) (by simpa [norm_smul])

end Box

section ZPer
variable {E F : Type*} {f : R3 → E} {ℓ : ℝ}

lemma ZPer.post (h : ZPer ℓ f) (g : E → F) : ZPer ℓ (fun x => g (f x)) :=
  Function.Periodic.comp h g

lemma ZPer.eq (h : ZPer ℓ f) (x : R3) (k : ℤ) : f (x + (k * ℓ) • ez) = f x := by
  rw [← smul_smul, Int.cast_smul_eq_zsmul]
  exact Function.Periodic.zsmul h k x

lemma ZPer.slice (h : ZPer ℓ f) (X : R2) :
    Function.Periodic (fun z => f (put X z)) ℓ := by
  intro z
  simpa only [← put_add_right] using h (put X z)

lemma ZPer.fderiv [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ZPer ℓ f) :
    ZPer ℓ (fderiv ℝ f) := by
  intro x
  rw [← fderiv_comp_add_right, show (fun y => f (y + ℓ • ez)) = f from funext h]

end ZPer

/-! ## Horizontal periodicization on model patches -/

namespace Cell16

variable {x y : R2}

theorem wrap_aux (t : ℝ) : ∃! k : ℤ, t + 16 * k ∈ Ico (-16 / 2) (16 / 2) := by
  convert existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < 16 by norm_num) t (-16 / 2) using 1
  norm_num [zsmul_eq_mul, mul_comm]

def idx (t) := (wrap_aux t).exists.choose

def wrap (x : R2) := x + perShift 16 (fun i => idx (x i))

theorem wrap_mem (x) : wrap x ∈ perBox 16 :=
  fun i => (wrap_aux (x i)).exists.choose_spec

theorem wrap_congr (i) (h : x i = y i) : wrap x i = wrap y i := by
  simp [wrap, h]

theorem wrap_eq_of_mem {k} (hx : x + perShift 16 k ∈ perBox 16) :
    wrap x = x + perShift 16 k := by
  rw [wrap, (existsUnique_shift_mem_perBox (by norm_num) x).unique (wrap_mem x) hx]

theorem wrap_eq (hx : ‖x‖ < 8) : wrap x = x := by
  have hm : x + perShift 16 0 ∈ perBox 16 := by
    apply ball_subset_perBox
    norm_num
    exact hx
  simpa using wrap_eq_of_mem hm

theorem wrap_perShift (x) (k) : wrap (x + perShift 16 k) = wrap x := by
  symm
  unfold wrap
  rw [add_assoc, ← perShift_add]
  apply wrap_eq_of_mem
  rw [perShift_add, ← add_assoc]
  exact wrap_mem _

end Cell16

section Patch
open Cell16

/-- Horizontal representative in the half-open period cell about center `w`. -/
def represent (w x : R3) : R3 :=
  put (wrap (hor (x - w)) + hor w) (x 2)

variable {w x : R3} {B a b r W : ℝ}

@[simp] lemma represent_2 (w x : R3) : represent w x 2 = x 2 := rfl

lemma represent_eq_hor (hx : ‖hor (x - w)‖ < 8) : represent w x = x := by
  rw [represent, wrap_eq hx, map_sub, sub_add_cancel, put_hor]

lemma represent_eq (hx : x ∈ box w B r) (hr : r < 8) : represent w x = x :=
  represent_eq_hor ((hor_le_of_mem_box hx).trans_lt hr)

lemma hPer_represent (w : R3) : HPer 16 (represent w) := by
  intro z
  refine isPer_iff.mpr fun X k => ?_
  rw [represent, represent]
  simp only [map_sub, hor_put, put_2]
  rw [← sub_add_eq_add_sub, wrap_perShift]

lemma HPer.add_right {E : Type*} {f : R3 → E} (hf : HPer W f) (y : R3) :
    HPer W (fun x => f (x + y)) := by
  rw [← put_hor y]
  intro z i X
  dsimp only
  rw [← put_add, ← put_add, add_right_comm]
  exact hf _ i _

lemma HPer.represent {E : Type*} {f : R3 → E} (hf : HPer 16 f) (a x : R3) :
    f (VortexLayer.represent a x) = f x := by
  rw [VortexLayer.represent, wrap, add_right_comm, map_sub, sub_add_cancel, (hf _).perShift, put_hor]

lemma represent_add (w : R3) (x y) :
    represent w (represent w x + y) = represent w (x + y) :=
  ((hPer_represent w).add_right y).represent w x

lemma HPer.post {E F : Type*} {f : R3 → E} (hf : HPer W f) (g : E → F) :
    HPer W (fun x => g (f x)) :=
  fun z i X => congrArg g (hf z i X)

lemma tendsto_vertScale_zero (d : ℝ) : Tendsto (vertScale d) (𝓝 0) (𝓝 0) := by
  simpa using (vertScale d).continuous.tendsto 0

variable {E : Type*}

lemma represent_local (w : R3) (B : ℝ) (x : R3) (hr : r < 8) :
    ∀ᶠ h in 𝓝 (0 : R3),
      represent w (x + h) = represent w x + h ∨
      represent w (x + h) ∉ box w B r ∧ represent w x + h ∉ box w B r := by
  have hlt : ‖hor (0 : R3)‖ < 8 - r := by simpa
  filter_upwards [(hor.continuous.norm.continuousAt).eventually (gt_mem_nhds hlt)] with h hh
  change ‖hor h‖ < 8 - r at hh
  refine or_iff_not_imp_left.mpr fun hn => ⟨fun hm => hn ?_, fun hm => hn ?_⟩
  · have h' : ‖hor (represent w (x + h) + -h - w)‖ < 8 := by
      rw [← sub_add_eq_add_sub, map_add, map_neg]
      apply (norm_add_le ..).trans_lt
      rw [norm_neg]
      linarith [hor_le_of_mem_box hm]
    have he := represent_eq_hor h'
    rw [represent_add, add_neg_cancel_right] at he
    rw [he, add_assoc, neg_add_cancel, add_zero]
  · rw [← represent_add, represent_eq hm hr]

/-- Germ identity, including dependence of the test on the increment. -/
lemma eventually_represent_add [Zero E] {α : Type*} {l : Filter α} {u : α → R3}
    (hr : r < 8) (x : R3) (hu : Tendsto u l (𝓝 0))
    {f : α → R3 → E} (hf : ∀ᶠ p in l, ∀ y ∉ box w B r, f p y = 0) :
    ∀ᶠ p in l, f p (represent w (x + u p)) = f p (represent w x + u p) := by
  filter_upwards [hu.eventually (represent_local w B x hr), hf] with p hp hf
  rcases hp with he | ⟨h₁, h₂⟩
  · rw [he]
  · rw [hf _ h₁, hf _ h₂]

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}

lemma contDiff_represent (hr : r < 8) (hs : ∀ y ∉ box w B r, f y = 0)
    {k : ℕ∞ω} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x => f (represent w x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  apply (hf.comp (contDiff_const.add (contDiff_id.sub contDiff_const)) :
    ContDiff ℝ k (fun y => f (represent w x + (y - x)))).contDiffAt.congr_of_eventuallyEq
  have h : Tendsto (· - x) (𝓝 x) (𝓝 0) := by simpa using (continuous_id'.tendsto x).sub_const x
  simpa only [add_sub_cancel] using! eventually_represent_add (f := fun _ => f)
    hr x h (Eventually.of_forall fun _ => hs)

variable {k : ℕ} {σ s A : ℝ}

/-- Periodizing compactly supported coefficients preserves jets. May have
additional dependence on the differentiation variable not to be periodized. -/
lemma jet_represent_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : r < 8) {u : F → R3} (hu : Tendsto u (𝓝 0) (𝓝 0))
    {g : F → R3 → E}
    (hs : ∀ᶠ p in 𝓝 (0 : F), ∀ y ∉ box w B r, g p y = 0)
    (ha : 0 ≤ A)
    (hf : ∀ y ∈ box w B r, JetBoundAt k σ s (fun p => g p (y + u p)) 0 A)
    (x : R3) :
    JetBoundAt k σ s (fun p => g p (represent w (x + u p))) 0 A := by
  refine JetBoundAt.congr ?_ (eventually_represent_add hr x hu hs)
  by_cases h : represent w x ∈ box w B r
  · exact hf _ h
  · have hlim : Tendsto (fun p => represent w x + u p) (𝓝 0) (𝓝 (represent w x)) := by
      simpa using hu.const_add (represent w x)
    refine (JetBoundAt.zero.weaken ha).congr ?_
    filter_upwards [hs, hlim.eventually (isClosed_box.isOpen_compl.eventually_mem h)]
      with p hs hp using hs _ hp

lemma jet_represent {d : ℝ} (hr : r < 8)
    (hs : ∀ y ∉ box w B r, f y = 0)
    (ha : 0 ≤ A)
    (hf : ∀ y ∈ box w B r, JetBoundAt k σ s (fun z => f (y + vertScale d z)) 0 A)
    (x : R3) :
    JetBoundAt k σ s (fun z => f (represent w (x + vertScale d z))) 0 A :=
  jet_represent_local hr (tendsto_vertScale_zero d)
    (g := fun _ => f) (Eventually.of_forall fun _ => hs) ha hf x

lemma jet_represent_joint {d : ℝ} (hr : r < 8)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : R3 → F → E} {u : F}
    (hs : ∀ᶠ v in 𝓝 u, ∀ y ∉ box w B r, g y v = 0)
    (ha : 0 ≤ A)
    (hf : ∀ y ∈ box w B r, JetBoundAt k σ s
      (fun z : R3 × F => g (y + vertScale d z.1) (u + z.2)) 0 A)
    (x : R3) :
    JetBoundAt k σ s
      (fun z : R3 × F => g (represent w (x + vertScale d z.1)) (u + z.2)) 0 A := by
  have h : Tendsto (fun z : R3 × F => u + z.2) (𝓝 0) (𝓝 u) := by
    simpa using (continuous_snd.tendsto (0 : R3 × F)).const_add u
  exact jet_represent_local hr ((tendsto_vertScale_zero d).comp (continuous_fst.tendsto (0 : R3 × F)))
    (g := fun z y => g y (u + z.2)) (h.eventually hs) ha hf x

end

/-- Box cutoff, 1 through radius `a`, 0 from radius `b` (for `0 ≤ a < b`). -/
def bcut (w : R3) (B a b : ℝ) (x : R3) : ℝ :=
  cutBall (vertScale B⁻¹ w) a b (vertScale B⁻¹ x)

lemma bcut_eq : bcut w B a b =
    fun y => cutBall (vertScale B⁻¹ w) a b (vertScale B⁻¹ y) := rfl

lemma bcut_nonneg : 0 ≤ bcut w B a b x :=
  cutBall_nonneg

lemma bcut_le_one : bcut w B a b x ≤ 1 :=
  cutBall_le_one

lemma bcut_one (hb : a < b) (hx : x ∈ box w B a) : bcut w B a b x = 1 := by
  rw [bcut]
  apply cutBall_one hb
  rwa [dist_eq_norm_sub, ← map_sub]

lemma bcut_zero (ha : 0 ≤ a) (hb : a < b) (hx : x ∉ box w B b) :
    bcut w B a b x = 0 := by
  rw [bcut]
  apply cutBall_zero ha hb
  rw [dist_eq_norm_sub, ← map_sub]
  exact (not_le.mp hx).le

lemma contDiff_bcut : ContDiff ℝ ∞ (bcut w B a b) := by
  exact contDiff_cutBall.comp (vertScale B⁻¹).contDiff

@[fun_prop] lemma continuous_bcut : Continuous (bcut w B a b) :=
  contDiff_bcut.continuous

lemma jet_bcut (ha : 0 ≤ a) (hb : a < b)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ B) (k : ℕ) :
    JetBoundAt k 2 ((b - a) / 8192) (fun z => bcut w B a b (x + vertScale d z)) 0 36 := by
  simp only [bcut, map_add, vertScale_comp_apply]
  apply (jetAt_cutBall ha hb).pull
  apply mul_le_of_le_one_left (by linarith)
  refine (norm_vertScale_le _).trans (max_le le_rfl ?_)
  have hB := hd.trans hd'
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd' (inv_nonneg.mpr hB)).trans inv_mul_le_one

end Patch

/-! ## The chart and derivative matrices -/

/-- Chain rule at an arbitrary point in affine axial units.
Useful under further differentiation since there is no hypothesis on the point. -/
lemma fderiv_on_axis {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E →L[ℝ] F} (h : L.IsInvertible) (f : F → G) (x : F) (y : E) :
    fderiv ℝ (fun z => f (x + L z)) y = (fderiv ℝ f (x + L y)).comp L := by
  obtain ⟨M, rfl⟩ := h
  simpa only [fderiv_comp_add_left] using! M.comp_right_fderiv (f := fun z => f (x + z)) (x := y)

variable {c : Chart} {I : Set ℝ} {t : ℝ} {x y z : R3}
variable {E : Type*}

namespace Chart

@[refl] lemma Rel.refl (c : Chart) (x : R3) : c.Rel x x :=
  ⟨0, by simp⟩

@[symm] lemma Rel.symm (h : c.Rel x y) : c.Rel y x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

@[trans] lemma Rel.trans (h : c.Rel x y) (h' : c.Rel y z) : c.Rel x z := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k + l, by rw [Int.cast_add, add_mul, add_smul, add_assoc]⟩

lemma Rel.hor_eq (h : c.Rel x y) : hor x = hor y := by
  obtain ⟨_, rfl⟩ := h
  simp

lemma Rel.eq (h : c.Rel x y) {f : R3 → E} (hf : ZPer c.per f) : f x = f y := by
  obtain ⟨k, rfl⟩ := h
  exact (hf.eq x k).symm

lemma Rel.mem_iff (h : c.Rel x y) {S : Set R3}
    (hS : ZPer c.per (fun x => x ∈ S)) : x ∈ S ↔ y ∈ S :=
  Iff.of_eq (h.eq hS)

lemma Rel.add (h : c.Rel x y) (a : R3) : c.Rel (x + a) (y + a) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, add_right_comm ..⟩

lemma Descends.post {f : R3 → E} (hf : c.Descends f) {F : Type*} (g : E → F) :
    c.Descends (fun x => g (f x)) :=
  fun _ _ hx hy h => congrArg g (hf hx hy h)

lemma Descends.pair {f : R3 → E} (hf : c.Descends f)
    {F : Type*} {g : R3 → F} (hg : c.Descends g) :
    c.Descends (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)

lemma Descends.fderiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : c.Descends f) (ho : IsOpen c.dom) :
    c.Descends (fderiv ℝ f) := by
  intro x y hx hy h
  have he : (fun z => f (y + z)) =ᶠ[𝓝 0] (fun z => f (x + z)) := by
    have hn {p : R3} (hp : p ∈ c.dom) : ∀ᶠ z in 𝓝 0, p + z ∈ c.dom := by
      exact (continuous_const.add continuous_id').continuousAt.eventually
        (ho.eventually_mem (by simpa))
    filter_upwards [hn hx, hn hy] with z hx hy
    exact hf hx hy (h.add z)
  simpa only [fderiv_comp_add_left, add_zero] using he.fderiv_eq (𝕜 := ℝ)

lemma labelAt_self {c : Chart} {x} (L t) (hx : x ∈ c.dom) : c.LabelAt L t (c.F t x) x :=
  ⟨hx, 0, by simp⟩

lemma LabelAt.shift {L t x y} (hx : c.LabelAt L t y x) (j) :
    c.LabelAt L t (y + perShift L j) x := by
  obtain ⟨hx, k, rfl⟩ := hx
  exact ⟨hx, k + j, by rw [perShift_add, add_assoc]⟩

lemma L_apply (c : Chart) (t) (x v) :
    c.L t x v = fderiv ℝ (c.F t) x (c.ax t v) := rfl

end Chart

lemma ZPer.descends {f : R3 → E} (hf : ZPer c.per f) : c.Descends f :=
  fun _ _ _ _ h => h.symm.eq hf

namespace IsChart
variable (hc : IsChart c I)
include hc

lemma of_subset {I' : Set ℝ} (h : I' ⊆ I) : IsChart c I' :=
  { hc with
    R_one := fun _ ht => hc.R_one _ (h ht)
    R_cont := hc.R_cont.mono h
    smooth := hc.smooth.mono (prod_mono h .rfl)
    vol := fun _ ht => hc.vol _ (h ht)
    eqv := fun _ ht => hc.eqv _ (h ht) }

lemma rel_iff (ht : t ∈ I) (hx : x ∈ c.dom) (hy : y ∈ c.dom) :
    c.Rel x y ↔ c.F t x = c.F t y :=
  (hc.eqv _ ht _ hx _ hy).symm

lemma bounded_rep (x : R3) : ∃ z, c.Rel x z ∧ ‖z‖ ≤ ‖hor x‖ + c.per := by
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hc.per_pos (x 2) 0).exists
  let z := x + ((k : ℝ) * c.per) • ez
  have he : c.Rel x z := ⟨k, rfl⟩

  have hz2 : z 2 ∈ Ico 0 c.per := by
    simpa [z, zsmul_eq_mul] using hk
  refine ⟨z, he, ?_⟩
  rw [he.hor_eq]
  calc ‖z‖ = ‖put (hor z) (z 2)‖ := by rw [put_hor]
    _ ≤ ‖hor z‖ + |z 2| := norm_put_le _ _
    _ ≤ _ := add_le_add le_rfl (by rw [abs_of_nonneg hz2.1]; exact hz2.2.le)

/-- Compactness modulo longitude shifts. -/
theorem compact_rep {S} (hS : c.Interior S) :
    ∃ K ⊆ S, IsCompact K ∧ ∀ x ∈ S, ∃ z ∈ K, c.Rel x z := by
  obtain ⟨r, hr⟩ := hc.dom_bdd
  refine ⟨Metric.closedBall 0 (r + c.per) ∩ S, inter_subset_right,
    (isCompact_closedBall _ _).inter_right hS.closed, ?_⟩
  intro x hx
  obtain ⟨z, he, hz⟩ := hc.bounded_rep x
  refine ⟨z, ⟨mem_closedBall_zero_iff.mpr ?_, (he.mem_iff hS.periodic).mp hx⟩, he⟩
  exact hz.trans (add_le_add_left (hr x (hS.subset hx)) _)

lemma descends_F (ht : t ∈ I) : c.Descends (c.F t) :=
  fun _ _ hx hy h => ((hc.rel_iff ht hx hy).mp h).symm

lemma descends_L (ht : t ∈ I) : c.Descends (c.L t) :=
  ((hc.descends_F ht).fderiv hc.dom_open).post (fun A => A.comp (c.ax t))

lemma R_pos (ht : t ∈ I) : 0 < c.R t := zero_lt_one.trans_le (hc.R_one _ ht)

lemma det_ax (ht : t ∈ I) : (c.ax t).det = 1 := by
  rw [Chart.ax, mat_det_smul, det_vertScale]
  exact mul_inv_cancel₀ (pow_ne_zero _ (hc.R_pos ht).ne')

lemma det_L (ht : t ∈ I) (hx : x ∈ c.dom) : (c.L t x).det = 1 := by
  rw [Chart.L, det_comp_clm, hc.det_ax ht, hc.vol _ ht _ hx, mul_one]

lemma inv_ax (ht : t ∈ I) : (c.ax t).IsInvertible :=
  mat_isInvertible.mpr ((hc.det_ax ht).trans_ne one_ne_zero)

lemma inv_L (ht : t ∈ I) (hx : x ∈ c.dom) : (c.L t x).IsInvertible :=
  mat_isInvertible.mpr ((hc.det_L ht hx).trans_ne one_ne_zero)

lemma inv_fderiv (ht : t ∈ I) (hx : x ∈ c.dom) :
    (fderiv ℝ (c.F t) x).IsInvertible :=
  mat_isInvertible.mpr ((hc.vol _ ht _ hx).trans_ne one_ne_zero)

lemma fderiv_eq (ht : t ∈ I) (x) :
    fderiv ℝ (c.F t) x = (c.L t x).comp (c.ax t).inverse := by
  ext v : 1
  rw [ContinuousLinearMap.comp_apply, Chart.L_apply, (hc.inv_ax ht).self_apply_inverse]

lemma inverse_fderiv (ht : t ∈ I) (hx : x ∈ c.dom) :
    (fderiv ℝ (c.F t) x).inverse = (c.ax t).comp (c.L t x).inverse := by
  ext v : 1
  rw [ContinuousLinearMap.comp_apply, (hc.inv_fderiv ht hx).inverse_apply_eq,
    ← Chart.L_apply, (hc.inv_L ht hx).self_apply_inverse]

lemma inverse_ax (ht : t ∈ I) :
    (c.ax t).inverse = (c.R t)⁻¹ • vertScale (c.R t ^ 3) := by
  ext v : 1
  rw [(hc.inv_ax ht).inverse_apply_eq, Chart.ax]
  rw [smul_apply, smul_apply, map_smul]
  rw [smul_inv_smul₀ (hc.R_pos ht).ne', vertScale_inv_cancel (pow_ne_zero _ (hc.R_pos ht).ne')]

lemma norm_ax (ht : t ∈ I) : ‖c.ax t‖ ≤ c.R t := by
  rw [Chart.ax, norm_smul, Real.norm_of_nonneg (hc.R_pos ht).le]
  apply mul_le_of_le_one_right (hc.R_pos ht).le
  refine (norm_vertScale_le _).trans (max_le le_rfl ?_)
  have hp := one_le_pow₀ (n := 3) (hc.R_one _ ht)
  rwa [abs_inv, abs_of_pos (zero_lt_one.trans_le hp), inv_le_one₀ (zero_lt_one.trans_le hp)]

lemma norm_inverse_ax (ht : t ∈ I) : ‖(c.ax t).inverse‖ ≤ c.R t ^ 2 := by
  rw [hc.inverse_ax ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc.R_pos ht).le),
    inv_mul_le_iff₀ (hc.R_pos ht), ← pow_succ']
  have hp := one_le_pow₀ (n := 3) (hc.R_one _ ht)
  exact (norm_vertScale_le _).trans (max_le hp (abs_of_pos (zero_lt_one.trans_le hp)).le)

lemma diff (ht : t ∈ I) (hx : x ∈ c.dom) :
    DifferentiableAt ℝ (c.F t) x :=
  hc.smooth.diff (by simp) ⟨ht, hx⟩

lemma cont_ax : ContinuousOn c.ax I :=
  hc.R_cont.smul (continuous_vertScale.comp_continuousOn
    ((hc.R_cont.pow 3).inv₀ fun _ ht => pow_ne_zero _ (hc.R_pos ht).ne'))

lemma cx_fderiv : SpatialContDiffOn ∞ (fun t => fderiv ℝ (c.F t)) (I ×ˢ c.dom) :=
  hc.smooth.fderiv (by simp)

lemma cx_ax : SpatialContDiffOn ∞ (fun t _ => c.ax t) (I ×ˢ c.dom) :=
  cxOn_param (hc.cont_ax.comp continuousOn_fst fun _ hp => hp.1)

lemma cx_L : SpatialContDiffOn ∞ c.L (I ×ˢ c.dom) :=
  (hc.cx_fderiv.prodMk hc.cx_ax).postcomp (fun p => p.1.comp p.2)
    (contDiff_fst.clm_comp contDiff_snd)

lemma cx_inverse_fderiv :
    SpatialContDiffOn ∞ (fun t x => (fderiv ℝ (c.F t) x).inverse) (I ×ˢ c.dom) :=
  hc.cx_fderiv.postcompAt _ fun _ _ h => (hc.inv_fderiv h.1 h.2).contDiffAt_map_inverse

lemma cx_inverse_L : SpatialContDiffOn ∞ (fun t x => (c.L t x).inverse) (I ×ˢ c.dom) :=
  hc.cx_L.postcompAt _ fun _ _ h => (hc.inv_L h.1 h.2).contDiffAt_map_inverse

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma flatPD_comp (ht : t ∈ I) (hx : x ∈ c.dom) (i : Fin 3) {f : R3 → E}
    (hf : DifferentiableAt ℝ f (c.F t x)) :
    c.flatPD t i (f ∘ c.F t) x = partialDeriv i f (c.F t x) := by
  rw [Chart.flatPD, partialDeriv, fderiv_comp _ hf (hc.diff ht hx), ContinuousLinearMap.comp_apply,
    ← Chart.L_apply, (hc.inv_L ht hx).self_apply_inverse]

lemma descends_flatPD (ht : t ∈ I) {f : R3 → E}
    (hf : c.Descends f) (i : Fin 3) : c.Descends (c.flatPD t i f) := by
  intro x y hx hy h
  rw [Chart.flatPD, Chart.flatPD, hf.fderiv hc.dom_open hx hy h, hc.descends_L ht hx hy h]

lemma cx_flatPD {k : ℕ∞ω} (hk : k ≤ ∞) {f : ℝ → R3 → E}
    (hf : SpatialContDiffOn (k + 1) f (I ×ˢ c.dom)) (i : Fin 3) :
    SpatialContDiffOn k (fun t => c.flatPD t i (f t)) (I ×ˢ c.dom) :=
  (hf.fderiv le_rfl).clm_apply ((hc.cx_ax.of_le hk).clm_apply
    ((hc.cx_inverse_L.of_le hk).clm_apply (cxOn_const _)))

end IsChart

namespace ChartBound

variable {K : ℝ} (hc : ChartBound c I K)
include hc

lemma of_subset {I' : Set ℝ} (h : I' ⊆ I) : ChartBound c I' K :=
  ⟨hc.toIsChart.of_subset h, hc.one, fun _ ht => hc.gev _ (h ht)⟩

end ChartBound

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
