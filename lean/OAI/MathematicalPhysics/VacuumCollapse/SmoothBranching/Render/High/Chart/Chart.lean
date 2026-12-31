module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks

/-!
# Localization for the high part of the linearized solver

Each patch is a torus problem, where we propagate high frequency data
for a fixed time. We need one patch big enough to cover any propagating
path, and smooth nested cutoffs. Use one patch per dyadic scale. In patch
number `j`, torus variable `y`, physical variable `dy j y`, the **center**
is provided by a dyadic spot at scale `j - B`. By taking `B` sufficiently
large the paths fit in the patch. We will have `B = O(time)` so the overlap
cost can be absorbed.

See also V.C.2. Here we're working entirely with uniformly local Sobolev
norms; using one patch per scale and a local torus solve helps
reduce the sharp error estimate to fixed compact domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology FastInstances

open Cyl

variable (w : ℕ)

def B : ℤ := w + 256
def depth : ℝ := shift (B w)
def around (a : ℝ) : Set (V 4) :=
  band (-depth w - a) (-depth w + a)

private theorem log_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  simpa only [show (1 : ℝ) - 2⁻¹ = 1/2 by norm_num] using
    Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)

theorem div_two_le_depth : w / (2 : ℝ) + 128 ≤ depth w := by
  rw [depth, shift, B]
  push_cast
  rw [← show (w + 256 : ℝ) * (1/2) = w/2 + 128 by ring]
  exact mul_le_mul_of_nonneg_left log_half (by positivity)

theorem large : 128 ≤ depth w :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ w / (2 : ℝ))).trans (div_two_le_depth w)

variable {w} {a b : ℝ} {x : V 4}

theorem mem_around : x ∈ around w a ↔ x ≠ 0 ∧ |ell x + depth w| ≤ a := by
  rw [abs_le]
  exact and_congr Iff.rfl <| and_congr
    (by rw [← sub_le_iff_le_add, neg_sub_comm]) (by rw [← le_sub_iff_add_le, sub_eq_neg_add])

theorem around_mono (h : a ≤ b) : around w a ⊆ around w b :=
  fun _ hx => mem_around.mpr ⟨hx.1, (mem_around.mp hx).2.trans h⟩

theorem around_small (hx : x ∈ around w a) (ha : a ≤ depth w - 4) : ‖x‖ < 1/4 := by
  refine (norm_le_rad x).trans_lt
    ((Real.log_lt_log_iff (rad_pos_iff.mpr hx.1) (by norm_num)).mp ?_)
  change ell x < Real.log (1/4)
  refine hx.2.2.trans_lt (lt_of_lt_of_le ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num)))
  linarith only [ha]

variable (w)

structure IsCut (a : ℝ) (f : V 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ x, f x ∈ Icc 0 1
  supp : tsupport f ⊆ around w (a + 1)
  one : ∀ ⦃x⦄, x ∈ around w a → f =ᶠ[𝓝 x] 1

theorem exists_cut (a : ℝ) : ∃ f, IsCut w a f := by
  have hs : around w a ⊆ interior (around w (a + 1)) := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have ht : ContinuousAt (fun x => |ell x + depth w|) x :=
      ((contDiffAt_ell (m := 0) hx.1).continuousAt.add continuousAt_const).abs
    have h := (mem_around.mp hx).2.trans_lt (lt_add_one _)
    filter_upwards [ht.eventually (ge_mem_nhds h), eventually_ne_nhds hx.1] with y hy hy'
    exact mem_around.mpr ⟨hy', hy⟩
  obtain ⟨f, hd, -, hs, ho, hb⟩ := tile_cutoff (isCompact_band ..) isOpen_interior hs
  exact ⟨f, hd, hb, hs.trans interior_subset, fun _ hx => ho.filter_mono (nhds_le_nhdsSet hx)⟩

def taper (a : ℝ) : V 4 → ℝ := (exists_cut w a).choose

private theorem cut_taper (a : ℝ) : IsCut w a (taper w a) :=
  (exists_cut w a).choose_spec

private theorem IsCut.mask {w} {f : V 4 → ℝ} (hf : IsCut w a f)
    (ha : a + 1 ≤ depth w - 4) : Mask f :=
  ⟨hf.smooth, _, isCompact_band .., fun _ hx => ⟨hx.1, around_small hx ha⟩,
    (subset_tsupport _).trans hf.supp⟩

/-- Narrow, for splitting input into two outgoing signs. -/
def θ : V 4 → ℝ := taper w 8

/-- Hamilton taper; paths from center stay in `ν=1`. -/
def ν : V 4 → ℝ := taper w (depth w / 2)

/-- Localization for solutions (post-multiply `V,W`). -/
def η : V 4 → ℝ := taper w (depth w / 2 + 1)

/-- Splice to cylinder. -/
def γ : V 4 → ℝ := taper w (depth w / 2 + 1 + 1)

/-- Outermost, for coefficients of `L`. -/
def coat : V 4 → ℝ := taper w (depth w / 2 + 1 + 1 + 1)

theorem cut_θ : IsCut w 8 (θ w) := cut_taper ..

theorem cut_ν : IsCut w (depth w / 2) (ν w) := cut_taper ..

theorem cut_η : IsCut w (depth w / 2 + 1) (η w) := cut_taper ..

theorem cut_γ : IsCut w (depth w / 2 + 1 + 1) (γ w) := cut_taper ..

theorem cut_coat : IsCut w (depth w / 2 + 1 + 1 + 1) (coat w) := cut_taper ..

theorem mask_θ : Mask (θ w) :=
  (cut_θ w).mask (by linarith only [large w])

theorem mask_ν : Mask (ν w) :=
  (cut_ν w).mask (by linarith only [large w])

theorem mask_η : Mask (η w) :=
  (cut_η w).mask (by linarith only [large w])

theorem mask_γ : Mask (γ w) :=
  (cut_γ w).mask (by linarith only [large w])

theorem mask_coat : Mask (coat w) :=
  (cut_coat w).mask (by linarith only [large w])

variable {w}

theorem ν_on_θ (hx : x ∈ tsupport (θ w)) : ν w =ᶠ[𝓝 x] 1 :=
  (cut_ν w).one (around_mono (by linarith only [large w]) ((cut_θ w).supp hx))

theorem η_on_ν (hx : x ∈ tsupport (ν w)) : η w =ᶠ[𝓝 x] 1 :=
  (cut_η w).one ((cut_ν w).supp hx)

theorem γ_on_η (hx : x ∈ tsupport (η w)) : γ w =ᶠ[𝓝 x] 1 :=
  (cut_γ w).one ((cut_η w).supp hx)

theorem coat_on_γ (hx : x ∈ tsupport (γ w)) : coat w =ᶠ[𝓝 x] 1 :=
  (cut_coat w).one ((cut_γ w).supp hx)

theorem supp_γ (hx : x ∈ tsupport (γ w)) : x ∈ band (-(2 * depth w)) 0 := by
  have ha := (cut_γ w).supp hx
  exact ⟨ha.1, (le_trans (by linarith only [large w]) ha.2.1),
    ha.2.2.trans (by linarith only [large w])⟩

theorem in_supp_of_one {f : V 4 → ℝ} (h : f =ᶠ[𝓝 x] 1) : x ∈ tsupport f :=
  subset_tsupport _ (h.self_of_nhds.trans_ne one_ne_zero)

variable (w)

/-- Quadratic input partition mask. -/
def σ (x : V 4) : ℝ := spotMask (dy (B w) x) ^ 2

/-- Input for an unweighted-Hessian solve in patch variables; physical
operator includes `rad²`. -/
def src (x : V 4) : ℝ := σ w x * (rad x ^ 2)⁻¹

/-- Corresponding factor on lifting residuals. -/
def ret (x : V 4) : ℝ := γ w x * rad x ^ 2

theorem supp_σ : tsupport (σ w) ⊆ around w 6 := by
  apply closure_minimal _ (isCompact_band ..).isClosed
  intro x hx
  have h := support_spotMask (show spotMask (dy (B w) x) ≠ 0 from
    fun h => hx (by rw [σ, h]; norm_num))
  have hz := (dy_eq_zero _).not.mp h.1
  change x ∈ around w 6
  rw [mem_around, depth, ← ell_dy hz, abs_le]
  refine ⟨hz, le_trans ?_ h.2.1, h.2.2.trans ?_⟩
  · norm_num [shift]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · norm_num [shift]
    linarith only [log_half]

theorem θ_on_σ (hx : x ∈ tsupport (σ w)) : θ w =ᶠ[𝓝 x] 1 :=
  (cut_θ w).one (around_mono (by norm_num) (supp_σ w hx))

theorem mask_σ : Mask (σ w) :=
  (mask_θ w).of_subset
    (fun _ hx => in_supp_of_one (θ_on_σ w (subset_tsupport _ hx))) fun _ _ =>
      ((mask_spotMask.smooth.comp (contDiff_dy _)).pow 2).contDiffAt

theorem mask_src : Mask (src w) :=
  (mask_σ w).mul_off fun _ hx =>
    ((contDiffAt_rad hx).pow 2).inv (pow_ne_zero _ (rad_eq_zero.not.mpr hx))

theorem mask_ret : Mask (ret w) :=
  (mask_γ w).mul_off fun _ hx => (contDiffAt_rad hx).pow 2

theorem ret_mul_src (x : V 4) : ret w x * src w x = σ w x := by
  rw [ret, src]
  by_cases hx : σ w x = 0
  · rw [hx, zero_mul, mul_zero]
  have h := (cut_γ w).one (around_mono (by linarith only [large w])
    (supp_σ w (subset_tsupport _ hx)))
  have hz : rad x ≠ 0 :=
    rad_eq_zero.not.mpr (supp_σ w (subset_tsupport _ hx)).1
  rw [h.self_of_nhds, Pi.one_apply, one_mul, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

theorem partition_σ (hx : x ≠ 0) : ∑ᶠ j : ℤ, σ w (dy (-j) x) = 1 := by
  simp only [σ, ← dy_add, add_comm (B w)]
  simp only [dy_add, spot_partition ((dy_eq_zero _).not.mpr hx)]

theorem bound_σ (x : V 4) : σ w x ∈ Icc 0 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  by_cases hx : σ w x = 0
  · exact hx.trans_le zero_le_one
  rw [← partition_σ w (supp_σ w (subset_tsupport _ hx)).1,
    finsum_eq_sum_of_support_subset (fun j => σ w (dy (-j) x)) (s := patchAt (σ w) x)
      (fun _ hj => (mem_patchAt (mask_σ w).annular).mpr hj)]
  have hz : (0 : ℤ) ∈ patchAt (σ w) x := by
    rw [mem_patchAt (mask_σ w).annular, neg_zero, dy_zero]
    exact hx
  simpa only [neg_zero, dy_zero] using
    Finset.single_le_sum (f := fun j => σ w (dy (-j) x)) (fun _ _ => sq_nonneg _) hz

/-- Exact reconstruction. -/
theorem ret_src {E : Type*} [AddCommGroup E] [Module ℝ E] {f : V 4 → E} (hf : f 0 = 0) :
    patchSum (ret w) (fun j => look j (src w) f) = f := by
  funext x
  by_cases hx : x = 0
  · rw [hx, patchSum_at_zero (mask_ret w).annular, hf]
  rw [patchSum_finsum (mask_ret w).annular]
  simp only [patch_look (mask_ret w).short, ret_mul_src, ← finsum_smul, partition_σ _ hx, one_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart
