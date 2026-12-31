module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.StatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Evolution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Splicing torus solutions

Algebra of the real, supported patch outputs and their residuals; physical
interpretation of the frequency-space construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Micro Cyl Chart Gravity Filter Matrix
open scoped Ultra ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC

sb_fix_matrix
open scoped ModuleShortcut

noncomputable def inc : (Pol → ℝ) →L[ℝ] (Pol → ℂ) where
  toFun x i := x i
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp
  cont := by fun_prop

noncomputable def takeRe : (Pol → ℂ) →L[ℝ] (Pol → ℝ) where
  toFun x i := (x i).re
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp
  cont := by fun_prop

def encode : Tensor →ₗ[ℝ] Wave :=
  vanalyze.restrictScalars ℝ ∘ₗ inc.toLinearMap.compLeft (V 4)

lemma encode_eq (x : Tensor) : encode x = vanalyze (inc ∘ x) := rfl

lemma realize_eq (u : Wave) : realize u = takeRe ∘ vsynth u := rfl

lemma norm_inc : ‖inc‖ ≤ 1 := by
  apply inc.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖(x i : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact norm_le_pi_norm _ _

lemma norm_takeRe : ‖takeRe‖ ≤ 1 := by
  apply takeRe.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ _)

variable {s r : ℝ} {u : Wave} {x : Tensor}

lemma tb_encode (h : TorBall (sob s) x r) :
    Ball (vsob s) (encode x) (20 * r) := by
  refine (h.contract norm_inc).vanalyze_sob.mono (le_of_eq ?_)
  simp [Pol]
  ring

lemma tb_realize (h : Ball (vsob s) u r) (hm : Fits (vsob 3) u) :
    TorBall (sob s) (realize u) r := by
  have ha := hm.summable_vsob (by norm_num)
  rw [realize_eq]
  refine TorBall.contract ?_ norm_takeRe
  apply Ball.torBall_vsob _ (tper_vsynth _) (continuous_vsynth ha)
  rwa [vanalyze_vsynth' ha]

lemma decode_encode (h : TorBall (sob 3) x r) :
    realize (encode x) = x := by
  rw [encode_eq, realize_eq]
  have a : TorBall (sob 3) (inc ∘ x) r := h.contract norm_inc
  have b := a.vanalyze_sob.fits.summable_vsob (by norm_num)
  rw [vsynth_vanalyze a.per a.continuous b]
  rfl

/-- Projection to real fields. -/
def realPart : Wave →ₗ[ℝ] Wave :=
  (2:ℝ)⁻¹ • (LinearMap.id + vflipConj)

lemma realPart_eq (u : Wave) : realPart u = (2:ℝ)⁻¹ • (u + vflipConj u) := rfl

lemma ball_realPart (h : Ball (vsob s) u r) : Ball (vsob s) (realPart u) r :=
  ((h.add h.vflip).rsmul (2:ℝ)⁻¹).mono (by norm_num; linarith)

lemma flip_realPart (u : Wave) : vflipConj (realPart u) = realPart u := by
  simp [realPart_eq, add_comm]

lemma realize_flip (u : Wave) : realize (vflipConj u) = realize u := by
  funext x i
  simp [realize_apply, vsynth_vflipConj]

lemma realize_realPart (u : Wave) : realize (realPart u) = realize u := by
  simp [realPart_eq, realize_flip, ← two_smul ℝ]

lemma realPart_map (L : Endo) (h : ∀ x, vflipConj (L x) = L (vflipConj x)) :
    realPart (L u) = L (realPart u) := by
  simp [realPart_eq, h]

variable {χ : V 4 → ℝ}

lemma smooth_cut (h : Mask χ) :
    ContDiff ℝ ∞ (fun x => χ (wrap x) • (1 : CM)) :=
  (h.short.contDiff_wrap h.smooth).smul contDiff_const

lemma cut_encode (h : Mask χ) (hc : Continuous x) :
    cutOp χ (encode x) = encode (fun y => χ (wrap y) • x y) := by
  rw [cutOp, encode_eq, vmulOp_vanalyze (matLp (smooth_cut h).continuous 2)
    (memLp_tvol (inc.continuous.comp hc) 2)]
  simp [smul_mulVec, encode_eq, Function.comp_def]

lemma realize_cut (h : Mask χ) (hu : Fits (vsob 3) u) (y : V 4) :
    realize (cutOp χ u) y = χ (wrap y) • realize u y := by
  rw [realize_eq, cutOp, hu.vsynth_vmulOp (k := 3) (by norm_num)
    (by intro i x; simp [wrap_grid])
    ((smooth_cut h).of_le (by norm_cast)) (by norm_num)]
  simp [smul_mulVec, realize_eq]

lemma per_realize : TPer (realize u) := by
  rw [realize_eq]
  intro i x; simp only [Function.comp_apply]
  rw [tper_vsynth u i]

lemma look_realize (h : Mask χ) (hu : Fits (vsob 3) u) :
    look 0 χ (realize u) = realize (cutOp χ u) := by
  funext y
  rw [realize_cut h hu, look_apply, dy_zero, tPer_wrap per_realize]

def feed (w : ℕ) : Tensor →ₗ[ℝ] Tiles :=
  LinearMap.pi fun j => encode ∘ₗ look j (src w)

lemma feed_apply (w : ℕ) (x : Tensor) (j : ℤ) :
    feed w x j = encode (look j (src w) x) := rfl

lemma lay_feed (w : ℕ) (hx : x 0 = 0)
    (hf : ∀ j, (torGauge (sob 3)).mem (look j (src w) x)) :
    lay (ret w) (feed w x) = x := by
  rw [lay_apply]
  have : (fun j => realize (feed w x j)) = fun j => look j (src w) x := by
    funext j
    obtain ⟨_, h⟩ := hf j
    exact decode_encode h
  rw [this, ret_src w hx]

lemma via_feed {w : ℕ} {m : V 4 → ℝ} {j : ℤ}
    (h : Mask χ) (hc : Continuous (look j m x))
    (he : ∀ y, χ y * m y = src w y) :
    cutOp χ (encode (look j m x)) = feed w x j := by
  rw [cut_encode h hc, feed_apply]
  congr 1
  funext y
  rw [look_apply, look_apply, smul_smul, he]

lemma loops_feed {p : ℕ} (w : ℕ) (h : Loops p x) :
    Function.Periodic (feed w x) (p : ℤ) := by
  intro i
  simp only [feed_apply]
  congr 1
  funext y
  rw [look_apply, look_apply]
  change _ • scroll (i + p) x (wrap y) = _
  rw [scroll_add, h.eq]
  rfl

/-! ### Response projected to real fields -/

lemma DiffOp.flip_op [ParaAPI] (D : DiffOp) (p : ParaCfg 4) (u : Wave) :
    vflipConj (D.op p u) = D.op p (vflipConj u) := by
  have e (x : RM) : (cpx x).map (starRingEnd ℂ) = cpx x := by
    ext i j : 1
    exact Complex.conj_ofReal _
  simp [DiffOp.op, LinearMap.sum_apply, ParaCfg.flip_pmul, e, vflipConj_vdiffOp]

def basePage (d : Data) (j : Tensor) : Page := ⟨d.1.1, j, d.2.2, none⟩

/-- Global scene: positive-order page and full operator to invert.
This interface lets us reuse the construction even under a change
of frame or with different zeroth-order terms. -/
structure SceneCard where
  surface : Page
  op : Ctrl → Force

def ordinary (d : Data) (j : Tensor) : SceneCard :=
  ⟨basePage d j, modOp d j⟩

def SceneCard.focus (Y : SceneCard) (i : ℤ) : Page where
  g := scroll i Y.surface.g
  b := scroll i Y.surface.b
  h := scroll i Y.surface.h
  replaceB := Y.surface.replaceB.map (fun f => f ∘ dy i)

lemma ordinary_focus (d : Data) (j : Tensor) (i : ℤ) :
    (ordinary d j).focus i = page d j i := rfl

def Aligned (Y Z : SceneCard) (k : ℤ) : Prop :=
  ∀ i, Z.focus i = Y.focus (i + k)

lemma aligned_ordinary (d : Data) (j : Tensor) (k : ℤ) :
    Aligned (ordinary d j) (ordinary (scroll k d) (scroll k j)) k := by
  intro i
  simp only [ordinary_focus, page, scroll_add]; rfl

lemma aligned_loops {p : ℕ} {d : Data} {j : Tensor}
    (hd : Loops p d) (hj : Loops p j) :
    Aligned (ordinary d j) (ordinary d j) (p : ℤ) := by
  simpa only [hj.eq, hd.eq] using aligned_ordinary d j (p : ℤ)

/-- Real, supported output tiles and terminal residual tiles (the latter
not assumed supported or real). -/
irreducible_def tiles (c : Config) (Y : SceneCard) (Δ : ℤ → Change) :
    Tensor →ₗ[ℝ] Tiles :=
  LinearMap.pi fun i => realPart ∘ₗ ((Y.focus i).response c (Δ i)).restrictScalars ℝ ∘ₗ
    LinearMap.proj i ∘ₗ feed c.w

irreducible_def leftover (c : Config) (Y : SceneCard) (Δ : ℤ → Change) :
    Tensor →ₗ[ℝ] Tiles :=
  LinearMap.pi fun i => ((Y.focus i).miss c (Δ i)).restrictScalars ℝ ∘ₗ
    LinearMap.proj i ∘ₗ feed c.w

section
variable (c : Config) (Y : SceneCard) (Δ : ℤ → Change) (x : Tensor) (i : ℤ)

lemma tiles_apply :
    tiles c Y Δ x i =
    realPart ((Y.focus i).response c (Δ i) (feed c.w x i)) := by
  rw [tiles]; rfl

lemma leftover_apply :
    leftover c Y Δ x i = (Y.focus i).miss c (Δ i) (feed c.w x i) := by
  rw [leftover]; rfl

lemma tiles_real : vflipConj (tiles c Y Δ x i) = tiles c Y Δ x i := by
  rw [tiles_apply, flip_realPart]

variable {Y Δ x}

lemma loops_tiles {p : ℕ} (hd : Aligned Y Y (p : ℤ))
    (hΔ : Function.Periodic Δ (p : ℤ)) (hx : Loops p x) :
    Function.Periodic (tiles c Y Δ x) (p : ℤ) := by
  intro i
  rw [tiles_apply, tiles_apply, hΔ, loops_feed _ hx]
  rw [← hd i]

end

open Ultra

def Cropped (w : ℕ) (u : Wave) : Prop :=
  ∀ y, η w (wrap y) = 0 → realize u y = 0

section
variable {c : Config} {Y : Hy SceneCard} {Δ : Hy (ℤ → Change)}
variable {x : Hy Tensor} {i : Hy ℤ}

lemma tiles_cropped (hs : 2 ≤ s)
    (ha : Active s (Y.focus i) c (Δ i))
    (hx : Ev (Fits (vsob s) (feed c.w x i))) :
    Ev (Cropped c.w (tiles c Y Δ x i)) := by
  filter_upwards [ha.uncut.maps, hx] with _ hm hu y hy
  have hf := (hm.ap hu).wmono (vsob_mono (show 3 ≤ s + 1 by linarith))
  rw [tiles_apply, realize_realPart, Page.response, LinearMap.comp_apply,
    realize_cut (mask_η _) hf, hy, zero_smul]

lemma tiles_eq [ParaAPI] {k : ℕ}
    (hn : Nominal (Y.focus i) c)
    (ht : Tested (Y.focus i) c k s (Δ i))
    (hx : Ev (Fits (vsob s) (feed c.w x i))) :
    Ev ((Y.focus i).L c (Δ i) (tiles c Y Δ x i) =
      realPart (feed c.w x i - leftover c Y Δ x i)) := by
  have ha := ht.active hn
  obtain ⟨_, _, _, he⟩ := ht
  filter_upwards [ha.identity hx, he] with _ he ht
  rw [tiles_apply, ← realPart_map, he, leftover_apply]
  intro u
  simp only [Page.L, LinearMap.add_apply, map_add, DiffOp.flip_op, ht.real]

end

/-! ### Physical differential operator -/

irreducible_def DiffOp.actual (D : DiffOp) : Endo :=
  (∑ i, ∑ j, vmulOp (fun x => cpx (D.a i j x)) ∘ₗ (-vdiffOp i) ∘ₗ vdiffOp j) +
  ∑ i, vmulOp (fun x => cpx (D.b i x)) ∘ₗ (-vdiffOp i)

lemma takeRe_mulVec (M : RM) (v : Pol → ℂ) :
    takeRe (cpx M *ᵥ v) = M *ᵥ takeRe v := by
  funext i
  change (∑ j, (M i j : ℂ) * v j).re = ∑ j, M i j * (v j).re
  simp

lemma realize_vmulOp {M : V 4 → RM}
    (hm : (torGauge (sob 6)).mem M) (hu : Fits (vsob 3) u) (x : V 4) :
    realize (vmulOp (fun y => cpx (M y)) u) x = M x *ᵥ realize u x := by
  obtain ⟨_, h⟩ := hm
  change TorBall _ _ _ at h
  have hc : ContDiff ℝ ((3:ℕ):ℕ∞ω) (fun y => cpx (M y)) :=
    cpx.contDiff.comp (h.contDiff (by norm_num))
  rw [realize_eq, hu.vsynth_vmulOp (by norm_num) _ hc (by norm_num)]
  · exact takeRe_mulVec _ _
  · exact fun _ _ => congrArg cpx (h.per ..)

lemma smooth_realize {k : ℕ} (hu : Fits (vsob s) u) (hk : k + 2 < s) :
    ContDiff ℝ k (realize u) :=
  takeRe.contDiff.comp (hu.contDiff_vsynth (by norm_num; exact hk))

lemma realize_vdiff (hu : Fits (vsob s) u) (hs : 3 < s) (i : Fin 4) :
    realize (vdiffOp i u) = pd i (realize u) := by
  funext x
  simp only [realize_eq, Function.comp_def]
  rw [pd_clm_comp takeRe
    ((hu.contDiff_vsynth (k := 1) (by norm_num; linarith)).differentiable
      (by norm_num) _)]
  have h := hu.pds_vsynth (l := [i]) (by norm_num; linarith)
  rw [pds_cons, pds_nil, vdiffsOp_cons, vdiffsOp_nil, LinearMap.comp_id] at h
  rw [h]

def DiffOp.Regular (D : DiffOp) : Prop :=
  (∀ i j, (torGauge (sob 6)).mem (D.a i j)) ∧ (∀ i, (torGauge (sob 6)).mem (D.b i))

lemma realize_actual {D : DiffOp} (h : D.Regular) (hu : Fits (vsob 5) u) (x : V 4) :
    realize (D.actual u) x =
      (∑ i, ∑ j, -(D.a i j x *ᵥ pd i (pd j (realize u)) x)) +
      ∑ i, -(D.b i x *ᵥ pd i (realize u) x) := by
  have h₁ (i) : Fits (vsob 4) (vdiffOp i u) :=
    (bd_vdiffOp_sob 4 i).maps.ap (by norm_num; exact hu)
  have h₂ (i j) : Fits (vsob 3) (vdiffOp i (vdiffOp j u)) :=
    (bd_vdiffOp_sob 3 i).maps.ap (by norm_num; exact h₁ j)
  simp only [DiffOp.actual, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, map_neg, map_add, map_sum, Pi.add_apply, Finset.sum_apply, Pi.neg_apply]
  simp only [realize_vmulOp (h.1 ..) (h₂ ..),
    realize_vmulOp (h.2 _) ((h₁ _).wmono (vsob_mono (by norm_num))),
    realize_vdiff (h₁ _) (by norm_num), realize_vdiff hu (by norm_num)]

/-! ### Sewing up

Only the positive derivative terms of gravity need to pass through
the patches; the rest is lower order. There is no cutoff error on
the positive terms because of the nesting of the masks.
-/

namespace Page

def comb (a : Fin 4 → Fin 4 → RM) (b : Fin 4 → RM) :
    WJ.Jet2 (Pol → ℝ) →ₗ[ℝ] (Pol → ℝ) where
  toFun u := (∑ i, ∑ j, -(a i j *ᵥ u.2 i j)) + ∑ i, -(b i *ᵥ u.1.2 i)
  map_add' u v := by simp [mulVec_add, Finset.sum_add_distrib]; abel
  map_smul' r u := by simp [mulVec_smul, ← Finset.smul_sum, smul_add]

def drift (P : Page) (h : Tensor) : Tensor :=
  fun x => comb (P.coeffA x) (P.coeffB x) (rj2 h x)

variable {P : Page} {h : Tensor}

lemma drift_congr {h' : Tensor} {x} (he : h =ᶠ[𝓝 x] h') :
    P.drift h x = P.drift h' x :=
  by rw [drift, drift, rj2_congr he]

lemma drift_zero (P : Page) : P.drift 0 = 0 := by
  funext x
  simp [drift, rj2_linear.zero]

lemma drift_apply (P : Page) (h : Tensor) (x) :
    P.drift h x =
      (∑ i, ∑ j, -(P.coeffA x i j *ᵥ (rad x ^ 2 • pd i (pd j h) x))) +
      ∑ i, -(P.coeffB x i *ᵥ (rad x • pd i h x)) := rfl

lemma drift_origin (P : Page) (h : Tensor) : P.drift h 0 = 0 := by
  simp [drift_apply]

lemma drift_sum (P : Page) (f : ℤ → Tensor) (hf : ∀ i, IsCd 2 (f i)) (t : Finset ℤ) :
    P.drift (∑ i ∈ t, f i) = ∑ i ∈ t, P.drift (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [drift_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    funext x
    simp only [drift, rj2_linear.add (hf i) (.sum (fun i _ => hf i)), Pi.add_apply, map_add]

end Page

lemma SceneCard.coeffB_focus (Y : SceneCard) (i : ℤ) (x : V 4) :
    (Y.focus i).coeffB x = Y.surface.coeffB (dy i x) := by
  have hi : 0 ≤ (2:ℝ) ^ i := by positivity
  cases h : Y.surface.replaceB with
  | some _ => simp [Page.coeffB, SceneCard.focus, h]
  | none =>
    simp only [Page.coeffB, SceneCard.focus, h]
    change linB (rj1 (dilate (2 ^ i) Y.surface.g) x)
      (rj1 (dilate (2 ^ i) Y.surface.b) x) = _
    rw [rj1_dilate hi, rj1_dilate hi]; rfl

lemma drift_scroll (Y : SceneCard) (h : Tensor) (i : ℤ) :
    scroll i (Y.surface.drift h) = (Y.focus i).drift (scroll i h) := by
  have hi : 0 ≤ (2:ℝ) ^ i := by positivity
  funext x
  change Y.surface.drift h (dy i x) = (Y.focus i).drift (dilate (2 ^ i) h) x
  rw [Page.drift, Page.drift, Y.coeffB_focus, rj2_dilate hi]; rfl

def Wide (w : ℕ) (u : Wave) : Prop :=
  ∀ x : V 4, ‖x‖ < 1/2 → γ w =ᶠ[𝓝 x] 1 ∨ realize u =ᶠ[𝓝 x] 0

lemma Cropped.wide {w : ℕ} (hu : Cropped w u) : Wide w u := by
  intro x hx
  by_cases he : x ∈ tsupport (η w)
  · exact Or.inl (γ_on_η he)
  right
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp he,
    continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy hz
  exact hu _ (by rw [wrap_eq hz, hy]; rfl)

namespace Page
open SmoothBranching.Extensions

lemma drift_cut (P : Page) {w : ℕ} (hu : Wide w u) (x : V 4) :
    P.drift (γ w • realize u) x = γ w x • P.drift (realize u) x := by
  by_cases hx : ‖x‖ < 1/2
  · rcases hu x hx with he|eq
    · have eq : γ w • realize u =ᶠ[𝓝 x] realize u := by
        filter_upwards [he] with y hy
        simp [hy]
      rw [drift_congr eq, (he).eq_of_nhds]
      simp
    · have eq' : γ w • realize u =ᶠ[𝓝 x] 0 := by
        filter_upwards [eq] with y hy
        simp [hy]
      rw [drift_congr eq', drift_congr eq, drift_zero]; simp
  · have he : γ w =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (show 1/4 < ‖x‖ by linarith))] with y hy
      by_contra h
      exact not_lt_of_ge ((mask_γ w).short h) hy
    have eq : γ w • realize u =ᶠ[𝓝 x] 0 := by
      filter_upwards [he] with y hy
      simp [hy]
    rw [drift_congr eq, drift_zero, he.eq_of_nhds]; simp

lemma drift_actual (P : Page) (c : Config)
    (h : (P.diff c).Regular) (hu : Wide c.w u) (hf : Fits (vsob 5) u) (x : V 4) :
    P.drift (γ c.w • realize u) x =
      ret c.w x • realize ((P.diff c).actual u) x := by
  rw [P.drift_cut hu, ret, mul_smul]
  by_cases hx : γ c.w x = 0
  · simp [hx]
  congr 1
  have h' := subset_tsupport _ (show x ∈ Function.support _ from hx)
  have hr := rad_eq_zero.not.mpr (mem_band.mp (supp_γ h')).1
  have hw := wrap_eq (((mask_γ c.w).short hx).trans_lt (by norm_num))
  have he := coat_on_γ h'
  have ec (i) : pd i (coat c.w) x = 0 := he.pd_eq.trans (pd_const _)
  have a (i j) : (P.diff c).a i j x = P.coeffA x i j := by
    simp [diff, hw, he.eq_of_nhds]
  have b (i) : (P.diff c).b i x = (rad x)⁻¹ • P.coeffB x i := by
    simp [diff, hw, he.eq_of_nhds, ec]
  rw [realize_actual h hf, drift_apply]
  simp only [a, b, mulVec_smul, smul_mulVec, smul_add, Finset.smul_sum, smul_neg, smul_smul,
    show rad x ^ 2 * (rad x)⁻¹ = rad x by field_simp]

end Page

structure Sewn (c : Config) (Y : SceneCard) (z : Tiles) : Prop where
  good : Good Y.surface.g
  block : IsCd 2 Y.surface.b
  regular (i) : ((Y.focus i).diff c).Regular
  crop (i) : Wide c.w (z i)
  fit (i) : Fits (vsob 5) (z i)

namespace Sewn
variable {c : Config} {Y : SceneCard} {z : Tiles}
variable (h : Sewn c Y z)
include h

lemma smooth (i) : ContDiff ℝ 2 (realize (z i)) := by
  exact_mod_cast smooth_realize (k := 2) (h.fit i) (by norm_num)

lemma cd : IsCd 2 (lay (γ c.w) z) :=
  isCd_patchSum (mask_γ _).annular ((mask_γ _).isCd.of_le (by decide)) h.smooth

lemma drift_patch (i) :
    Y.surface.drift (patch i (γ c.w) (realize (z i))) =
      patch i (ret c.w) (realize (((Y.focus i).diff c).actual (z i))) := by
  have hinj : Function.Injective (scroll i : Tensor →ₗ[ℝ] Tensor) :=
    Function.LeftInverse.injective (g := scroll (-i)) fun x => by
      rw [← scroll_add, neg_add_cancel, scroll_zero]
  have e (χ) (w : Tensor) : scroll i (patch i χ w) = χ • w := by
    funext x
    change patch i χ w (dy i x) = _
    rw [patch_apply, dy_neg_dy]; rfl
  apply hinj
  rw [drift_scroll, e, e]
  funext x
  exact Page.drift_actual _ _ (h.regular i) (h.crop i) (h.fit i) x

lemma drift_lay :
    Y.surface.drift (lay (γ c.w) z) =
      lay (ret c.w) (fun i => ((Y.focus i).diff c).actual (z i)) := by
  funext x
  have hm := (mask_γ c.w).annular
  have hr := (mask_ret c.w).annular
  rw [lay_apply (ret _)]
  by_cases hx : x = 0
  · rw [hx, Page.drift_origin, patchSum_at_zero hr]
  obtain ⟨K, hn, hc, h₀⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := hm.overlaps hc h₀
  have he : lay (γ c.w) z =ᶠ[𝓝 x] ∑ i ∈ t, patch i (γ c.w) (realize (z i)) := by
    filter_upwards [hn] with y hy
    rw [lay_apply, Finset.sum_apply]
    exact patchSum_eq hm _ (fun i => ht i y hy)
  rw [Page.drift_congr he, Page.drift_sum, Finset.sum_apply, patchSum_eq hr _ (t:=t)]
  · simp_rw [h.drift_patch]
  · exact fun i hi => ht i x (mem_of_mem_nhds hn)
      (left_ne_zero_of_mul (by exact hi))
  · exact fun i => isCd_patch ((mask_γ _).isCd.of_le (by decide)) i (h.smooth i)

end Sewn

def haze (d : Data) (h : Tensor) : Tensor :=
  fun x => linC (dir x) (rj2 d.1.1 x) (rj2 d.2.2 x) *ᵥ h x

section
variable [Gravity.API]
variable {c : Config} {d : Data} {j h : Tensor} {z : Tiles}

lemma gravity_drift (hd : Good d.1.1) (hb : IsCd 2 d.2.2) (hh : IsCd 2 h) :
    gravLin d.1.1 h + gaugeZ d.2.2 (gaugeC d.2.2 h)
      + (gravPrin (d.1.1 + j) h - gravPrin d.1.1 h) =
    (basePage d j).drift h - haze d h := by
  funext x
  by_cases hx : x = 0
  · simp [hx, Page.drift_origin, haze, hh.at_zero]
  simp only [Pi.add_apply, Pi.sub_apply, API.lin_expand hx (det_ne_of_good hd hx)
    (hb.contDiffAt hx) (hh.contDiffAt hx)]
  simp only [gravPrin, puncture_eq _ hx, prin, linA, Pi.add_apply, add_mulVec,
    Finset.sum_add_distrib, haze]
  rw [Page.drift]
  simp only [Page.comb, Page.coeffA, Page.coeffB, basePage, Page.met, LinearMap.coe_mk,
    AddHom.coe_mk, linA, Pi.add_apply, add_mulVec, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, rj2_fst]
  have h₁ (i) : (rj1 h x).2 i = rpd i h x := rfl
  simp only [h₁]
  abel

lemma mod_inject (h : Sewn c (ordinary d j) z) (v : Tensor) :
    let g := lay (γ c.w) z
    (ordinary d j).op (inject (g, v)) =
    (lay (ret c.w) (fun i => (((ordinary d j).focus i).diff c).actual (z i)) -
      haze d g - Gas.dStressSeed d.1 (g, 0) - v,
      divert d.1.1 v + divertLin d.1.1 g d.2.1) := by
  dsimp only
  have e : (ordinary d j).op = modOp d j := rfl
  have ee : (ordinary d j).surface = basePage d j := rfl
  rw [e, ← h.drift_lay, ee, ← gravity_drift (d := d) h.good h.block h.cd]
  simp only [inject_apply, modOp, linOp, driver, stressLin, sub_zero, Prod.mk_add_mk, add_zero]
  congr 1
  abel

end

abbrev Pipe := VField →ₗ[ℝ] Tensor

def poured (P : Pipe) : Force →ₗ[ℝ] Tensor :=
  LinearMap.fst .. + P ∘ₗ LinearMap.snd ..

lemma poured_apply (P : Pipe) (f : Force) : poured P f = f.1 + P f.2 := rfl

irreducible_def warp (c : Config) (Y : SceneCard) (Δ : ℤ → Change) :
    Tiles →ₗ[ℝ] Tiles :=
  LinearMap.pi fun i => ((Y.focus i).L c (Δ i)).restrictScalars ℝ ∘ₗ LinearMap.proj i

def tweak (Δ : ℤ → Change) : Tiles →ₗ[ℝ] Tiles :=
  LinearMap.pi fun i => (Δ i).1.restrictScalars ℝ ∘ₗ LinearMap.proj i

lemma warp_apply (c : Config) (Y : SceneCard) (Δ : ℤ → Change) (z i) :
    warp c Y Δ z i = (Y.focus i).L c (Δ i) (z i) := by
  rw [warp]; rfl

/-- A decorated patch solution for input f (typically high-passed), with
terminal residual e and correction q (both to be returned by the output
lift). This form also covers differences when changing patch operators. -/
structure Sew (P : Pipe) (c : Config) (Y : SceneCard) (f : Force)
    (z e q : Tiles) : Prop extends Sewn c Y z where
  eq : lay (ret c.w) (warp c Y 0 z + q + e) = poured P f

variable {P : Pipe} {c : Config} {Y : SceneCard}

lemma sew_of {Δ} {f z e} (h : Sewn c Y z)
    (he : ∀ i, (Y.focus i).L c (Δ i) (z i) =
      realPart (feed c.w (poured P f) i - e i))
    (hp : lay (ret c.w) (feed c.w (poured P f)) = poured P f) :
    Sew P c Y f z e (tweak Δ z) := by
  refine ⟨h, ?_⟩
  rw [← hp, lay_apply, lay_apply]
  congr 1
  funext i
  have eq : warp c Y 0 z i + tweak Δ z i = (Y.focus i).L c (Δ i) (z i) := by
    rw [warp_apply, Page.L, LinearMap.add_apply]
    simp only [Pi.zero_apply, Prod.fst_zero, LinearMap.zero_apply, add_zero]
    rfl
  rw [Pi.add_apply, Pi.add_apply, eq, he, map_add, realize_realPart, map_sub, sub_add_cancel]

/-- Paraproduct mismatch (lower order). -/
def snag (c : Config) (Y : SceneCard) (z : Tiles) : Tiles :=
  (fun i => ((Y.focus i).diff c).actual (z i)) - warp c Y 0 z

def flawed (P : Pipe) (c : Config) (Y : SceneCard) (f : Force) (z q : Tiles) : Force :=
  f - Y.op (inject (lay (γ c.w) z, P f.2)) - (lay (ret c.w) q, 0)

namespace Sew
section

variable {f : Force} {z e q : Tiles}
variable (h : Sew P c Y f z e q)
include h

lemma sub {f' z' e' q'} (h' : Sew P c Y f' z' e' q') :
    Sew P c Y (f - f') (z - z') (e - e') (q - q') where
  good := h.good
  block := h.block
  regular := h.regular
  fit i := (h.fit i).sub (h'.fit i)
  crop i y hy := by
    rw [Pi.sub_apply, map_sub]
    rcases h.crop i y hy with e|e
    · exact Or.inl e
    rcases h'.crop i y hy with g|g
    · exact Or.inl g
    exact Or.inr (by simpa only [sub_self] using e.sub g)
  eq := by
    rw [map_sub, map_sub (poured _), ← h.eq, ← h'.eq, ← map_sub (lay _)]
    congr 1
    abel

lemma smul (r : ℝ) : Sew P c Y (r • f) (r • z) (r • e) (r • q) where
  good := h.good
  block := h.block
  regular := h.regular
  fit i := (h.fit i).rsmul r
  crop i y hy := by
    rw [Pi.smul_apply, map_smul]
    rcases h.crop i y hy with e|e
    · exact Or.inl e
    right
    filter_upwards [e] with y hy
    simp [hy]
  eq := by rw [map_smul, ← smul_add, ← smul_add, map_smul, h.eq, map_smul]

end

lemma error [Gravity.API] {d : Data} {j : Tensor} {f : Force} {z e q : Tiles}
    (h : Sew P c (ordinary d j) f z e q) :
    let g := lay (γ c.w) z
    flawed P c (ordinary d j) f z q - (lay (ret c.w) e, 0) =
      (haze d g + Gas.dStressSeed d.1 (g, 0) - lay (ret c.w) (snag c (ordinary d j) z),
        f.2 - divert d.1.1 (P f.2) - divertLin d.1.1 g d.2.1) := by
  dsimp only
  have hf : f.1 = _ := eq_sub_of_add_eq (show f.1 + P f.2 = _ from h.eq.symm)
  rw [flawed, mod_inject h.toSewn, snag, map_sub]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub]
  · rw [hf, map_add, map_add]
    abel
  · abel

end Sew

def slide (k : ℤ) (z : Tiles) : Tiles := fun i => z (i + k)

lemma scroll_lay (k : ℤ) (h : Mask χ) (z : Tiles) :
    scroll k (lay χ z) = lay χ (slide k z) :=
  recenter_patchSum h.annular k _

lemma slide_feed (k : ℤ) (w : ℕ) (x : Tensor) :
    feed w (scroll k x) = slide k (feed w x) := by
  funext i
  rw [slide, feed_apply, feed_apply]
  congr 1
  funext y
  rw [look_apply, look_apply]
  change _ • scroll i (scroll k x) (wrap y) = _
  rw [← scroll_add]; rfl

lemma slide_tiles {Y Z} {k : ℤ} (h : Aligned Y Z k) (c : Config) (x : Tensor) :
    tiles c Z 0 (scroll k x) = slide k (tiles c Y 0 x) := by
  funext i
  rw [slide, tiles_apply, tiles_apply, slide_feed, h]; rfl

/-! ### Tame paraproduct remainder

`snag` is bounded on order `s` (so lower by one than needed to
control the para error on output at solution regularity `s+1`).
In a high-order estimate, one may allow a loss `W` in high
derivatives of the coefficients, charging that loss to a low norm
of the solution.
-/

local notation "ℬ" => Budget.base

section
variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R ℬ] {r : Hy ℝ}

lemma g_tiles {z : Hy Tiles} :
    GBound R (tilesH s) z r ↔ ∀ i : Hy ℤ, RBall R (vsob s) (z i) r :=
  gbound_pi_iff (.of_forall fun _ => wg_valid _)

/-- Tame coefficients of the differential operator. -/
structure DPrice (D : Hy DiffOp) (s : ℝ) (W : Hy ℝ) : Prop where
  a (i j) : D.a i j ≲g[torGauge (sob s)] W
  b (i) : D.b i ≲g[torGauge (sob s)] W

lemma DPrice.regular {D : Hy DiffOp} {W} (h : DPrice D s W) (hs : 6 ≤ s) :
    Ev D.Regular := by
  simp only [DiffOp.Regular]
  refine ev_and.mpr ⟨?_, ?_⟩
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (h.a i j).mem.mono fun ⟨_, ha⟩ => ⟨_, TorBall.wmono ha (sob_mono hs)⟩
  · refine eventually_all.mpr fun i => ?_
    exact (h.b i).mem.mono fun ⟨_, ha⟩ => ⟨_, TorBall.wmono ha (sob_mono hs)⟩

variable {W : Hy ℝ} [ParaAPI]

private lemma snag_aux (c : Config) (hs : 0 ≤ s)
    {M : Hy (V 4 → RM)} {y : Hy Wave}
    (hm : M ≲g[torGauge (sob 8)] 1)
    (hm' : M ≲g[torGauge (sob (max s 8))] W)
    (hy : RBall R (vsob (min s 8 - 2)) y r)
    (hy' : RBall R (vsob (s - 2)) y (r * W)) :
    RBall R (vsob s)
      (vmulOp (fun x => cpx (M x)) y - c.para.pmul (fun x => cpx (M x)) y)
      (r * W) := by
  have g : ParaGain 4 8 (min s 8 - 2) (min s 8) 0 := by
    constructor <;> norm_num
    linarith [min_le_right s 8]
  have hd : 0 ≤ s - min s 8 := sub_nonneg.mpr (min_le_left ..)
  obtain ⟨C, _, h⟩ := ParaAPI.tame_sub_pmul c.stencil g hd Pol Pol
  rw [show 8 + (s - min s 8) = max s 8 by grind,
    show min s 8 - 2 + (s - min s 8) = s - 2 by ring,
    add_sub_cancel] at h
  obtain ⟨A, hA, a⟩ := hm
  obtain ⟨A', hA', a'⟩ := hm'
  obtain ⟨B, hB, b⟩ := hy
  obtain ⟨B', hB', b'⟩ := hy'
  let C' := C * c.para.scale ^ (-(0:ℝ))
  refine ⟨C' * (‖cpx‖ * A * B' + ‖cpx‖ * A' * B), ?_, ?_⟩
  · filter_upwards [hA, hA', hB, hB'] with _ ha ha' hb hb'
    exact h _ rfl rfl (TorBall.clm ha cpx) (TorBall.clm ha' cpx) hb hb'
  · have e : R (‖cpx‖ * A * B' + ‖cpx‖ * A' * B) (r * W) := by
      apply GRel.add
      · simpa only [one_mul] using GRel.mul_right ((Budget.Bound.const ‖cpx‖).mul a) b'
      · simpa only [one_mul, mul_comm, mul_one] using GRel.mul_right
          ((Budget.Bound.const ‖cpx‖).mul a') b
    simpa only [one_mul] using GRel.mul_right (.const C') e

private lemma snag_torus (c : Config) (hs : 0 ≤ s)
    {D : Hy DiffOp} {y : Hy Wave}
    (hm : DPrice D 8 1)
    (hm' : DPrice D (max s 8) W)
    (hy : RBall R (vsob (min s 8)) y r)
    (hy' : RBall R (vsob s) y (r * W)) :
    RBall R (vsob s) (D.actual y - D.op c.para y) (r * W) := by
  have vd {u : Hy Wave} {r : Hy ℝ} {s t : ℝ} (h : RBall R (vsob s) u r)
      (ht : t + 1 ≤ s) (i : Fin 4) : RBall R (vsob t) (vdiffOp i u) r := by
    obtain ⟨a, ha, b⟩ := h
    refine ⟨a, ?_, b⟩
    filter_upwards [ha] with _ hm
    change Ball _ _ _
    simpa only [one_mul] using (bd_vdiffOp_sob t i).ap (hm.wmono (vsob_mono ht))
  simp only [DiffOp.actual, DiffOp.op, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  refine RBall.add (RBall.sum fun i _ => RBall.sum fun j _ => ?_) (RBall.sum fun i _ => ?_)
  · refine snag_aux c hs (hm.a i j) (hm'.a i j) ?_ ?_
    · exact (vd (vd hy (t := min s 8 - 1) (by linarith) j) (by linarith) i).neg
    · exact (vd (vd hy' (t := s - 1) (by linarith) j) (by linarith) i).neg
  · refine snag_aux c hs (hm.b i) (hm'.b i) ?_ ?_
    · exact (vd hy (by linarith) i).neg
    · exact (vd hy' (by linarith) i).neg

lemma snag_bound (c : Config) (hs : 0 ≤ s)
    {Y : Hy SceneCard} {z : Hy Tiles}
    (hm : ∀ i : Hy ℤ, DPrice ((Y.focus i).diff c) 8 1)
    (hm' : ∀ i : Hy ℤ, DPrice ((Y.focus i).diff c) (max s 8) W)
    (hy : GBound R (tilesH (min s 8)) z r)
    (hy' : GBound R (tilesH s) z (r * W)) :
    GBound R (tilesH s) (snag c Y z) (r * W) := by
  refine g_tiles.mpr fun i => ?_
  simp [snag, warp_apply, Page.L]
  exact snag_torus c hs (hm i) (hm' i) (g_tiles.mp hy i) (g_tiles.mp hy' i)

lemma snag_fit {Y : Hy SceneCard} {z : Hy Tiles}
    (hm : ∀ i : Hy ℤ, DPrice ((Y.focus i).diff c) 8 1)
    (hz : Ev (∀ i, Fits (vsob 3) (z i))) :
    Ev (∀ i, Fits (vsob 3) (snag c Y z i)) := by
  refine ev_forall.mpr fun i => ?_
  simp [snag, warp_apply, Page.L]
  have h := ev_forall.mp hz i
  obtain ⟨r, hr⟩ := ev_exists.mp h
  have hr' : RBall (ℬ).Bound (vsob 3) (z i) r := ⟨r, hr, .refl _⟩
  exact (snag_torus c (show 0 ≤ (3:ℝ) by norm_num) (W := 1) (R := (ℬ).Bound)
    (hm i) (by norm_num; exact hm i) (y := z i) (r := r)
    (by norm_num; exact hr') (by simpa only [mul_one])).mem

end

/-! ### Tile estimates -/

section tiles
variable {Y : Hy SceneCard} {Δ : Hy (ℤ → Change)}
variable {x : Hy Tensor} {r : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} [GRel R ℬ]

/-- All patch operators under control. -/
structure Primed (c : Config) (Y : Hy SceneCard) (Δ : Hy (ℤ → Change))
    (k : ℕ) (s : ℝ) : Prop where
  nominal (i : Hy ℤ) : Nominal (Y.focus i) c
  tested (i : Hy ℤ) : Tested (Y.focus i) c k s (Δ i)

omit [GRel R ℬ] in
lemma g_realPart {u : Hy Wave} (h : RBall R (vsob s) u r) :
    RBall R (vsob s) (realPart u) r :=
  h.map (.of_forall fun _ => ball_realPart)

lemma tiles_bounds (ha : ∀ i : Hy ℤ, Active s (Y.focus i) c (Δ i))
    (hx : GBound R (tilesH s) (feed c.w x) r) :
    GBound R (tilesH (s+1)) (tiles c Y Δ x) r ∧
    GBound R (tilesH s) (leftover c Y Δ x) r := by
  simp only [g_tiles, tiles_apply, leftover_apply] at *
  exact ⟨fun i => g_realPart ((ha i).response.apply (hx i)),
    fun i => (ha i).miss.apply (hx i)⟩

namespace Primed
variable {k : ℕ} (h : Primed c Y Δ k s)
include h

lemma active (i : Hy ℤ) : Active s (Y.focus i) c (Δ i) :=
  (h.tested i).active (h.nominal i)

lemma below (i : Hy ℤ) : Active (s-1) (Y.focus i) c (Δ i) :=
  (h.tested i).below (h.nominal i)

lemma eqTiles [ParaAPI] (hx : Ev ((tilesH s).mem (feed c.w x))) :
    Ev (∀ i, warp c Y Δ (tiles c Y Δ x) i =
      realPart (feed c.w x i - leftover c Y Δ x i)) := by
  refine ev_forall.mpr fun i => ?_
  simp only [warp_apply]
  apply tiles_eq (h.nominal i) (h.tested i)
  exact hx.mono fun ⟨_, ha⟩ => (tilesH_ball.mp ha i).fits

lemma bounds [ParaAPI] (hx : GBound R (tilesH s) (feed c.w x) r) :
    GBound R (tilesH (s+1)) (tiles c Y Δ x) r ∧
    GBound R (tilesH s) (warp c Y Δ (tiles c Y Δ x)) r := by
  obtain ⟨g, e⟩ := tiles_bounds h.active hx
  refine ⟨g, g_tiles.mpr fun i => ?_⟩
  exact (g_realPart ((g_tiles.mp hx i).sub (g_tiles.mp e i))).congr
    ((h.eqTiles hx.mem).mono fun h => (h i).symm)

lemma sew [ParaAPI] {f : Hy Force} (hs : 4 ≤ s)
    (hd : Ev (Good Y.surface.g ∧ IsCd 2 Y.surface.b))
    (hm : ∀ i : Hy ℤ, DPrice ((Y.focus i).diff c) 8 1)
    (hx : Ev ((tilesH s).mem (feed c.w (poured P f))))
    (he : Ev (lay (ret c.w) (feed c.w (poured P f)) = poured P f)) :
    Ev (Sew P c Y f (tiles c Y Δ (poured P f)) (leftover c Y Δ (poured P f))
      (tweak Δ (tiles c Y Δ (poured P f)))) := by
  have hr : Ev (∀ i, ((Y.focus i).diff c).Regular) :=
    ev_forall.mpr fun i => (hm i).regular (by norm_num)
  have hc : Ev (∀ i, Cropped c.w (tiles c Y Δ (poured P f) i)) :=
    ev_forall.mpr fun i => tiles_cropped (by linarith) (h.active i)
      (hx.mono fun ⟨_, a⟩ => (tilesH_ball.mp a i).fits)
  obtain ⟨r, hb⟩ := ev_exists.mp hx
  have hz := (tiles_bounds h.active (R := Budget.base.Bound) (r := r)
    (x := poured P f) ⟨r, hb, .refl _⟩).1.mem
  filter_upwards [hd, hr, hc, hz, h.eqTiles hx, he] with _ hd hr hc hz hw he
  refine sew_of ⟨hd.1, hd.2, hr, fun i => (hc i).wide, fun i => ?_⟩ (fun i => ?_) he
  · obtain ⟨_, hz⟩ := hz
    exact (tilesH_ball.mp hz i).fits.wmono (vsob_mono (by linarith))
  · rw [← warp_apply, hw]

lemma lip [ParaAPI] {Y' : Hy SceneCard} {Δ' : Hy (ℤ → Change)} {t : Hy ℝ}
    (h' : Primed c Y' Δ' k s)
    (hx : feed c.w x ≲g[tilesH (s+1)] r)
    (hΔ : Ev (∀ i, Small s t (Δ i - Δ' i)))
    (hs : ∀ (l : Hy Step), Long t l → ∀ i : Hy ℤ,
      SqNominal (edge l) (flipCube (Y.focus i) (Y'.focus i)) c) :
    tiles c Y Δ x - tiles c Y' Δ' x ≲g[tilesH (s+1)] (t*r) ∧
    warp c Y Δ (tiles c Y Δ x) - warp c Y' Δ' (tiles c Y' Δ' x)
      ≲g[tilesH s] (t*r) ∧
    leftover c Y Δ x - leftover c Y' Δ' x ≲g[tilesH s] (t*r) := by
  have diff (i : Hy ℤ) := (h.tested i).lip (h'.tested i) (h.nominal i)
    (h'.nominal i) (hΔ.mono fun h => h i) (fun l hl => hs l hl i)
  have hm : Ev ((tilesH s).mem (feed c.w x)) :=
    hx.mem.mono fun ⟨_, a⟩ => ⟨_, tilesH_ball.mpr fun i =>
      (tilesH_ball.mp a i).wmono (vsob_mono (by linarith))⟩
  simp only [g_tiles, Pi.sub_apply]
  have e (i : Hy ℤ) : OBall ℬ (vsob s)
      (leftover c Y Δ x i - leftover c Y' Δ' x i) (t*r) := by
    simp only [leftover_apply, ← LinearMap.sub_apply]
    exact (diff i).2.ap (g_tiles.mp hx i)
  refine ⟨fun i => ?_, fun i => ?_, e⟩
  · simp only [tiles_apply, ← map_sub, ← LinearMap.sub_apply]
    exact g_realPart ((diff i).1.ap (g_tiles.mp hx i))
  · refine (g_realPart (e i)).neg.congr ?_
    filter_upwards [h.eqTiles hm, h'.eqTiles hm] with _ a b
    rw [a, b]
    simp only [map_sub]
    abel

end Primed
end tiles

lemma tiles_box {q : Hy SqBox} {n : ℕ} {Y : Hy (Cu SceneCard)}
    {x : Hy (Cu Tensor)} {r : Hy ℝ}
    (hd : Ev (q.dim ≤ n))
    (hm : ∀ i : Hy ℤ, SqNominal q (Y.focus i) c)
    (hv : ∀ v : Hy (Finset ℕ), Ev (v ⊆ q.axes) →
      ∀ i : Hy ℤ, Nominal ((vertex v Y).focus i) c)
    (hx : feed c.w x ≲g[(tilesH (s+n)).box q] r) :
    tiles c Y 0 x ≲g[(tilesH (s+1)).box q] r := by
  unfold tilesH at hx ⊢
  rw [gbound_box_pi_iff (.of_forall fun _ => wg_valid _)] at hx ⊢
  intro i
  have b := ((hm i).endpoints (s := s) hd (.zero hd)
    (fun v he _ _ => (hv v he i).active)).1.apply (hx i)
  simp only [tiles_apply]
  exact b.box_map (wg_valid _).evValid realPart (fun _ => g_realPart)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
