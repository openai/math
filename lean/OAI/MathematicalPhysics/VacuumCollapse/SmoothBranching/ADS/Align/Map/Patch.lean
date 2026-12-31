module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Calculus for the annular estimates

A layer over `AllJetAt` for jets in scaled coordinates with a scale
`L` specified at a point. Derivative loss by a factor `1/L`; to compose,
the inner map should have its positive-order jets bounded by the scale
used at the target. Here we compare variations on the actual radial
scale, even at points where a larger scale might have worked.

* `Patch`: the estimate. Basic calculus, chords and comparisons.
* `PatchMap`: changes of variables regular on this scale. Pullback estimates.
* `Nearby` and `Soft`: small changes relative to radius.
* `Faint`: cost tending to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra Filter Set
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Scaled patch estimate for `f`: jets at `x`, in coordinates of size `L`. -/
def Patch (b : Budget) (x : Hy E) (L A : Hy ℝ) (f : Hy (E → F)) : Prop :=
  AllJetAt b A (fun z => f (x + L • z)) 0

namespace Patch
open scoped FilterAll

variable {b c : Budget} {A B L D : Hy ℝ} {x : Hy E} {f g : Hy (E → F)}

theorem zoom (hf : Patch b x L A f) :
    AllJetAt b A (fun z => f (x + L • z)) 0 := hf

theorem mono (hf : Patch b x L A f) (h : A ≲[b] B) :
    Patch b x L B f :=
  hf.zoom.mono h

theorem relax (hf : Patch b x L A f) (h : b ≤ c) :
    Patch c x L A f :=
  hf.zoom.mono_budget h

theorem val (hf : Patch b x L A f) : ‖f x‖ ≲[b] A := by
  simpa only [smul_zero, add_zero] using hf.zoom.val

theorem congr (hf : Patch b x L A f) (he : Ev (g =ᶠ[𝓝 x] f)) :
    Patch b x L A g := by
  refine hf.zoom.congr ?_
  filter_upwards [he] with i hi
  have h : Tendsto (fun z : E => x + L • z) (𝓝 0) (𝓝 x) := by
    simpa only [smul_zero, add_zero] using
      (show Continuous (fun z : E => x + L • z) from
        continuous_const.add (continuous_const.smul continuous_id')).tendsto (0 : E)
  exact h.eventually hi

theorem eq (hf : Patch b x L A f) (he : Ev (∀ z, g z = f z)) :
    Patch b x L A g :=
  hf.congr (he.mono fun h => Eventually.of_forall h)

theorem at_point (hf : Patch b x L A f) {y : Hy E} (he : Ev (x = y)) :
    Patch b y L A f :=
  hf.zoom.congr (filter_all _ => by rw [¡he])

theorem const {v : Hy F} (hv : ‖v‖ ≲[b] A) :
    Patch b x L A (fun _ => v) :=
  AllJetAt.const hv

theorem fixed (v : F) : Patch b x L 1 (fun _ => v) :=
  .const (.const _)

theorem add (hf : Patch b x L A f) (hg : Patch b x L A g) :
    Patch b x L A (f + g) :=
  hf.zoom.add hg.zoom

theorem sub (hf : Patch b x L A f) (hg : Patch b x L A g) :
    Patch b x L A (f - g) :=
  hf.zoom.sub hg.zoom

theorem neg (hf : Patch b x L A f) : Patch b x L A (-f) := hf.zoom.neg

theorem centered (hf : Patch b x L A f) :
    Patch b x L A (fun y => f y - f x) :=
  hf.sub (.const hf.val)

theorem map (a : F →L[ℝ] G) (hf : Patch b x L A f) :
    Patch b x L A (fun y => a (f y)) :=
  hf.zoom.map a

theorem prod {g : Hy (E → G)} (hf : Patch b x L A f) (hg : Patch b x L A g) :
    Patch b x L A (fun y => (f y, g y)) :=
  hf.zoom.prodMk hg.zoom

theorem smul {k : Hy (E → ℝ)} (hk : Patch b x L A k) (hf : Patch b x L B f) :
    Patch b x L (A * B) (fun y => k y • f y) :=
  hk.zoom.smul hf.zoom

theorem mul {u v : Hy (E → ℝ)} (hu : Patch b x L A u) (hv : Patch b x L B v) :
    Patch b x L (A * B) (u * v) :=
  hu.zoom.mul hv.zoom

theorem scale (a : Hy ℝ) (hf : Patch b x L A f) :
    Patch b x L (a * A) (fun y => a • f y) :=
  hf.zoom.const_smul (.refl _)

theorem bilinear (a : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Patch b x L A f) (hg : Patch b x L B g) :
    Patch b x L (A * B) (fun y => a (f y) (g y)) :=
  hf.zoom.bilinear a hg.zoom

/-! ## Composition -/

theorem offset : Patch b x L L (fun y => y - x) := by
  have h : AllJetAt b 1 (fun z : E => z) 0 := .id (.const _)
  unfold Patch
  simpa only [add_sub_cancel_left, mul_one] using h.const_smul (c := L) (.refl _)

protected theorem id (hx : ‖x‖ ≲[b] A) (hL : L ≲[b] A) :
    Patch b x L A (fun y => y) :=
  ((offset.mono hL).add (.const hx)).eq
    (.of_forall fun y => (sub_add_cancel y x).symm)

theorem post_centered (f : Hy (E → F))
    (hf : Patch b x L 1 (fun y => f y - f x))
    {g : Hy (F → G)} (hg : AllJetAt b A g (f x)) :
    Patch b x L A (g ∘ f) := by
  unfold Patch
  refine AllJetAt.comp_centered (f := fun z => f (x + L • z))
    (g := g) ?_ ?_
  · simpa only [smul_zero, add_zero] using hg
  · simpa only [smul_zero, add_zero] using hf.zoom

theorem post (hf : Patch b x L 1 f)
    {g : Hy (F → G)} (hg : AllJetAt b A g (f x)) :
    Patch b x L A (g ∘ f) :=
  post_centered f hf.centered hg

theorem of_jet (hf : AllJetAt b A f x) (hL : L ≲[b] 1) :
    Patch b x L A f :=
  post_centered (fun y => y) (offset.mono hL) hf

theorem comp_centered (f : Hy (E → F))
    (hf : Patch b x L D (fun y => f y - f x))
    {g : Hy (F → G)} (hg : Patch b (f x) D A g)
    (hD : Ev (D ≠ 0)) :
    Patch b x L A (g ∘ f) := by
  have h := (hf.scale D⁻¹).mono (B := 1) (by ugrow [hD])
  refine (h.post (g := fun z => g (f x + D • z)) ?_).eq ?_
  · simpa only [sub_self, smul_zero] using hg.zoom
  · exact hD.mono fun hd y => by simp only [Function.comp_apply, smul_inv_smul₀ hd,
      add_sub_cancel]

theorem rescale (hf : Patch b x L A f) (hL : Ev (L ≠ 0)) (hD : D ≲[b] L) :
    Patch b x D A f :=
  comp_centered (fun y => y) (offset.mono hD) hf hL

theorem one_jet (hf : Patch b x 1 A f) :
    AllJetAt b A f x := by
  have h : AllJetAt b A (fun y => f (x + y)) (-x + x) := by
    simpa only [one_smul, neg_add_cancel] using hf.zoom
  simpa only [← add_assoc, add_neg_cancel, zero_add] using h.comp_add_left (-x)

theorem jet (hf : Patch b x L A f) (hL : 1 ≲[b] L) :
    AllJetAt b A f x :=
  (hf.rescale (by ugrow [hL]) hL).one_jet

protected theorem fderiv (hf : Patch b x L A f) (hL : Ev (L ≠ 0)) :
    Patch b x L (A / L) (fderiv ℝ f) := by
  refine ((hf.zoom.fderiv.const_smul (c := L⁻¹) (.refl _)).mono (B := A / L)
    (by ugrow [])).congr ?_
  filter_upwards [hL] with i h
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [fderiv_comp_smul (f := fun y => f (x + y)) L, fderiv_comp_add_left,
    inv_smul_smul₀ h]

theorem cd (hf : Patch b x L A f) (hL : Ev (L ≠ 0)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f x) := by
  filter_upwards [(hf.zoom n).cd, hL] with i h hl
  let a (z : E) := L⁻¹ • (z - x)
  have ha : ContDiffAt ℝ n a x :=
    contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const)
  rw [show (0 : E) = a x by simp [a]] at h
  refine (h.comp _ ha).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, a, smul_inv_smul₀ hl, add_sub_cancel]

/-! ## Comparing compositions -/

variable {k : Hy (F → G)}

theorem post_sub [CompleteSpace G] (hd : Patch b x L A (f - g))
    (hf : Patch b x L 1 (fun y => f y - f x))
    (hg : Patch b x L 1 (fun y => g y - g x))
    (hk : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt b B k z) :
    Patch b x L (B * A) ((k ∘ f) - (k ∘ g)) := by
  unfold Patch
  refine AllJetAt.comp_sub_centered (h := k)
    (f := fun y => f (x + L • y)) (g := fun y => g (x + L • y)) hd.zoom ?_ ?_ ?_
  · simpa only [smul_zero, add_zero] using hf.zoom
  · simpa only [smul_zero, add_zero] using hg.zoom
  · simpa only [smul_zero, add_zero] using hk

private theorem scaled_osc (f : Hy (E → F))
    (hf : Patch b x L D (fun y => f y - f x)) :
    Patch b x L 1 (fun y => D⁻¹ • f y - D⁻¹ • f x) :=
  ((hf.scale D⁻¹).mono (B := 1) (by ugrow [])).eq
    (.of_forall fun _ => (smul_sub ..).symm)

private theorem dilate_post {z : Hy F}
    (hk : Patch b (D • z) D B k) :
    AllJetAt b B (fun y => k (D • y)) z := by
  apply Patch.one_jet
  refine hk.zoom.congr (Eventually.of_forall fun _ => Eventually.of_forall fun y => ?_)
  simp only [one_smul, smul_add]

theorem comp_sub [CompleteSpace G] (hd : Patch b x L A (f - g))
    (hf : Patch b x L D (fun y => f y - f x))
    (hg : Patch b x L D (fun y => g y - g x))
    (hk : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → Patch b z D B k)
    (hD : Ev (D ≠ 0)) :
    Patch b x L (B * (D⁻¹ * A)) ((k ∘ f) - (k ∘ g)) := by
  refine (Patch.post_sub (f := fun y => D⁻¹ • f y) (g := fun y => D⁻¹ • g y)
    (k := fun y => k (D • y)) ?_ (scaled_osc f hf) (scaled_osc g hg) ?_).eq ?_
  · exact (hd.scale D⁻¹).eq (.of_forall fun _ => (smul_sub ..).symm)
  · intro z hz
    refine dilate_post (hk _ ?_)
    filter_upwards [hD, hz] with i h he
    obtain ⟨u,v,hu,hv,he,e⟩ := he
    exact ⟨u,v,hu,hv,he,by
      rw [← e, smul_add, smul_comm D u, smul_comm D v,
        smul_inv_smul₀ h, smul_inv_smul₀ h]⟩
  · exact hD.mono fun h y => by simp only [Pi.sub_apply, Function.comp_apply, smul_inv_smul₀ h]

theorem clm {u : Hy (E → (F →L[ℝ] G))} (hu : Patch b x L A u)
    (hf : Patch b x L B f) : Patch b x L (A * B) (fun z => u z (f z)) :=
  hu.zoom.clm_apply hf.zoom

theorem zero : Patch b x L A (fun _ => (0 : F)) := AllJetAt.zero

/-! ## Improvement from vanishing -/

section
variable [CompleteSpace F]

theorem centered_at (y : Hy E)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b A f z)
    (hL : L ≲[b] 1) (hx : ‖x - y‖ ≲[b] L) :
    Patch b x L (A * L) (fun z => f z - f y) := by
  refine post_sub (f := fun z => z) (g := fun _ => y) (k := f) ?_ (offset.mono hL) ?_ hf
  · exact (offset.add (.const hx)).eq (.of_forall fun z => (sub_add_sub_cancel z x y).symm)
  · simp only [sub_self]
    exact .zero

theorem centered_of_jet (hf : AllJetAt b A f x) (hL : L ≲[b] 1) :
    Patch b x L (A * L) (fun z => f z - f x) := by
  refine centered_at x (fun _ hz => hf.congr_point ?_) hL ?_
  · simpa only [segment_same, mem_singleton_iff, eq_comm] using hz
  · simp only [sub_self, norm_zero]
    exact .zero

/-- A second-order estimate. Here we assume global jet control,
as appropriate for a function already cut off. -/
theorem second (hf : ∀ z : Hy E, AllJetAt b A f z)
    (h0 : Ev (f 0 = 0)) (hd : ‖fderiv ℝ f 0‖ ≲[b] B) (h : A * L ≲[b] B)
    (hx : ‖x‖ ≲[b] L) (hL : L ≲[b] 1) :
    Patch b x L (B * L) f := by
  let u : Hy (E → (E →L[ℝ] F)) := fun z => chord f (z, 0)
  have hu (z : Hy E) : AllJetAt b A u z := by
    refine AllJetAt.comp_centered (f := fun w => (w, (0 : E))) (g := chord f)
      (.chord (fun _ _ => hf _)) ?_
    suffices hh : AllJetAt b 1 (fun w => (w - z, (0 : E))) z by
      simpa only [Prod.mk_sub_mk, sub_self]
    exact (one_jet (x := z) offset).prodMk .zero
  have hv : Patch b x L B u := by
    have hc := (centered_at (x := x) 0 (fun z _ => hu z) hL
      (by simpa only [sub_zero] using hx)).mono h
    refine (hc.add (.const hd)).eq (.of_forall fun z => ?_)
    simp only [Pi.add_apply, u, chord_diag, sub_add_cancel]
  refine (hv.clm (.id hx (.refl _))).eq ?_
  have hcd : Ev (∀ z, ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => by simpa only [Nat.cast_one] using (hf z 1).cd
  exact filter_all _ => fun z => by
    simpa only [¡h0, sub_zero] using (chord_apply_sub (x := z) (y := 0) (fun _ _ => (¡hcd) _)).symm

end

/-! ## More operations -/

theorem post_near (hf : Patch b x L 1 f) {g : F → G} {y : F}
    (hg : ContDiffAt ℝ ∞ g y) (hy : Near (𝓝 y) (f x)) :
    Patch b x L 1 (g ∘ f) :=
  hf.post (.of_near hg hy)

theorem pow {u : Hy (E → ℝ)} (hu : Patch b x L A u) (n : ℕ) :
    Patch b x L (A ^ n) (fun z => u z ^ n) :=
  (hu.zoom.jAt.pow n).jet

theorem inv {u : Hy (E → ℝ)} (hu : Patch b x L A u)
    (ha : Ev (A ≠ 0)) (h : A ≲[b] u x) :
    Patch b x L A⁻¹ (fun z => (u z)⁻¹) := by
  refine (hu.zoom.jAt.inv ?_ ?_).jet <;>
    simp only [smul_zero, add_zero, Real.norm_eq_abs] <;>
    ugrow [ha, h]

theorem div {u v : Hy (E → ℝ)} (hu : Patch b x L A u) (hv : Patch b x L B v)
    (hb : Ev (B ≠ 0)) (h : B ≲[b] v x) :
    Patch b x L (A / B) (fun z => u z / v z) := by
  simp only [div_eq_mul_inv]
  exact hu.mul (hv.inv hb h)

theorem const_real (a : Hy ℝ) : Patch b x L a (fun _ => a) :=
  .const (by ugrow [])

theorem weaken (b : Budget) (hf : Patch .base x L A f) : Patch b x L A f :=
  hf.relax (Budget.base_le b)

end Patch

/-! ## Regular changes of variables -/

/-- Regular on scale `L` (oscillation jets on that scale cost `L`).
The value `f x` can be arbitrary. -/
structure PatchMap (x : Hy E) (L : Hy ℝ) (f : Hy (E → F)) : Prop where
  nz : Ev (L ≠ 0)
  finite : L ≲ 1
  centered : Patch .base x L L (fun z => f z - f x)

namespace PatchMap

variable {b : Budget} {x : Hy E} {L A : Hy ℝ} {f : Hy (E → F)}

theorem transport (hf : PatchMap x L f) {g : Hy (F → G)}
    (hg : Patch b (f x) L A g) :
    Patch b x L A (g ∘ f) :=
  .comp_centered f (hf.centered.weaken b) hg hf.nz

protected theorem id (h : Ev (L ≠ 0)) (hL : L ≲ 1) :
    PatchMap x L (fun z => z) :=
  ⟨h, hL, .offset⟩

theorem of_shift {g : Hy (E → E)} (h : Ev (L ≠ 0)) (hL : L ≲ 1)
    (hg : Patch .base x L L (g - id)) :
    PatchMap x L g := by
  refine ⟨h, hL, (hg.centered.add .offset).eq ?_⟩
  exact .of_forall fun z => by
    simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    abel

theorem near_diff (hf : PatchMap x L f) :
    Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) := by
  filter_upwards [hf.centered.cd hf.nz 1] with i h
  rw [Nat.cast_one] at h
  filter_upwards [h.eventually (by simp)] with y hy
  simpa only [sub_add_cancel] using
    (hy.differentiableAt one_ne_zero).add_const (f x)

protected theorem fderiv (hf : PatchMap x L f) :
    Patch .base x L 1 (fderiv ℝ f) := by
  refine ((hf.centered.fderiv hf.nz).mono (B := 1) (by ugrow [])).eq ?_
  exact .of_forall fun _ => (fderiv_sub_const _).symm

theorem fderiv_diff (hf : PatchMap x L f) {g : Hy (E → F)}
    (hg : PatchMap x L g) (hd : Patch b x L A (f - g)) :
    Patch b x L (A / L) (fderiv ℝ f - fderiv ℝ g) := by
  refine (hd.fderiv hf.nz).congr ?_
  filter_upwards [hf.near_diff, hg.near_diff] with i h k
  filter_upwards [h, k] with z hz kz
  exact (fderiv_sub hz kz).symm

end PatchMap

/-! ## Matrix calculus -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

variable {n : ℕ} {b : Budget} {L A B D : Hy ℝ}

namespace Patch

variable {x : Hy E} {u v : Hy (E → Mat n n)}

theorem transpose (h : Patch b x L A u) : Patch b x L A (fun z => (u z)ᵀ) :=
  h.map transposeL

theorem matmul (hu : Patch b x L A u) (hv : Patch b x L B v) :
    Patch b x L (A * B) (fun z => u z * v z) :=
  hu.bilinear matrixMulB hv

theorem vecMulVec {f g : Hy (E → V n)} (hf : Patch b x L A f) (hg : Patch b x L B g) :
    Patch b x L (A * B) (fun z => Matrix.vecMulVec (f z) (g z)) := by
  let L' : V n →ₗ[ℝ] V n →ₗ[ℝ] Mat n n :=
    LinearMap.mk₂ ℝ Matrix.vecMulVec Matrix.add_vecMulVec Matrix.smul_vecMulVec
      Matrix.vecMulVec_add Matrix.vecMulVec_smul
  exact hf.bilinear (isBoundedBilinearMap_of_linear L').toContinuousLinearMap hg

protected theorem pull (hu : Patch b x L A u) (hv : Patch b x L 1 v) :
    Patch b x L A (fun z => pull (u z) (v z)) := by
  exact ((hv.transpose.matmul hu).matmul hv).mono (by ugrow [])

theorem pull_sub_right {w : Hy (E → Mat n n)}
    (hu : Patch b x L A u)
    (hv : Patch b x L 1 v) (hw : Patch b x L 1 w)
    (hd : Patch b x L D (v - w)) :
    Patch b x L (A * D) (fun z => pull (u z) (v z) - pull (u z) (w z)) := by
  have h₁ := (hd.transpose.matmul hu).matmul hv
  have h₂ := (hw.transpose.matmul hu).matmul hd
  refine ((h₁.mono (B := A * D) (by ugrow [])).add (h₂.mono (by ugrow []))).eq ?_
  exact .of_forall fun z => by
    rw [Pi.add_apply, Pi.sub_apply, Matrix.transpose_sub, sub_mul, sub_mul, mul_sub,
      sub_add_sub_cancel]
    rfl

theorem swap {f g : Hy (E → F)} (h : Patch b x L A (f - g)) :
    Patch b x L A (g - f) := by
  simpa only [neg_sub] using h.neg

theorem trans {f g h : Hy (E → F)} (h₁ : Patch b x L A (f - g)) (h₂ : Patch b x L A (g - h)) :
    Patch b x L A (f - h) := by
  simpa only [sub_add_sub_cancel] using h₁.add h₂

theorem of_sub {f g : Hy (E → F)} (hd : Patch b x L A (f - g)) (hg : Patch b x L A g) :
    Patch b x L A f := by
  simpa only [sub_add_cancel] using hd.add hg

theorem pull_diff {u' v' : Hy (E → Mat n n)}
    (hu : Patch b x L A u') (huu : Patch b x L B (u - u'))
    (hv : Patch b x L 1 v) (hv' : Patch b x L 1 v')
    (hvv : Patch b x L D (v - v')) (hd : A * D ≲[b] B) :
    Patch b x L B ((fun z => pull (u z) (v z)) - fun z => pull (u' z) (v' z)) := by
  refine trans (g := fun z => pull (u' z) (v z)) ?_ ((hu.pull_sub_right hv hv' hvv).mono hd)
  exact (huu.pull hv).eq (.of_forall fun z => (sub_pull ..).symm)

theorem pull_sub (hu : Patch b x L A u)
    (hv : Patch b x L 1 v) (hd : Patch b x L D (v - 1)) :
    Patch b x L (A * D) ((fun z => pull (u z) (v z)) - u) := by
  refine (hu.pull_sub_right hv (.fixed 1) hd).eq (.of_forall fun z => ?_)
  rw [pull_one]
  rfl

end Patch

namespace PatchMap

variable {x : Hy (V n)} {f g : Hy (V n → V n)} {u : Hy (V n → Mat n n)}

private theorem fderiv_to_mat {a : Hy (V n → Mat n n)}
    (ha : Patch b x L A (fun z => matCL n n (a z))) :
    Patch b x L A a :=
  (ha.map (matCL n n).symm.toContinuousLinearMap).eq
    (.of_forall fun _ => ((matCL n n).symm_apply_apply _).symm)

theorem jac (hf : PatchMap x L f) :
    Patch .base x L 1 (jacmat f) := by
  apply fderiv_to_mat
  simp only [matCL_jacmat]
  exact hf.fderiv

theorem jac_diff (hf : PatchMap x L f) (hg : PatchMap x L g)
    (hd : Patch b x L A (f - g)) :
    Patch b x L (A / L) (jacmat f - jacmat g) := by
  apply fderiv_to_mat
  simp only [Pi.sub_apply, map_sub, matCL_jacmat]
  exact hf.fderiv_diff hg hd

theorem jac_sub (hf : PatchMap x L f) (hd : Patch b x L A (f - id)) :
    Patch b x L (A / L) (jacmat f - 1) := by
  refine (hf.jac_diff (g := id) (.id hf.nz hf.finite) hd).eq (.of_forall fun z => ?_)
  simp only [Pi.sub_apply, Pi.one_apply, jacmat_id]

theorem pullback (hf : PatchMap x L f)
    (hu : Patch b (f x) L A u) :
    Patch b x L A (Coord.pullback f u) :=
  (hf.transport hu).pull (hf.jac.weaken b)

theorem pullback_diff (hf : PatchMap x L f) (hg : PatchMap x L g)
    (hd : Patch b x L D (f - g))
    (hu : ∀ z : Hy (V n), Ev (z ∈ segment ℝ (f x) (g x)) → Patch b z L A u) :
    Patch b x L (A * (D / L)) (Coord.pullback f u - Coord.pullback g u) := by
  refine (hg.transport (hu _ (.of_forall (right_mem_segment ..)))).pull_diff ?_
    (hf.jac.weaken b) (hg.jac.weaken b) (hf.jac_diff hg hd) (.refl _)
  exact (hd.comp_sub (hf.centered.weaken b) (hg.centered.weaken b) hu hf.nz).mono
    (by ugrow [])

theorem pullback_sub (hf : PatchMap x L f)
    (hd : Patch b x L D (f - id))
    (hu : ∀ z : Hy (V n), Ev (z ∈ segment ℝ (f x) x) → Patch b z L A u) :
    Patch b x L (A * (D / L)) (Coord.pullback f u - u) := by
  refine (hf.pullback_diff (g := id) (.id hf.nz hf.finite) hd hu).eq (.of_forall fun z => ?_)
  simp only [Pi.sub_apply, Coord.pullback, id_eq, jacmat_id, pull_one]

end PatchMap

/-! ## Compactness helpers -/

section
omit [NormedSpace ℝ E]
variable {x y : Hy E} {z : E}

theorem near_tiny (h : ‖x - z‖ ≺ 1) : Near (𝓝 z) x := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  simp only [dist_eq_norm]
  change Ev (‖x - z‖ < ε)
  ugrow [h, he]

theorem near_zero (h : ‖x‖ ≺ 1) : Near (𝓝 0) x :=
  near_tiny (by simpa only [sub_zero] using h)

theorem near_also (hx : Near (𝓝 z) x) (hd : ‖y - x‖ ≺ 1) : Near (𝓝 z) y := by
  simpa only [sub_add_cancel, zero_add] using (near_zero hd).add hx

theorem exists_near [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ z, Near (𝓝 z) x := by
  obtain ⟨C, _, h⟩ := hx
  exact exists_near_of_norm_le (C := C)
    (by simpa only [abs_norm, abs_one, mul_one] using h)

theorem exists_near_real {a : Hy ℝ} (h : a ≲ 1) : ∃ z, Near (𝓝 z) a :=
  exists_near (by ugrow [h])

end

theorem lower_of_near {a : Hy ℝ} {z : ℝ} (ha : Near (𝓝 z) a) (hz : 0 < z) : 1 ≲ a := by
  have h : Ev (z / 2 < a) := ha.ev (lt_mem_nhds (half_lt_self hz))
  ugrow [hz, h]

theorem Patch.val₀ {x : Hy E} {f : Hy (E → F)}
    (hf : Patch .base x L A f) : ‖f x‖ ≲ A :=
  Budget.bound_base.mp hf.val

theorem Patch.post_smooth [ProperSpace F] {x : Hy E} {f : Hy (E → F)} {g : F → G}
    (hf : Patch .base x L 1 f) (hg : ContDiff ℝ ∞ g) :
    Patch .base x L 1 (g ∘ f) := by
  obtain ⟨_, h⟩ := exists_near hf.val₀
  exact hf.post_near hg.contDiffAt h

/-! ## Radial estimates -/

abbrev χ (p : V 4) : ℝ := rad (sp p)

theorem continuous_chi : Continuous χ := continuous_rad.comp continuous_sp

theorem smooth_chi {p : V 4} (h : 0 < χ p) : ContDiffAt ℝ ∞ χ p :=
  (contDiffAt_rad (rad_pos_iff.mp h)).comp p contDiff_sp.contDiffAt

variable {x y z w : Hy (V 4)}

theorem chi_nonneg (x : Hy (V 4)) : Ev (0 ≤ χ x) :=
  .of_forall (rad_nonneg _)

theorem sp_bound (x : Hy (V 4)) : ‖sp x‖ ≲ χ x := by
  ugrow [show Ev (‖sp x‖ ≤ χ x) from .of_forall (norm_le_rad _)]

theorem chi_bound (x : Hy (V 4)) : χ x ≲ ‖x‖ := by
  have h : Ev (χ x ≤ Real.sqrt (Nat.cast 3) * ‖sp x‖) := .of_forall (rad_le (sp x))
  have g : Ev (‖sp x‖ ≤ ‖x‖) := .of_forall (norm_sp_le x)
  ugrow [h, g, chi_nonneg x]

theorem time_bound (x : Hy (V 4)) : x 0 ≲ ‖x‖ := by
  ugrow [show Ev (‖x 0‖ ≤ ‖x‖) from .of_forall (norm_le_pi_norm x 0)]

theorem point_bound (hc : χ x ≲[b] A) (ht : x 0 ≲[b] A) : ‖x‖ ≲[b] A := by
  have h : Ev (‖x‖ = ‖x 0‖ ∨ ‖x‖ = ‖sp x‖) := .of_forall (by
    intro i
    have e : ‖x‖ = max ‖x 0‖ ‖sp x‖ := by rw [← norm_tx, tx_sp]
    rw [e]
    exact max_choice ..)
  rw [ev_or] at h
  ugrow [h, hc, ht, sp_bound x]

theorem point_bound₀ (hc : χ x ≲ A) (ht : x 0 ≲ A) : ‖x‖ ≲ A :=
  Budget.bound_base.mp (point_bound (Budget.base.of_bound hc) (Budget.base.of_bound ht))

theorem chi_diff (x y : Hy (V 4)) : χ x - χ y ≲ ‖x - y‖ := by
  have h : Ev (|χ x - χ y| ≤ χ (x - y)) :=
    .of_forall (abs_rad_sub_rad_le (sp x) (sp y))
  ugrow [h, chi_bound (x - y)]

theorem time_diff (x y : Hy (V 4)) : x 0 - y 0 ≲ ‖x - y‖ :=
  time_bound (x - y)

namespace Patch
open Ultra.Extensions

protected theorem tx {x : Hy E} {t : Hy (E → ℝ)} {f : Hy (E → V 3)}
    (ht : Patch b x L A t) (hf : Patch b x L A f) :
    Patch b x L A (fun z => tx (t z) (f z)) :=
  (ht.prod hf).map (txCLE 3).toContinuousLinearMap

theorem space (hc : χ x ≲ A) (hL : L ≲ A) :
    Patch .base x L A sp := by
  have h : Patch .base x L A (fun p => p - x) := .mono .offset (Budget.base.of_bound hL)
  have hh := (h.map (spCLM 3)).add (.const (v := sp x) (by ugrow [sp_bound x, hc]))
  exact hh.eq (.of_forall fun p => (sub_add_cancel (sp p) (sp x)).symm)

theorem time (ht : x 0 ≲ A) (hL : L ≲ A) :
    Patch .base x L A (fun p => p 0) := by
  have h : Patch .base x L A (fun p => p - x) := .mono .offset (Budget.base.of_bound hL)
  have hh := (h.map (ContinuousLinearMap.proj 0)).add (.const (v := x 0) (by ugrow [ht]))
  exact hh.eq (.of_forall fun p => (sub_add_cancel (p 0) (x 0)).symm)

theorem chi (hx : Ev (0 < χ x)) : Patch .base x (χ x) (χ x) χ := by
  have hs := space (x := x) (.refl _) (.refl _)
  have hu := (hs.scale (χ x)⁻¹).mono (B := 1) (by ugrow [])
  have hc : Ev (rad ((χ x)⁻¹ • sp x) = 1) :=
    hx.mono fun h => rad_dir (rad_pos_iff.mp h)
  obtain ⟨w, hw, hn⟩ := (isCompact_rad_eq 1).exists_near hc
  have hp : 0 < rad w := lt_of_lt_of_eq zero_lt_one (Eq.symm hw)
  have hr := hu.post_near (contDiffAt_rad (rad_pos_iff.mp hp)) hn
  refine ((hr.scale (χ x)).mono (B := χ x) (by ugrow [])).eq ?_
  exact hx.mono fun h z => by
    rw [Function.comp_apply, rad_smul, abs_of_pos (inv_pos.mpr h), smul_eq_mul,
      mul_inv_cancel_left₀ h.ne']

theorem angular (hx : Ev (0 < χ x)) :
    Patch .base x (χ x) 1 (fun z => dir (sp z)) :=
  (((chi hx).inv (by ugrow [hx]) (.refl _)).smul (space (.refl _) (.refl _))).mono
    (by ugrow [])

end Patch

/-! ## Displacements small relative to radius -/

structure Nearby (x y : Hy (V 4)) : Prop where
  small : ‖y - x‖ ≺ χ x

namespace Nearby

theorem pos (h : Nearby x y) : Ev (0 < χ x) := by ugrow [h.small, chi_nonneg x]

theorem nz (h : Nearby x y) : Ev (χ x ≠ 0) := by ugrow [h.small]

theorem delta (h : Nearby x y) : χ y - χ x ≺ χ x := by
  ugrow [h.small, chi_diff y x]

theorem delta_time (h : Nearby x y) : y 0 - x 0 ≺ χ x := by
  ugrow [h.small, time_diff y x]

theorem delta_abs_time (h : Nearby x y) : |y 0| - |x 0| ≺ χ x := by
  have h' : Ev (abs (|y 0| - |x 0|) ≤ |y 0 - x 0|) :=
    .of_forall (abs_abs_sub_abs_le_abs_sub ..)
  ugrow [h', h.delta_time]

theorem up (h : Nearby x y) : χ y ≲ χ x := by ugrow [h.delta]

theorem down (h : Nearby x y) : χ x ≲ χ y := by ugrow [h.delta]

theorem comp (h : Nearby x y) : χ x ≐ χ y := by ugrow [h.delta]

theorem symm (h : Nearby x y) : Nearby y x := by
  constructor
  ugrow [h.small, h.down,
    show Ev (‖x - y‖ = ‖y - x‖) from .of_forall (norm_sub_rev ..)]

theorem trans (h : Nearby x y) (k : Nearby y z) : Nearby x z := by
  constructor
  have e : Ev (‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [e, h.small, h.up, k.small]

theorem along (h : Nearby x y) (hz : Ev (z ∈ segment ℝ x y)) : Nearby x z := by
  have h' : Ev (‖z - x‖ ≤ ‖y - x‖) := hz.mono fun hz => norm_sub_le_of_mem_segment hz
  constructor
  ugrow [h', h.small]

theorem along_rev (h : Nearby x y) (hz : Ev (z ∈ segment ℝ y x)) : Nearby x z :=
  h.trans (h.symm.along hz)

theorem between (h : Nearby x y) (k : Nearby x z)
    (hw : Ev (w ∈ segment ℝ y z)) : Nearby x w :=
  h.trans ((h.symm.trans k).along hw)

/-- Standard strict inequality persists up to infinitesimal change. -/
theorem widen {u v : Hy ℝ} {a b : ℝ}
    (hd : v - u ≺ 1) (hu : Ev (u ≤ a)) (hab : a < b) : Ev (v < b) := by
  have h' : Ev (v - u < b - a) := by ugrow [hd, sub_pos.mpr hab]
  filter_upwards [hu, h'] with _ hu h'
  exact (sub_lt_sub_iff_right _).mp ((sub_le_sub_left hu _).trans_lt h')

variable {c d : ℝ}

theorem chi_lt (h : Nearby x y)
    (hx : Ev (χ x ≤ c)) (hd : c < d) : Ev (χ y < d) :=
  widen (by ugrow [h.delta, h.pos, hx]) hx hd

theorem time_lt (h : Nearby x y) (hf : χ x ≲ 1)
    (hx : Ev (|x 0| ≤ c)) (hd : c < d) : Ev (|y 0| < d) :=
  widen (by ugrow [h.delta_abs_time, hf]) hx hd

theorem slope (h : Nearby x y)
    (hx : Ev (|x 0| ≤ c * χ x)) (hd : c < d) : Ev (|y 0| < d * χ y) := by
  have h' : Ev ((|y 0| - |x 0|) - d * (χ y - χ x) < (d - c) * χ x) := by
    ugrow [h.delta_abs_time, h.delta, h.pos, sub_pos.mpr hd]
  filter_upwards [hx, h'] with i hx h'
  linarith only [hx, h']

end Nearby

theorem Patch.near_rescale (h : Nearby x y) {f : Hy (V 4 → F)}
    (hf : Patch b y (χ y) A f) : Patch b y (χ x) A f :=
  hf.rescale h.symm.nz (b.of_bound h.down)

/-! ## Soft changes of variable -/

/-- Small displacement on the radial scale (limited, nonzero),
with jets in that scale and local smoothness. -/
structure Soft (x : Hy (V 4)) (f : Hy (V 4 → V 4)) : Prop where
  finite : χ x ≲ 1
  small : ∃ D : Hy ℝ, D ≺ χ x ∧ Patch .base x (χ x) D (f - id)
  smooth : Ev (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)

namespace Soft
open SmoothBranching.Extensions

variable {f g : Hy (V 4 → V 4)}

theorem near (h : Soft x f) : Nearby x (f x) := by
  obtain ⟨D,hD,hd⟩ := h.small
  have hw : ‖f x - x‖ ≲ D := hd.val₀
  exact ⟨by ugrow [hD, hw]⟩

theorem reg (h : Soft x f) : PatchMap x (χ x) f := by
  obtain ⟨D,hD,hd⟩ := h.small
  exact .of_shift h.near.nz h.finite (hd.mono (by ugrow [hD]))

theorem jac_near (h : Soft x f) : Near (𝓝 1) (jacmat f x) := by
  obtain ⟨D,hD,hd⟩ := h.small
  have hw : ‖jacmat f x - 1‖ ≲ D / χ x := (h.reg.jac_sub hd).val₀
  exact near_tiny (by ugrow [hD, hw])

theorem det_ne (h : Soft x f) : Ev (∀ᶠ z in 𝓝 x, (jacmat f z).det ≠ 0) := by
  have hd : Ev ((jacmat f x).det ≠ 0) :=
    h.jac_near.ev (continuous_id'.matrix_det.continuousAt.eventually_ne (by simp))
  filter_upwards [h.smooth, hd] with i hc hd
  exact ((hc.self_of_nhds.jacmat (r := ∞) (by simp)).matrix_det).continuousAt.eventually_ne hd

theorem congr (h : Soft x f) (he : Ev (g =ᶠ[𝓝 x] f)) : Soft x g := by
  refine ⟨h.finite, ?_, ?_⟩
  · obtain ⟨D,hD,hd⟩ := h.small
    exact ⟨D,hD,hd.congr (he.mono fun he => he.sub .rfl)⟩
  · filter_upwards [h.smooth, he] with i hc he
    filter_upwards [hc, he.eventuallyEq_nhds] with z hc he
    exact hc.congr_of_eventuallyEq he

protected theorem id (hf : χ x ≲ 1) (hn : Ev (χ x ≠ 0)) :
    Soft x (fun z => z) := by
  refine ⟨hf, ⟨0, by ugrow [hn], ?_⟩, .of_forall (Eventually.of_forall fun _ => contDiffAt_id)⟩
  exact Patch.zero.eq (.of_forall fun z => sub_self z)

theorem transport (h : Soft x f) {k : Hy (V 4 → F)}
    (hk : Patch b (f x) (χ (f x)) A k) :
    Patch b x (χ x) A (k ∘ f) :=
  h.reg.transport (hk.near_rescale h.near)

theorem pullback (h : Soft x f) {u : Hy (V 4 → Mat 4 4)}
    (hu : Patch b (f x) (χ (f x)) A u) :
    Patch b x (χ x) A (Coord.pullback f u) :=
  h.reg.pullback (hu.near_rescale h.near)

end Soft

/-! ## Tiny jets -/

def Faint (x : Hy E) (L : Hy ℝ) (u : Hy (E → F)) : Prop :=
  ∃ D : Hy ℝ, D ≺ 1 ∧ Patch .base x L D u

theorem Patch.faint {x : Hy E} {u : Hy (E → F)}
    (hu : Patch .base x L D u) (hD : D ≺ 1) : Faint x L u :=
  ⟨D,hD,hu⟩

namespace Faint

variable {p : Hy E} {u v w : Hy (E → F)}

theorem val (hu : Faint p L u) : ‖u p‖ ≺ 1 := by
  obtain ⟨_,h,g⟩ := hu
  ugrow [h, g.val₀]

theorem congr (hu : Faint p L u) (he : Ev (v =ᶠ[𝓝 p] u)) : Faint p L v := by
  obtain ⟨_,h,g⟩ := hu
  exact ⟨_, h, g.congr he⟩

theorem eq (hu : Faint p L u) (he : Ev (∀ z, v z = u z)) : Faint p L v := by
  obtain ⟨_,h,g⟩ := hu
  exact ⟨_, h, g.eq he⟩

theorem add (hu : Faint p L u) (hv : Faint p L v) : Faint p L (u + v) := by
  obtain ⟨D,h,g⟩ := hu
  obtain ⟨D',h',g'⟩ := hv
  exact ⟨|D| + |D'|, by ugrow [h, h'], (g.mono (by ugrow [])).add (g'.mono (by ugrow []))⟩

theorem trans (huv : Faint p L (u - v)) (hvw : Faint p L (v - w)) :
    Faint p L (u - w) := by simpa only [sub_add_sub_cancel] using huv.add hvw

theorem swap (huv : Faint p L (u - v)) : Faint p L (v - u) := by
  obtain ⟨_,h,g⟩ := huv
  exact ⟨_,h,g.swap⟩

theorem smul {a : Hy (E → ℝ)} (hu : Faint p L u) (ha : Patch .base p L 1 a) :
    Faint p L (fun z => a z • u z) := by
  obtain ⟨_,h,g⟩ := hu
  exact (ha.smul g).faint (by ugrow [h])

theorem near {q : F} (hu : Faint p L (u - v)) (hv : Near (𝓝 q) (v p)) :
    Near (𝓝 q) (u p) :=
  near_also hv hu.val

theorem jet (hu : Faint p L u) (hL : 1 ≲ L) :
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A u p := by
  obtain ⟨_,h,g⟩ := hu
  exact ⟨_, h, g.jet (Budget.base.of_bound hL)⟩

theorem of_jet (hu : ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A u p) (hL : L ≲ 1) :
    Faint p L u := by
  obtain ⟨_,h,g⟩ := hu
  exact ⟨_, h, Patch.of_jet g (Budget.base.of_bound hL)⟩

end Faint

/-! ### Linear pullback formulas -/

theorem pullback_add (f : V n → V n) (u v : V n → Mat n n) :
    Coord.pullback f (u + v) = Coord.pullback f u + Coord.pullback f v :=
  funext fun _ => add_pull ..

theorem pullback_sub (f : V n → V n) (u v : V n → Mat n n) :
    Coord.pullback f (u - v) = Coord.pullback f u - Coord.pullback f v :=
  funext fun _ => sub_pull ..

theorem pullback_id (u : V n → Mat n n) : Coord.pullback id u = u := by
  funext z
  rw [Coord.pullback, id_eq, jacmat_id, pull_one]

/-- Pulling a background plus tiny error through a soft map. -/
theorem Soft.pullback_faint {f : Hy (V 4 → V 4)} {u v : Hy (V 4 → Mat 4 4)}
    (hf : Soft x f) (hu : Faint (f x) (χ (f x)) (u - v))
    (hv : ∀ z : Hy (V 4), Nearby x z → Patch .base z (χ z) 1 v) :
    Faint x (χ x) (Coord.pullback f u - v) := by
  refine Faint.trans (v := Coord.pullback f v) ?_ ?_
  · simp only [← pullback_sub]
    obtain ⟨_,h,g⟩ := hu
    exact (hf.pullback g).faint h
  · obtain ⟨D,hD,hd⟩ := hf.small
    refine (hf.reg.pullback_sub (A := 1) hd ?_).faint (by ugrow [hD])
    intro z hz
    have h := hf.near.along_rev hz
    exact (hv _ h).near_rescale h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
