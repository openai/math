module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Preparation for incoming radiation (§NP of CLK): smooth jet bounds and comparisons

All construction estimates will be pointwise in scaled chart samples. Internal
smoothness on some open neighborhood and bounds at each standard order are
bundled in `Cost`. `Close` compares two bounded families: e.g. a prepared
field against a reference. We include the corresponding smooth-profile
estimates on wave residuals. Then some consequences for vanishing jets,
and local chart changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
section

open Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {D E F G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {ι : Type}

/-- Smooth on a neighborhood (not just all finite orders at the point). -/
def Sm (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- Internal smoothness on a neighborhood and cost in all fixed jets. -/
structure Cost (w : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  sm : Ev (Sm f x)
  jet : AllJetAt .base w f x

/-- Both cost one, and the difference is controlled at a given weight. -/
structure Close (w : Hy ℝ) (f g : Hy (E → F)) (x : Hy E) : Prop where
  left : Cost 1 f x
  right : Cost 1 g x
  diff : Cost w (fun y => f y - g y) x

/-! ### Smoothness -/

namespace Sm

variable {x : E} {f g : E → F}

lemma cd (h : Sm f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

lemma cont (h : Sm f x) : ContinuousAt f x := h.cd.continuousAt

lemma diff (h : Sm f x) : DifferentiableAt ℝ f x := h.cd.differentiableAt (by simp)

lemma eventually (h : Sm f x) : ∀ᶠ y in 𝓝 x, Sm f y := eventually_eventually_nhds.mpr h

lemma congr (h : Sm f x) (he : g =ᶠ[𝓝 x] f) : Sm g x := by
  filter_upwards [h, he.eventuallyEq_nhds] with _ h he using h.congr_of_eventuallyEq he

lemma of_cd (h : ContDiff ℝ ∞ f) : Sm f x :=
  Eventually.of_forall fun _ => h.contDiffAt

lemma const {c : F} : Sm (fun _ => c) x := of_cd contDiff_const

protected lemma id : Sm (fun y => y) x := of_cd contDiff_id

lemma comp {g : F → G} (hg : Sm g (f x)) (hf : Sm f x) : Sm (fun y => g (f y)) x := by
  filter_upwards [hf.cont.eventually hg, hf] with y hg hf using hg.comp y hf

lemma then_cd {g : F → G} (hf : Sm f x) (hg : ContDiff ℝ ∞ g) :
    Sm (fun y => g (f y)) x :=
  (of_cd hg).comp hf

lemma map (L : F →L[ℝ] G) (hf : Sm f x) : Sm (fun y => L (f y)) x :=
  hf.then_cd L.contDiff

lemma prod {g : E → G} (hf : Sm f x) (hg : Sm g x) :
    Sm (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.prodMk hg

lemma add (hf : Sm f x) (hg : Sm g x) : Sm (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.add hg

lemma neg (hf : Sm f x) : Sm (fun y => -f y) x := by
  filter_upwards [hf] with _ hf using hf.neg

lemma sub (hf : Sm f x) (hg : Sm g x) : Sm (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : E → ℝ} (hf : Sm f x) (hg : Sm g x) : Sm (fun y => f y • g y) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.smul hg

lemma mul {f g : E → ℝ} (hf : Sm f x) (hg : Sm g x) : Sm (fun y => f y * g y) x := hf.smul hg

lemma pow {f : E → ℝ} (hf : Sm f x) (n : ℕ) : Sm (fun y => f y ^ n) x := by
  filter_upwards [hf] with _ hf using hf.pow n

lemma inv {f : E → ℝ} (hf : Sm f x) (hx : f x ≠ 0) : Sm (fun y => (f y)⁻¹) x := by
  filter_upwards [hf, hf.cont.eventually_ne hx] with _ hf hn using hf.inv hn

lemma div {f g : E → ℝ} (hf : Sm f x) (hg : Sm g x) (hx : g x ≠ 0) :
    Sm (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hx)

lemma sum [Fintype ι] {f : ι → E → F} (hf : ∀ i, Sm (f i) x) :
    Sm (fun y => ∑ i, f i y) x := by
  filter_upwards [eventually_all.mpr hf] with _ h using ContDiffAt.sum fun i _ => h i

lemma pi [Fintype ι] {f : E → ι → F} (hf : ∀ i, Sm (fun y => f y i) x) : Sm f x := by
  filter_upwards [eventually_all.mpr hf] with _ h using contDiffAt_pi.mpr h

lemma apply [Fintype ι] {f : E → ι → F} (hf : Sm f x) (i : ι) : Sm (fun y => f y i) x :=
  hf.map (.proj i)

lemma matrix {m n : ℕ} {f : E → Mat m n}
    (hf : ∀ i j, Sm (fun y => f y i j) x) : Sm f x := by
  exact pi fun i => pi fun j => hf i j

lemma entry {m n : ℕ} {f : E → Mat m n}
    (hf : Sm f x) (i j) : Sm (fun y => f y i j) x := by
  change Sm (F := Fin m → Fin n → ℝ) f x at hf
  exact (hf.apply i).apply j

lemma clm {f : E → F →L[ℝ] G} (hf : Sm f x) (hg : Sm g x) : Sm (fun y => f y (g y)) x := by
  filter_upwards [hf, hg] with _ hf hg using hf.clm_apply hg

protected lemma fderiv (hf : Sm f x) : Sm (fderiv ℝ f) x := by
  filter_upwards [hf] with _ hf using hf.fderiv_right (by simp)

section
variable {n : ℕ} {x : V n} {f : V n → F}

protected lemma pd (hf : Sm f x) (i) : Sm (pd i f) x := hf.fderiv.clm const

protected lemma grad (hf : Sm f x) : Sm (grad f) x := pi hf.pd

end

end Sm

/-! ### Standard shadows -/

omit [NormedSpace ℝ E] in
lemma near_zero {x : Hy E} : Near (𝓝 0) x ↔ ‖x‖ ≺ 1 := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]

lemma nonzero {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) (h : 1 ≲ x) : a ≠ 0 :=
  fun he => near_zero_iff.mp (he ▸ hx) h

lemma ev_all_finite [Finite ι] {p : Hy (ι → Prop)} :
    Ev (∀ i, p i) ↔ ∀ i, Ev (p i) := eventually_all

variable {w v : Hy ℝ} {x : Hy E} {f g : Hy (E → F)}

/-! ### Cost rules -/

namespace Cost

lemma val (h : Cost w f x) : ‖f x‖ ≲ w := Budget.bound_base.mp h.jet.val

lemma shadow [ProperSpace F] (h : Cost 1 f x) : ∃ a, Near (𝓝 a) (f x) :=
  let ⟨_, hv⟩ := bound_one_iff.mp h.val
  exists_near_of_norm_le (hv.mono fun hi => (le_abs_self _).trans hi)

lemma tiny (h : Cost w f x) (hw : w ≺ 1) : Near (𝓝 0) (f x) :=
  near_zero.mpr (h.val.trans_strict hw)

lemma val' {f : Hy (E → ℝ)} (h : Cost w f x) : f x ≲ w :=
  (abs_same _).2.trans h.val

lemma mono (h : Cost w f x) (hv : w ≲ v) : Cost v f x :=
  ⟨h.sm, h.jet.mono (Budget.bound_base.mpr hv)⟩

lemma congr (h : Cost w f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Cost w g x :=
  ⟨he.mp (h.sm.mono fun hf => hf.congr), h.jet.congr he⟩

lemma point {y : Hy E} (h : Cost w f x) (he : Ev (x = y)) : Cost w f y :=
  ⟨he.mp (h.sm.mono fun hf e => e ▸ hf), h.jet.congr_point he⟩

lemma zero : Cost w (fun _ => (0 : F)) x :=
  ⟨.of_forall .const, .zero⟩

lemma const {c : Hy F} (h : ‖c‖ ≲ w) : Cost w (fun _ => c) x :=
  ⟨.of_forall .const, .const (Budget.bound_base.mpr h)⟩

lemma const' {c : Hy ℝ} (h : c ≲ w) : Cost w (fun _ => c) x := const h.abs

lemma std (c : F) : Cost 1 (fun _ => c) x := const (.const _)

lemma near {f : E → F} {a : E} (h : Sm f a) (hx : Near (𝓝 a) x) :
    Cost 1 f x :=
  ⟨hx.ev h.eventually, .of_near h.cd hx⟩

lemma standard {f : E → F} {a : E} (h : Sm f a) : Cost 1 f a :=
  near h (.const _)

protected lemma id (hx : ‖x‖ ≲ 1) : Cost 1 (fun y => y) x :=
  ⟨.of_forall .id, .id (Budget.bound_base.mpr hx)⟩

lemma comp {g : Hy (F → G)} (hg : Cost w g (f x)) (hf : Cost 1 f x) :
    Cost w (fun y => g (f y)) x :=
  ⟨hf.sm.mp (hg.sm.mono fun h => h.comp), hf.jet.comp_left hg.jet⟩

lemma profile {g : F → G} [ProperSpace F] (hf : Cost 1 f x)
    (hg : ∀ a, Near (𝓝 a) (f x) → Sm g a) :
    Cost 1 (fun y => g (f y)) x :=
  let ⟨_, h⟩ := hf.shadow
  (near (hg _ h) h).comp hf

lemma then_cd {g : F → G} [ProperSpace F] (hf : Cost 1 f x) (hg : ContDiff ℝ ∞ g) :
    Cost 1 (fun y => g (f y)) x :=
  hf.profile fun _ _ => .of_cd hg

lemma map (L : F →L[ℝ] G) (hf : Cost w f x) :
    Cost w (fun y => L (f y)) x :=
  ⟨hf.sm.mono (fun h => h.map L), hf.jet.map L⟩

lemma add (hf : Cost w f x) (hg : Cost w g x) :
    Cost w (fun y => f y + g y) x :=
  ⟨hg.sm.mp (hf.sm.mono fun h => h.add), hf.jet.add hg.jet⟩

lemma neg (hf : Cost w f x) : Cost w (fun y => -f y) x :=
  ⟨hf.sm.mono (fun h => h.neg), hf.jet.neg⟩

lemma sub (hf : Cost w f x) (hg : Cost w g x) :
    Cost w (fun y => f y - g y) x :=
  ⟨hg.sm.mp (hf.sm.mono fun h => h.sub), hf.jet.sub hg.jet⟩

lemma center (hf : Cost w f x) : Cost w (fun y => f y - f x) x :=
  hf.sub (.const hf.val)

lemma comp_center {g : Hy (F → G)} (hg : Cost w g (f x))
    (hf : Cost 1 (fun y => f y - f x) x) : Cost w (fun y => g (f y)) x := by
  refine ⟨?_, hg.jet.comp_centered hf.jet⟩
  filter_upwards [hf.sm, hg.sm] with _ hf hg
  apply hg.comp
  simpa only [sub_add_cancel] using hf.add (.const (c := f x))

lemma sum [Fintype ι] {f : Hy (ι → E → F)} (hf : ∀ i, Cost w (f i) x) :
    Cost w (fun y => ∑ i, f i y) x :=
  ⟨(ev_all_finite.mpr fun i => (hf i).sm).mono (fun h => .sum h),
    .sum (f := f) fun i _ => (hf i).jet⟩

lemma prod {g : Hy (E → G)} (hf : Cost w f x) (hg : Cost w g x) :
    Cost w (fun y => (f y, g y)) x :=
  ⟨hg.sm.mp (hf.sm.mono fun h => h.prod), hf.jet.prodMk hg.jet⟩

lemma fst {f : Hy (E → F × G)} (hf : Cost w f x) :
    Cost w (fun y => (f y).1) x :=
  hf.map (.fst ℝ F G)

lemma snd {f : Hy (E → F × G)} (hf : Cost w f x) :
    Cost w (fun y => (f y).2) x :=
  hf.map (.snd ℝ F G)

lemma apply [Fintype ι] {f : Hy (E → ι → F)} (hf : Cost w f x) (i) :
    Cost w (fun y => f y i) x :=
  hf.map (.proj i)

lemma pi [Fintype ι] {f : Hy (E → ι → F)} (hf : ∀ i, Cost w (fun y => f y i) x) :
    Cost w f x :=
  ⟨(ev_all_finite.mpr fun i => (hf i).sm).mono (fun h => .pi h),
    .pi fun i => (hf i).jet⟩

lemma matrix {m n : ℕ} {f : Hy (E → Mat m n)}
    (hf : ∀ i j, Cost w (fun y => f y i j) x) : Cost w f x := by
  exact pi fun i => pi fun j => hf i j

lemma entry {m n : ℕ} {f : Hy (E → Mat m n)}
    (hf : Cost w f x) (i j) : Cost w (fun y => f y i j) x := by
  change Cost (F := Fin m → Fin n → ℝ) w f x at hf
  exact (hf.apply i).apply j

lemma clm' {f : Hy (E → F →L[ℝ] G)} (hf : Cost v f x) (hg : Cost w g x) :
    Cost (v * w) (fun y => f y (g y)) x :=
  ⟨hg.sm.mp (hf.sm.mono fun h => h.clm), hf.jet.clm_apply hg.jet⟩

lemma clm {f : Hy (E → F →L[ℝ] G)} (hf : Cost 1 f x) (hg : Cost w g x) :
    Cost w (fun y => f y (g y)) x := by
  simpa only [one_mul] using hf.clm' hg

lemma clm_one {f : Hy (E → F →L[ℝ] G)} (hf : Cost w f x) (hg : Cost 1 g x) :
    Cost w (fun y => f y (g y)) x := by
  simpa only [mul_one] using hf.clm' hg

lemma smul' {f : Hy (E → ℝ)} (hf : Cost v f x) (hg : Cost w g x) :
    Cost (v * w) (fun y => f y • g y) x :=
  ⟨hg.sm.mp (hf.sm.mono fun h => h.smul), hf.jet.smul hg.jet⟩

lemma smul {f : Hy (E → ℝ)} (hf : Cost 1 f x) (hg : Cost w g x) :
    Cost w (fun y => f y • g y) x := by
  simpa only [one_mul] using hf.smul' hg

lemma smul_one {f : Hy (E → ℝ)} (hf : Cost w f x) (hg : Cost 1 g x) :
    Cost w (fun y => f y • g y) x := by
  simpa only [mul_one] using hf.smul' hg

lemma mul' {f g : Hy (E → ℝ)} (hf : Cost v f x) (hg : Cost w g x) :
    Cost (v * w) (fun y => f y * g y) x :=
  hf.smul' hg

lemma mul {f g : Hy (E → ℝ)} (hf : Cost 1 f x) (hg : Cost w g x) :
    Cost w (fun y => f y * g y) x :=
  hf.smul hg

lemma mul_one {f g : Hy (E → ℝ)} (hf : Cost w f x) (hg : Cost 1 g x) :
    Cost w (fun y => f y * g y) x :=
  hf.smul_one hg

lemma pow {f : Hy (E → ℝ)} (hf : Cost 1 f x) (n : ℕ) :
    Cost 1 (fun y => f y ^ n) x :=
  hf.then_cd (contDiff_id.pow n)

lemma inv {f : Hy (E → ℝ)} (hf : Cost 1 f x) (h : 1 ≲ f x) :
    Cost 1 (fun y => (f y)⁻¹) x :=
  hf.profile fun _ ha => Sm.id.inv (nonzero ha h)

lemma div {f g : Hy (E → ℝ)} (hf : Cost w f x) (hg : Cost 1 g x) (h : 1 ≲ g x) :
    Cost w (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.mul_one (hg.inv h)

protected lemma fderiv (hf : Cost w f x) : Cost w (fderiv ℝ f) x :=
  ⟨hf.sm.mono (fun h => h.fderiv), hf.jet.fderiv⟩

section
variable {n : ℕ} {x : Hy (V n)} {f : Hy (V n → F)}

protected lemma pd (hf : Cost w f x) (i) : Cost w (pd i f) x :=
  hf.fderiv.clm_one (.std _)

protected lemma grad (hf : Cost w f x) : Cost w (grad f) x := pi hf.pd

end

lemma close (hf : Cost 1 f x) : Close w f f x :=
  ⟨hf, hf, by simp only [sub_self]; exact .zero⟩

end Cost

/-! ### Comparing two fields -/

namespace Close

lemma of_diff (hg : Cost 1 g x) (hd : Cost w (fun y => f y - g y) x) (hw : w ≲ 1) :
    Close w f g x :=
  ⟨by simpa only [sub_add_cancel] using (hd.mono hw).add hg, hg, hd⟩

lemma of_cost (hf : Cost w f x) (hw : w ≲ 1) :
    Close w f (fun _ => 0) x :=
  of_diff .zero (by simpa only [sub_zero] using hf) hw

lemma symm (h : Close w f g x) : Close w g f x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.diff.neg⟩

lemma trans {k : Hy (E → F)} (h : Close w f g x) (h' : Close w g k x) :
    Close w f k x :=
  ⟨h.left, h'.right, by simpa only [sub_add_sub_cancel] using h.diff.add h'.diff⟩

lemma mono (h : Close w f g x) (hv : w ≲ v) : Close v f g x :=
  ⟨h.left, h.right, h.diff.mono hv⟩

lemma congr {f' g' : Hy (E → F)} (h : Close w f g x)
    (hf : Ev (f' =ᶠ[𝓝 x] f)) (hg : Ev (g' =ᶠ[𝓝 x] g)) :
    Close w f' g' x :=
  ⟨h.left.congr hf, h.right.congr hg, h.diff.congr ((hf.and hg).mono fun e => e.1.sub e.2)⟩

lemma point {y : Hy E} (h : Close w f g x) (he : Ev (x = y)) :
    Close w f g y :=
  ⟨h.left.point he, h.right.point he, h.diff.point he⟩

lemma cost (h : Close w f g x) (hg : Cost w g x) : Cost w f x := by
  simpa only [sub_add_cancel] using h.diff.add hg

lemma near {a : F} (h : Close w f g x) (hw : w ≺ 1) (ha : Near (𝓝 a) (g x)) :
    Near (𝓝 a) (f x) := by
  simpa only [sub_add_cancel, zero_add] using (h.diff.tiny hw).add ha

lemma comp {g g' : Hy (F → G)} (hg : Close w g g' (f x)) (hf : Cost 1 f x) :
    Close w (fun y => g (f y)) (fun y => g' (f y)) x :=
  ⟨hg.left.comp hf, hg.right.comp hf, hg.diff.comp hf⟩

lemma comp_center {g g' : Hy (F → G)} (hg : Close w g g' (f x))
    (hf : Cost 1 (fun y => f y - f x) x) :
    Close w (fun y => g (f y)) (fun y => g' (f y)) x :=
  ⟨hg.left.comp_center hf, hg.right.comp_center hf, hg.diff.comp_center hf⟩

lemma profile {k : F → G} [ProperSpace F] [CompleteSpace G]
    (h : Close w f g x) (hw : w ≺ 1)
    (hk : ∀ a, Near (𝓝 a) (g x) → Sm k a) :
    Close w (fun y => k (f y)) (fun y => k (g y)) x := by
  obtain ⟨a, ha⟩ := h.right.shadow
  have ha' := h.near hw ha
  have hl := (Cost.near (hk _ ha) ha').comp h.left
  have hr := h.right.profile hk
  exact ⟨hl, hr, (hl.sub hr).sm, h.diff.jet.comp_sub_of_near h.left.jet h.right.jet
    (hk _ ha).cd ha' ha⟩

lemma then_cd {k : F → G} [ProperSpace F] [CompleteSpace G]
    (h : Close w f g x) (hk : ContDiff ℝ ∞ k) :
    Close w (fun y => k (f y)) (fun y => k (g y)) x := by
  by_cases hw : 1 ≲ w
  · have hl := h.left.then_cd hk
    have hr := h.right.then_cd hk
    exact ⟨hl, hr, (hl.sub hr).mono hw⟩
  exact h.profile hw fun _ _ => .of_cd hk

lemma map (L : F →L[ℝ] G) (h : Close w f g x) :
    Close w (fun y => L (f y)) (fun y => L (g y)) x :=
  ⟨h.left.map L, h.right.map L, by simpa only [map_sub] using h.diff.map L⟩

lemma prod {k k' : Hy (E → G)} (h : Close w f g x) (hk : Close w k k' x) :
    Close w (fun y => (f y, k y)) (fun y => (g y, k' y)) x :=
  ⟨h.left.prod hk.left, h.right.prod hk.right, h.diff.prod hk.diff⟩

lemma apply [Fintype ι] {f g : Hy (E → ι → F)} (h : Close w f g x) (i) :
    Close w (fun y => f y i) (fun y => g y i) x :=
  h.map (.proj i)

lemma pi [Fintype ι] {f g : Hy (E → ι → F)}
    (h : ∀ i, Close w (fun y => f y i) (fun y => g y i) x) : Close w f g x :=
  ⟨.pi fun i => (h i).left, .pi fun i => (h i).right, .pi fun i => (h i).diff⟩

lemma matrix {m n : ℕ} {f g : Hy (E → Mat m n)}
    (h : ∀ i j, Close w (fun y => f y i j) (fun y => g y i j) x) : Close w f g x := by
  exact pi fun i => pi fun j => h i j

lemma entry {m n : ℕ} {f g : Hy (E → Mat m n)} (h : Close w f g x) (i j) :
    Close w (fun y => f y i j) (fun y => g y i j) x := by
  change Close (F := Fin m → Fin n → ℝ) w f g x at h
  exact (h.apply i).apply j

lemma add {f' g' : Hy (E → F)} (hf : Close w f f' x) (hg : Close w g g' x) :
    Close w (fun y => f y + g y) (fun y => f' y + g' y) x :=
  ⟨hf.left.add hg.left, hf.right.add hg.right, by
    simp only [add_sub_add_comm]
    exact hf.diff.add hg.diff⟩

lemma neg (h : Close w f g x) :
    Close w (fun y => -f y) (fun y => -g y) x :=
  ⟨h.left.neg, h.right.neg, by
    simp only [neg_sub_neg]
    exact h.symm.diff⟩

lemma sub {f' g' : Hy (E → F)} (hf : Close w f f' x) (hg : Close w g g' x) :
    Close w (fun y => f y - g y) (fun y => f' y - g' y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma shift (hf : Close w f g x) {k : Hy (E → F)} (hk : Cost w k x) (hw : w ≲ 1) :
    Close w (fun y => f y + k y) g x := by
  simpa only [add_zero] using hf.add (of_cost hk hw)

lemma sum [Fintype ι] {f g : Hy (ι → E → F)}
    (h : ∀ i, Close w (f i) (g i) x) :
    Close w (fun y => ∑ i, f i y) (fun y => ∑ i, g i y) x :=
  ⟨Cost.sum (fun i => (h i).left), Cost.sum (fun i => (h i).right), by
    simp only [← Finset.sum_sub_distrib]
    exact Cost.sum (fun i => (h i).diff)⟩

lemma smul {f f' : Hy (E → ℝ)} {g' : Hy (E → F)}
    (hf : Close w f f' x) (hg : Close w g g' x) :
    Close w (fun y => f y • g y) (fun y => f' y • g' y) x :=
  ⟨hf.left.smul hg.left, hf.right.smul hg.right, by
    simpa only [sub_smul, smul_sub, sub_add_sub_cancel] using
      (hf.diff.smul_one hg.left).add (hf.right.smul hg.diff)⟩

lemma mul {f f' g g' : Hy (E → ℝ)} (hf : Close w f f' x) (hg : Close w g g' x) :
    Close w (fun y => f y * g y) (fun y => f' y * g' y) x :=
  hf.smul hg

lemma pow {f g : Hy (E → ℝ)} (h : Close w f g x) (n : ℕ) :
    Close w (fun y => f y ^ n) (fun y => g y ^ n) x :=
  h.then_cd (contDiff_id.pow n)

protected lemma fderiv (h : Close w f g x) :
    Close w (fderiv ℝ f) (fderiv ℝ g) x := by
  refine ⟨h.left.fderiv, h.right.fderiv, h.diff.fderiv.congr ?_⟩
  filter_upwards [h.left.sm, h.right.sm] with _ hf hg
  filter_upwards [hf.eventually, hg.eventually] with _ hf hg
  exact (fderiv_fun_sub hf.diff hg.diff).symm

section
variable {n : ℕ} {x : Hy (V n)} {f g : Hy (V n → F)}

protected lemma pd (h : Close w f g x) (i) : Close w (pd i f) (pd i g) x :=
  h.fderiv.map (.apply ℝ F _)

protected lemma grad (h : Close w f g x) : Close w (grad f) (grad g) x :=
  pi h.pd

end

end Close

/-! ### Wave profiles

`Sound` means a coframe and connection are regular through the point;
`Stable` also requires unit cost and regularity of the shadow. The latter
is needed in estimating inverse determinants.
-/

structure Sound (b : BField) (u : WField) (x : V 4) : Prop where
  bSm : Sm b x
  uSm : Sm u x
  reg : RegularPair (b x) (u x)

namespace Sound

variable {x : V 4} {b : BField} {u : WField} {h : HField}

lemma fields (s : Sound b u x) (hh : Sm h x) : FieldsAt b u h x :=
  ⟨s.reg, s.bSm.cd, s.uSm.cd, hh.cd⟩

lemma fields0 (s : Sound b u x) : FieldsAt b u 0 x :=
  s.fields Sm.const

lemma of_fields (h : HField) (s : ∀ᶠ y in 𝓝 x, FieldsAt b u h y) :
    Sound b u x :=
  ⟨s.mono fun _ h => h.cdB, s.mono fun _ h => h.cdW, s.self_of_nhds.reg⟩

variable [ReducedAPI]

lemma eventually (s : Sound b u x) : ∀ᶠ y in 𝓝 x, Sound b u y := by
  have hr := (s.bSm.cont.prodMk s.uSm.cont).eventually
    (ReducedAPI.isOpen_reg.mem_nhds s.reg)
  filter_upwards [s.bSm.eventually, s.uSm.eventually, hr] with _ hb hu hr using ⟨hb, hu, hr⟩

lemma eventually_fields (s : Sound b u x) (hh : Sm h x) :
    ∀ᶠ y in 𝓝 x, FieldsAt b u h y := by
  filter_upwards [s.eventually, hh.eventually] with _ s hh using s.fields hh

lemma cx_regular (s : Sound b u x) : Cartan.Regular (cx b u) ∞ x :=
  ReducedAPI.regular_cx s.fields0

protected lemma drive (s : Sound b u x) : Sm (drive b u) x :=
  s.eventually.mono fun _ s => ReducedAPI.cd_drive s.fields0

protected lemma residual (s : Sound b u x) (hh : Sm h x) : Sm (residual b u h) x :=
  (s.eventually_fields hh).mono fun _ s => ReducedAPI.cd_residual s

end Sound

structure Stable (b : Hy BField) (u : Hy WField) (x : Hy (V 4)) : Prop where
  bCost : Cost 1 b x
  uCost : Cost 1 u x
  regular : ∀ {b₀ u₀}, Near (𝓝 b₀) (b x) → Near (𝓝 u₀) (u x) → RegularPair b₀ u₀

variable {x : Hy (V 4)} {b c : Hy BField} {u t : Hy WField} {h k : Hy HField}

lemma Stable.of_shadow {b₀ u₀} (hb : Cost 1 b x) (hu : Cost 1 u x)
    (hb₀ : Near (𝓝 b₀) (b x)) (hu₀ : Near (𝓝 u₀) (u x))
    (hr : RegularPair b₀ u₀) : Stable b u x :=
  ⟨hb, hu, by
    intro b₁ u₁ hb₁ hu₁
    rw [hb₁.unique hb₀, hu₁.unique hu₀]
    exact hr⟩

lemma Sound.stable {x : V 4} {b : BField} {u : WField}
    (s : Sound b u x) : Stable b u x :=
  .of_shadow (.standard s.bSm) (.standard s.uSm) (.const _) (.const _) s.reg

lemma Stable.close (s : Stable c t x) (hb : Close w b c x) (hu : Close w u t x)
    (hw : w ≺ 1) : Stable b u x :=
  ⟨hb.left, hu.left, fun h h' => s.regular (hb.symm.near hw h) (hu.symm.near hw h')⟩

lemma Stable.change (s : Stable b t x) (hu : Cost 1 u x)
    (he : Ev (u x = t x)) : Stable b u x :=
  ⟨s.bCost, hu, fun h h' => s.regular h (h'.congr he)⟩

lemma Close.pack (hb : Close w b c x) (hu : Close w u t x) (hh : Close w h k x) :
    Close w (pack b u h) (pack c t k) x := by
  refine (Close.prod ?_ (hh.prod hh.grad)).prod (hu.prod hu.grad)
  exact hb.prod (hb.grad.prod (.pi fun i => .pi fun j => (hb.pd j).pd i))

section
variable [ReducedAPI]

lemma Stable.sound (s : Stable b u x) : Ev (Sound b u x) := by
  obtain ⟨_, hb⟩ := s.bCost.shadow
  obtain ⟨_, hu⟩ := s.uCost.shadow
  have hr := (hb.prodMk hu).open ReducedAPI.isOpen_reg (s.regular hb hu)
  filter_upwards [s.bCost.sm, s.uCost.sm, hr] with _ hb hu hr using ⟨hb, hu, hr⟩

lemma sm_inverse {p : Mat 4 4 × WVal} (hp : RegularPair p.1 p.2) :
    Sm (fun p : _ × _ => inverse p.1 p.2) p := by
  filter_upwards [ReducedAPI.isOpen_reg.mem_nhds hp] with _ hr using ReducedAPI.cd_inverse hr

lemma sm_driver {p : Mat 4 4 × WJet} (hp : RegularPair p.1 p.2.1) :
    Sm (fun p : _ × _ × _ => driver p.1 p.2.1 p.2.2) p := by
  have h : ContinuousAt (fun p => (p.1, p.2.1)) p :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  filter_upwards [h.eventually (ReducedAPI.isOpen_reg.mem_nhds hp)] with _ hr
  exact ReducedAPI.cd_driver hr

lemma Stable.inverse_close (s : Stable c t x) (hb : Close w b c x) (hu : Close w u t x)
    (hw : w ≺ 1) :
    Close w (fun y => inverse (b y) (u y)) (fun y => inverse (c y) (t y)) x :=
  (hb.prod hu).profile hw fun _ ha => sm_inverse (s.regular ha.fst ha.snd)

lemma Stable.drive_close (s : Stable c t x) (hb : Close w b c x) (hu : Close w u t x)
    (hw : w ≺ 1) :
    Close w (drive b u) (drive c t) x :=
  (hb.prod (hu.prod hu.grad)).profile hw fun _ ha =>
    sm_driver (s.regular ha.fst ha.snd.fst)

omit [ReducedAPI] in
lemma tiny_zero : 0 ≺ 1 := near_zero_iff.mp (.const _)

lemma Stable.drive_cost (s : Stable b u x) : Cost 1 (drive b u) x :=
  (s.drive_close s.bCost.close s.uCost.close tiny_zero).left

variable [Profile] [ProfileAPI]

lemma sm_low {p : Pack} (hp : RegularPair p.1.1.1 p.2.1) : Sm low p := by
  have h : ContinuousAt (fun p => (p.1.1.1, p.2.1)) p :=
    continuousAt_fst.fst.fst.prodMk continuousAt_snd.fst
  filter_upwards [h.eventually (ReducedAPI.isOpen_reg.mem_nhds hp)] with _ hr
  exact ProfileAPI.cd_low hr

lemma Stable.wave (s : Stable b u x) (hh : Cost 1 h x) :
    Ev (residual b u h =ᶠ[𝓝 x]
      fun y => wavePrincipal (inverse (b y) (u y)) u y + low (pack b u h y)) := by
  filter_upwards [s.sound, hh.sm] with _ s hh
  exact (s.eventually_fields hh).mono fun _ h => ProfileAPI.wave h

lemma Stable.residual_close (s : Stable c t x) (hb : Close w b c x)
    (hu : Close w u t x) (hh : Close w h k x) (hw : w ≺ 1) :
    Close w (residual b u h) (residual c t k) x := by
  have hi := s.inverse_close hb hu hw
  refine Close.congr ?_ ((s.close hb hu hw).wave hh.left) (s.wave hh.right)
  apply Close.add
  · unfold wavePrincipal
    exact Close.sum fun i => Close.sum fun j => (hi.entry i j).smul ((hu.pd j).pd i)
  · exact (hb.pack hu hh).profile hw fun _ ha =>
      sm_low (s.regular ha.fst.fst.fst ha.snd.fst)

lemma Stable.residual_cost (s : Stable b u x) (hh : Cost 1 h x) :
    Cost 1 (residual b u h) x :=
  (s.residual_close s.bCost.close s.uCost.close hh.close tiny_zero).left

end

/-! ### Vanishing jets and rapid remainder through the vertex

`Vanish n` specifies smoothness and vanishing to order at least n. We give
a rescaling criterion by Taylor bounds (proved by chord iteration).
`FlatAt` requires all orders and has the same calculus as cost bounds,
since it's exactly zero cost at a standard point.
-/

end
open scoped Ultra.Grow

open Set Filter Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Vanish (n : ℕ) (f : E → F) (x : E) : Prop :=
  Sm f x ∧ ∀ k < n, jnorm k f x = 0

def FlatAt (f : E → F) (x : E) : Prop :=
  Cost 0 f x

/-- The affine rescaling. -/
def dil (x : E) (d : ℝ) (y : E) := x + d • y

variable {n : ℕ} {f : E → F} {x : E}
variable {d : Hy ℝ} {y : Hy E}

lemma dil_fderiv (x : E) (d : ℝ) (y : E) :
    fderiv ℝ (fun z => f (dil x d z)) y = d • fderiv ℝ f (dil x d y) := by
  simpa only [dil, fderiv_comp_add_left] using
    (fderiv_comp_smul (x := y) (f := fun z => f (x + z)) d)

lemma dil_cost (x : E) (hd : d ≲ 1) (hy : ‖y‖ ≲ 1) :
    Cost 1 (dil x d) y :=
  (Cost.std x).add ((Cost.const' hd).smul (.id hy))

lemma dil_near (x : E) (hd : d ≺ 1) (hy : ‖y‖ ≲ 1) :
    Near (𝓝 x) (dil x d y) := by
  rw [near_nhds_iff]
  simp only [dil, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  ugrow [hd, hy]

lemma Sm.scale (hf : Sm f x) (hd : d ≺ 1) (hy : ‖y‖ ≲ 1) :
    Cost 1 (fun z => f (dil x d z)) y :=
  (Cost.near hf (dil_near x hd hy)).comp (dil_cost x hd.bound hy)

namespace Vanish

lemma sm (h : Vanish n f x) : Sm f x := h.1

lemma jzero (h : Vanish n f x) {k} (hk : k < n) : jnorm k f x = 0 :=
  h.2 k hk

lemma mono (h : Vanish n f x) {m} (hm : m ≤ n) : Vanish m f x :=
  ⟨h.sm, fun _ hk => h.jzero (hk.trans_le hm)⟩

lemma value (h : Vanish n f x) (hn : 0 < n) : f x = 0 := by
  simpa only [jnorm_zero, norm_eq_zero] using h.jzero hn

lemma iter (h : Vanish n f x) {k} (hk : k < n) : iteratedFDeriv ℝ k f x = 0 :=
  norm_le_zero_iff.mp ((iteratedFDeriv_le_jnorm le_rfl).trans_eq (h.jzero hk))

lemma congr {g : E → F} (h : Vanish n f x) (he : g =ᶠ[𝓝 x] f) : Vanish n g x :=
  ⟨h.sm.congr he, fun _ hk => (jnorm_congr he).trans (h.jzero hk)⟩

protected lemma fderiv (h : Vanish (n + 1) f x) : Vanish n (fderiv ℝ f) x :=
  ⟨h.sm.fderiv, fun _ hk =>
    le_antisymm (jnorm_fderiv_le.trans_eq (h.jzero (Nat.succ_lt_succ hk))) (jnorm_nonneg ..)⟩

lemma succ (hf : Sm f x) (hz : f x = 0) (h : Vanish n (fderiv ℝ f) x) :
    Vanish (n + 1) f x := by
  refine ⟨hf, ?_⟩
  rintro (_ | k) hk
  · rw [jnorm_zero, hz, norm_zero]
  · rw [jnorm_succ', hz, norm_zero, h.jzero (Nat.lt_of_succ_lt_succ hk), max_self]

lemma one (hf : Sm f x) (hz : f x = 0) : Vanish 1 f x :=
  succ hf hz ⟨hf.fderiv, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

lemma add {g : E → F} (hf : Vanish n f x) (hg : Vanish n g x) :
    Vanish n (fun z => f z + g z) x :=
  ⟨hf.sm.add hg.sm, fun k hk => le_antisymm
    ((jnorm_add (contDiffAt_infty.mp hf.sm.cd k) (contDiffAt_infty.mp hg.sm.cd k)).trans
      (by rw [hf.jzero hk, hg.jzero hk, add_zero]))
    (jnorm_nonneg ..)⟩

end Vanish

lemma bounded_segment (hy : ‖y‖ ≲ 1) {z : Hy E} (hz : Ev (z ∈ segment ℝ y 0)) :
    ‖z‖ ≲ 1 := by
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hy
  filter_upwards [hz] with _ hz
  simpa using (convex_closedBall (0 : E) ‖y‖).segment_subset (by simp) (by simp) hz

lemma cost_of_fderiv [CompleteSpace F] {w : Hy ℝ} {g : Hy (E → F)} (hy : ‖y‖ ≲ 1)
    (hg : ∀ z : Hy E, ‖z‖ ≲ 1 → Ev (Sm g z))
    (hz : Ev (g 0 = 0))
    (hg' : ∀ z : Hy E, ‖z‖ ≲ 1 → Cost w (fderiv ℝ g) z) :
    Cost w g y := by
  refine ⟨hg y hy, ?_⟩
  have hi := (Cost.id hy).jet
  have hc := (hi.prodMk AllJetAt.zero).comp_left
    (.chord' fun z hz => (hg' z (bounded_segment hy hz)).jet)
  refine (show AllJetAt .base w (fun y => chord g (y, 0) y) y from
    by simpa only [mul_one] using hc.clm_apply hi).congr ?_
  have hseg : Ev (∀ z ∈ segment ℝ y 0, ContDiffAt ℝ 1 g z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun h =>
      (hg z (bounded_segment hy h)).mono fun hs => hs.cd.of_le (by simp)
  filter_upwards [hseg, hz] with _ hs hz
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
    (eventually_chord_apply_sub hs)] with _ e
  simpa only [id_eq, sub_zero, hz] using e.symm

lemma Vanish.scale [CompleteSpace F] (hf : Vanish n f x) (hd : d ≺ 1) (hy : ‖y‖ ≲ 1) :
    Cost (d ^ n) (fun z => f (dil x d z)) y := by
  induction n generalizing F y with
  | zero => simpa only [pow_zero] using hf.sm.scale hd hy
  | succ n ih =>
    refine cost_of_fderiv hy (fun _ h => (hf.sm.scale hd h).sm) ?_ ?_
    · filter_upwards with _
      simpa only [dil, smul_zero, add_zero] using hf.value (Nat.succ_pos n)
    · intro z hz
      have h := (Cost.const' (.refl d)).smul' (ih hf.fderiv hz)
      simp only [pow_succ']
      exact h.congr (.of_forall (.of_forall (dil_fderiv x d)))

lemma dil_fderiv_cost (hd : Ev (d ≠ 0))
    (h : Cost (d ^ (n + 1)) (fun z => f (dil x d z)) y) :
    Cost (d ^ n) (fun z => fderiv ℝ f (dil x d z)) y := by
  refine (((Cost.const' (.refl (d⁻¹))).smul' h.fderiv).mono (.of_ev_eq ?_)).congr ?_
  · filter_upwards [hd] with _ hd
    rw [pow_succ', inv_mul_cancel_left₀ hd]
  · filter_upwards [hd] with _ hd
    filter_upwards with _
    rw [dil_fderiv, inv_smul_smul₀ hd]

lemma vanish_of_scale (hf : Sm f x) (d : Hy ℝ) (hd : d ≺ 1) (hd' : Ev (d ≠ 0))
    (h : Cost (d ^ n) (fun z => f (dil x d z)) 0) :
    Vanish n f x := by
  induction n generalizing F with
  | zero => exact ⟨hf, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    refine Vanish.succ hf ?_ (ih hf.fderiv (dil_fderiv_cost hd' h))
    have hi : d ^ (n + 1) ≺ 1 := by
      have hn := hd.bound.pow n
      simp only [pow_succ]
      ugrow [hd, hn]
    apply (Near.const _).unique
    simpa only [dil, smul_zero, add_zero] using h.tiny hi

lemma Cost.pow' {w : Hy ℝ} {f : Hy (E → ℝ)} (h : Cost w f y) (n : ℕ) :
    Cost (w ^ n) (fun z => f z ^ n) y := by
  induction n with
  | zero => simp only [pow_zero]; exact Cost.std 1
  | succ n ih => simp only [pow_succ]; exact ih.mul' h

lemma exists_tiny : ∃ d : Hy ℝ, d ≺ 1 ∧ Ev (0 < d) :=
  let ⟨_, h, h'⟩ := Budget.base.exists_eps
  ⟨_, h.strict, h'⟩

omit [NormedSpace ℝ E] in
lemma norm_zero_bounded : ‖(0 : E)‖ ≲ 1 := .const _

lemma vanish_power {g : E → ℝ} (hg : Sm g x) (hz : g x = 0)
    (hf : Sm f x) (n : ℕ) :
    Vanish n (fun z => g z ^ n • f z) x := by
  obtain ⟨d, hd, hp⟩ := exists_tiny
  have h := (Vanish.one hg hz).scale hd norm_zero_bounded
  simp only [pow_one] at h
  apply vanish_of_scale ((hg.pow n).smul hf) d hd (hp.mono fun h => h.ne')
  exact (h.pow' n).smul_one (hf.scale hd norm_zero_bounded)

namespace FlatAt

lemma cost (h : FlatAt f x) : Cost 0 f x := h

lemma sm (h : FlatAt f x) : Sm f x := ev_const.mp h.cost.sm

lemma jzero (h : FlatAt f x) (n : ℕ) : jnorm n f x = 0 :=
  ev_const.mp (bound_zero_iff.mp (Budget.bound_base.mp (h.cost.jet n).bound))

lemma vanish (h : FlatAt f x) (n : ℕ) : Vanish n f x :=
  ⟨h.sm, fun _ _ => h.jzero _⟩

lemma value (h : FlatAt f x) : f x = 0 := (h.vanish 1).value Nat.zero_lt_one

lemma iter (h : FlatAt f x) (n : ℕ) : iteratedFDeriv ℝ n f x = 0 :=
  (h.vanish (n + 1)).iter (Nat.lt_succ_self _)

lemma of_jnorm (h : Sm f x) (hz : ∀ n, jnorm n f x = 0) : FlatAt f x :=
  ⟨ev_const.mpr h, fun n => ⟨ev_const.mpr (contDiffAt_infty.mp h.cd n),
    Budget.bound_base.mpr (.of_ev_eq (ev_const.mpr (hz n)))⟩⟩

lemma of_iter (h : Sm f x) (hz : ∀ n, iteratedFDeriv ℝ n f x = 0) :
    FlatAt f x :=
  of_jnorm h fun _ => le_antisymm
    (jnorm_le_iff.mpr fun _ _ => norm_le_zero_iff.mpr (hz _)) (jnorm_nonneg ..)

lemma of_vanish (h : ∀ n, Vanish n f x) : FlatAt f x :=
  of_jnorm (h 0).sm fun n => (h (n + 1)).jzero (Nat.lt_succ_self _)

lemma zero : FlatAt (fun _ => (0 : F)) x := Cost.zero

lemma congr {g : E → F} (h : FlatAt f x) (he : g =ᶠ[𝓝 x] f) : FlatAt g x :=
  h.cost.congr (ev_const.mpr he)

lemma add {g : E → F} (hf : FlatAt f x) (hg : FlatAt g x) :
    FlatAt (fun z => f z + g z) x := hf.cost.add hg.cost

lemma smul {g : E → ℝ} (hf : FlatAt f x) (hg : Sm g x) :
    FlatAt (fun z => g z • f z) x := (Cost.standard hg).smul hf.cost

lemma scale [CompleteSpace F] (h : FlatAt f x) (hd : d ≺ 1) (hy : ‖y‖ ≲ 1) (n : ℕ) :
    Cost (d ^ n) (fun z => f (dil x d z)) y :=
  (h.vanish n).scale hd hy

end FlatAt

lemma flat_diff_iff {g : E → F} (hg : Sm g x) :
    FlatAt (fun z => f z - g z) x ↔ Close 0 f g x :=
  ⟨fun h => Close.of_diff (Cost.standard hg) h.cost .zero, fun h => h.diff⟩

/-- Criterion for extending through the vertex. Note that all the rescaled
jet bounds are tested at points on the punctured domain. -/
structure Rapid (f : E → F) (x : E) : Prop where
  value : f x = 0
  scale : ∀ d : Hy ℝ, d ≺ 1 → Ev (0 < d) → ∀ y : Hy E, ‖y‖ ≐ 1 → ∀ n : ℕ,
    Cost (d ^ n) (fun z => f (dil x d z)) y

lemma FlatAt.rapid [CompleteSpace F] (h : FlatAt f x) : Rapid f x :=
  ⟨h.value, fun _ hd _ _ hy => h.scale hd hy.1⟩

namespace Rapid

lemma punctured (h : Rapid f x) (hy : Near (𝓝 x) y) (hne : Ev (y ≠ x)) :
    Ev (Sm f y) ∧ ‖f y‖ ≺₀ ‖y - x‖ := by
  let d : Hy ℝ := ‖y - x‖
  let z : Hy E := d⁻¹ • (y - x)
  have hd : d ≺ 1 := by
    simpa only [dist_eq_norm] using near_nhds_iff.mp hy
  have hp : Ev (0 < d) :=
    hne.mono fun hi => norm_pos_iff.mpr (sub_ne_zero.mpr hi)
  have hz : ‖z‖ ≐ 1 := by
    refine .of_ev_eq ?_
    filter_upwards [hp] with _ hp
    change ‖d⁻¹ • (y - x)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have hs := h.scale d hd hp z hz 2
  have he : Ev (∀ w, f w = f (dil x d (d⁻¹ • (w - x)))) := by
    filter_upwards [hp] with _ hp
    intro w
    rw [dil, smul_inv_smul₀ hp.ne', add_sub_cancel]
  constructor
  · filter_upwards [hs.sm, he] with _ hs he
    exact (Sm.comp (f := fun w => d⁻¹ • (w - x)) hs (Sm.const.smul (Sm.id.sub Sm.const))).congr (.of_forall he)
  · have hv : ‖f y‖ ≲ d ^ 2 :=
      Bound.trans (.of_ev_eq (he.mono fun hi => congrArg norm (hi y))) hs.val
    change ‖f y‖ ≺₀ d
    ugrow [hd, hv]

lemma has (h : Rapid f x) : HasFDerivAt f (0 : E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO, ← Asymptotics.isLittleO_norm_left,
    ← Asymptotics.isLittleO_norm_right]
  simp only [h.value, zero_apply, sub_zero]
  refine isLittleO_iff_little.mpr fun y hy => ?_
  by_cases he : Ev (y = x)
  · refine Bound.trans_little (.of_ev_eq ?_) Little.zero
    filter_upwards [he] with _ he
    rw [he, h.value, norm_zero]
  exact (h.punctured hy (ev_not.mpr he)).2

protected lemma fderiv (h : Rapid f x) : Rapid (fderiv ℝ f) x where
  value := h.has.fderiv
  scale d hd hp y hy n :=
    dil_fderiv_cost (hp.mono fun hi => hi.ne') (h.scale d hd hp y hy (n + 1))

lemma off (h : Rapid f x) : ∀ᶠ y in 𝓝 x, y = x ∨ Sm f y := by
  refine eventually_iff_near.mpr fun y hy => ev_or.mpr ?_
  by_cases he : Ev (y = x)
  · exact .inl he
  exact .inr (h.punctured hy (ev_not.mpr he)).1

lemma differentiable (h : Rapid f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [h.off] with y hy
  rcases hy with rfl | hy
  · exact h.has.differentiableAt
  · exact hy.diff

lemma cd (h : Rapid f x) (n : ℕ) : ContDiffAt ℝ n f x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, h.differentiable, fun _ hy =>
      (DifferentiableAt.continuousAt hy).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fderiv ℝ f, ⟨_, h.differentiable, fun _ hy => hy.hasFDerivAt⟩, ih h.fderiv⟩

lemma sm (h : Rapid f x) : Sm f x := by
  filter_upwards [h.off] with y hy
  rcases hy with rfl | hy
  · exact contDiffAt_infty.mpr h.cd
  · exact hy.cd

lemma vanish (h : Rapid f x) (n : ℕ) : Vanish n f x := by
  induction n generalizing F with
  | zero => exact ⟨h.sm, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih => exact .succ h.sm h.value (ih h.fderiv)

lemma flat (h : Rapid f x) : FlatAt f x :=
  .of_vanish h.vanish

end Rapid

section
variable {m : ℕ} {x : V m} {f g : V m → F}

lemma Sm.cd_nat (h : Sm f x) (k : ℕ) : ContDiffAt ℝ k f x :=
  contDiffAt_infty.mp h.cd k

lemma Vanish.pds_zero (h : Vanish n f x) {l : List (Fin m)} (hl : l.length < n) :
    pds l f x = 0 :=
  norm_le_zero_iff.mp ((norm_pds_le_jnorm (h.sm.cd_nat _) le_rfl).trans_eq (h.jzero hl))

lemma FlatAt.pds_zero (h : FlatAt f x) (l : List (Fin m)) : pds l f x = 0 :=
  (h.vanish (l.length + 1)).pds_zero (Nat.lt_succ_self _)

lemma Vanish.pds_eq (h : Vanish n (f - g) x) (hg : Sm g x)
    {l : List (Fin m)} (hl : l.length < n) : pds l f x = pds l g x := by
  have hf : Sm f x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using h.sm.add hg
  rw [← sub_eq_zero, ← pds_sub (hf.cd_nat _) (hg.cd_nat _)]
  exact h.pds_zero hl

lemma Vanish.grad_eq (h : Vanish 2 (f - g) x) (hg : Sm g x) :
    grad f x = grad g x :=
  funext fun i => h.pds_eq hg (l := [i]) (by simp)

end

/-! ### Local coordinate changes

We will use these to work in any of the scale-invariant sample charts.
-/

structure Change (φ : E → F) (x : E) : Prop where
  sm : Sm φ x
  inverse : ∃ ψ : F → E, Sm ψ (φ x) ∧
    (∀ᶠ y in 𝓝 x, ψ (φ y) = y) ∧
    (∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z)

namespace Change

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E → F}

lemma sm_of_comp_left {g : G → E} {x : G}
    (h : Change φ (g x)) (hg : ContinuousAt g x)
    (hc : Sm (fun z => φ (g z)) x) : Sm g x := by
  obtain ⟨ψ, hs, hl, _⟩ := h.inverse
  refine (Sm.comp (f := fun z => φ (g z)) hs hc).congr ?_
  filter_upwards [hg.eventually hl] with _ e using e.symm

lemma sm_of_comp_right {g : F → G} (h : Change φ x)
    (hc : Sm (fun z => g (φ z)) x) : Sm g (φ x) := by
  obtain ⟨ψ, hs, hl, hr⟩ := h.inverse
  have hs' : Sm (fun z => g (φ z)) (ψ (φ x)) := hl.self_of_nhds.symm ▸ hc
  refine (hs'.comp hs).congr ?_
  filter_upwards [hr] with _ e using congrArg g e.symm

lemma tendsto_inverse {ψ : F → E} (hs : Sm ψ (φ x)) (hl : ∀ᶠ y in 𝓝 x, ψ (φ y) = y) :
    Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by
  simpa only [ContinuousAt, hl.self_of_nhds] using hs.cont

lemma of_eventually {p : F → Prop} (h : Change φ x) (hp : ∀ᶠ z in 𝓝 x, p (φ z)) :
    ∀ᶠ z in 𝓝 (φ x), p z := by
  obtain ⟨ψ, hs, hl, hr⟩ := h.inverse
  filter_upwards [(tendsto_inverse hs hl).eventually hp, hr] with _ hp he using he ▸ hp

lemma comp {g : F → G} (hg : Change g (φ x)) (h : Change φ x) :
    Change (fun z => g (φ z)) x := by
  obtain ⟨ψ, hs, hl, hr⟩ := h.inverse
  obtain ⟨k, hk, hkl, hkr⟩ := hg.inverse
  refine ⟨hg.sm.comp h.sm, fun z => ψ (k z),
    Sm.comp (by rw [hkl.self_of_nhds]; exact hs) hk, ?_, ?_⟩
  · filter_upwards [hl, h.sm.cont.eventually hkl] with _ hl hkl
    rw [hkl, hl]
  · filter_upwards [hkr, (tendsto_inverse hk hkl).eventually hr] with _ hkr hr
    rw [hr, hkr]

lemma smul {a : ℝ} (ha : a ≠ 0) (x : E) : Change (fun z => a • z) x :=
  ⟨Sm.const.smul Sm.id, (fun z => a⁻¹ • z), Sm.const.smul Sm.id,
    .of_forall (inv_smul_smul₀ ha), .of_forall (smul_inv_smul₀ ha)⟩

section
variable {m : ℕ} {x : V m} {φ : V m → V m}

-- As for Euclidean step in Man.Inverse.

lemma hasCLE (hs : Sm φ x) (hd : (jacmat φ x).det ≠ 0) :
    ∃ L : V m ≃L[ℝ] V m, HasFDerivAt φ (L : V m →L[ℝ] V m) x := by
  have h : (fderiv ℝ φ x).det ≠ 0 := by
    change LinearMap.det _ ≠ _
    rw [← LinearMap.det_toMatrix']
    exact hd
  exact ⟨(fderiv ℝ φ x).toContinuousLinearEquivOfDetNeZero h, hs.diff.hasFDerivAt⟩

lemma of_det (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y ∧ (jacmat φ y).det ≠ 0) :
    Change φ x := by
  have hs : Sm φ x := h.mono fun _ hy => hy.1
  obtain ⟨L, hL⟩ := hasCLE hs h.self_of_nhds.2
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hs.cd.toOpenPartialHomeomorph φ hL hn
  have hx : x ∈ e.source := hs.cd.mem_toOpenPartialHomeomorph_source hL hn
  have hy : φ x ∈ e.target := e.map_source hx
  have ht : Tendsto e.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv hx] using! e.continuousAt_symm (e.map_source hx)
  refine ⟨hs, e.symm, ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually hs.eventually, ht.eventually h, e.open_target.eventually_mem hy]
      with z hz hd hzt
    obtain ⟨M, hM⟩ := hasCLE hz hd.2
    exact e.contDiffAt_symm hzt hM hd.1
  · exact (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
  · exact (e.open_target.eventually_mem hy).mono fun _ hz => e.right_inv hz

end
end Change

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE
