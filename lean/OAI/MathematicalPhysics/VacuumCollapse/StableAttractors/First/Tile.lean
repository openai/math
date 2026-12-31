module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FirstStatAuxBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Windowed coordinate changes

The tile transfer lemma (Both.band / Both.tone): pull through a
coordinate change and cut off on both sides to the region of
subpower distortion. Preserves band by duality through change of
variables: a low output Fourier test gives an input test supported
at low frequency in the power calculus. With time-compatible change,
also preserves tones via slice-by-slice energy estimates.

For example this applies to changing between annular charts:
`band_loc` and `tone_loc` allow a change of localization window
(by the partition-of-squares identity and stability under transfer
between touching charts). We also give the related bridges from
punctured to torus symbolic estimates, and from packet regularity
to global Sobolev and parameter joint continuity properties.

Throughout, `Torus.Fold.rep` reduces into the fundamental cube; a function
supported strictly inside the cube can be treated either as is,
or as a torus function by evaluating after rep.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance StableAttractors.Price
set_option autoImplicit false
open Torus.Fold

section

open Filter Topology Torus Stat Real MeasureTheory

variable {d : ℕ}

/-- Supported strictly inside the cell. -/
def Box {E : Type} [Zero E] (f : X d → E) : Prop :=
  ∀ x ∈ tsupport f, ‖x‖ < π

section

variable {E F : Type} [Zero E] [Zero F] {f : X d → E}

lemma Box.mem (h : Box f) {x} (hx : f x ≠ 0) : x ∈ Torus.cube d :=
  mem_cube_of_lt (h _ (subset_tsupport _ hx))

lemma Box.vanish (h : Box f) {x} (hx : x ∉ Torus.cube d) : f x = 0 :=
  by_contra fun hne => hx (h.mem hne)

lemma Box.compact (h : Box f) : IsCompact (tsupport f) :=
  (isCompact_closedBall 0 π).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
    by simpa using (h x hx).le

lemma Box.mono (h : Box f) {g : X d → F} (hg : ∀ x, f x = 0 → g x = 0) :
    Box g := by
  have : Function.support g ⊆ Function.support f := fun x => mt (hg x)
  exact fun x hx => h _ (closure_mono this hx)

lemma Box.bound (h : Box f) : ∃ r < π, ∀ x, f x ≠ 0 → ‖x‖ ≤ r := by
  rcases Set.eq_empty_or_nonempty (tsupport f) with he|hne
  · exact ⟨0, pi_pos, fun x hx => (Set.notMem_empty x (he ▸ subset_tsupport f hx)).elim⟩
  obtain ⟨x, hx, hm⟩ := h.compact.exists_isMaxOn hne continuous_norm.continuousOn
  exact ⟨_, h x hx, fun y hy => hm (subset_tsupport _ hy)⟩

/-- Local tiling formula uniform over any family with fixed support radius. -/
theorem rep_local {b : ℝ} (hb : b < π) (x : X d) :
    ∀ᶠ y in 𝓝 x, rep y = y + (rep x - x) ∨
      (b < ‖rep y‖ ∧ b < ‖y + (rep x - x)‖) := by
  rw [show rep x - x = step (wind x) by simp [rep]]
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr hb)
  have hx : ‖x + step (wind x)‖ < π+δ :=
    (norm_le_of_mem_cube (rep_mem x)).trans_lt (lt_add_of_pos_right _ hδ)
  filter_upwards [(continuous_id'.add continuous_const).norm.continuousAt.eventually
    (ge_mem_nhds hx)] with y hy
  rw [← per_rep y (wind x)]
  exact (rep_or hy).imp_right fun ⟨h₁, h₂⟩ =>
    ⟨(by linarith : b < π-δ).trans_le h₁.1, hb.trans_le h₂.1⟩

lemma Box.near (h : Box f) (x : X d) :
    (fun y => f (rep y)) =ᶠ[𝓝 x] (fun y => f (y + (rep x-x))) := by
  obtain ⟨_, hr, h⟩ := h.bound
  filter_upwards [rep_local hr x] with y hy
  rcases hy with hy | ⟨h₁, h₂⟩
  · rw [hy]
  · exact (by_contra (mt (h _) h₁.not_ge)).trans (by_contra (mt (h _) h₂.not_ge)).symm

lemma Box.continuous [TopologicalSpace E] (h : Box f) (hc : Continuous f) :
    Continuous (fun y => f (rep y)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hc.comp (continuous_id.add continuous_const)).continuousAt.congr (h.near x).symm

end

lemma sym_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Gauge}
    {f : ℋ (X d → E)} (h : Ev (Box f)) {x : ℋ (X d)}
    {c : ℋ (Fin d → ℝ)} {s : ℋ ℝ}
    (hf : P.Sym ⊤ f (rep x) c s) :
    P.Sym ⊤ (fun y => f (rep y)) x c s := by
  refine (Gauge.Sym.translate (f := f) (v := rep x-x) ?_).congr
    (h.mono fun h => h.near x)
  simpa using hf

/-! ## Jacobian estimates -/

def detD (g : X d → X d) (x : X d) := (fderiv ℝ g x).det

lemma sym_det {P : Gauge} {g : ℋ (X d → X d)} {x : ℋ (X d)}
    (hg : P.Sym ⊤ g x (fun _ => 1) 1) :
    P.Sym ⊤ (detD g) x (fun _ => 1) 1 := by
  unfold detD
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply',
    LinearMap.toMatrix'_apply]
  refine Gauge.Sym.sum _ (fun σ _ => ?_)
  have hp := Gauge.Sym.prod Finset.univ (fun i _ => (hg.pd (l := ⊤) i le_top).apply (σ i))
  simp only [mul_one, Finset.prod_const_one] at hp
  simpa only [mul_one] using! (Gauge.Sym.fixed ((σ.sign : ℤ) : ℝ)).mul hp

lemma det_ne {g h : X d → X d} (dg : Differentiable ℝ g) (dh : Differentiable ℝ h)
    (he : Function.LeftInverse h g) (x : X d) : detD g x ≠ 0 := by
  have hm := congrArg ContinuousLinearMap.det (fderiv_comp x (dh (g x)) (dg x))
  rw [show h ∘ g = id from funext he, fderiv_id] at hm
  change (LinearMap.id : X d →ₗ[ℝ] X d).det = LinearMap.det
    ((fderiv ℝ h (g x)).toLinearMap.comp (fderiv ℝ g x).toLinearMap) at hm
  rw [LinearMap.det_id, LinearMap.det_comp] at hm
  change 1 = detD h (g x) * detD g x at hm
  intro hz
  simp [hz] at hm

lemma sym_abs {P : Gauge} {g : ℋ (X d → ℝ)} {x : ℋ (X d)}
    (hg : P.Sym ⊤ g x (fun _ => 1) 1) (hne : Ev (g x ≠ 0)) :
    P.Sym ⊤ (fun y => |g y|) x (fun _ => 1) 1 := by
  have hc := hg.uc 0 le_top
  rcases Ev.or_iff.mp (hne.mono fun h => lt_or_gt_of_ne h) with h|h
  · refine hg.neg.congr ?_
    evt [hc, h]
    exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy => abs_of_neg hy
  · refine hg.congr ?_
    evt [hc, h]
    exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => abs_of_pos hy

/-- One side of a coordinate intersection, with cutoff. -/
structure Side (K : Scale) (φ ψ : ℋ (X d → ℝ)) (g h : ℋ (X d → X d)) : Prop where
  box : Ev (Box φ)
  mask (x : ℋ (X d)) : K.g.Sym ⊤ φ x (fun _ => 1) 1
  diff : Ev (Differentiable ℝ g)
  inv : Ev (Function.LeftInverse h g)
  sharp (x : ℋ (X d)) : Ev (x ∈ tsupport φ ∧ g x ∈ tsupport ψ) →
    K.g.Sym ⊤ g x (fun _ => 1) 1

/-- Two overlapping tiles (both coordinate changes and their window controls). -/
def Both (K : Scale) (φ ψ : ℋ (X d → ℝ)) (g h : ℋ (X d → X d)) : Prop :=
  Side K φ ψ g h ∧ Side K ψ φ h g

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mask (φ ψ : X d → ℝ) (g : X d → X d) (x : X d) := φ x * ψ (g x)

def raw (φ ψ : X d → ℝ) (g : X d → X d) (f : X d → E) (x : X d) :=
  mask φ ψ g x • f (g x)

/-- Cut off to the overlap and pull back; read on the torus by periodic extension. -/
def pull (φ ψ : X d → ℝ) (g : X d → X d) (f : X d → E) (x : X d) :=
  raw φ ψ g f (rep x)

section

variable {φ ψ : X d → ℝ} {g h : X d → X d}

lemma raw_box (hφ : Box φ) (ψ : X d → ℝ) (g : X d → X d) (f : X d → E) :
    Box (raw φ ψ g f) :=
  hφ.mono fun x he => by simp [raw, mask, he]

lemma per_pull (φ ψ : X d → ℝ) (g : X d → X d) (f : X d → E) : Per (pull φ ψ g f) := by
  intro x k
  simp only [pull, per_rep x k]

lemma cp_pull (bφ : Box φ) (hφ : Continuous φ) (hψ : Continuous ψ) (hg : Continuous g)
    {f : X d → E} (hf : Continuous f) :
    CPer (pull φ ψ g f) :=
  ⟨(raw_box bφ ψ g f).continuous ((hφ.mul (hψ.comp hg)).smul (hf.comp hg)), per_pull _ _ _ _⟩

lemma transfer (dh : Differentiable ℝ h) (lh : Function.LeftInverse g h)
    (lg : Function.LeftInverse h g) {u v : X d → E} (hu : Box u) (hv : Box v)
    (he : ∀ y, v y = |detD h y| • u (h y)) :
    (∫ x, u x ∂μ d) = ∫ y, v y ∂μ d := by
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun y _ => (dh y).hasFDerivAt.hasFDerivWithinAt) lh.injective.injOn u
  rw [Set.image_univ, lg.surjective.range_eq, setIntegral_univ, setIntegral_univ] at hj
  rw [μ, integral_smul_measure, integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hu.vanish),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hv.vanish), hj]
  simp only [he, detD]

/-- For norm control we bound both the forward weight and the adjoint weight. -/
lemma map_pull (m : Mode) (bφ : Box φ) (bψ : Box ψ) (hφ : Continuous φ)
    (hψ : Continuous ψ) (hg : Continuous g) (dh : Differentiable ℝ h)
    (lg : Function.LeftInverse h g) (lh : Function.LeftInverse g h)
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, |mask φ ψ g x| ≤ c)
    (hb : ∀ y, |mask ψ φ h y| * |detD h y| ≤ c) :
    ToneMap m c (pull φ ψ g (E := E)) := by
  refine ⟨hc, fun hu => cp_pull bφ hφ hψ hg hu.1, ?_, ?_, ?_, ?_⟩
  · intro u v _ _; funext x
    exact smul_add ..
  · intro u a _; funext x
    exact smul_comm ..
  · intro u _ hu
    let v y := |mask φ ψ g (h y)| * (|mask ψ φ h y| * |detD h y|) * ‖u y‖ ^ 2
    have ht : (∫ x, ‖pull φ ψ g u x‖ ^ 2 ∂μ d) = ∫ y, v y ∂μ d := by
      refine Eq.trans ?_ (transfer dh lh lg (u := fun x => ‖raw φ ψ g u x‖ ^ 2)
        ((raw_box bφ ψ g u).mono (by simp)) (bψ.mono (fun x he => by simp [v, mask, he])) ?_)
      · exact integral_congr_ae ((ae_cube d).mono fun x hx => by simp [pull, rep_of_mem hx])
      · intro y
        simp only [v, raw, mask, lh y, norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul]
        ring
    have he : (∫ y, v y ∂μ d) ≤ c ^ 2 * (∫ y, ‖u y‖ ^ 2 ∂μ d) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun y => show 0 ≤ v y by unfold v; positivity)
        (integrable_μ (continuous_const.mul (hu.1.norm.pow _))) (.of_forall fun y => ?_)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (hf _) (hb _) (by positivity) hc).trans_eq
        (sq c).symm) (sq_nonneg _)
    simpa only [mass, sqrt_mul (sq_nonneg c), sqrt_sq hc] using sqrt_le_sqrt (ht.trans_le he)
  · intro u r _ _ hu x
    rw [pull, raw, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hf _) (hu _) (norm_nonneg _) hc

end

section coord

variable {K : Scale} {φ ψ : ℋ (X d → ℝ)} {g h : ℋ (X d → X d)}
  {x : ℋ (X d)}

lemma Both.symm (hb : Both K φ ψ g h) : Both K ψ φ h g := ⟨hb.2, hb.1⟩

lemma Both.det (hb : Both K φ ψ g h) (hx : Ev (x ∈ tsupport φ ∧ g x ∈ tsupport ψ)) :
    K.g.Sym ⊤ (fun y => |detD g y|) x (fun _ => 1) 1 := by
  refine sym_abs (sym_det (hb.1.sharp _ hx)) ?_
  evt [hb.1.diff, hb.2.diff, hb.1.inv] with dg dh he
  exact det_ne dg dh he x

lemma Side.cont (hs : Side K φ ψ g h) : Ev (Continuous φ) := by
  simp only [continuous_iff_continuousAt]
  exact Ev.forall_iff.mpr fun x => ((hs.mask x).uc 0 le_top).mono fun h => h.continuousAt

/-- If the expression vanishes when the joint mask vanishes, enough
to prove symbolic estimates on the overlap of the two supports. -/
lemma Both.of_overlap (hb : Both K φ ψ g h) {f : ℋ (X d → E)} {r s : ℋ ℝ}
    (hz : ∀ [Cur] y, mask φ ψ g y = 0 → f y = 0)
    (hf : Ev (x ∈ tsupport φ ∧ g x ∈ tsupport ψ) → K.g.Sym ⊤ f x (fun _ => r) s) :
    K.g.Sym ⊤ f x (fun _ => r) s := by
  by_cases hx : Ev (x ∈ tsupport φ ∧ g x ∈ tsupport ψ)
  · exact hf hx
  refine Gauge.Sym.zero.congr ?_
  evt [Ev.not_iff.mpr hx, hb.1.diff] with hx dg
  apply Eventually.mono _ hz
  exact notMem_tsupport_iff_eventuallyEq.mp fun h => hx
    ⟨tsupport_mul_subset_left h,
      tsupport_comp_subset_preimage ψ dg.continuous (tsupport_mul_subset_right h)⟩

lemma Both.mask_sym (hb : Both K φ ψ g h) (x : ℋ (X d)) :
    K.g.Sym ⊤ (mask φ ψ g) x (fun _ => 1) 1 := by
  refine hb.of_overlap (fun _ => id) fun hx => ?_
  have h := (hb.2.mask (g x)).comp (f := g) (hb.1.sharp _ hx).drift.fits_one
  exact ((hb.1.mask x).mul h).mono (by dominance)

lemma Both.adj_sym (hb : Both K φ ψ g h) (x : ℋ (X d)) :
    K.g.Sym ⊤ (fun y => mask φ ψ g y * |detD g y|) x (fun _ => 1) 1 :=
  hb.of_overlap (fun _ h => by simp [h]) fun hx =>
    ((hb.mask_sym x).mul (hb.det hx)).mono (by dominance)

variable {r s : ℋ ℝ} {f : ℋ (X d → E)}

lemma Both.raw_sym (hb : Both K φ ψ g h) (hr : K.g.Dom (1 : ℋ ℝ) r)
    (hf : K.g.Sym ⊤ f (g x) (fun _ => r) s) :
    K.g.Sym ⊤ (raw φ ψ g f) x (fun _ => r) s :=
  hb.of_overlap (fun _ h => by simp [raw, h]) fun hx =>
    (((hb.mask_sym x).cost (fun _ => hr)).smul
      (hf.comp (f := g) ((hb.1.sharp x hx).drift.raise_unit hr).fits_inv)).mono (by dominance)

lemma Both.pull_sym (hb : Both K φ ψ g h) (hr : K.g.Dom (1 : ℋ ℝ) r)
    (hf : ∀ y : ℋ (X d), K.g.Sym ⊤ f y (fun _ => r) s) (x : ℋ (X d)) :
    K.g.Sym ⊤ (pull φ ψ g f) x (fun _ => r) s :=
  sym_rep (hb.1.box.mono fun b => raw_box b ψ g f) (hb.raw_sym hr (hf _))

/-! ## Band preservation -/

variable {a b : ℝ}

def test (φ ψ : X d → ℝ) (g : X d → X d) (k : Z d) (x : X d) :=
  |detD g x| • raw φ ψ g (wave (-lat k)) x

lemma Both.test_sym (hb : Both K φ ψ g h)
    (hb0 : 0 ≤ b) {k : ℋ (Z d)} (hk : K.Bd b (wt k)) (x : ℋ (X d)) :
    K.g.Sym ⊤ (test φ ψ g k) x (fun _ => K.val ^ b) (K.val ^ (0 : ℝ)) := by
  refine hb.of_overlap (fun _ h => by simp [test, raw, h]) fun hx => ?_
  have hr : K.g.Dom (1 : ℋ ℝ) (K.val ^ b) := by dominance only [hb0]
  refine (((hb.det hx).cost (fun _ => hr)).smul
    (hb.raw_sym hr ((K.g.sym_wave (-lat k) (g x)).cost ?_))).mono (by dominance)
  intro i
  have : Ev (‖(-lat k) i‖ ≤ wt k) := Ev.all fun [Cur] => by
    rw [Pi.neg_apply, norm_neg]
    exact (norm_le_pi_norm _ _).trans (norm_le_br _)
  dominance only [this, hk]

lemma test_box {φ : X d → ℝ} (hφ : Box φ) (ψ : X d → ℝ) (g : X d → X d) (k : Z d) :
    Box (test φ ψ g k) :=
  hφ.mono fun x he => by simp [test, raw, mask, he]

lemma Both.test_band (hb : Both K φ ψ g h)
    (hb0 : 0 ≤ b) {k : ℋ (Z d)} (hk : K.Bd b (wt k)) :
    K.BandT 0 b (fun x => test φ ψ g k (rep x)) := by
  refine Scale.BandT.of_sym (Ev.all fun x i => by simp only [per_rep x i]) 0 hb0 fun x =>
    sym_rep (hb.1.box.mono fun h => test_box h ψ g k) (hb.test_sym hb0 hk _)

lemma Both.adjoint (hb : Both K φ ψ g h)
    (u : ℋ (X d → ℂ)) (k : ℋ (Z d)) :
    Ev (fc (pull φ ψ g u) k =
      fc (fun y => u y * test ψ φ h k (rep y)) 0) := by
  evt [hb.2.diff, hb.2.inv, hb.1.inv, hb.1.box, hb.2.box] with dh lh lg bφ bψ
  unfold fc
  simp only [lat_zero, neg_zero, wave_zero_left, one_mul]
  calc
    _ = ∫ x, wave (-lat k) x * raw φ ψ g u x ∂μ d :=
      integral_congr_ae ((ae_cube d).mono fun x hx => by simp [pull, rep_of_mem hx])
    _ = ∫ y, u y * test ψ φ h k y ∂μ d := by
      refine transfer dh lh lg (bφ.mono ?_) (bψ.mono ?_) ?_
      · intro x hx; simp [raw, mask, hx]
      · intro y hy; simp [test, raw, mask, hy]
      · intro y
        simp only [test, raw, mask, lh y, Complex.real_smul, Complex.ofReal_mul]
        ring
    _ = _ := integral_congr_ae ((ae_cube d).mono fun y hy => by simp [rep_of_mem hy])

lemma uniform {I E : Type} [Norm E] {u : ℋ (I → E)} (hu : ∀ i : ℋ I, K.Modt (u i)) :
    ∃ b : ℝ, ∀ i : ℋ I, K.Bd b (u i) := by
  obtain ⟨b, h⟩ := Scale.Modt.uniform (f := u) (Sat.const True) (fun i _ => hu i)
  exact ⟨b, fun i => .of_le (h i trivial)⟩

lemma Both.upper [FiniteDimensional ℝ E]
    (hb : Both K φ ψ g h) (hb0 : 0 ≤ b) (hf : K.BandT a b f) :
    K.BandT 0 b (pull φ ψ g f) := by
  obtain ⟨c, hc⟩ := uniform (u := f) hf.reg.val
  exact .of_sym (Ev.all (per_pull _ _ _ _)) c hb0
    (hb.pull_sym (by dominance only [hb0]) (hf.sym hc))

lemma Both.lower (hb : Both K φ ψ g h) {u : ℋ (X d → ℂ)}
    (hu : K.BandT a b u) {k : ℋ (Z d)} (hn : ¬ K.Negl (fc (pull φ ψ g u) k)) :
    K.Lo a (wt k) := by
  by_contra hl
  obtain ⟨c, hc, hk⟩ := Scale.not_lo_iff.mp hl
  have hw : Ev (1 ≤ wt k) := Ev.all (one_le_wt _)
  have hc0 : 0 ≤ c := by dominance only [hw, hk]
  have hlo := ((hu.mul_low (hb.symm.test_band hc0 hk) hc).freq (k := 0)
    (fun he => hn (he.congr ((hb.adjoint u k).mono Eq.symm)))).1
  exact (not_le_of_gt (hc0.trans_lt hc)) (hlo.le (K.const_bd _))

lemma Both.scalar_band (hb : Both K φ ψ g h) {u : ℋ (X d → ℂ)}
    (hu : K.BandT a b u) : K.BandT a b (pull φ ψ g u) := by
  rcases le_or_gt 0 b with hb0|hb0
  · have h := hb.upper hb0 hu
    exact .of_freq h.reg (fun k hn => ⟨hb.lower hu hn, (h.freq hn).2⟩)
  · have h := hb.upper le_rfl (hu.mono le_rfl hb0.le)
    refine Scale.BandT.zero.congr_negl h.reg fun x => ?_
    have hm := (hb.mask_sym (rep x)).val
    have hn := hu.max_zero.negl_of_lt (hb0.trans_le (le_max_right ..)) (g (rep x))
    unfold pull raw
    dominance only [hm, hn]

lemma Both.band [FiniteDimensional ℝ E]
    (hb : Both K φ ψ g h) (hf : K.BandT a b f) :
    K.BandT a b (pull φ ψ g f) :=
  .of_scalar (fun L => (hb.scalar_band (hf.clm L)).congr
    (Ev.all (by intro; funext; simp [pull, raw])))

/-! ## Spatial tone preservation -/

lemma Both.mask_bd (hb : Both K φ ψ g h) (x : ℋ (X d)) :
    K.Bd 0 (mask φ ψ g x) := by dominance only [(hb.mask_sym x).val]

lemma Both.adj_bd (hb : Both K φ ψ g h) (x : ℋ (X d)) :
    K.Bd 0 (mask φ ψ g x * |detD g x|) := by dominance only [(hb.adj_sym x).val]

lemma Both.toneS [FiniteDimensional ℝ E] {P A B : ℋ Type}
    [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] {m : Mode} {e : ℝ}
    (hb : Both K φ ψ g h) {u : ℋ (P → A → B → X d → E)} (hu : ToneS K m e u) :
    ToneS K m e (fun p i j => pull φ ψ g (u p i j)) := by
  refine ToneS.close fun b hbe => ?_
  rw [← sub_add_cancel b e]
  refine hu.map ?_ (K.pow_mag (b-e)).bd
  have hf : Ev (∀ x, |mask φ ψ g x| ≤ K.val ^ (b-e)) :=
    Ev.forall_iff.mpr fun x => hb.mask_bd x _ (sub_pos.mpr hbe)
  have ha : Ev (∀ y, |mask ψ φ h y| * |detD h y| ≤ K.val ^ (b-e)) := by
    refine Ev.forall_iff.mpr fun y => ?_
    simpa [Real.norm_eq_abs] using hb.symm.adj_bd y _ (sub_pos.mpr hbe)
  evt [hf, ha, hb.1.box, hb.2.box, hb.1.cont, hb.2.cont, hb.1.diff, hb.2.diff, hb.1.inv, hb.2.inv] with
    hf ha bφ bψ cφ cψ dg dh ig ih
  exact map_pull m bφ bψ cφ cψ dg.continuous dh ig ih (Real.rpow_nonneg K.pos.le _) hf ha

end coord

/-! ## Slicing -/

def Timed (g : X 4 → X 4) : Prop :=
  ∀ x y : X 4, x 0 = y 0 → g x 0 = g y 0

lemma drift_cons {P : Gauge} (t : ℋ ℝ) (x : ℋ (X d)) :
    P.Drift ⊤ (X.cons t) x (fun _ => 1) 1 :=
  ((Gauge.Drift.const t).prodMk Gauge.Drift.id).clm
    (X.consEquiv d).toContinuousLinearEquiv.toContinuousLinearMap

def subg (g : X 4 → X 4) (t : ℝ) (y : X 3) := X.tail (g (X.cons t y))

lemma support_slice {φ : X 4 → ℝ} {t : ℝ} {y : X 3}
    (hy : y ∈ tsupport (fun y => φ (X.cons t y))) :
    X.cons t y ∈ tsupport φ :=
  tsupport_comp_subset_preimage φ (f := X.cons t) (by fun_prop) hy

lemma rep_cons (t : ℝ) (x : X d) :
    rep (X.cons t x) =
      X.cons (rep (X.cons t (0 : X d)) 0) (rep x) := by
  let l : Z (d+1) := Fin.cons (wind (X.cons t (0 : X d)) 0) (wind x)
  have he : X.cons t x + step l =
      X.cons (rep (X.cons t (0 : X d)) 0) (rep x) := by
    funext i
    cases i using Fin.cases <;> simp [rep, step_apply, l]
  rw [← per_rep _ l, he]
  apply rep_of_mem
  intro i
  cases i using Fin.cases with
  | zero => rw [X.cons_zero]; exact rep_mem _ _
  | succ i => rw [X.cons_succ]; exact rep_mem _ _

variable {K : Scale} {φ ψ : ℋ (X 4 → ℝ)} {g h : ℋ (X 4 → X 4)}

lemma Side.slice (hs : Side K φ ψ g h) {t s : ℋ ℝ}
    (he : Ev (∀ y : X 3, X.cons s (subg g t y) = g (X.cons t y))) :
    Side K (fun y => φ (X.cons t y)) (fun y => ψ (X.cons s y))
      (subg g t) (subg h s) := by
  constructor
  · refine hs.box.mono fun hb y hy => ?_
    have := hb _ (support_slice hy)
    rw [X.norm_cons] at this
    exact (le_max_right ..).trans_lt this
  · exact fun y => (hs.mask _).comp (drift_cons t y).fits_one
  · exact hs.diff.mono fun dg => by unfold subg; fun_prop
  · evt [hs.inv, he] with hi he
    intro y
    rw [subg, he y, hi _, X.tail_cons]
  · intro y hy
    refine ((hs.sharp _ ?_).comp (drift_cons t y).fits_one).clm (X.tailL 3)
    evt [he, hy]
    exact ⟨support_slice hy.1, he y ▸ support_slice hy.2⟩

lemma Both.tone [FiniteDimensional ℝ E] {P A B : ℋ Type}
    [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] {m : Mode} {e : ℝ}
    (hb : Both K φ ψ g h) (tg : Ev (Timed g)) (th : Ev (Timed h))
    {u : ℋ (P → A → B → X 4 → E)} (hu : ToneT K m e u) :
    ToneT K m e (fun p i j => pull φ ψ g (u p i j)) := by
  refine ⟨?_, ?_, fun hm => hb.toneS (hu.slab hm)⟩
  · evt [hb.1.box, hb.1.cont, hb.2.cont, hb.1.diff, hu.cper] with b c d g' cu
    exact fun _ _ _ => cp_pull b c d g'.continuous (cu ..).1
  intro hm t
  let r : ℋ ℝ := rep (X.cons t (0 : X 3)) 0
  let s : ℋ ℝ := g (X.cons r 0) 0
  have he : Ev (∀ y : X 3, X.cons s (subg g r y) = g (X.cons r y)) := by
    evt [tg]
    intro y
    rw [show s = g (X.cons r y) 0 from tg _ _ (by simp), subg, X.cons_tail]
  have he' : Ev (∀ y : X 3, X.cons r (subg h s y) = h (X.cons s y)) := by
    evt [th, hb.1.inv] with th hi
    intro y
    have : h (X.cons s y) 0 = r := by
      rw [th _ (g (X.cons r 0)) (X.cons_zero ..), hi _, X.cons_zero]
    exact this ▸ X.cons_tail _
  refine (Both.toneS ⟨hb.1.slice he, hb.2.slice he'⟩ (hu.slice hm s)).congr ?_
  evt [he]
  funext p i j y
  rw [pull, pull, rep_cons]
  simp only [raw, mask, he]
  rfl

end

/-! ## Annular localization -/

section

open Filter Topology DSS Stat Torus Real

variable {d : ℕ} {φ ψ : X d → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Scale}

lemma box_of (hw : Window φ) : Box φ := fun _ h => (hw.supp h).1

lemma sym_cut (hw : Window φ) (x : ℋ (X d)) :
    K.g.Sym ⊤ φ x (fun _ => 1) 1 := by
  constructor
  · exact fun n _ => Ev.all ((hw.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  · intro w _ _
    obtain ⟨r, h⟩ := CBd.exists_of_compact (k := w.length) hw.compact
      (hw.smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
    exact .of_const (C := r) (Ev.all (by intro; simpa using h.bound w le_rfl x))

lemma len_cut (hw : Window φ) {x : ℋ (X d)} (hx : Ev (x ∈ tsupport φ)) :
    K.Mag 0 (len x) := by
  have hc := (box_of hw).compact
  have he : (tsupport φ).Nonempty := hx.exists.elim fun _ hx => ⟨_, hx⟩
  obtain ⟨a, ha, hs⟩ := hc.exists_isMinOn he continuous_len.continuousOn
  obtain ⟨b, _, hb⟩ := hc.exists_isMaxOn he continuous_len.continuousOn
  have : 0 < len a := len_pos.mpr (hw.supp ha).2
  have h : Ev (0 ≤ len x) := Ev.all (len_nonneg _)
  have hl : Ev (len a ≤ len x) := hx.mono fun hx => hs hx
  have hr : Ev (len x ≤ len b) := hx.mono fun hx => hb hx
  dominance only [this, h, hl, hr, K.const_bd (len b)]

lemma id_cut (hw : Window φ) {x : ℋ (X d)} (hx : Ev (x ∈ tsupport φ)) :
    K.g.Sym ⊤ (fun y => y) x (fun _ => 1) 1 := by
  refine Gauge.Drift.id.sym ?_
  exact .of_const (C := π) (hx.mono fun hx => by simpa using (box_of hw _ hx).le)

lemma side_scale (hw : Window φ) (hw' : Window ψ) {c c' : ℋ ℝ}
    (hc : Ev (c' * c = 1)) :
    Side K φ ψ (fun x => c • x) (fun x => c' • x) := by
  refine ⟨Ev.all (box_of hw), sym_cut hw, Ev.all (by intro; fun_prop),
    hc.mono (fun h x => by simp [smul_smul, h]), ?_⟩
  intro x hx
  have hl := len_cut (K := K) hw (x := x) (hx.mono And.left)
  have hr := len_cut (K := K) hw' (x := c • x) (hx.mono And.right)
  simp only [len_smul] at hr
  have hc : K.g.Dom c 1 := by dominance only [hl, hr]
  exact ((Gauge.Sym.const hc).smul (id_cut hw (hx.mono And.left))).mono (by dominance)

def dil (k : ℤ) (x : X d) := (2 : ℝ) ^ k • x

lemma both_dil (hw : Window φ) (hw' : Window ψ) (k : ℋ ℤ) :
    Both K φ ψ (dil k) (dil (-k)) :=
  ⟨side_scale hw hw' (Ev.all (by intro; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp)),
    side_scale hw' hw (Ev.all (by intro; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp))⟩

lemma timed_dil (k : ℤ) : Timed (dil k) := fun x y h => by simp [dil, h]

lemma loc_rep (hw : Window φ) (s : ℤ) (u : X d → E) (x : X d) :
    loc φ s u x = φ (rep x) • patch s u (rep x) :=
  (per_loc _ _ _ x (wind x)).symm.trans (hw.loc_apply s u (rep_mem x))

lemma exists_layers (hw : Window φ) (hw' : Window ψ) :
    ∃ t : Finset ℤ, ∀ i, i ∉ t → ∀ x, φ x ≠ 0 → ψ (dil (-i) x) = 0 := by
  obtain t := hw'.finite_on (box_of hw).compact (fun h => (hw.supp h).2 rfl)
  refine ⟨t.toFinset.image Neg.neg, fun i hi x hx => by_contra fun hn => hi ?_⟩
  exact Finset.mem_image.mpr ⟨-i, t.mem_toFinset.mpr ⟨x, subset_tsupport φ hx, hn⟩, neg_neg i⟩

lemma loc_glue (hw : Window φ) {t : Finset ℤ}
    (ht : ∀ i, i ∉ t → ∀ x, φ x ≠ 0 → ψ (dil (-i) x) = 0)
    (u : ℤ → X d → E) (s : ℤ) (x : X d) :
    loc φ s (glue ψ u) x =
      ∑ i ∈ t, pull φ ψ (dil (-i)) (u (i+s)) x := by
  rw [loc_rep hw, patch_glue]
  by_cases hx : φ (rep x) = 0
  · simp [pull, raw, mask, hx]
  rw [glue, tsum_eq_sum (s := t), Finset.smul_sum]
  · simp only [pull, raw, mask, dil, patch, mul_smul]
  · intro i hi
    rw [show patch (-i) ψ (rep x) = 0 from ht i hi (rep x) hx, zero_smul]

variable [FiniteDimensional ℝ E] {a b : ℝ}

lemma band_glue (hw : Window φ) (hw' : Window ψ)
    {u : ℋ (ℤ → X d → E)} (hu : ∀ i : ℋ ℤ, K.BandT a b (u i)) (s : ℋ ℤ) :
    K.BandT a b (loc φ s (glue ψ u)) := by
  obtain ⟨t, ht⟩ := exists_layers hw hw'
  refine (Scale.BandT.finsetSum
    (f := fun i => pull φ ψ (dil (-i)) (u (i+s))) (t := t) (K.const_bd _).modt
    (fun i _ => (both_dil hw hw' (-i)).band (hu (i+s)))).congr ?_
  exact Ev.all fun [Cur] => (funext (loc_glue hw ht u s)).symm

lemma band_loc {u : ℋ (X d → E)} (hu : K.Band a b u)
    (hw : Window φ) (s : ℋ ℤ) :
    K.BandT a b (loc φ s u) :=
  (band_glue hw window_χ (u := fun i => loc χ i u) hu s).congr
    (Ev.all fun [Cur] => hw.loc_congr s (fun _ hx => glue_loc _ hx))

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  {m : Mode} {e : ℝ} {φ ψ : X 4 → ℝ}

lemma tone_glue (hw : Window φ) (hw' : Window ψ)
    {u : ℋ (P → A → B → ℤ → X 4 → E)}
    (hu : ∀ i : ℋ ℤ, ToneT K m e (fun p a b => u p a b i)) (s : ℋ ℤ) :
    ToneT K m e (fun p a b => loc φ s (glue ψ (u p a b))) := by
  obtain ⟨t, ht⟩ := exists_layers hw hw'
  rw [← zero_add e]
  refine (ToneT.finsetSum (s := t)
    (u := fun i p a b => pull φ ψ (dil (-i)) (u p a b (i+s))) (K.const_bd _)
    (fun i _ => (both_dil hw hw' (-i)).tone
      (Ev.all (timed_dil _)) (Ev.all (timed_dil _)) (hu (i+s)))).congr ?_
  apply Ev.all; intro; funext p a b
  exact (funext (loc_glue hw ht _ _)).symm

lemma tone_loc {u : ℋ (P → A → B → X 4 → E)}
    (hu : ∀ s : ℋ ℤ, ToneT K m e (fun p a b => loc χ s (u p a b)))
    (hw : Window φ) (s : ℋ ℤ) :
    ToneT K m e (fun p a b => loc φ s (u p a b)) := by
  refine (tone_glue hw window_χ (u := fun p a b i => loc χ i (u p a b)) hu s).congr ?_
  apply Ev.all; intro; funext p a b
  exact hw.loc_congr _ fun _ hx => glue_loc _ hx

end

/-! ## From packet regularity to Sobolev and joint continuity -/

section
open scoped Sat.Tactic

open Filter Topology Torus Real

variable {d : ℕ} {K : Scale} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : ℋ Type} [∀ [Cur], Nonempty P]
variable {f : ℋ (P → X d → E)}

lemma uniformCBd (hf : ∀ p : ℋ P, K.RegT (f p)) (k : ℕ) :
    ∃ b : ℝ, Ev (∀ p, CBd k (f p) (K.val ^ b)) := by
  have : ∃ n : ℕ, ∀ p : ℋ P, True → Ev (CBd k (f p) (K.val ^ (n : ℝ))) := by
    apply (Sat.const True).uniform
      (Q := fun n (p : ℋ P) => Ev (CBd k (f p) (K.val ^ (n : ℝ))))
    · intro n
      sati
    · intro p i j hij h
      exact h.mono fun h => h.mono
        (rpow_le_rpow_of_exponent_le K.one_lt.le (Nat.cast_le.mpr hij))
    · intro p _
      obtain ⟨b, hb⟩ := (hf p).cBd k
      obtain ⟨n, hn⟩ := exists_nat_gt b
      exact ⟨n, hb.mono fun h => h.mono (rpow_le_rpow_of_exponent_le K.one_lt.le hn.le)⟩
  obtain ⟨n, hn⟩ := this
  exact ⟨n, Ev.forall_dep.mpr fun p => hn p trivial⟩

lemma cbd_sob [FiniteDimensional ℝ E] {f : X d → E} {k : ℕ} {r : ℝ}
    (hp : Per f) (hc : CBd k f r) :
    Torus.Bd k f ((1+d)^k * r) := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, pow_zero, one_mul]
    exact (CPer.bd_mass ⟨hc.continuous, hp⟩).mono (mass_le hc.continuous hc.le)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    have h : ContDiff ℝ 1 f := (hc.lower (show 1 ≤ _ from Nat.succ_pos k)).reg
    refine ((ih hp (hc.lower (Nat.le_succ k))).of_pd h
      (fun i => ih (hp.pd i) (hc.pd i))).mono ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    exact le_of_eq (by ring)

lemma uniformSob [FiniteDimensional ℝ E] (hf : ∀ p : ℋ P, K.RegT (f p)) (s : ℝ) :
    ∃ r : ℋ ℝ, K.Modt r ∧ Ev (∀ p, Torus.Bd s (f p) r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s
  obtain ⟨b, hb⟩ := uniformCBd hf k
  refine ⟨_, ((K.const_bd ((1+(d : ℝ))^k)).mul (K.pow_mag b).bd).modt, Ev.forall_dep.mpr fun p => ?_⟩
  evt [hb, (hf p).per] with hc hp
  exact (cbd_sob hp (hc p)).lower hk.le

lemma jointT [∀ [Cur], TopologicalSpace P] (hf : ∀ p : ℋ P, K.RegT (f p))
    (hc : Ev (Continuous f)) (k : ℕ) :
    Ev (∀ p x, Joint k f p x) := by
  obtain ⟨b, hb⟩ := uniformCBd hf (k+1)
  evt [hc, hb]
  intro p x
  refine Joint.of_locally_bounded hc _ isOpen_univ ?_ ?_ x trivial p
  · intro p x _
    simpa only [Nat.cast_add, Nat.cast_one] using! (hb p).cAt x
  · intro j hj x _
    have hj' : j ≤ k+1 := by exact_mod_cast hj
    exact ⟨_, .of_forall fun y p =>
      let hc := (hb p).lower hj'
      FiniteDifference.iter_bound (hc.cAt y) hc.nonneg (fun w hw => hc.bound _ hw.le y)⟩

variable [FiniteDimensional ℝ E]

lemma uniformUb (hf : ∀ p : ℋ P, K.Reg (f p)) (s : ℝ) :
    ∃ r : ℋ ℝ, K.Modt r ∧ Ev (∀ p, DSS.Ub s (f p) r) := by
  obtain ⟨r, hr, h⟩ := uniformSob (f := fun x : P × ℤ => DSS.loc DSS.χ x.2 (f x.1))
    (fun x => hf x.1 x.2) s
  exact ⟨r, hr, h.mono fun h p i => h (p, i)⟩

lemma joint [∀ [Cur], TopologicalSpace P] (hf : ∀ p : ℋ P, K.Reg (f p))
    (hc : Ev (Continuous f)) (k : ℕ) :
    Ev (∀ p x, x ≠ 0 → Joint k f p x) := by
  let s : ℝ := d+k+2
  obtain ⟨r, _, hu⟩ := uniformUb hf s
  obtain ⟨c, _, he⟩ := DSS.ub_embed d E s (k+1) (by unfold s; push_cast; price)
  evt [hc, hu]
  intro p x hx
  refine Joint.of_locally_bounded hc {0}ᶜ isClosed_singleton.isOpen_compl ?_ ?_ x hx p
  · intro p x hx
    simpa only [Nat.cast_add, Nat.cast_one] using! (he (hu p)).reg x hx
  · intro j hj x hx
    have hl := len_pos.mpr (show x ≠ 0 from hx)
    refine ⟨c * r / ((len x / 2)^j), ?_⟩
    filter_upwards [continuous_len.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hl))] with y hy
    change len x / 2 < len y at hy
    intro p
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy.le j)
      (norm_nonneg _)).trans ((he (hu p)).bound j y (by exact_mod_cast hj)
        (len_pos.mp ((half_pos hl).trans hy)))

end

/-! ## Global Sym estimates -/

open Filter Topology DSS Torus Real

variable {d : ℕ} {K : Scale} {a b c : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (X d → E)}

def Inner (x : X d) : Prop := len x ∈ Set.Ioo (1/2) 2

lemma dil_neg (i : ℤ) (x : X d) : dil (-i) (dil i x) = x := by
  rw [dil, dil, smul_smul, zpow_neg, inv_mul_cancel₀ (by positivity), one_smul]

lemma Inner.one {x : X d} (hx : Inner x) : χBig x = 1 := by
  obtain ⟨_, _⟩ := hx
  exact (χBig_one (x := x) ⟨by price, by price⟩).self_of_nhds

lemma Inner.read {x : X d} (hx : Inner x) (f : X d → E) (i : ℤ) :
    loc χBig i f x = f (dil i x) := by
  have hm := (box_of window_χBig).mem (show χBig x ≠ 0 from hx.one.symm ▸ one_ne_zero)
  rw [window_χBig.loc_apply i f hm, hx.one, one_smul]
  rfl

lemma findInner {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    ∃ i : ℋ ℤ, Ev (Inner (dil i x)) := by
  refine (Ev.exists_iff (r := fun i => Inner (dil i x))).mp ?_
  evt [hx]
  obtain ⟨i, hi⟩ := exists_patch_χ hx
  have : χ (dil i x) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hi)
  exact ⟨i, tsupport_χ (subset_tsupport _ this)⟩

lemma sym_dilate {G : Gauge} {x : ℋ (X d)} {a b c r : ℋ ℝ}
    (hf : G.Sym ⊤ f (r • x) (fun _ => a) c) (h : G.Dom (a*r) b) :
    G.Sym ⊤ (fun y => f (r • y)) x (fun _ => b) c := by
  refine hf.comp (f := fun y => r • y) ?_
  refine Gauge.Fits.of_linear (r • ContinuousLinearMap.id ℝ (X d)) ?_
  intro i j
  simp only [smul_apply, ContinuousLinearMap.id_apply,
    map_smul, Axes.coord_axis, smul_eq_mul]
  by_cases e : j = i
  · simpa [e]
  · simp only [e, ↓reduceIte, mul_zero]
    dominance

lemma of_sym (hb : 0 ≤ b)
    (hf : ∀ x : ℋ (X d), Ev (x ≠ 0) →
      K.g.Sym ⊤ f x (fun _ => K.val ^ b / len x) (K.val ^ c)) :
    K.Band 0 b f := by
  intro i
  refine .of_sym (Ev.all (per_loc _ _ _)) c hb fun x => ?_
  simp only [show ∀ f : X d → E, ∀ i, loc χ i f =
    fun x => χ (rep x) • patch i f (rep x) from
    fun _ _ => funext (loc_rep window_χ _ _)]
  refine sym_rep (f := fun y => χ y • patch i f y)
    (Ev.all ((box_of window_χ).mono (fun y h => by simp [h]))) ?_
  by_cases hx : Ev (rep x ∈ tsupport χ)
  · have hne : Ev ((2 : ℝ) ^ i • rep x ≠ 0) :=
      hx.mono fun hx => smul_ne_zero (by positivity) (window_χ.supp hx).2
    have hm := len_cut (K := K) window_χ hx
    have hs : K.g.Sym ⊤ (patch i f) (rep x) (fun _ => K.val ^ b) (K.val ^ c) := by
      refine sym_dilate (hf _ hne) ?_
      simp only [len_smul]
      dominance only [hm]
    exact (((sym_cut window_χ _).cost (fun _ => by dominance only [hb])).smul hs).mono
      (by dominance)
  · exact Gauge.Sym.zero.congr ((Ev.not_iff.mpr hx).mono fun h =>
      (notMem_tsupport_iff_eventuallyEq.mp h).mono fun y hy => by simp [hy])

lemma bd_loc (hf : ∀ y : ℋ (X d), K.Bd c (f y)) {φ : X d → ℝ} (hw : Window φ)
    (i : ℋ ℤ) (x : ℋ (X d)) :
    K.Bd c (loc φ i f x) := by
  simp only [loc_rep hw, patch]
  dominance! only [(sym_cut (K := K) hw (rep x)).val, hf ((2 : ℝ)^i • rep x)]

lemma sym [FiniteDimensional ℝ E] (hb : K.Band a b f)
    (hf : ∀ y : ℋ (X d), K.Bd c (f y)) {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    K.g.Sym ⊤ f x (fun _ => K.val ^ b / len x) (K.val ^ c) := by
  obtain ⟨i, hi⟩ := findInner hx
  have h := (band_loc hb window_χBig (-i)).sym (bd_loc hf window_χBig _) (dil i x)
  have hw : K.Mag 0 (len (dil i x)) :=
    len_cut window_χBig (hi.mono fun hi => subset_tsupport _
      (show χBig (dil i x) ≠ 0 by rw [hi.one]; norm_num))
  simp only [dil, len_smul] at hw
  refine (sym_dilate (x := x) (r := (2 : ℝ)^i) h ?_).congr ?_
  · dominance! only [hw]
  · evt [hi]
    have hc : Continuous (fun y : X d => len (dil i y)) :=
      continuous_len.comp (by unfold dil; fun_prop)
    filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hi)] with y hy
    exact ((Inner.read hy f (-i)).trans (congrArg f (dil_neg i y))).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile
