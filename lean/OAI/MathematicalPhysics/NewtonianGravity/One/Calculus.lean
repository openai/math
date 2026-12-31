module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Calculus for moderate $C^k$ bounds

See `Tame` and `TameJet`. Two layers: the pointwise jet calculus, then
the tube calculus, amounting to the pointwise version on `micro`.
Composition on tubes uses a derivative (via the mean value theorem).
This makes the inner function send one tube into the next, enabling
direct composition, with no need to keep track of radii.
-/

public section
noncomputable section
open Filter Topology Metric Set
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι κ : Type*} {l : Filter ι} {a b : ι → ℝ} {k k' : ℕ}
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {x x' : ι → E} {f f' : ι → E → F} {g : ι → E → G} {w v : ι → ℝ}

namespace TameJet

@[elab_without_expected_type]
theorem reindex (h : TameJet k l a x f w) {p : κ → ι} {l' : Filter κ} (hp : Tendsto p l' l) :
    TameJet k l' (a ∘ p) (x ∘ p) (f ∘ p) (w ∘ p) :=
  ⟨h.bound.imp fun _ hn => hp.eventually hn⟩

theorem cd (h : TameJet k l a x f w) :
    ∀ᶠ i in l, ContDiffAt ℝ k (f i) (x i) :=
  h.bound.choose_spec.mono fun _ hi => hi.contDiffAt

theorem modLe (h : TameJet k l a x f w) : ModLe l a (fun i => f i (x i)) w :=
  h.bound.imp fun _ hn => hn.mono fun _ hi => hi.norm_le

theorem moderate (h : TameJet k l a x f) : Moderate l a (fun i => f i (x i)) := h.modLe

theorem of_bound (hb : ModLe l a b w)
    (h : ∀ᶠ i in l, CBound k (f i) (x i) (b i)) :
    TameJet k l a x f w :=
  ⟨hb.imp fun _ hn => (h.and hn).mono fun _ ⟨hi, hi'⟩ =>
    hi.mono ((le_abs_self _).trans hi')⟩

theorem exists_bound (h : TameJet k l a x f w) :
    ∃ b : ι → ℝ, ModLe l a b w ∧ ∀ᶠ i in l, CBound k (f i) (x i) (b i) := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨_, ⟨n, hn.mono fun _ hi => (abs_of_nonneg hi.nonneg).le⟩, hn⟩

theorem scale (h : TameJet k l a x f w) (hab : Subscale l a b) :
    TameJet k l b x f w :=
  let ⟨_, hb, hb'⟩ := h.exists_bound
  .of_bound (hb.scale hab) hb'

theorem mono (h : TameJet k l a x f v) (hvw : ModLe l a v w) :
    TameJet k l a x f w :=
  let ⟨_, hb, hb'⟩ := h.exists_bound
  .of_bound (hb.trans hvw) hb'

theorem unit (h : TameJet k l a x f w) (hw : Moderate l a w) :
    TameJet k l a x f := h.mono hw.le

theorem congr (h : TameJet k l a x f w) (hfg : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] f' i) :
    TameJet k l a x f' w :=
  ⟨h.bound.imp fun _ hn => (hn.and hfg).mono fun _ ⟨hi, he⟩ => hi.congr he.symm⟩

theorem of_le (h : TameJet k l a x f w) (hk : k' ≤ k) :
    TameJet k' l a x f w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.of_le hk⟩

protected theorem fderiv (h : TameJet (k + 1) l a x f w) :
    TameJet k l a x (fun i => fderiv ℝ (f i)) w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.fderiv⟩

theorem add (h : TameJet k l a x f w) (h' : TameJet k l a x f' w) :
    TameJet k l a x (fun i z => f i z + f' i z) w :=
  let ⟨_, hb, hb'⟩ := h.exists_bound
  let ⟨_, hc, hc'⟩ := h'.exists_bound
  .of_bound (hb.add hc) ((hb'.and hc').mono fun _ ⟨hi, hj⟩ => hi.add hj)

theorem neg (h : TameJet k l a x f w) :
    TameJet k l a x (fun i z => - f i z) w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.neg⟩

theorem sub (h : TameJet k l a x f w) (h' : TameJet k l a x f' w) :
    TameJet k l a x (fun i z => f i z - f' i z) w :=
  (h.add h'.neg).congr (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

theorem prod (h : TameJet k l a x f w) (h' : TameJet k l a x g w) :
    TameJet k l a x (fun i z => (f i z, g i z)) w :=
  let ⟨_, hb, hb'⟩ := h.exists_bound
  let ⟨_, hc, hc'⟩ := h'.exists_bound
  .of_bound (hb.add hc) ((hb'.and hc').mono fun _ ⟨hi, hj⟩ =>
    (hi.prodMk hj).mono (max_le (le_add_of_nonneg_right hj.nonneg)
      (le_add_of_nonneg_left hi.nonneg)))

theorem fst {p : ι → E → F × G} (h : TameJet k l a x p w) :
    TameJet k l a x (fun i z => (p i z).1) w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.fst⟩

theorem snd {p : ι → E → F × G} (h : TameJet k l a x p w) :
    TameJet k l a x (fun i z => (p i z).2) w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.snd⟩

theorem const_weight {c : ι → F} (hc : ModLe l a c w) :
    TameJet k l a x (fun i _ => c i) w :=
  ⟨hc.imp fun _ hn => hn.mono fun _ hi => (CBound.const _).mono hi⟩

theorem const {c : ι → F} (hc : Moderate l a c) :
    TameJet k l a x (fun i _ => c i) :=
  .const_weight hc.le

theorem zero : TameJet k l a x (fun _ _ => (0 : F)) w :=
  .const_weight .zero

protected theorem id (hx : Moderate l a x) :
    TameJet k l a x (fun _ z => z) :=
  .of_bound ((Moderate.const 1).add hx.norm).le
    (Eventually.of_forall fun _ => CBound.id.mono
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)))

theorem sum {s : Finset κ} {u : ι → E → κ → F}
    (hu : ∀ j ∈ s, TameJet k l a x (fun i z => u i z j) w) :
    TameJet k l a x (fun i z => ∑ j ∈ s, u i z j) w := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction (fun j i z => u i z j) (fun f => TameJet k l a x f w)
      (fun _ _ => add) zero hu

section
variable [Fintype κ] {R : κ → Type*} [∀ j, NormedAddCommGroup (R j)]
  [∀ j, NormedSpace ℝ (R j)] {p : ι → E → ∀ j, R j}

theorem apply (h : TameJet k l a x p w) (j : κ) :
    TameJet k l a x (fun i z => p i z j) w :=
  ⟨h.bound.imp fun _ hn => hn.mono fun _ hi => hi.apply j⟩

theorem pi (h : ∀ j, TameJet k l a x (fun i z => p i z j) w) :
    TameJet k l a x p w := by
  choose n hn using fun j => (h j).bound
  refine ⟨Finset.univ.sup n, (eventually_all.mpr hn).mono fun i hi => ?_⟩
  refine CBound.pi (mul_nonneg (scaleBar_pow_pos _ _).le (abs_nonneg _)) fun j => ?_
  exact (hi j).mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_scaleBar _) (Finset.le_sup (f := n) (Finset.mem_univ j)))
    (abs_nonneg _))

end

private theorem mul_modLe {r s : ι → ℝ} (hr : Moderate l a r) (hs : ModLe l a s w) :
    ModLe l a (fun i => r i * s i) w :=
  (ModLe.of_le_mul hr.norm (Eventually.of_forall fun _ => norm_mul_le _ _)).trans hs

theorem clm (A : F →L[ℝ] G) (h : TameJet k l a x f w) :
    TameJet k l a x (fun i z => A (f i z)) w :=
  let ⟨_, hb, hb'⟩ := h.exists_bound
  .of_bound (mul_modLe (.const _) hb) (hb'.mono fun _ hi => hi.clm A)

theorem clm_apply_weight {u : ι → E → F →L[ℝ] G} (hu : TameJet k l a x u w)
    (hf : TameJet k l a x f v) :
    TameJet k l a x (fun i z => u i z (f i z)) (fun i => w i * v i) :=
  let ⟨_, hb, hb'⟩ := hu.exists_bound
  let ⟨_, hc, hc'⟩ := hf.exists_bound
  .of_bound ((mul_modLe (.const _) hb).mul hc)
    ((hb'.and hc').mono fun _ ⟨hi, hj⟩ => hi.clm_apply hj)

@[elab_without_expected_type]
theorem trans {u : ι → F → G} (hf : TameJet k l a x f)
    (hu : TameJet k l a (fun i => f i (x i)) u w) :
    TameJet k l a x (fun i z => u i (f i z)) w := by
  obtain ⟨c, hc, hc'⟩ := hu.exists_bound
  obtain ⟨d, hd, hd'⟩ := hf.exists_bound
  have hp : Moderate l a (fun i => (max 1 (d i)) ^ k) :=
    ((Moderate.bar hd).of_le (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (le_max_left ..))]
      exact max_le (one_le_scaleBar _) ((le_abs_self _).trans (abs_le_scaleBar _)))).pow _
  apply of_bound _ ((hc'.and hd').mono fun _ ⟨hi, hj⟩ => hi.comp hj)
  have h := mul_modLe hp (mul_modLe (.const (k.factorial : ℝ)) hc)
  exact (ModBoth.of_eventuallyEq (Eventually.of_forall fun _ => mul_comm ..)).1.trans h

end TameJet

/-! ## Tube calculus -/

namespace Tame

theorem jet (h : Tame k l a x f w) : TameJet k l a x f w :=
  h.jet_micro.reindex tendsto_micro_self

theorem cd (h : Tame k l a x f w) : ∀ᶠ i in l, ContDiffAt ℝ k (f i) (x i) :=
  h.jet.cd

theorem modLe (h : Tame k l a x f w) : ModLe l a (fun i => f i (x i)) w :=
  h.jet.modLe

theorem moderate (h : Tame k l a x f) : Moderate l a (fun i => f i (x i)) :=
  h.jet.moderate

@[elab_without_expected_type]
theorem reindex (h : Tame k l a x f w) {p : κ → ι} {l' : Filter κ} (hp : Tendsto p l' l) :
    Tame k l' (a ∘ p) (x ∘ p) (f ∘ p) (w ∘ p) :=
  ⟨h.jet_micro.reindex (tendsto_micro_map hp)⟩

theorem on_micro (h : Tame k l a x f w) :
    Tame k (micro l a x) (fun p => a p.1) Prod.snd (fun p => f p.1) (fun p => w p.1) :=
  ⟨h.jet_micro.reindex tendsto_micro_micro⟩

theorem move (h : Tame k l a x f w) (d : Tiny l a (fun i => x' i - x i)) :
    Tame k l a x' f w := by
  constructor
  rw [micro_eq d]
  exact h.jet_micro

theorem congr (h : Tame k l a x f w) (he : ∀ᶠ p in micro l a x, f p.1 p.2 = f' p.1 p.2) :
    Tame k l a x f' w :=
  ⟨h.jet_micro.congr (eventually_micro_nhds he)⟩

theorem scale (h : Tame k l a x f w) (hab : Subscale l a b) :
    Tame k l b x f w :=
  ⟨(h.jet_micro.reindex (tendsto_id'.mpr (micro_scale hab))).scale
    (hab.comp_tendsto micro_fst)⟩

theorem mono (h : Tame k l a x f v) (hvw : ModLe l a v w) :
    Tame k l a x f w :=
  ⟨h.jet_micro.mono (hvw.comp_tendsto micro_fst)⟩

theorem unit (h : Tame k l a x f w) (hw : Moderate l a w) :
    Tame k l a x f :=
  h.mono hw.le

theorem of_le (h : Tame k l a x f w) (hk : k' ≤ k) :
    Tame k' l a x f w :=
  ⟨h.jet_micro.of_le hk⟩

protected theorem fderiv (h : Tame (k + 1) l a x f w) :
    Tame k l a x (fun i => fderiv ℝ (f i)) w :=
  ⟨h.jet_micro.fderiv⟩

theorem add (h : Tame k l a x f w) (h' : Tame k l a x f' w) :
    Tame k l a x (fun i z => f i z + f' i z) w :=
  ⟨h.jet_micro.add h'.jet_micro⟩

theorem neg (h : Tame k l a x f w) :
    Tame k l a x (fun i z => - f i z) w :=
  ⟨h.jet_micro.neg⟩

theorem sub (h : Tame k l a x f w) (h' : Tame k l a x f' w) :
    Tame k l a x (fun i z => f i z - f' i z) w :=
  ⟨h.jet_micro.sub h'.jet_micro⟩

theorem prod (h : Tame k l a x f w) (h' : Tame k l a x g w) :
    Tame k l a x (fun i z => (f i z, g i z)) w :=
  ⟨h.jet_micro.prod h'.jet_micro⟩

theorem fst {p : ι → E → F × G} (h : Tame k l a x p w) :
    Tame k l a x (fun i z => (p i z).1) w :=
  ⟨h.jet_micro.fst⟩

theorem snd {p : ι → E → F × G} (h : Tame k l a x p w) :
    Tame k l a x (fun i z => (p i z).2) w :=
  ⟨h.jet_micro.snd⟩

theorem const_weight {c : ι → F} (hc : ModLe l a c w) :
    Tame k l a x (fun i _ => c i) w :=
  ⟨.const_weight (hc.comp_tendsto micro_fst)⟩

theorem const {c : ι → F} (hc : Moderate l a c) :
    Tame k l a x (fun i _ => c i) :=
  .const_weight hc.le

theorem zero : Tame k l a x (fun _ _ => (0 : F)) w :=
  .const_weight .zero

protected theorem id (hx : Moderate l a x) :
    Tame k l a x (fun _ z => z) :=
  ⟨.id hx.micro_snd⟩

theorem sum {s : Finset κ} {u : ι → E → κ → F}
    (hu : ∀ j ∈ s, Tame k l a x (fun i z => u i z j) w) :
    Tame k l a x (fun i z => ∑ j ∈ s, u i z j) w :=
  ⟨.sum (fun j hj => (hu j hj).jet_micro)⟩

section
variable [Fintype κ] {R : κ → Type*} [∀ j, NormedAddCommGroup (R j)]
  [∀ j, NormedSpace ℝ (R j)] {p : ι → E → ∀ j, R j}

theorem apply (h : Tame k l a x p w) (j : κ) :
    Tame k l a x (fun i z => p i z j) w :=
  ⟨h.jet_micro.apply j⟩

theorem pi (h : ∀ j, Tame k l a x (fun i z => p i z j) w) :
    Tame k l a x p w :=
  ⟨.pi (fun j => (h j).jet_micro)⟩

end

theorem clm (A : F →L[ℝ] G) (h : Tame k l a x f w) :
    Tame k l a x (fun i z => A (f i z)) w :=
  ⟨h.jet_micro.clm A⟩

theorem clm_apply_weight {u : ι → E → F →L[ℝ] G} (hu : Tame k l a x u w)
    (hf : Tame k l a x f v) :
    Tame k l a x (fun i z => u i z (f i z)) (fun i => w i * v i) :=
  ⟨hu.jet_micro.clm_apply_weight hf.jet_micro⟩

theorem clm_apply {u : ι → E → F →L[ℝ] G} (hu : Tame k l a x u w)
    (hf : Tame k l a x f) :
    Tame k l a x (fun i z => u i z (f i z)) w := by
  simpa only [mul_one] using hu.clm_apply_weight hf

theorem clm_apply_right {u : ι → E → F →L[ℝ] G} (hu : Tame k l a x u)
    (hf : Tame k l a x f w) :
    Tame k l a x (fun i z => u i z (f i z)) w := by
  simpa only [one_mul] using hu.clm_apply_weight hf

theorem bilin_weight (B : F →L[ℝ] G →L[ℝ] H)
    (hf : Tame k l a x f w) (hg : Tame k l a x g v) :
    Tame k l a x (fun i z => B (f i z) (g i z)) (fun i => w i * v i) :=
  (hf.clm B).clm_apply_weight hg

theorem bilin (B : F →L[ℝ] G →L[ℝ] H)
    (hf : Tame k l a x f w) (hg : Tame k l a x g) :
    Tame k l a x (fun i z => B (f i z) (g i z)) w :=
  (hf.clm B).clm_apply hg

theorem bilin_right (B : F →L[ℝ] G →L[ℝ] H)
    (hf : Tame k l a x f) (hg : Tame k l a x g w) :
    Tame k l a x (fun i z => B (f i z) (g i z)) w :=
  (hf.clm B).clm_apply_right hg

theorem smul_weight {u : ι → E → ℝ} (hu : Tame k l a x u w)
    (hf : Tame k l a x f v) :
    Tame k l a x (fun i z => u i z • f i z) (fun i => w i * v i) :=
  hu.bilin_weight (.lsmul ℝ ℝ) hf

theorem smul {u : ι → E → ℝ} (hu : Tame k l a x u w)
    (hf : Tame k l a x f) :
    Tame k l a x (fun i z => u i z • f i z) w :=
  hu.bilin (.lsmul ℝ ℝ) hf

theorem smul_right {u : ι → E → ℝ} (hu : Tame k l a x u)
    (hf : Tame k l a x f w) :
    Tame k l a x (fun i z => u i z • f i z) w :=
  hu.bilin_right (.lsmul ℝ ℝ) hf

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {u u' : ι → E → R}

theorem mul_weight (hu : Tame k l a x u w) (hu' : Tame k l a x u' v) :
    Tame k l a x (fun i z => u i z * u' i z) (fun i => w i * v i) :=
  hu.bilin_weight (.mul ℝ R) hu'

theorem mul (hu : Tame k l a x u w) (hu' : Tame k l a x u') :
    Tame k l a x (fun i z => u i z * u' i z) w :=
  hu.bilin (.mul ℝ R) hu'

theorem mul_right (hu : Tame k l a x u) (hu' : Tame k l a x u' w) :
    Tame k l a x (fun i z => u i z * u' i z) w :=
  hu.bilin_right (.mul ℝ R) hu'

theorem pow (hu : Tame k l a x u) (m : ℕ) :
    Tame k l a x (fun i z => u i z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact .const (.const _)
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul hu

end

theorem clm_comp {u : ι → E → F →L[ℝ] G} {u' : ι → E → G →L[ℝ] H}
    (hu' : Tame k l a x u') (hu : Tame k l a x u) :
    Tame k l a x (fun i z => (u' i z).comp (u i z)) :=
  hu'.bilin (.compL ℝ F G H) hu

/-! ### Lipschitz estimates and composition -/

/-- Extract a uniform bound on an inverse-polynomial tube. -/
theorem bound (h : Tame k l a x f w) :
    ∃ n : ℕ, ∀ᶠ i in l, ∀ y ∈ closedBall (x i) ((scaleBar (a i) ^ n)⁻¹),
      CBound k (f i) y (scaleBar (a i) ^ n * |w i|) := by
  obtain ⟨m, hm⟩ := h.jet_micro.bound
  obtain ⟨n, hn⟩ := eventually_micro.mp hm
  refine ⟨max m n, hn.mono fun i hi y hy => ?_⟩
  have grow {r} (hr : r ≤ max m n) := pow_le_pow_right₀ (one_le_scaleBar (a i)) hr
  exact (hi y (closedBall_subset_closedBall
    (inv_anti₀ (scaleBar_pow_pos _ _) (grow (le_max_right _ _))) hy)).mono
    (mul_le_mul_of_nonneg_right (grow (le_max_left _ _)) (abs_nonneg _))

theorem bound_one (h : Tame k l a x f) :
    ∃ n : ℕ, ∀ᶠ i in l, ∀ y ∈ closedBall (x i) ((scaleBar (a i) ^ n)⁻¹),
      CBound k (f i) y (scaleBar (a i) ^ n) := by
  simpa only [abs_one, mul_one] using h.bound

private theorem order_ne_zero (hk : 1 ≤ k) : (k : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt hk)

theorem diff (h : Tame k l a x f w) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    ∀ᶠ i in l, DifferentiableAt ℝ (f i) (x i) :=
  h.cd.mono fun _ hi => hi.differentiableAt (order_ne_zero hk)

private theorem lip_micro
    (hf : ∀ᶠ p in micro l a x, DifferentiableAt ℝ (f p.1) p.2)
    (hd : Tame k l a x (fun i => fderiv ℝ (f i)) w) :
    ModLe (micro l a x) (fun p => a p.1) (fun p => f p.1 p.2 - f p.1 (x p.1))
      (fun p => w p.1 * ‖p.2 - x p.1‖) := by
  obtain ⟨n, hn⟩ := hd.jet_micro.modLe
  obtain ⟨r, hr⟩ := eventually_micro.mp (hf.and hn)
  refine ⟨n, eventually_micro.mpr ⟨r, hr.mono fun i hi y hy => ?_⟩⟩
  rw [norm_mul, norm_norm, ← mul_assoc]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
    (mem_closedBall_self (inv_nonneg.mpr (scaleBar_pow_pos _ _).le)) hy

theorem lip_weight (h : Tame k l a x f w) (hx : Tiny l a (fun i => x' i - x i))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    ModLe l a (fun i => f i (x' i) - f i (x i)) (fun i => w i * ‖x' i - x i‖) :=
  (lip_micro (h.on_micro.diff hk) (h.of_le hk).fderiv).comp_tendsto hx.along_micro

theorem lip (h : Tame k l a x f) (hx : Tiny l a (fun i => x' i - x i))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    ModLe l a (fun i => f i (x' i) - f i (x i)) (fun i => x' i - x i) :=
  (h.lip_weight hx hk).trans (.of_bound (Eventually.of_forall fun _ => by
    rw [one_mul, norm_norm]))

theorem tiny (h : Tame k l a x f) (hx : Tiny l a (fun i => x' i - x i))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tiny l a (fun i => f i (x' i) - f i (x i)) :=
  hx.of_modLe (h.lip hx hk)

/-- A tame $C^1$ map takes the tube into the tube. -/
theorem tendsto (h : Tame k l a x f) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tendsto (fun p => (p.1, f p.1 p.2)) (micro l a x)
      (micro l a (fun i => f i (x i))) :=
  tendsto_micro.mpr ⟨micro_fst, (h.reindex micro_fst).tiny tiny_micro hk⟩

@[elab_without_expected_type]
theorem trans {u : ι → F → G} (hf : Tame k l a x f)
    (hu : Tame k l a (fun i => f i (x i)) u w) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => u i (f i z)) w :=
  ⟨hf.jet_micro.trans (hu.jet_micro.reindex (hf.tendsto hk))⟩

@[elab_without_expected_type]
theorem comp {y : ι → F} {u : ι → F → G} (hu : Tame k l a y u w)
    (hf : Tame k l a x f)
    (hy : Tiny l a (fun i => f i (x i) - y i))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => u i (f i z)) w :=
  hf.trans (hu.move hy) hk

/-- Converse to differentiation. Given tameness of the derivative and differentiability
on a tube, it suffices to check the value bound at the center. -/
theorem of_fderiv
    (hd : Tame k l a x (fun i => fderiv ℝ (f i)) w)
    (hf : ∀ᶠ p in micro l a x, DifferentiableAt ℝ (f p.1) p.2)
    (hx : ModLe l a (fun i => f i (x i)) w) :
    Tame (k + 1) l a x f w := by
  -- The value bound holds throughout the tube by the derivative bound.
  have hval : ModLe (micro l a x) (fun p => a p.1) (fun p => f p.1 p.2) (fun p => w p.1) := by
    refine (hx.comp_tendsto micro_fst).move ((lip_micro hf hd).trans ?_)
    apply ModLe.of_le_mul tiny_micro.norm.moderate
    exact .of_forall fun _ => by rw [norm_mul, norm_norm, mul_comm, Function.comp_apply]
  -- Take common bound on derivative jet and value by pairing.
  obtain ⟨n, hn⟩ := (hd.jet_micro.prod (.const_weight hval)).bound
  exact ⟨⟨n, ((eventually_micro_nhds hf).and hn).mono fun _ ⟨hi, h⟩ =>
    h.fst.of_fderiv hi h.snd.norm_le⟩⟩

theorem zero_of (hf : ∀ᶠ p in micro l a x,
      ContDiffAt ℝ (0 : ℕ) (f p.1) p.2)
    (hb : ModLe (micro l a x) (fun p => a p.1) (fun p => f p.1 p.2) (fun p => w p.1)) :
    Tame 0 l a x f w := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨⟨n, (hf.and hn).mono fun p ⟨hp, hq⟩ => ⟨hp, ?_⟩⟩⟩
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj, norm_iteratedFDeriv_zero]
  exact hq

theorem pull {u : ι → F → G} {y : ι → F} {p : κ → ι × F} {l' : Filter κ}
    (h : Tame k l a y u w) (hp : Tendsto p l' (micro l a y)) :
    Tame k l' (fun i => a (p i).1) (fun i => (p i).2) (fun i => u (p i).1)
      (fun i => w (p i).1) :=
  h.on_micro.reindex hp

private theorem fd_sub_comp {p q : E → F} {r : F → G} {z : E}
    (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z)
    (hr : DifferentiableAt ℝ r (p z)) (hr' : DifferentiableAt ℝ r (q z)) :
    (fderiv ℝ r (p z) - fderiv ℝ r (q z)).comp (fderiv ℝ p z) +
      (fderiv ℝ r (q z)).comp (fderiv ℝ (fun y => p y - q y) z)
      = fderiv ℝ (fun y => r (p y) - r (q y)) z := by
  rw [fderiv_fun_sub hp hq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    sub_add_sub_cancel]
  exact ((fderiv_fun_sub (hr.comp z hp) (hr'.comp z hq)).trans
    (congrArg₂ (· - ·) (fderiv_comp z hr hp) (fderiv_comp z hr' hq))).symm

private theorem trans_sub_zero (hf : Tame 1 l a x f) (hf' : Tame 1 l a x f')
    {u : ι → F → G} (hu : Tame 1 l a (fun i => f' i (x i)) u)
    (h : Tame 0 l a x (fun i z => f i z - f' i z) w) (hw : Tiny l a w) :
    Tame 0 l a x (fun i z => u i (f i z) - u i (f' i z)) w := by
  have hh := (hf.trans (hu.move (hw.of_modLe h.modLe))).sub (hf'.trans hu)
  refine zero_of ((hh.of_le (show 0 ≤ 1 from Nat.zero_le _)).jet_micro.cd) ?_
  have hdiff := h.jet_micro.modLe
  have ht := (hw.comp_tendsto micro_fst).of_modLe hdiff
  have hu' := hu.pull hf'.tendsto
  exact (hu'.lip ht).trans hdiff

private theorem trans_sub_succ (hf : Tame (k + 1) l a x f) (hf' : Tame (k + 1) l a x f')
    {u : ι → F → G} (hu : Tame (k + 2) l a (fun i => f' i (x i)) u)
    (h : Tame (k + 1) l a x (fun i z => f i z - f' i z) w) (hw : Tiny l a w)
    (ih : Tame k l a x
      (fun i z => fderiv ℝ (u i) (f i z) - fderiv ℝ (u i) (f' i z)) w) :
    Tame (k + 1) l a x (fun i z => u i (f i z) - u i (f' i z)) w := by
  have ht := hw.of_modLe h.modLe
  have hu₁ := hu.of_le (Nat.le_succ _)
  have hu₂ := hu₁.move ht
  refine of_fderiv ?_ ((hf.trans hu₂).sub (hf'.trans hu₁)).on_micro.diff
    ((hu.lip ht).trans h.modLe)
  let B := ContinuousLinearMap.compL ℝ E F G
  have hu' := (hf'.trans hu.fderiv).of_le (Nat.le_succ k)
  refine ((ih.bilin B hf.fderiv).add (hu'.bilin_right B h.fderiv)).congr ?_
  have h₁ := hf.on_micro.diff (Nat.succ_pos k)
  have h₂ := hf'.on_micro.diff (Nat.succ_pos k)
  have h₃ := (hu₂.pull hf.tendsto).diff (Nat.succ_pos k)
  have h₄ := (hu₁.pull hf'.tendsto).diff (Nat.succ_pos k)
  exact (((h₁.and h₂).and h₃).and h₄).mono fun _ ⟨⟨⟨a, b⟩, c⟩, d⟩ =>
    fd_sub_comp a b c d

universe u

/-- Composition preserves a small $C^k$ displacement if the outer map is tame to one
more order. The difference bound `hd` (together with `hq` and `hw`) implies tameness
of the perturbed map `p`.
See also `Tame.trans`. -/
@[elab_without_expected_type]
theorem trans_sub {P Q : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p q : ι → E → P} {r : ι → P → Q} (hq : Tame k l a x q)
    (hr : Tame (k + 1) l a (fun i => q i (x i)) r)
    (hd : Tame k l a x (fun i z => p i z - q i z) w) (hw : Tiny l a w)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => r i (p i z) - r i (q i z)) w := by
  have hp : Tame k l a x p :=
    ((hd.unit hw.moderate).add hq).congr (Eventually.of_forall fun _ => sub_add_cancel ..)
  suffices ∀ j ≤ k, Tame (j + 1) l a (fun i => q i (x i)) r →
      Tame j l a x (fun i z => r i (p i z) - r i (q i z)) w from this k le_rfl hr
  clear hr
  intro j hj hr
  induction j generalizing Q with
  | zero => exact trans_sub_zero (hp.of_le hk) (hq.of_le hk) hr (hd.of_le hj) hw
  | succ j ih =>
    exact trans_sub_succ (hp.of_le hj) (hq.of_le hj) hr (hd.of_le hj) hw
      (ih ((Nat.le_succ _).trans hj) hr.fderiv)

/-- Tameness for a fixed local $C^k$ function. -/
theorem of_compact {s : Set E} {u : E → F} (hs : IsCompact s)
    (hx : ∀ᶠ i in l, x i ∈ s) (hu : ∀ z ∈ s, ContDiffAt ℝ k u z) :
    Tame k l a x (fun _ => u) := by
  let U (r : ℝ) := interior {z | CBound k u z r}
  have hcover : s ⊆ ⋃ r, U r := by
    intro z hz
    exact mem_iUnion.mpr ⟨_, mem_interior_iff_mem_nhds.mpr
      ((cBound_jNorm (hu z hz)).eventually (lt_add_one _))⟩
  have hmono : Monotone U := fun _ _ h =>
    interior_mono fun _ hz => CBound.mono hz h
  obtain ⟨r, hr⟩ := hs.elim_directed_cover U (fun _ => isOpen_interior)
    hcover hmono.directed_le
  obtain ⟨δ, hδ, hsub⟩ := hs.exists_cthickening_subset_open isOpen_interior hr
  have hd : ∀ᶠ p in micro l a x, dist p.2 (x p.1) < δ :=
    tiny_micro_dist.tendsto.eventually (gt_mem_nhds hδ)
  exact ⟨.of_bound (Moderate.const r).le (((micro_fst.eventually hx).and hd).mono
    fun _ ⟨hx, hd⟩ => (show U r ⊆ {z | CBound k u z r} from interior_subset)
      (hsub (mem_cthickening_of_dist_le _ _ _ _ hx hd.le)))⟩

theorem of_tendsto {z : E} {u : E → F} (hx : Tendsto x l (𝓝 z))
    (hu : ContDiffAt ℝ k u z) :
    Tame k l a x (fun _ => u) := by
  have hy : Tendsto Prod.snd (micro l a x) (𝓝 z) :=
    (hx.comp micro_fst).congr_dist (tiny_micro_dist.tendsto.congr'
      (Eventually.of_forall fun _ => dist_comm ..))
  exact ⟨.of_bound (Moderate.const _).le
    (hy.eventually ((cBound_jNorm hu).eventually (lt_add_one _)))⟩

/-- A quadratic Taylor estimate on the tube. -/
theorem remainder (h : Tame k l a x f) (hx : Tiny l a (fun i => x' i - x i))
    (hk : 2 ≤ k := by exact Nat.succ_le_succ (Nat.succ_pos _)) :
    ModLe l a (fun i => f i (x' i) - f i (x i) - fderiv ℝ (f i) (x i) (x' i - x i))
      (fun i => ‖x' i - x i‖ ^ 2) := by
  obtain ⟨n, hn⟩ := (h.of_le hk).bound_one
  refine ⟨n, (hn.and (tiny_iff.mp hx n)).mono fun i ⟨hi, di⟩ => ?_⟩
  rw [norm_pow, norm_norm, sq, ← mul_assoc]
  let s := closedBall (x i) ‖x' i - x i‖
  have hxs : x i ∈ s := mem_closedBall_self (norm_nonneg _)
  have hb (y) (hy : y ∈ s) := hi y (closedBall_subset_closedBall di hy)
  have hc : Convex ℝ s := convex_closedBall ..
  refine hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hb y hy).contDiffAt.differentiableAt (order_ne_zero (Nat.succ_pos 1)))
    ?_ hxs (mem_closedBall.mpr (dist_eq_norm ..).le)
  intro y hy
  exact (hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hb z hz).fderiv.contDiffAt.differentiableAt
      (order_ne_zero (Nat.succ_pos 0)))
    (fun z hz => (hb z hz).fderiv.norm_fderiv_le le_rfl) hxs hy).trans
      (mul_le_mul_of_nonneg_left ((dist_eq_norm ..).symm.trans_le hy)
        (scaleBar_pow_pos _ _).le)

end Tame

end OAI.MathematicalPhysics.NewtonianGravity.One
