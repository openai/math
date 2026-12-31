module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Runway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Radio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj

/-!
# Separated kernels

Convert the physical tester bounds into launch bounds on a family
of slabs. In particular we handle a long flight to the reader by
working in shifted time coordinates, clipping the path and
factoring out a price to cover all crude bounds needed.

Also prepare the physical source and receiver aperture and tools
to compare with the prepared slab. We prove the kernel estimates
for separated pairs (no near coincidence of the emission and
reception events), including the actual detuning estimate.

See PRS III.D.
* `Slab.Board.good`: produces the Scene hypothesis for the optical tester.
* `StationPair`: the physical test field & fan, using `Volley`.
* `Cabin`: hypotheses including our choices of rates and orders.
* `Cruise`: a separated-links experiment, with time shift.
* `Trial`: proves the kernel results on separated links.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Shard (Scene Test Tame)
open Stab.Port.Control (Desk)
open Flight

/-! ## From path and coefficient jet estimates to the crude test estimate -/
def testOrder (k : ℕ) := Volley.fee (k+1)
def reserve (k : ℕ) := max (Stage.high k (testOrder k)) (testOrder k)
def bill [Volley.API] (k : ℕ) (M : ℝ) : ℝ := (Volley.ok.crude (k+1) M).choose
def power (k : ℕ) := 2*(k+1)+2

/-- Wave field ingredients for the launch estimates. `T` is the slab end time;
we run the path from its own start, but need the field equation only after
`cut`. Normalise the field by factoring out `c`. The bookkeeping parameters
`L` and `price` cover the time span and input costs before that factoring. -/
structure Slab where
  Q : Dial → Forecast
  s : Dial → Source
  T : ℝ
  cut : ℝ
  c : ℝ
  L : ℝ
  price : ℝ

namespace Slab

variable (b : Slab)

def start (θ : Dial) := (b.s θ).start
def lo (θ : Dial) := max (b.start θ) b.cut
def path (θ : Dial) := (b.s θ).path
def amt (θ : Dial) := (b.s θ).amt
def paths := Function.uncurry b.path
def amts := Function.uncurry b.amt

def p (z : Dial × V 4) := (b.Q z.1 z.2).toComplex
def src (θ : Dial) (t : ℝ) := b.c⁻¹ • up (b.amt θ t)

def raw (θ : Dial) := Volley.W (b.Q θ) b.T (b.s θ)
def weak (θ : Dial) : Volley.ProbeMap := b.c⁻¹ • b.raw θ

def w (θ : Dial) := Volley.re (b.weak θ)

def scene (b : Hy Slab) (Ω E : Set (V 4)) (g : Met) (z : V 4) (A : Set Dial) :
    Scene Dial (Fin 10) :=
  ⟨Ω, E, g, z, A, 0, b.p, fun θ f ↦ b.weak θ f, b.lo, fun _ ↦ b.T, b.path, b.src⟩

def stage (b : Hy Slab) (Ω E : Set (V 4)) (g : Met)
    (f : Hy (Dial → Fan)) (f₀ : Dial → Fan) (e : ℝ) (q : V 3) : Stage :=
  ⟨Ω, E, g, b.p, fun θ v ↦ b.weak θ v, b.lo, fun _ ↦ b.T, b.path, b.src, f, f₀, e, q⟩

def full (θ : Dial) := Icc (b.start θ) b.T
def arc (θ : Dial) := Icc (b.lo θ) b.T

/-- Regular path through the slab, giving one of two ways to meet terminal set
`E` in the zero region of the tested field. -/
structure Slot (E : Set (V 4)) (θ : Dial) : Prop where
  le : b.start θ ∈ Icc (b.T-b.L) b.T
  cd : ContDiffAt ℝ ∞ b.start θ
  time (t) : t ∈ b.full θ → b.path θ t 0 = t
  inside : Volley.Inside b.T (b.s θ) 0.2
  paths (t) : t ∈ b.full θ → ContDiffAt ℝ ∞ b.paths (θ, t)
  amts (t) : t ∈ b.full θ → ContDiffAt ℝ ∞ b.amts (θ, t)
  terminal : (∀ x ∈ E, x 0 ≤ b.start θ) ∨
    Volley.Inward (b.Q θ) ∧ Volley.Inside b.T (b.s θ) 0.12 ∧
      ∀ x ∈ E, 0.12 < rad (sp x)

structure Window (Ω : Set (V 4)) : Prop where
  price : 1 ≤ b.price
  paid : 0 < b.c
  length : 0 ≤ b.L
  cut : b.cut ≤ b.T
  room (x) : x ∈ Ω → x ∈ Volley.room b.T ∧ b.cut < x 0 ∧ b.T-b.L-1 ≤ x 0

def box := Icc (b.T-b.L-1) (b.T+1)

/-- Local inputs, in particular:
* `fees`: on the full path (not just in the estimated region) we can pay jointly;
* `calm`: after cutting, even at infinite delay, the path has limited **time** jets.

We ask only for bounds on a parameter monad. That will buy (`Board.rated`) the
actual estimates on standard patches; first at the crude source level
(`Volley`), then for the field in `Ω` modulo `c` (`Board.good`). -/
structure Board [Volley.API] (b : Hy Slab) (k : ℕ) (Ω E : Set (V 4)) (g : Met)
    (M : ℝ) : Prop where
  open_Ω : IsOpen Ω
  open_E : IsOpen E
  regular (x) : x ∈ Ω → Regular g x
  window : Ev (b.Window Ω)
  small_cut : b.cut ≲ 1
  small_t : b.T ≲ 1
  coef : ∃ U ∈ 𝓝 (0 : Dial), ∀ A, closure A ⊆ U →
    Ev (Volley.CoeffFamily A b.Q ∧ Volley.CoeffBounds (reserve k) M A b.box b.Q)
  principal (x) : x ∈ Ω → Near (𝓝 (symbol (g x))) (b.Q 0 x).a
  slot : Cloud 0 (b.Slot E)
  start (θ : Hy Dial) : Near (𝓝 0) θ → jnorm (reserve k) b.start θ ≲ b.price
  fees (θ : Hy Dial) : Near (𝓝 0) θ → ∀ t : Hy ℝ, Ev (t ∈ b.full θ) →
    jnorm (reserve k) b.paths (θ, t) ≲ b.price ∧ jnorm (reserve k) b.amts (θ, t) ≲ b.price
  calm (θ : Hy Dial) : Near (𝓝 0) θ → ∀ t : Hy ℝ, Ev (t ∈ b.arc θ) →
    jnorm (reserve k) (b.path θ) t ≲ 1
  pays : b.c⁻¹ * (Real.exp (bill k M * (1+b.L)) * b.price ^ power k) ≲ 1
  charge : b.c⁻¹ * b.price ≲ 1

lemma linear (b : Hy Slab) : Cloud 0 (fun θ ↦ Fan.Linear (b.w θ)) :=
  fun _ _ ↦ .of_forall fun [_] ↦ Volley.re_linear _

variable {b} {Ω E : Set (V 4)} {θ : Dial} {A : Set Dial}

lemma arc_subset : b.arc θ ⊆ b.full θ := Icc_subset_Icc (le_max_left ..) le_rfl

lemma Window.subset (h : b.Window Ω) : Ω ⊆ Volley.room b.T :=
  fun _ hx ↦ (h.room _ hx).1

lemma Window.mem_box (h : b.Window Ω) {x} (hx : x ∈ Ω) : x 0 ∈ b.box :=
  ⟨(h.room _ hx).2.2, (h.subset hx).1.le.trans (le_add_of_nonneg_right zero_le_one)⟩

namespace Slot

variable (h : b.Slot E θ)
include h

lemma path (t) (ht : t ∈ b.full θ) : ContDiffAt ℝ ∞ (b.path θ) t :=
  (h.paths _ ht).comp t (contDiffAt_const.prodMk contDiffAt_id)

lemma amt (t) (ht : t ∈ b.full θ) : ContDiffAt ℝ ∞ (b.amt θ) t :=
  (h.amts _ ht).comp t (contDiffAt_const.prodMk contDiffAt_id)

lemma src (t) (ht : t ∈ b.full θ) : ContDiffAt ℝ ∞ (b.src θ) t :=
  (contDiffAt_const (c := b.c⁻¹)).smul (up.contDiff.contDiffAt.comp t (h.amt t ht))

lemma runs : Volley.Runs b.T (b.s θ) :=
  ⟨h.le.2, fun t ht ↦ (h.path t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (h.amt t ht).continuousAt.continuousWithinAt, h.time, h.inside⟩

variable (hw : b.Window Ω)
include hw

lemma lo_le : b.lo θ ≤ b.T := max_le h.le.2 hw.cut

variable [Volley.API] (hq : Windy (b.Q θ))
include hq

lemma zero {f} (hf : Test (Ω ∩ E) f) : b.weak θ f = 0 := by
  have he := Volley.ok.solves hq h.runs
  suffices b.raw θ f = 0 by rw [weak, LinearMap.smul_apply, this, smul_zero]
  rcases h.terminal with ho | ⟨hi, hb, ho⟩
  · exact he.early (hf.mono fun _ hx ↦ ⟨hw.subset hx.1, ho _ hx.2⟩)
  · exact he.rim hi hb (hf.mono fun _ hx ↦ ⟨hw.subset hx.1, ho _ hx.2⟩)

lemma eqn {f} (hf : Test Ω f) :
    b.weak θ (Shard.act (fun x ↦ b.p (θ, x)) f) =
      ∫ t in b.lo θ..b.T, b.src θ t ⬝ᵥ f (b.path θ t) := by
  simp only [weak, LinearMap.smul_apply, Slab.src, smul_dotProduct,
    intervalIntegral.integral_smul]
  congr 1
  refine ((Volley.ok.solves hq h.runs).eqn (hf.mono hw.subset)).trans ?_
  rw [intervalIntegral.integral_of_le h.runs.le, intervalIntegral.integral_of_le (h.lo_le hw)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc (le_max_left ..) le_rfl) ?_
  rintro t ⟨ht, hnt⟩
  have ez : f ((b.s θ).path t) = 0 := by
    by_contra hn
    have hl := (hw.room _ (hf.supp (subset_tsupport _ hn))).2.1
    rw [h.runs.time t ⟨ht.1.le, ht.2⟩] at hl
    exact hnt ⟨max_lt ht.1 hl, ht.2⟩
  rw [ez, dotProduct_zero]

end Slot

lemma partial_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Dial × ℝ → F} {t : ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f (θ, t)) :
    jnorm m (fun v ↦ f (θ, v)) t ≤ jnorm m f (θ, t) := by
  let L := ContinuousLinearMap.inr ℝ Dial ℝ
  have e (v : ℝ) : (θ, 0) + L v = (θ, v) := Prod.ext (add_zero _) (zero_add _)
  have hc : ContDiffAt ℝ m f ((θ, 0) + L t) := by rwa [e]
  have h := jnorm_comp_clm L (hc.fun_comp (L t) (contDiffAt_const.add contDiffAt_id))
  rw [jnorm_comp_add_left, e, max_eq_left (ContinuousLinearMap.norm_inr_le_one ..),
    one_pow, one_mul] at h
  simpa only [e] using h

lemma Slot.src_bound {t : ℝ} (h : b.Slot E θ) (ht : t ∈ b.full θ) (m : ℕ) :
    jnorm m (b.src θ) t ≤ ‖b.c⁻¹‖ * (‖up‖ * jnorm m b.amts (θ, t)) := by
  have hc := (h.amt t ht).of_le (cast_inf m)
  refine (jnorm_const_smul b.c⁻¹ (up.contDiff.contDiffAt.comp _ hc)).trans_le ?_
  exact mul_le_mul_of_nonneg_left ((jnorm_clm_comp up hc).trans
    (mul_le_mul_of_nonneg_left (partial_bound (f := b.amts) ((h.amts _ ht).of_le (cast_inf m)))
      (norm_nonneg _))) (norm_nonneg _)

structure Basis (b : Slab) (Ω E : Set (V 4)) (A : Set Dial) : Prop where
  window : b.Window Ω
  slot (θ : Dial) : θ ∈ closure A → b.Slot E θ
  coeff : Volley.CoeffFamily A b.Q

namespace Basis
open SmoothBranching.Extensions

variable (h : b.Basis Ω E A)
include h

lemma family : Volley.Family A b.T b.L b.s :=
  ⟨fun _ hθ ↦ (h.slot _ hθ).le, fun _ hθ ↦ (h.slot _ hθ).time,
    fun _ hθ ↦ (h.slot _ hθ).inside, fun _ hθ ↦ (h.slot _ hθ).cd,
    fun _ hθ ↦ (h.slot _ hθ).paths, fun _ hθ ↦ (h.slot _ hθ).amts⟩

lemma high (hc : IsCompact (closure A)) (m : ℕ) :
    ∃ C, ∀ θ ∈ A, ∀ t ∈ b.arc θ, jnorm m (b.path θ) t ≤ C ∧ jnorm m (b.src θ) t ≤ C := by
  let D := closure A ×ˢ Icc (b.T-b.L) b.T
  have hd : IsCompact D := hc.prod isCompact_Icc
  let K := D ∩ (fun z ↦ b.start z.1 - z.2) ⁻¹' Iic 0
  have hk : IsCompact K := by
    have : ContinuousOn (fun z ↦ b.start z.1 - z.2) D :=
      fun _ hz ↦ (((h.slot _ hz.1).cd.continuousAt.comp continuousAt_fst).sub
        continuousAt_snd).continuousWithinAt
    exact hd.of_isClosed_subset
      (this.preimage_isClosed_of_isClosed hd.isClosed isClosed_Iic) inter_subset_left
  have hb : ContinuousOn (fun z ↦ max (jnorm m b.paths z)
      (‖b.c⁻¹‖ * (‖up‖ * jnorm m b.amts z))) K := by
    rintro ⟨θ, t⟩ ⟨⟨hθ, ht⟩, hl⟩
    have ht : t ∈ b.full θ := ⟨sub_nonpos.mp hl, ht.2⟩
    have hs := h.slot _ hθ
    exact ContinuousAt.continuousWithinAt (((hs.paths _ ht).of_le (cast_inf m)).continuousAt_jnorm.max
      (continuousAt_const.mul (continuousAt_const.mul
        ((hs.amts _ ht).of_le (cast_inf m)).continuousAt_jnorm)))
  obtain ⟨C, hC⟩ := hk.bddAbove_image hb
  refine ⟨C, fun θ hθ t ht ↦ ?_⟩
  replace hθ := subset_closure hθ
  have hs := h.slot _ hθ
  replace ht := arc_subset ht
  have hz : (θ, t) ∈ K := ⟨⟨hθ, hs.le.1.trans ht.1, ht.2⟩, sub_nonpos.mpr ht.1⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hC (mem_image_of_mem _ hz))
  exact ⟨(partial_bound ((hs.paths _ ht).of_le (cast_inf m))).trans h₁,
    (hs.src_bound ht m).trans h₂⟩

end Basis

/-- Patch-level uniformity for the `Volley` estimates. -/
structure Rated (b : Slab) (Ω E : Set (V 4)) (A : Set Dial) (k : ℕ) (M C : ℝ) : Prop
    extends b.Basis Ω E A where
  coeffs : Volley.CoeffBounds (reserve k) M A b.box b.Q
  run : Volley.RunBounds (reserve k) (C*b.price) A b.T b.s
  calm (θ : Dial) : θ ∈ A → ∀ t ∈ b.arc θ, jnorm (reserve k) (b.path θ) t ≤ C

variable {k : ℕ} {M C : ℝ}

lemma Rated.crude [Volley.API] (h : b.Rated Ω E A k M C) (ha : IsOpen A) {K}
    (hk : IsCompact K) (he : K ⊆ Ω) {D : ℝ}
    (hd : b.c⁻¹ * (Real.exp (bill k M * (1+b.L)) * (C*b.price)^power k) ≤ D) :
    Scene.Estimate A K (fun θ f ↦ b.weak θ f) (k+1) (testOrder k) D := by
  have hl : Volley.fee (k+1) ≤ reserve k := le_max_right ..
  refine (Volley.ok.crude (k+1) M).choose_spec.2 ha h.coeff h.toBasis.family
    h.window.length ?_ hk (he.trans h.window.subset) (R := C*b.price) (c := b.c⁻¹) ?_ ?_
  · exact ⟨h.coeffs.one_le, fun _ hθ x hx ↦
      (jnorm_mono hl).trans (h.coeffs.jets _ hθ x hx), h.coeffs.det⟩
  · exact ⟨h.run.one_le, h.run.param, h.run.horizon,
      fun _ hθ ↦ (jnorm_mono hl).trans (h.run.start _ hθ),
      fun _ hθ t ht ↦ (jnorm_mono hl).trans (h.run.path _ hθ t ht),
      fun _ hθ t ht ↦ (jnorm_mono hl).trans (h.run.amt _ hθ t ht)⟩
  · rw [abs_of_pos (inv_pos.mpr h.window.paid)]; exact hd

lemma Rated.src (h : b.Rated Ω E A k M C) (hθ : θ ∈ A) {t : ℝ} (ht : t ∈ b.arc θ) :
    jnorm (reserve k) (b.src θ) t ≤ ‖up‖ * C * (b.c⁻¹ * b.price) := by
  refine ((h.slot _ (subset_closure hθ)).src_bound (arc_subset ht) _).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.window.paid)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.run.amt _ hθ _ (arc_subset ht)) (norm_nonneg _))
      (inv_nonneg.mpr h.window.paid.le)).trans_eq (by ring)

lemma batch {r : Hy ℝ} (hr : Ev (0 ≤ r))
    (J : Hy (Dial → Set ℝ)) (f : Hy (Dial → ℝ → ℝ))
    (h : ∀ θ : Hy Dial, Near (𝓝 0) θ → ∀ t : Hy ℝ, Ev (t ∈ J θ) → f θ t ≲ r) :
    ∀ᶠ C : ℝ in atTop, Cloud 0 (fun θ ↦ ∀ t ∈ J θ, f θ t ≤ C*r) := by
  obtain ⟨D, _, S, hS, he⟩ := uniformizeBound_near (l := comap Prod.fst (𝓝 0))
    (fun z ↦ z.2 ∈ J z.1) (fun z ↦ f z.1 z.2) (fun _ ↦ r)
    (fun z hz ↦ h z.1 (hz.map tendsto_comap) z.2)
  obtain ⟨U, hU, hs⟩ := mem_comap.mp hS
  filter_upwards [eventually_ge_atTop D] with C hC
  intro θ hθ
  filter_upwards [he, hr, hθ.mem hU] with i hi hp hu t ht
  refine ((le_abs_self _).trans (hi (θ, t) (hs hu) ht)).trans ?_
  rw [abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hC hp

namespace Board
open scoped Ultra.Grow
variable [Volley.API] {b : Hy Slab} {g : Met} (h : Board b k Ω E g M)
include h

lemma rated :
    ∃ C : ℝ, ∃ D ∈ 𝓝 (0 : Dial), ∀ A ⊆ D,
      IsCompact (closure A) ∧ Ev (b.Rated Ω E A k M C) := by
  have hp : Ev (0 ≤ b.price) := h.window.mono fun hi ↦ zero_le_one.trans hi.price
  obtain ⟨B, hB⟩ := bound_one_iff.mp h.small_t
  let m := reserve k
  obtain ⟨C, h₁, h₂, h₃, h₄, hC, hl⟩ := ((batch hp (fun _ ↦ univ)
    (fun θ _ ↦ jnorm m b.start θ) (fun θ hθ _ _ ↦ h.start θ hθ)).and <|
    (batch hp b.full (fun θ t ↦ jnorm m b.paths (θ, t))
        (fun θ hθ t ht ↦ (h.fees θ hθ t ht).1)).and <|
    (batch hp b.full (fun θ t ↦ jnorm m b.amts (θ, t))
        (fun θ hθ t ht ↦ (h.fees θ hθ t ht).2)).and <|
    (batch (ev_const.mpr zero_le_one) b.arc (fun θ t ↦ jnorm m (b.path θ) t) h.calm).and <|
    (eventually_ge_atTop 1).and (eventually_ge_atTop B)).exists
  obtain ⟨U, hU, he⟩ := (h.slot.and (h₁.and (h₂.and (h₃.and h₄)))).patch
  obtain ⟨V, hV, hf⟩ := h.coef
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (inter_mem hV (Metric.closedBall_mem_nhds _ zero_lt_one)))
  refine ⟨C, _, Metric.closedBall_mem_nhds _ hr, fun A ha ↦ ?_⟩
  have hc := closure_minimal ha Metric.isClosed_closedBall
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hc, ?_⟩
  filter_upwards [h.window, hB, he, hf A (fun _ ht ↦ (hs (hc ht)).2.1)] with i hw hB he hf
  have ha' : A ⊆ U := fun _ hθ ↦ (hs (ha hθ)).1
  have hl' : C ≤ C*b.price := le_mul_of_one_le_right (zero_le_one.trans hC) hw.price
  refine ⟨⟨hw, fun _ ht ↦ (he _ (hs (hc ht)).1).1, hf.1⟩, hf.2, ?_, fun θ hθ t ht ↦ ?_⟩
  · exact ⟨hC.trans hl', fun _ hθ ↦ (mem_closedBall_zero_iff.mp
        (hs (ha hθ)).2.2).trans (hC.trans hl'),
      (hB.trans hl).trans hl', fun _ hθ ↦ (he _ (ha' hθ)).2.1 0 trivial,
      fun _ hθ ↦ (he _ (ha' hθ)).2.2.1, fun _ hθ ↦ (he _ (ha' hθ)).2.2.2.1⟩
  · simpa only [mul_one] using (he _ (ha' hθ)).2.2.2.2 t ht

lemma invoice (C : ℝ) :
    b.c⁻¹ * (Real.exp (bill k M * (1+b.L)) * (C*b.price)^power k) ≲ 1 := by
  calc
    _ ≲ C^power k * (b.c⁻¹ * (Real.exp (bill k M * (1+b.L)) * b.price^power k)) :=
      Bound.of_ev_eq (.of_forall fun [_] ↦ by rw [mul_pow]; ring)
    _ ≲ 1 := by ugrow [h.pays]

lemma good : ∃ D ∈ 𝓝 (0 : Dial), ∀ A, IsOpen A → 0 ∈ A → A ⊆ D →
    ∀ z ∈ Ω, (scene b Ω E g z A).Good k (testOrder k) := by
  obtain ⟨C, D, hD, he⟩ := h.rated
  refine ⟨D, hD, fun A ha hz hs z hΩ ↦ ?_⟩
  obtain ⟨hc, hr⟩ := he A hs
  have hl : Shard.loss k (testOrder k) ≤ reserve k :=
    le_trans ((le_max_left _ k).trans (Nat.le_add_right ..)) (le_max_left ..)
  refine ⟨h.open_Ω, h.open_E, hΩ, ha, hz, h.regular, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hr.mono (fun hi ↦ hi.toBasis.high hc)⟩
  · let L := Shard.toComplexL (Fin 10)
    refine ⟨hr.mono (fun hi z hz ↦ L.contDiff.contDiffAt.comp z
      (hi.coeff.smooth _ (subset_closure hz.1) _)), fun z hz ↦ ?_⟩
    refine (Bound.of_le (.of_forall fun [_] ↦ jnorm_nonneg ..) ?_).trans (Bound.const (‖L‖*M))
    filter_upwards [hr, hz] with i hi hx
    exact (jnorm_mono hl).trans ((jnorm_clm_comp L
      ((hi.coeff.smooth _ (subset_closure hx.1) _).of_le (cast_inf _))).trans
      (mul_le_mul_of_nonneg_left (hi.coeffs.jets _ hx.1 _ (hi.window.mem_box hx.2))
        (norm_nonneg _)))
  · intro x hx
    obtain ⟨r, hp, he⟩ := symbol_form (h.regular x hx).sliced
    refine ⟨r, hp, ?_⟩
    simpa only [dist_eq_norm, he] using! near_nhds_iff.mp (h.principal x hx)
  · filter_upwards with i θ _ f g _ _ x y
    change b.weak θ _ = x * b.weak θ f + y * b.weak θ g
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · intro K hk he
    obtain ⟨B, hb⟩ := bound_one_iff.mp (h.invoice C)
    exact ⟨B, (hr.and hb).mono fun hi ↦ hi.1.crude ha hk he ((le_abs_self _).trans hi.2)⟩
  · intro K hk he
    filter_upwards [hr] with i hi n
    exact ⟨_, Volley.ok.crude_high b.c⁻¹ ha hc hi.coeff hi.toBasis.family hi.window.length
      hk (he.trans hi.window.subset) n⟩
  · exact hr.mono fun hi θ hθ _ hf ↦ (hi.slot θ (subset_closure hθ)).zero hi.window
      (hi.coeff.windy θ (subset_closure hθ)) hf
  · exact hr.mono fun hi θ hθ _ hf ↦ (hi.slot θ (subset_closure hθ)).eqn hi.window
      (hi.coeff.windy θ (subset_closure hθ)) hf
  · intro θ hθ
    have hs := (hr.and hθ).mono fun hi ↦ hi.1.slot _ (subset_closure hi.2)
    have hle := (hs.and h.window).mono fun hi ↦ hi.1.lo_le hi.2
    refine ⟨hle, ?_, h.small_t, ⟨hs.mono (fun hi t ht ↦ hi.path _ (arc_subset ht)), ?_⟩,
      ⟨hs.mono (fun hi t ht ↦ hi.src _ (arc_subset ht)), ?_⟩⟩
    · obtain ⟨B, hb⟩ := bound_one_iff.mp h.small_cut
      obtain ⟨F, hf⟩ := bound_one_iff.mp h.small_t
      refine bound_one_iff.mpr ⟨max B F, ?_⟩
      filter_upwards [hb, hf, hle] with i hb hf hl
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans
        ((abs_le.mp hb).1.trans (le_max_right ..)),
        hl.trans (((abs_le.mp hf).2).trans (le_max_right ..))⟩
    · intro t ht
      refine (Bound.of_le (.of_forall fun [_] ↦ jnorm_nonneg ..) ?_).trans (Bound.const C)
      filter_upwards [hr, hθ, ht] with i hi hθ ht using (jnorm_mono hl).trans (hi.calm _ hθ _ ht)
    · intro t ht
      have hb : ‖up‖ * C * (b.c⁻¹ * b.price) ≲ 1 := by ugrow [h.charge]
      refine (Bound.of_le (.of_forall fun [_] ↦ jnorm_nonneg ..) ?_).trans hb
      filter_upwards [hr, hθ, ht] with i hi hθ ht using (jnorm_mono hl).trans (hi.src hθ ht)

end Board
end Slab

/-! ## Physical clock -/

/-- Physical inputs. The ultimate kit tap just uses the `radio` defined here.
In particular its definition has no coordinate-change choices. -/
structure StationPair where
  g : Met
  P : Forecast
  a : Node
  b : Node
  χ : ℝ → ℝ

section
variable (g : Met) (a : Node) (l : Desk) (t : ℝ)

lemma beam_start :
    (Source.beam g a l).start = stamp g a (desk.symm l) := rfl

lemma beam_path :
    (Source.beam g a l).path t = Shooting.map g a (tx t (desk.symm l)) :=
  congrArg Prod.fst (sweep_sky ..).symm

lemma beam_amt :
    (Source.beam g a l).amt t = charge g a (tx t (desk.symm l)) := by
  rw [charge, sp_tx, sweep_sky]
  rfl

end

namespace StationPair

open Radio

variable (s : StationPair)

def Q := Shard.adj s.P
def T := max s.a.time s.b.time + 1

def F := listen s.g s.b s.χ
def S := Source.beam s.g s.a
def W (m : Desk) := Volley.W s.Q s.T (s.S m)
def radio : Radio :=
  ⟨s.g, s.P, s.a, s.b, s.χ, s.F, fun m ↦ Volley.re (s.W m), Volley.room s.T⟩

structure Aperture (p : ℝ) : Prop where
  pos : 0 < p
  out (l) : l ∈ band p → Outgoing s.g s.a l
  reader (l) : l ∈ band p → Incoming s.g s.b l
  windy : Windy s.P
  cd : ContDiff ℝ ∞ s.χ

structure Ready (z : Leads) : Prop where
  windy : Windy s.P
  runs : Volley.Runs s.T (s.S z.2)
  band : ∃ p : ℝ, s.F.Good (band p) ∧ s.F.InWindow s.radio.D (band p) ∧
    desk.symm z.1 ∈ band p

variable {s} {p : ℝ} {z : Leads}

namespace Aperture

variable (h : s.Aperture p)
include h

lemma beam : Volley.InBeam s.T (Metric.ball 0 p) (Source.beam s.g s.a) := by
  have hc : Continuous (fun z : Desk × ℝ ↦ tx z.2 (desk.symm z.1)) :=
    (txCLE 3).continuous.comp (continuous_snd.prodMk (desk.symm.continuous.comp continuous_fst))
  refine ⟨fun m hm ↦ (h.out _ (desk_mem hm)).late.le.trans
      (add_le_add_left (le_max_left ..) _),
    fun _ _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro m hm t ht
    rw [beam_path]
    exact ((h.out _ (desk_mem hm)).small t ht.1).le.trans (by norm_num)
  · exact fun _ hm ↦ (h.out _ (desk_mem hm)).cd.continuousAt.comp desk.symm.continuous.continuousAt
  · intro m hm t ht
    simp only [beam_path]
    exact ((h.out _ (desk_mem hm)).cd_map t ht.1).continuousAt.comp
      (x := (m, t)) (f := fun z ↦ tx z.2 (desk.symm z.1)) hc.continuousAt
  · intro m hm t ht
    simp only [beam_amt]
    exact ((h.out _ (desk_mem hm)).cd_src t ht.1).continuousAt.comp
      (x := (m, t)) (f := fun z ↦ tx z.2 (desk.symm z.1)) hc.continuousAt

lemma window : s.F.InWindow s.radio.D (band p) := by
  intro y hy he
  have hr := h.reader _ hy
  refine ⟨(he.2.trans_lt hr.late).trans_le (add_le_add_left (le_max_right ..) _), ?_⟩
  have := hr.small (y 0) he.1
  simp at this
  exact this.trans_lt (by norm_num)

lemma setup [Volley.API] : s.radio.SetUp p :=
  ⟨h.pos, physical h.cd h.pos h.reader, h.window, Volley.ok.answers h.windy h.beam,
    fun _ _ ↦ Volley.re_linear _⟩

lemma ready [Volley.API] (hz : z ∈ Metric.ball 0 p) : s.Ready z :=
  have hh : max (dist z.1 0) (dist z.2 0) < p := hz
  ⟨h.windy, h.beam.runs (max_lt_iff.mp hh).2,
    p, h.setup.good, h.window, desk_mem (max_lt_iff.mp hh).1⟩

end Aperture

def Online (s : Hy StationPair) : Prop :=
  Equipped s.radio ∧ Cloud 0 s.Ready

lemma online [Volley.API] {s : Hy StationPair}
    (ho : Cloud 0 (Outgoing s.g s.a)) (hr : Cloud 0 (Incoming s.g s.b))
    (hw : Ev (Windy s.P)) (hc : Ev (ContDiff ℝ ∞ s.χ)) :
    Online s := by
  obtain ⟨U, hU, he⟩ := (ho.and hr).patch
  obtain ⟨p, hp, hs⟩ := Metric.mem_nhds_iff.mp hU
  have ha : Ev (s.Aperture p) := by
    filter_upwards [he, hw, hc] with i hi hw hc
    exact ⟨hp, fun _ ht ↦ (hi _ (hs ht)).1, fun _ ht ↦ (hi _ (hs ht)).2, hw, hc⟩
  exact ⟨⟨p, hp, ha.mono fun hi ↦ hi.setup⟩, fun z hz ↦
    (ha.and (hz.mem (Metric.ball_mem_nhds _ hp))).mono fun hi ↦ hi.1.ready hi.2⟩

/-- Reader kinematics in a proposed new window. -/
structure Film (s : StationPair) (z : Leads) (f : Fan) (x : V 4) (σ u : ℝ) (l : V 3) :
    Prop where
  positive : 0 < σ
  label : Fan.relabel σ u l = desk.symm z.1
  stop (v) : s.F.stop (Fan.relabel σ u v) = x 0 + σ*f.stop v
  curve (y : V 4) :
    let v := tx (x 0 + σ*y 0) (Fan.relabel σ u (sp y))
    s.F.x v = x + σ • f.x y ∧ s.F.amp v = f.amp y
  ramp :
    (s.F.lo = x 0 + σ*f.lo ∧ s.F.hi = x 0 + σ*f.hi) ∨
    (s.F.hi ≤ x 0 + σ*f.lo ∧ x 0 + σ*f.hi ≤ (s.S z.2).start)

/-- The reader label fits in the new slab. -/
def Enters (f : Fan) (T : ℝ) (v : V 3) : Prop :=
  f.lo < f.hi ∧ f.hi < f.stop v ∧ ∀ t ∈ Icc f.lo (f.stop v), f.x (tx t v) ∈ Volley.room T

namespace Ready
variable [Volley.API] (h : s.Ready z)
include h

lemma early {r : ℝ} (he : r ≤ (s.S z.2).start)
    {f} (hf : Test (s.radio.D ∩ {y | y 0 ≤ r}) f) : s.radio.W z.2 f = 0 :=
  (Volley.ok.solves (Volley.ok.adj_windy h.windy) h.runs).re_early
    (hf.mono fun _ hx ↦ ⟨hx.1, le_trans hx.2 he⟩)

variable [Fan.API]
lemma silent (he : s.b.stamp s.g z.1.1 ≤ s.a.stamp s.g z.2.1) : s.radio.Silent z := by
  obtain ⟨_, hg, hw, hp⟩ := h.band
  exact (Fan.API.late hg Metric.isOpen_ball hw hp
    (fun _ hf ↦
      h.early he (hf.mono fun x hx ↦ ⟨hx.1, (show x 0 < s.b.stamp s.g z.1.1 from hx.2).le⟩))).symm

/-- Use also the actual field identity. The reading in the new window gives
the physical one: physical = `b.c` times the new one. -/
lemma bridge {f x σ u l} (hf : s.Film z f x σ u l)
    {b : Slab} {θ : Dial} (hc : 0 < b.c) (hm : ∀ᶠ v in 𝓝 l, Enters f b.T v)
    (hw : Volley.Covaries (s.W z.2) (b.raw θ) s.T b.T x σ) :
    s.radio.Bridge z b.c f (b.w θ) l := by
  obtain ⟨p, hg, hr, hp⟩ := h.band
  have he : Continuous (Fan.relabel σ u) :=
    (txCLE 2).continuous.comp ((continuous_const.add
      (continuous_const.mul (continuous_apply 0))).prodMk (spCLM 2).continuous)
  rw [← hf.label] at hp
  have hh : Fan.relabel σ u ⁻¹' Radio.band p ∈ 𝓝 l :=
    (Metric.isOpen_ball.preimage he).mem_nhds hp
  obtain ⟨L, hL, ho, hl⟩ := mem_nhds_iff.mp (inter_mem hh hm)
  refine Radio.bridge (L := Radio.band p) (D' := Volley.room b.T) (x := x)
    ?_ hc.le hl hf.label
  refine ⟨hg, Metric.isOpen_ball, ho, fun _ hv ↦ (hL hv).1, hr, ?_, hf.positive,
    fun v _ ↦ hf.stop v, (hL hl).2.1, fun _ hv ↦ (hL hv).2.2.1,
    fun y _ _ ↦ hf.curve y, Volley.re_linear (s.W z.2), Volley.re_linear (b.weak θ), ?_, ?_⟩
  · intro y hy hc
    simpa using (hL hy).2.2.2 _ hc
  · exact hf.ramp.imp id fun ha ↦ ⟨ha.1, fun _ ht ↦ h.early ha.2 ht⟩
  · intro f g hf hg he
    refine (hw.re_test hf hg he).trans ?_
    rw [Slab.w, Volley.re, Volley.re, Slab.weak, LinearMap.smul_apply,
      Complex.smul_re, smul_eq_mul]
    rw [mul_comm b.c, mul_assoc, mul_inv_cancel_left₀ hc.ne']

end Ready
end StationPair

/-! ## Common hypotheses -/

/-- Reference geometry, family of actual geometries, and the fee schedule. -/
structure Cabin where
  D : Deck
  P : Hy Forecast
  χ : Hy (ℝ → ℝ)
  j : ℕ
  k : ℕ
  M : ℝ
  H : ℝ
  speed : ℝ
  jk : j ≤ k
  five : 5 ≤ k
  guard : reserve k + 5 ≤ D.m
  smooth : D.Smooth
  windy : Ev (Windy P)
  reads : Ev (Reads D.now P)
  sharp : Ev (Sharp (reserve k) M (Shard.adj P))
  high : Shooting.High (reserve k) H
  cd : Ev (ContDiff ℝ ∞ χ)
  jets (t : Hy ℝ) : jnorm (reserve k) χ t ≲ 1
  covers : H ≤ speed
  paid [Volley.API] : bill k M + power k * H ≤ speed

namespace Cabin

variable (c : Cabin)

abbrev r := reserve c.k
abbrev h := Stage.high c.k (testOrder c.k)

lemma kh : c.k ≤ c.h := (le_max_right ..).trans (Nat.le_add_right ..)

lemma hr : c.h ≤ c.r := le_max_left ..

lemma head : c.r + 4 ≤ c.D.k := Nat.le_sub_one_of_lt c.guard
lemma safe : c.r ≤ c.D.k := (Nat.le_add_right ..).trans c.head

lemma four : 4 ≤ c.k := le_trans (by decide) c.five

lemma top : 5 ≤ c.r := c.five.trans (c.kh.trans c.hr)

lemma rich (t) : Rich c.r c.χ t :=
  fun _ _ ↦ ⟨c.cd.mono (fun hi ↦ hi.contDiffAt), c.jets _⟩

lemma rich_shift (τ : Hy ℝ) (t) : Rich c.r (fun y ↦ c.χ (y+τ)) t := by
  intro y _
  exact ⟨c.cd.mono (fun hi ↦ (hi.comp (contDiff_id.add contDiff_const)).contDiffAt),
    by simpa only [jnorm_comp_add_right] using c.jets (y+τ)⟩

lemma level {t v : ℝ} {s u : Hy ℝ} (hs : Near (𝓝 t) s) (hv : Near (𝓝 v) (c.χ s))
    (hu : Near (𝓝 t) u) : Near (𝓝 v) (c.χ u) := by
  obtain ⟨B, _, he⟩ := uniformizeBound (fun _ ↦ True) (jnorm c.r c.χ) (fun _ ↦ 1)
    (fun y _ ↦ c.jets y)
  have hn : Near (𝓝 0) (B*‖u-s‖) := by simpa using (Near.const B).mul (hu.sub hs).norm
  have hd : Near (𝓝 0) (c.χ u - c.χ s) := by
    refine squeeze_zero_norm' ?_ hn.tendsto
    filter_upwards [he, c.cd] with i hi hc
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hc.differentiable (by simp) y)
      (fun y _ ↦ (fderiv_le_jnorm (le_trans (by decide) c.top)).trans
        ((le_abs_self _).trans (by simpa using hi y trivial))) trivial trivial
  simpa using hd.add hv

def Q : Hy Forecast := Shard.adj c.P

lemma adj [Volley.API] : Ev (Windy c.Q) := c.windy.mono fun hi ↦ Volley.ok.adj_windy hi

lemma inward : Ev (Volley.Inward c.Q) := c.reads.mono fun hi ↦ hi.inward

lemma phase {x : V 4} (hx : rad (sp x) < 0.138) :
    Strong c.r (fun y ↦ symbol (c.D.now y)) (fun y ↦ symbol (c.D.old y)) x :=
  ((c.smooth.strong x).post
    (.analytic (cd_symbol (c.D.reg _ (hx.trans (by norm_num))).sliced))).of_le
      (c.safe.trans c.D.k_le)

lemma phase_rule {x : V 4} (hx : rad (sp x) < 0.138) :
    Cloud x (fun y ↦ (c.Q y).a = symbol (c.D.now y)) := by
  intro y hy
  have hn := ((near_sp hy).map continuous_rad.continuousAt).ev_lt (Near.const _) hx
  exact (hn.and c.reads).mono fun hi ↦ hi.2.symbol _ hi.1.le

lemma strong_Q {x : V 4} (hx : rad (sp x) < 0.138) :
    Strong c.r (fun y ↦ (c.Q y).a) (fun y ↦ symbol (c.D.old y)) x :=
  (c.phase hx).congr (c.phase_rule hx) .rfl

lemma shifted {x : V 4} (hx : rad (sp x) < 0.138)
    {τ : Hy ℝ} (hp : Ev (Period c.D.now τ)) :
    Near (𝓝 (symbol (c.D.old x))) (Volley.shift c.Q τ x).a := by
  refine ((c.phase hx).near (.const _)).congr ?_
  filter_upwards [hp, c.reads] with i hi hr
  change _ = (c.P (axis τ+x)).a
  rw [add_comm, hr.symbol, hi.apply]
  · rfl
  · simpa [sp_add, axis] using hx.le

def pair (a b : Hy Node) : Hy StationPair := ⟨c.D.now, c.P, a, b, c.χ⟩

def radio (a b : Hy Node) : Hy Radio := (c.pair a b).radio

variable [Shooting.API] {a b : Node} {a' b' : Hy Node}

lemma out (ha : c.D.Site a a') : Cloud 0 (Outgoing c.D.now a') :=
  fun _ hl ↦ (ha.air c.smooth hl).mono fun hi ↦ hi.2

lemma reader (ha : c.D.Site a a') : Cloud 0 (Incoming c.D.now a') :=
  fun _ hl ↦ (ha.air c.smooth hl).mono fun hi ↦ hi.1

variable [Volley.API]

lemma online (ha : c.D.Site a a') (hb : c.D.Site b b') :
    StationPair.Online (c.pair a' b') :=
  StationPair.online (c.out ha) (c.reader hb) c.windy c.cd

lemma online_shift [Node.Theory] (ha : c.D.Site a a') (hb : c.D.Site b b')
    {τ : Hy ℝ} (hp : Ev (Period c.D.now τ)) :
    StationPair.Online (c.pair a' (b'.shift τ)) :=
  StationPair.online (c.out ha)
    (fun _ hl ↦ ((c.reader hb hl).and hp).mono fun hi ↦ hi.1.shift hi.2) c.windy c.cd

omit [Shooting.API] [Volley.API] in
lemma near_desk {l : Hy Desk} (hl : Near (𝓝 0) l) : Near (𝓝 0) (desk.symm l) := by
  simpa using hl.map desk.symm.continuous.continuousAt

variable [Fan.API]

lemma late (ha : c.D.Site a a') (hb : c.D.Site b b') (hlt : b.time < a.time) :
    Radio.Receipt (c.radio a' b') c.j false 1 := by
  have hon := c.online ha hb
  refine hon.1.late _ (hb.time.ev_lt ha.time hlt) ?_
  intro z hz
  have he := (hb.stamp_near (near_desk hz.fst)).ev_lt
    (ha.stamp_near (near_desk hz.snd)) hlt
  exact ((hon.2 hz).and he).mono fun hi ↦ hi.1.silent hi.2.le

lemma off (ha : c.D.Site a a') :
    Cloud 0 (fun z ↦ ¬Radio.active true z → (c.radio a' a').Silent z) := by
  intro z hz
  have he := ha.stamp_mono c.smooth hz.fst.fst hz.snd.fst
  filter_upwards [he, (c.online ha ha).2 hz] with i hi hr hf
  exact hr.silent (hi (le_of_not_gt fun h ↦ hf (fun _ ↦ h)))

end Cabin

/-! ## Separated clocks -/

/-- Receiver will be read with a time shift; always later for these estimates.
Here `b` is the node *before* the shift: our physical `pair` reads at
`b.shift τ`. -/
structure Cruise where
  g : Met
  P : Forecast
  a : Node
  b : Node
  χ : ℝ → ℝ
  τ : ℝ
  cut : ℝ
  speed : ℝ
  H : ℝ

namespace Cruise

variable (x : Cruise)

def T := x.b.time + 1

def pair : StationPair := ⟨x.g, x.P, x.a, x.b.shift x.τ, x.χ⟩

def slab : Slab where
  Q _ := Volley.shift x.pair.Q x.τ
  s θ :=
    { start := stamp x.g x.a θ.1 - x.τ
      path t := Shooting.map x.g x.a (emit x.τ (θ, t)) - axis x.τ
      amt t := charge x.g x.a (emit x.τ (θ, t)) }
  T := x.T
  cut := x.cut
  c := Real.exp (x.speed*x.τ)
  L := x.T - x.cut + x.τ + 1
  price := Real.exp (x.H*x.τ)

def fan := listen x.g x.b (fun t ↦ x.χ (t + x.τ))

def Ordered := x.a.time < x.b.time + x.τ

lemma time (θ t) : x.slab.path θ t 0 = t := add_sub_cancel_right ..

variable {θ : Dial}

lemma after {t} (ht : t ∈ x.slab.full θ) : stamp x.g x.a θ.1 ≤ t + x.τ :=
  sub_le_iff_le_add.mp ht.1

lemma slot (ho : Outgoing x.g x.a θ.1) (he : x.Ordered) (hc : x.cut ≤ x.a.time)
    (hi : Volley.Inward x.pair.Q) :
    x.slab.Slot outer θ := by
  have hb : Volley.Inside x.T (x.slab.s θ) 0.12 := by
    intro t ht
    change rad (sp (Shooting.map _ _ _ - axis x.τ)) ≤ _
    rw [sp_sub, axis, sp_tx, sub_zero]
    exact (ho.small _ (x.after ht)).le.trans (by norm_num)
  refine ⟨?_, ?_, fun t _ ↦ x.time ..,
    fun _ ht ↦ (hb _ ht).trans (by norm_num), ?_, ?_,
    .inr ⟨Volley.inward_shift hi _, hb, fun _ h ↦ h⟩⟩
  · change _ - (x.T - x.cut + x.τ + 1) ≤ stamp x.g x.a θ.1 - x.τ ∧
      stamp x.g x.a θ.1 - x.τ ≤ x.b.time + 1
    constructor
    · change x.T - _ ≤ _; linarith only [hc, ho.early]
    · unfold Ordered at he; linarith only [he, ho.late]
  · exact (ho.cd.comp _ contDiffAt_fst).sub contDiffAt_const
  · intro t ht
    exact ((ho.cd_map _ (x.after ht)).comp (f := emit x.τ)
      (θ, t) (emit_cd _).contDiffAt).sub contDiffAt_const
  · intro t ht
    exact (ho.cd_src _ (x.after ht)).comp (f := emit x.τ)
      (θ, t) (emit_cd _).contDiffAt

lemma window {b : Node} (hn : 0 ≤ x.τ) (hh : 0 ≤ x.H)
    (hc : x.cut ≤ x.T) (hb : b.time + 0.5 ≤ x.T) :
    x.slab.Window (space b x.cut) := by
  have hl := add_nonneg (add_nonneg (sub_nonneg.mpr hc) hn) zero_le_one
  refine ⟨Real.one_le_exp (mul_nonneg hh hn), Real.exp_pos _, hl, hc,
    fun y hy ↦ ⟨⟨hy.2.2.trans_le hb, hy.1.trans (by norm_num)⟩, hy.2.1, ?_⟩⟩
  change x.T - (x.T - x.cut + x.τ + 1) - 1 ≤ _
  linarith only [hn, hy.2.1]

lemma enters {l : V 3} (hr : Incoming x.g x.b l) :
    StationPair.Enters x.fan x.slab.T l :=
  ⟨hr.ramp, hr.before, fun _ ht ↦
    ⟨ht.2.trans_lt hr.late, (hr.small _ ht.1).trans_lt (by norm_num)⟩⟩

lemma film [Node.Theory] (hp : Period x.g x.τ) (z : Leads) :
    x.pair.Film z x.fan (axis x.τ) 1 0 (desk.symm z.1) := by
  have e (v : V 3) : Fan.relabel 1 0 v = v := by simp [Fan.relabel]
  refine ⟨zero_lt_one, e _, ?_, ?_, .inl ⟨?_, ?_⟩⟩
  · intro v
    rw [e, one_mul, add_comm]
    exact hp.stamp_shift _ _
  · intro y
    dsimp only
    rw [e, one_mul, one_smul, add_comm (axis _), add_comm ((axis x.τ) 0)]
    rw [← tx_shift, tx_sp]
    exact ⟨hp.map_shift x.b y,
      congrArg (x.χ (y 0+x.τ) • ·) (hp.amp_shift x.b y)⟩
  · rw [one_mul, add_comm]; exact hp.low_shift _
  · rw [one_mul, add_comm]; exact hp.high_shift _

lemma view (z : Leads) : Volley.View (x.pair.S z.2) (axis x.τ) 1 x.T
    (x.slab.s (Radio.direct z).1) := by
  refine ⟨?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [one_mul, add_comm]
    exact (sub_add_cancel _ _).symm
  · rw [one_mul, one_smul, add_comm (axis _), add_comm _ t]
    exact (beam_path ..).trans (sub_add_cancel _ _).symm
  · rw [one_mul, add_comm]
    exact beam_amt ..

lemma bridge [Node.Theory] [Volley.API] [Fan.API] (z : Leads)
    (hp : Period x.g x.τ) (he : x.Ordered) (hz : x.pair.Ready z)
    (hr : ∀ᶠ l in 𝓝 (desk.symm z.1), Incoming x.g x.b l)
    (hs : x.slab.Slot outer (Radio.direct z).1) :
    x.pair.radio.Bridge z x.slab.c x.fan (x.slab.w (Radio.direct z).1) (Radio.direct z).2 := by
  apply hz.bridge (x.film hp z) (Real.exp_pos _) (hr.mono fun _ hi ↦ x.enters hi)
  refine Volley.ok.covaries_shift (Volley.ok.adj_windy hz.windy) hz.runs hs.runs ?_ (x.view z)
  change max x.a.time (x.b.time+x.τ) + 1 = x.τ + (x.b.time+1)
  unfold Ordered at he
  rw [max_eq_right he.le]; abel

end Cruise

/-- The configuration in families. We'll use it at zero or infinite delay `τ`. -/
structure Trial where
  c : Cabin
  a : Node
  b : Node
  a' : Hy Node
  b' : Hy Node
  left : c.D.Site a a'
  right : c.D.Site b b'

namespace Trial

variable (x : Trial)

def floor := (x.right.base.above x.a.time).choose

lemma above : Above x.c.D.old x.b x.floor := (x.right.base.above _).choose_spec.1

lemma left_lt : x.floor < x.a.time := (x.right.base.above _).choose_spec.2

lemma right_lt : x.floor < x.b.time :=
  (x.right.base.above_edge x.above).trans x.right.base.lt

variable (τ : Hy ℝ)

def trip : Hy Cruise :=
  ⟨x.c.D.now, x.c.P, x.a', x.b', x.c.χ, τ, x.floor, x.c.speed, x.c.H⟩

def slab : Hy Slab := (x.trip τ).slab
def pair : Hy StationPair := (x.trip τ).pair
def radio : Hy Radio := (x.pair τ).radio
def endTime := x.b.time + 1
def Ω := space x.b x.floor

def stage : Stage :=
  Slab.stage (x.slab τ) x.Ω outer x.c.D.old (fun _ ↦ (x.trip τ).fan)
    (fun _ ↦ listen x.c.D.old x.b 1)
    (edge x.c.D.old x.b) (momentum x.c.D.old x.b)

lemma stop : (x.stage τ).stop = x.b.time := stamp_zero ..

/-- Common limiting geometry for the two separated regimes, giving both
the optical sweep (`see`) and the control needed for `Board.calm`. -/
structure Guide (w : Trace) : Prop where
  period : Ev (Period x.c.D.now τ)
  delay : Ev (0 ≤ τ)
  earlier : Ev (x.a'.time < x.b'.time + τ)
  hi : w.hi = x.endTime
  sweep : Sweep x.c.D.old x.Ω outer x.b (exitTime x.c.D.old x.b) w
  lo (θ : Hy Dial) : Near (𝓝 0) θ → Near (𝓝 w.lo) ((x.slab τ).lo θ)
  strong (θ : Hy Dial) : Near (𝓝 0) θ → ∀ t ∈ Icc w.lo w.hi,
    Strong x.c.r ((x.slab τ).path θ) (fun y ↦ (w.sky y).1) t
  deriv (t) : t ∈ Icc w.lo w.hi →
    deriv (fun y ↦ (w.sky y).1) t = pace x.c.D.old (w.sky t)

lemma tend : Near (𝓝 x.endTime) (x.slab τ).T := x.right.time.add (.const _)

lemma time : Cloud 0 (fun θ ↦ ∀ t ∈ Icc ((x.slab τ).lo θ) (x.slab τ).T,
    (x.slab τ).path θ t 0 = t) :=
  fun _ _ ↦ .of_forall fun [_] _ _ ↦ (x.trip τ).time ..

namespace Guide

variable {x τ} {w : Trace} (h : x.Guide τ w)
include h

lemma stop : Near (𝓝 w.hi) (x.slab τ).T := h.hi.symm ▸ x.tend τ

lemma see : (x.stage τ).See x.b (exitTime x.c.D.old x.b) w := by
  refine ⟨rfl, x.stop τ, rfl, edge_eq .., ⟨h.lo, fun _ _ ↦ h.stop, x.time τ, ?_⟩, h.sweep⟩
  exact fun θ hθ t ht r hr ↦ (h.strong θ hθ t ht).near_path
    (le_trans (by decide) x.c.top) hr (h.deriv t ht)

lemma charge :
    (Real.exp (x.c.speed*τ))⁻¹ * Real.exp (x.c.H*τ) ≲ 1 := by
  refine Bound.of_abs_le (h.delay.mono fun hi ↦ ?_)
  rw [← Real.exp_neg, ← Real.exp_add, Real.abs_exp, abs_one, Real.exp_le_one_iff,
    neg_add_nonpos_iff]
  exact mul_le_mul_of_nonneg_right x.c.covers hi

lemma pays [Volley.API] :
    (x.slab τ).c⁻¹ * (Real.exp (bill x.c.k x.c.M * (1 + (x.slab τ).L)) *
      (x.slab τ).price ^ power x.c.k) ≲ 1 := by
  let B := bill x.c.k x.c.M
  calc
    _ ≲ Real.exp (B * (1+((x.slab τ).T - x.floor + 1))) := by
      refine Bound.of_abs_le (h.delay.mono fun hi ↦ ?_)
      change |(Real.exp (x.c.speed*τ))⁻¹ *
        (Real.exp (B * (1+((x.slab τ).T - x.floor + τ + 1))) *
         (Real.exp (x.c.H*τ))^power x.c.k)| ≤ _
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
      have he : (B + power x.c.k * x.c.H) * τ ≤ x.c.speed * τ :=
        mul_le_mul_of_nonneg_right x.c.paid hi
      linarith only [he]
    _ ≲ 1 := finite_of_near ((Near.mul (.const B) (Near.add (.const 1)
      (((x.tend τ).sub (.const _)).add (.const 1)))).map Real.continuous_exp.continuousAt)

lemma axis : ‖Signal.axis τ‖ ≲ (x.slab τ).price :=
  axis_wage h.delay x.c.high.1

lemma start (θ : Hy Dial) (hθ : Near (𝓝 0) θ) :
    jnorm x.c.r (x.slab τ).start θ ≲ (x.slab τ).price := by
  have hs := ((Strong.id (x := (0 : Dial))).fst.post
    ((x.left.strong_stamp x.c.smooth).of_le x.c.safe)).rich hθ
  have ht : ‖τ‖ ≲ (x.slab τ).price := by simpa [Signal.axis, norm_tx] using h.axis
  exact Budget.bound_base.mp ((hs.jet.mono (Budget.bound_base.mpr
    (one_exp x.c.high.1.le h.delay))).sub (.const (Budget.bound_base.mpr ht))).bound

variable [Shooting.API]

lemma fees (θ : Hy Dial) (hθ : Near (𝓝 0) θ) (t : Hy ℝ) (ht : Ev (t ∈ (x.slab τ).full θ)) :
    jnorm x.c.r (x.slab τ).paths (θ, t) ≲ (x.slab τ).price ∧
    jnorm x.c.r (x.slab τ).amts (θ, t) ≲ (x.slab τ).price := by
  have hn : Near (𝓝 0) (sp (emit τ (θ, t))) := by simpa [emit] using hθ.fst
  obtain ⟨ha, hb⟩ := x.left.wage x.c.smooth x.c.high x.c.guard h.delay hn
    (ht.mono fun hi ↦ by
      rw [emit, sp_tx, tx_zero]; exact (x.trip τ).after hi)
    (x.endTime+1)
    (((x.tend τ).ev_lt (.const _) (lt_add_one _)).and ht |>.mono
      fun hi ↦ add_le_add_left (hi.2.2.trans hi.1.le) _)
  exact ⟨Budget.bound_base.mp
      ((jet_emit ha).sub (.const (Budget.bound_base.mpr h.axis))).bound,
    Budget.bound_base.mp (jet_emit hb).bound⟩

lemma slot : Cloud 0 ((x.slab τ).Slot outer) := by
  intro θ hθ
  filter_upwards [h.earlier, x.c.inward, x.c.out x.left hθ.fst,
    (Near.const _).ev_lt x.left.time x.left_lt] with i he hi ho hf
  exact (x.trip τ).slot ho he hf.le hi

variable [Volley.API]

lemma board : Slab.Board (x.slab τ) x.c.k x.Ω outer x.c.D.old x.c.M := by
  refine ⟨cylinder_open .., isOpen_lt continuous_const (continuous_rad.comp continuous_sp),
    fun y hy ↦ x.c.D.reg _ (hy.1.trans (by norm_num)), ?_, Bound.const _,
    finite_of_near (x.tend τ), ?_, fun _ hy ↦ x.c.shifted hy.1 h.period,
    h.slot, h.start, h.fees, ?_, h.pays, h.charge⟩
  · have hb : x.b.time + 0.5 < x.endTime := add_lt_add_right (by norm_num) _
    have hf : x.floor < x.endTime := x.right_lt.trans (lt_add_one _)
    filter_upwards [h.delay, (Near.const _).ev_lt (x.tend τ) hf,
      (Near.const _).ev_lt (x.tend τ) hb] with i hi hf hb
    exact (x.trip τ).window hi x.c.high.1.le hf.le hb.le
  · refine ⟨_, univ_mem, fun _ _ ↦ ?_⟩
    filter_upwards [x.c.adj, x.c.sharp] with i hi hs
    have hw := Volley.windy_shift hi τ
    exact ⟨Volley.constant hw, Volley.constant_bounds hw (Volley.sharp_shift hs τ)⟩
  · intro θ hθ t ht
    obtain ⟨_, hu, hn⟩ := compact_segment (h.lo θ hθ) h.stop ht
    exact ((h.strong θ hθ _ hu).rich hn).bound

lemma sound [LensAPI] : (x.stage τ).Sound x.c.k (testOrder x.c.k) := by
  have hj := x.c.hr.trans x.c.safe
  refine ⟨x.c.five, h.board.good, Slab.linear _, h.see.vertex, h.see.rear,
    x.right.base.lt_low, x.right.base.lt_high, x.right.base.lt_stop.trans_eq (x.stop τ).symm,
    Strong.const x.right.low_near, Strong.const x.right.high_near,
    ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (Strong.id (x := ((0 : Dial), (0 : V 3)))).snd.post
      ((x.right.strong_stamp x.c.smooth).of_le hj)
  · exact (Strong.id (x := ((0 : Dial), Signal.axis t))).snd.post
      ((x.right.strong_map x.c.smooth ht.1).of_le hj)
  · have hi := (Strong.id (k := x.c.h) (x := ((0 : Dial), Signal.axis t))).snd
    exact (hi.time.pull ((x.c.rich_shift τ _).of_le x.c.hr)).smul
      (hi.post ((x.right.strong_amp x.c.smooth ht.1).of_le hj)).rich

variable [Node.Theory]

lemma online : StationPair.Online (x.pair τ) :=
  x.c.online_shift x.left x.right h.period

variable [Fan.API]

lemma direct : Radio.Direct (x.radio τ) (x.stage τ) (Real.exp (x.c.speed * τ)) := by
  intro z hz
  unfold Radio.bridges
  filter_upwards [h.period, h.earlier, h.online.2 hz,
    (x.c.reader x.right).germ (Cabin.near_desk hz.fst),
    h.slot ((Cabin.near_desk hz.snd).prodMk (.const 0))] with i hp he hr hi hs
  exact (x.trip τ).bridge z hp he hr hi hs

lemma receipt [LensAPI] [Shard.API] (hc : (x.stage τ).Clean) :
    Radio.Receipt (x.radio τ) x.c.j false (Real.exp (x.c.speed * τ)) :=
  h.online.1.cross x.c.jk x.c.four h.earlier
    (.of_forall fun [_] ↦ (Real.exp_pos _).le)
    (h.sound.heard hc) h.direct

end Guide

lemma long
    [Shooting.API] [Volley.API] [Node.Theory] [Fan.API] [LensAPI] [Shard.API]
    (hp : Ev (∃ m : ℤ, τ = Cyl.shift (m*x.c.D.p))) (ht : Near atTop τ) :
    Radio.Receipt (x.radio τ) x.c.j false (Real.exp (x.c.speed * τ)) := by
  have h : x.Guide τ (far x.c.D.d x.c.D.g x.b x.floor) := by
    refine ⟨x.c.D.period hp, ht.ev (eventually_ge_atTop 0),
      (finite_lt (x.left.time.sub x.right.time) ht).mono (fun hi ↦ sub_lt_iff_lt_add'.mp hi),
      rfl, x.right.base.sweep_far x.above, ?_,
      fun _ hθ t _ ↦ (x.left.reset_strong x.c.smooth hθ.fst hp ht t).of_le x.c.safe,
      fun t _ ↦ x.c.D.deriv_final t⟩
    intro θ hθ
    apply (Near.const x.floor).congr
    filter_upwards [finite_lt ((x.left.stamp_near hθ.fst).sub (.const x.floor)) ht] with i hi
    exact (max_eq_right (sub_le_iff_le_add.mpr (sub_lt_iff_lt_add'.mp hi).le)).symm
  apply h.receipt
  intro t ht
  exact h.see.miss t fun _ ↦ x.right.base.misses_far
    (x.right.base.lt_low.le.trans ht.1)

/-! ### Short kernels -/

lemma axis0 : axis 0 = 0 := by simp [axis]

lemma radio_zero [UIdx] : x.radio 0 = x.c.radio x.a' x.b' :=
  congrArg StationPair.radio (congrArg (fun b : Node ↦
    ({ b := b, g := x.c.D.now, a := x.a', P := x.c.P, χ := x.c.χ } : StationPair))
    (show x.b'.shift 0 = _ from Prod.ext (by simp [Node.shift, Node.event]) rfl))

lemma path_zero [UIdx] (θ : Dial) (t) :
    (x.stage 0).path θ t = Shooting.map x.c.D.now x.a' (tx t θ.1) := by
  change Shooting.map x.c.D.now x.a' (tx (t+0) θ.1) - axis 0 = _
  rw [add_zero, axis0, sub_zero]

lemma src_zero [UIdx] (θ : Dial) (t) :
    (x.stage 0).src θ t = up (charge x.c.D.now x.a' (tx t θ.1)) := by
  change (Real.exp (_*0))⁻¹ • up (charge x.c.D.now x.a' (tx (t+0) θ.1)) = _
  rw [mul_zero, Real.exp_zero, inv_one, one_smul, add_zero]

lemma principal_zero [UIdx] (θ : Dial) (y) :
    ((x.stage 0).p (θ, y)).a = (x.c.Q y).a := by
  change (x.c.Q (axis 0 + y)).a = _
  rw [axis0, zero_add]

def shadow := short x.c.D.old x.a x.b

lemma nearby (he : Earlier x.c.D.g x.c.D.d x.a.event x.b.event) :
    x.Guide 0 x.shadow := by
  refine ⟨?_, ev_const.mpr le_rfl, ?_, rfl,
    x.right.base.sweep_short x.left.base he x.above, ?_, ?_, ?_⟩
  · filter_upwards with i y; rw [axis0, add_zero]
  · simpa only [add_zero] using x.left.time.ev_lt x.right.time he.lt
  · intro θ hθ
    have ht := x.left.stamp_near hθ.fst
    refine ht.congr (((Near.const _).ev_lt ht x.left_lt).mono fun hi ↦ ?_)
    change _ = max (stamp x.c.D.now x.a' θ.1 - 0) x.floor
    rw [sub_zero, max_eq_left hi.le]
  · intro θ hθ t ht
    have hs := (x.left.strong_map x.c.smooth (x.left.base.lt.le.trans ht.1)).of_le x.c.safe
    exact (((Strong.id (x := t)).tx (.const hθ.fst)).post hs).congr
      (fun _ _ ↦ .of_forall fun [_] ↦ x.path_zero ..) .rfl
  · exact fun t ht ↦ x.left.base.deriv_map (x.left.base.lt.le.trans ht.1)

lemma miss (hg : x.Guide 0 x.shadow)
    (t) (ht : t ∈ Icc ((x.stage 0).f₀ 0).lo (x.stage 0).stop)
    (hn : ¬Hit x.c.D.g x.c.D.d (launch x.c.D.g x.c.D.d x.a)
      (launch x.c.D.g x.c.D.d x.b) t) :
    (x.stage 0).Miss t :=
  hg.see.miss t fun hu ↦ x.right.base.misses_short x.left.base hu.1
    (x.right.base.lt_low.le.trans ht.1) hn

lemma clean
    [Shooting.API] [Volley.API] [Node.Theory] [Fan.API] [LensAPI] [Shard.API]
    (he : Earlier x.c.D.g x.c.D.d x.a.event x.b.event)
    (hn : ∀ t, ¬Hit x.c.D.g x.c.D.d (launch x.c.D.g x.c.D.d x.a)
      (launch x.c.D.g x.c.D.d x.b) t) :
    Radio.Receipt (x.c.radio x.a' x.b') x.c.j false 1 := by
  have g := x.nearby he
  simpa only [mul_zero, Real.exp_zero, radio_zero] using
    g.receipt (fun t ht ↦ x.miss g t ht (hn t))

/-- Near a contact, insert the more precise geometry supplied by `Runway` —
including high **joint** jets of the path and limiting values of the amplitudes.
Get amplification by `Stage.Tuned.amplified`, then the bridge knows our tap. -/
lemma hit
    [Shooting.API] [Volley.API] [Node.Theory] [Fan.API] [LensAPI] [Shard.API]
    {t : ℝ} (h : Strike x.c.D.p x.c.D.d x.c.D.g x.a x.b t)
    {q : V 4} (hq : complex ((stat x.c.D.old x.a x.b t).screen q) ^ 4 =
      (stat x.c.D.old x.a x.b t).aim)
    {t' ε : Hy ℝ} (ht : Near (𝓝 t) t') (he : Near (𝓝[>] 0) ε)
    (hv : Near (𝓝 1) (x.c.χ t'))
    (hd : Near (𝓝 q) (ε⁻¹ • (Layout.here x.c.D.g' x.c.D.d x.b' t' -
                               Layout.here x.c.D.g' x.c.D.d x.a' t'))) :
    Near (𝓝 (-(stat x.c.D.old x.a x.b t).spark)) (ε^4 * (x.c.radio x.a' x.b').tap) := by
  let m : Stage.Mark := ⟨t, stat x.c.D.old x.a x.b t, ε, Shooting.map x.c.D.old x.a⟩
  have g := x.nearby h.earlier
  suffices hm : (x.stage 0).Marked m x.c.k (testOrder x.c.k) by
    have ha : (x.stage 0).Tuned m x.c.k (testOrder x.c.k) := ⟨g.sound, hm⟩
    have hb : Radio.Direct (x.radio 0) (x.stage 0) 1 := by simpa using g.direct
    have hr := g.online.1.amplified g.earlier ha.amplified hb.angular
    exact hr.congr (.of_forall fun [_] ↦ congrArg (fun r : Radio ↦ _ * r.tap) x.radio_zero)
  have ha := h.edge_lt.le
  have hb := h.exit_lt.le
  have hj := x.c.hr.trans x.c.safe
  have hi := Strong.id (k := x.c.h) (x := ((0 : Dial), t))
  have hs := (hi.snd.tx hi.fst.fst).post
    ((x.left.strong_charge x.c.smooth ha).of_le hj)
  have hs' : Strong x.c.h (Function.uncurry (x.stage 0).src)
      (fun z ↦ up (charge x.c.D.old x.a (tx z.2 z.1.1))) ((0 : Dial), t) :=
    (hs.clm up).congr (fun _ _ ↦ .of_forall fun [_] ↦ x.src_zero ..) .rfl
  have hr : rad (sp (Shooting.map x.c.D.old x.b (axis t))) < 0.138 := by
    rw [← h.meets]
    exact (h.left.pad.outgoing ((stamp_zero _ _).trans_le h.left_lt.le)).trans (by norm_num)
  refine ⟨⟨h.interior.1, h.interior.2.trans_eq (x.stop _).symm⟩,
    fun t ht hn ↦ x.miss g t ht (fun he ↦ hn (h.contact.unique he)),
    rfl, rfl, rfl, h.meets, h.good, h.focus_a.1.diff, ?_, hs'.rich, ?_, ?_, x.time _,
    ?_, fun _ ↦ rfl, ?_, ?_, he, t', ht, q, hq, ?_⟩
  · exact ((hi.snd.tx hi.fst.fst).post
      ((x.left.strong_map x.c.smooth ha).of_le hj)).congr
        (fun _ _ ↦ .of_forall fun [_] ↦ x.path_zero ..) .rfl
  · intro z hz
    have hn := (x.right.strong_map x.c.smooth hb).near hz.snd
    filter_upwards [x.c.phase_rule hr hn, x.right.focus hb h.right_gt hz.snd] with i he hf
    exact ⟨_, _, (x.principal_zero ..).trans he, hf.lit⟩
  · exact (((Strong.id (x := ((0 : Dial), (x.stage 0).place t))).snd.post
      ((x.c.strong_Q hr).of_le x.c.hr))).congr
      (fun z _ ↦ .of_forall fun [_] ↦ x.principal_zero z.1 z.2) .rfl
  · exact fun z hz ↦ near_Ioo (g.lo _ hz.fst) g.stop hz.snd
      ⟨h.left_lt, h.right_gt.trans (lt_add_one _)⟩
  · intro y hy
    have hn : Near (𝓝 t) (y 0+0) := by simpa using! hy.apply 0
    have hl := (x.c.level ht hv hn).smul ((x.right.strong_amp x.c.smooth hb).near hy)
    rw [one_smul] at hl
    exact hl
  · intro r hr
    have hu := hs'.nears ((Near.const 0).prodMk hr) (congrArg up h.charge_eq)
    exact hu
  · apply hd.congr
    filter_upwards [x.left.map_here ha ht, x.right.map_here hb ht] with i ha hb
    rw [← ha, ← hb, x.path_zero]
    rfl

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
