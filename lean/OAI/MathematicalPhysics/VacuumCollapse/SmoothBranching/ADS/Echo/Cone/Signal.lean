module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Symm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# From wavefront to a kernel signal and propagation

In the echo cone lemma (ADS qecho) the short-range kernel is
a delta function of the cone equation, with a separate branch
condition from time orientation. Here we find a link as in
`Cone.Range` from any output wavefront frequency, back to
an input wavefront frequency. We use liftable input on the
whole doubled cylinder.

* Window the input to one patch.
* Replace the branch indicator by a liftable function of time
  difference preserving nonvanishing. Take this function 1 if
  the branch is automatic (away from ambiguous points).
* We can test the cone delta by an annular Fourier profile at
  some scale. We only need existence of a scale thanks to zoom
  calculus, and prove this by Fourier injectivity. Polar
  coordinates relate the delta and profile kernels.
* Wavefront partner via the window.
* Two short flights give a half-cycle; use symmetry to fold the input.
* Putting this together with the cone-relation geometry:
  the full wavefront rule propagates (`Sparse.echo`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

noncomputable section

open scoped ZoomCalc.ZRead KArith

open ZoomCalc Box
open Wave Rays
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

section
variable [Zoom]

public theorem interval {a b : K} (hab : a ≤ b) : (boxZ a b).set = Set.Icc a b :=
  (boxZ_set_k ..).trans (Set.uIcc_of_le hab)

public theorem some_ne {A : Type} {μ : MeasureZ A} {f : A → KC}
    (h : integralZ μ f ≠ 0) : ∃ x ∈ μ.set, f x ≠ 0 := by
  by_contra! hh
  exact h ((integralZ_congr' hh).trans (integralZ_zero _))

/-- Finite detector of a frequency. -/
structure Detector (ξ : Patch) where
  μ : MeasureZ Patch
  w : Patch → KC
  finite : μ.Finite
  small : μ.set ⊆ tile Patch
  lifts : Lifts w
  hear {f : Patch → KC} : LiftsOn f (tile Patch) →
    (∫ᶻ u, w u * f u ∂μ) ≠ 0 → WF f ξ

attribute [local instance] Detector.finite

variable [GenericTheory]

private theorem enclose {s : Set Patch} (hs : CompactZ s) (sm : s ⊆ tile Patch) :
    ∃ a b : Patch, Cart.LE a b ∧ (boxZ a b).set ⊆ tile Patch ∧ s ⊆ (boxZ a b).set := by
  obtain ⟨x,hx,m⟩ := (hs.insert 0).exists_isMaxOn (Set.insert_nonempty ..)
    (Cart.lifts_size.restrict _)
  let R := Cart.size x
  have pos : -R ≤ R := neg_le_self (Cart.size_nonneg x)
  refine ⟨Cart.const (-R), Cart.const R, fun i => by simpa only [Cart.coord_const], ?_, ?_⟩
  · have hp : Price 0 R := Cart.price_size.mpr (hx.elim (fun e => e ▸ Price.zero) (fun h => sm h))
    intro y hy
    refine mem_tile.mpr (Cart.price_iff.mpr fun i => ?_)
    have h := hy i
    rw [Cart.coord_const, Cart.coord_const, Set.uIcc_of_le pos] at h
    exact hp.of_abs_le ((abs_le.mpr h).trans (le_abs_self _))
  · intro y hy i
    rw [Cart.coord_const, Cart.coord_const, Set.uIcc_of_le pos]
    exact abs_le.mp ((Cart.abs_coord_le_size ..).trans (m (.inr hy)))

variable [IntegrationTheory] [LocalTheory]

theorem detect {f : Patch → KC} (lf : LiftsOn f (tile Patch)) {ξ} (h : WF f ξ) :
    ∃ d : Detector ξ, (∫ᶻ u, d.w u * f u ∂d.μ) ≠ 0 := by
  obtain ⟨χ,hχ,h⟩ := h
  obtain ⟨_,hs,sm,sp⟩ := hχ.support
  obtain ⟨a,b,hab,ha,hb⟩ := enclose hs sm
  let t u := KC.phase (-pairZ ξ u)
  have lt : Lifts t := (LiftsOn.id.linear (pairZLinear ξ)).neg.phase
  have e {g} (lg : LiftsOn g (tile Patch)) :
      fourierZ (fun u => χ u * g u) ξ ≠ 0 ↔ ∫ᶻ u in a..b, t u * χ u * g u ≠ 0 := by
    simp only [fourierZ_apply, smul_eq_mul]
    rw [volumeZ_eq_boxZ (lt.mul (hχ.lifts_mul lg)) hab
      (fun x hx => hb (sp x (left_ne_zero_of_mul (right_ne_zero_of_mul hx))))]
    simp only [smul_eq_zero, (fourierScale_pos _).ne', false_or, mul_assoc, ne_eq]
  exact ⟨⟨_,_,inferInstance,ha,lt.mul hχ.lifts,
    fun lg ne => ⟨_,hχ,(e lg).mpr ne⟩⟩, (e lf).mp h⟩

end

attribute [local instance] Detector.finite

section Boxes

variable [Zoom] [IntegrationTheory]

public theorem enclose_vol {f : K → KC} (lf : Lifts f) {a b : K} (ab : a ≤ b)
    (h : ∀ x, f x ≠ 0 → x ∈ Set.Icc a b) :
    integralZ volumeZ f = integralZ (boxZ a b) f :=
  volumeZ_eq_boxZ lf (fun _ => ab) (by rw [interval ab]; exact h)

public theorem box_scale {f : K → KC} (lf : Lifts f) (s a b : K) :
    ∫ᶻ x in a..b, s • f (s*x) = integralZ (boxZ (s*a) (s*b)) f := by
  have h := boxZ_scale (c := s) (a := a) (b := b) (lf.restrict _)
  rw [show Nat.card (Cart.Index K) = 1 from (Nat.card_unique : Nat.card Unit = _), pow_one] at h
  rw [integralZ_smul]; exact h

theorem tone [FourierTheory] {f : K → KC} (lf : Lifts f) {a b : K} (ab : a ≤ b)
    (h : ∀ x, f x ≠ 0 → x ∈ Set.Icc a b) {x} (hx : f x ≠ 0) :
    ∃ c, ∫ᶻ v in a..b, KC.phase (c*v) * f v ≠ 0 := by
  by_contra! e
  have supp : BoundSupportZ f :=
    hasCompactSupportZ_iff_bound.mp ⟨_, (boxZ a b).compact_set, Set.subset_univ _,
      by rw [interval ab]; exact fun x _ => h x⟩
  apply hx
  refine congrFun (fourierZ_inj lf supp (.const 0)
    ⟨0, fun _ ne => (ne rfl).elim⟩ ?_) _
  funext c
  rw [fourierZ_zero]
  simp only [fourierZ_apply, smul_eq_mul, pairZ_k, ← neg_mul]
  rw [enclose_vol (by zread [lf]) ab (fun v hv => h v (right_ne_zero_of_mul hv)),
    e, smul_zero]

end Boxes

/-! ## Detecting by an annular profile

Pick a nonnegative cutoff χ supported in [1,2], and profile
`ψ(x) = ∫ s χ(s) exp(i s x) ds`. If `N` is liftable with compact
support and nonzero at zero, then `∫ ψ(a r) N(r) dr` must be
nonzero for some `a`: by scaling and Fubini this is a Fourier
integral of `G(v) = ∫ χ(s) N(v/s) ds`, which is nonzero at zero.
-/

namespace Bandpass

variable [Zoom]

open ZoomCalc.K.smoothTransition

def χ (s : K) : K := K.smoothTransition (2*s-2) * K.smoothTransition (4-2*s)

theorem lifts_χ : Lifts χ := by
  unfold χ
  exact .mul (.smoothTransition (by zread)) (.smoothTransition (by zread))

def g (s : K) : KC := s • (χ s : KC)

theorem lifts_g : Lifts g := .smul .id lifts_χ.ofK

theorem supp (s : K) (h : g s ≠ 0) : s ∈ Set.Icc 1 2 := by
  unfold g χ at h
  constructor
  · by_contra! e
    rw [zero_of_nonpos (by karith [e]), zero_mul, KC.ofK_zero, smul_zero] at h
    exact h rfl
  · by_contra! e
    have : 4-2*s ≤ 0 := by karith [e]
    rw [zero_of_nonpos this, mul_zero, KC.ofK_zero, smul_zero] at h
    exact h rfl

abbrev μ : MeasureZ K := boxZ 1 2

theorem set_eq : μ.set = Set.Icc 1 2 := interval (by karith)

theorem small : Set.Icc (1:K) 2 ⊆ tile K := by
  rintro s ⟨s1,s2⟩
  exact (show Price 0 (2:K) by zprice []).of_abs_le
    ((abs_le.mpr ⟨by karith [s1], s2⟩).trans (le_abs_self _))

theorem hol_g [ElemTheory] {s : Set K}
    (h : ∀ x ∈ s, ∀ y ∈ s, Price 0 (x-y)) : Hol g s := by
  intro f hf m
  unfold g χ
  refine hf.smul (Arc.ofK (Arc.mul (Arc.smoothTransition
    (((Arc.const _).mul hf).sub (.const _)) ?_) (Arc.smoothTransition
    ((Arc.const _).sub ((Arc.const _).mul hf)) ?_)))
  · intro t ht
    rw [show 2*f t-2-(2*f 0-2) = 2*(f t - f 0) by karith]
    zprice [h _ (m ht) _ (m zero_mem_delta)]
  · intro t ht
    rw [show 4-2*f t-(4-2*f 0) = 2*(f 0-f t) by karith]
    zprice [h _ (m zero_mem_delta) _ (m ht)]

def ψ (x : K) : KC := ∫ᶻ s, KC.phase (s*x) * g s ∂μ

variable [IntegrationTheory]

theorem ψ_eq (x : K) : ψ x = ∫ᶻ s, KC.phase (s*x) * g s :=
  (enclose_vol (by zread [lifts_g]) (by karith) (fun _ h => supp _ (right_ne_zero_of_mul h))).symm

theorem mass_ne : ∫ᶻ s, (χ s : KC) ∂μ ≠ 0 := by
  have h : 0 < integralZ μ χ := by
    refine boxZ_pos (x := 3/2) (lifts_χ.restrict _) (by rw [Cart.content_k]; karith)
      (fun _ _ => mul_nonneg (nonneg _) (nonneg _)) ?_ ?_
    · rw [interval (by karith)]
      constructor <;> karith
    · rw [χ, one_of_one_le (by karith), one_of_one_le (by karith)]
      karith
  rw [← coe_integralZ]
  simpa using h.ne'

theorem profile [ElemTheory] [FourierTheory] : Profile ψ := by
  have hs : Test g :=
    ⟨lifts_g, hol_g (fun _ hx _ hy => Price.sub hx hy), _, μ.compact_set,
      set_eq.symm ▸ small, by rw [set_eq]; exact supp⟩
  refine ⟨?_, g, hs, supp, fun x => (ψ_eq x).trans (integralZ_congr fun s _ => mul_comm ..)⟩
  have b : PhaseBand 0 0 g := by
    refine ⟨lifts_g, ?_, fun x => hol_g ?_⟩
    · rw [neg_zero]
      exact fun s h => small (supp s h)
    · intro _ hy _ hz
      exact (High.price hy).sub_trans (High.price hz).sub_symm
  have eq : ψ = fun x => (fourierScale K)⁻¹ • fourierInvZ g x := by
    funext x
    simp only [ψ_eq, fourierInvZ_apply, inv_smul_smul₀ (fourierScale_pos K).ne',
      smul_eq_mul, pairZ_k, mul_comm x]
  rw [eq]
  have b' := b.fourierInvZ
  exact ⟨.smul (.const _) b'.lifts, fun x h => b'.support x (right_ne_zero_of_smul h),
    fun x => .smul (.const _) (b'.hol x)⟩

omit [IntegrationTheory] in
theorem pos {s : K} (hs : s ∈ μ.set) : 0 < s := by
  rw [set_eq] at hs
  exact zero_lt_one.trans_le hs.1

variable {N : K → KC} (l : Lifts N) (sp : ∀ x, N x ≠ 0 → x ∈ Set.Icc (-2) 2)
include sp

omit [IntegrationTheory] in
private theorem bound {s v} (hs : s ∈ μ.set) (h : N (v/s) ≠ 0) :
    v ∈ Set.Icc (s*(-2)) (s*2) ∧ v ∈ Set.Icc (-4) 4 := by
  obtain ⟨hl,hu⟩ := sp _ h
  rw [le_div_iff₀ (pos hs)] at hl
  rw [div_le_iff₀ (pos hs)] at hu
  rw [set_eq] at hs
  exact ⟨⟨by karith [hl], by karith [hu]⟩, by karith [hs.2,hl], by karith [hs.2,hu]⟩

include l

private theorem scale (a : K) {s : K} (hs : s ∈ μ.set) :
    (∫ᶻ v in -4..4, KC.phase (a*v) * (χ s * N (v/s))) =
    (∫ᶻ r in -2..2, KC.phase (s*(a*r)) * g s * N r) := by
  let F v := KC.phase (a*v) * (χ s * N (v/s))
  have lf : Lifts F := by unfold F; simp only [div_eq_mul_inv]; zread [l]
  have hs' : s*(-2) ≤ s*2 := by karith [pos hs]
  have h v (hv : F v ≠ 0) := bound sp hs (right_ne_zero_of_mul (right_ne_zero_of_mul hv))
  rw [← enclose_vol lf (by karith) (fun v hv => (h v hv).2), enclose_vol lf hs'
    (fun v hv => (h v hv).1), ← box_scale lf]
  refine integralZ_congr fun r _ => ?_
  dsimp [F]
  rw [g, mul_div_cancel_left₀ _ (pos hs).ne', mul_left_comm a, KC.smul_def, KC.smul_def,
    mul_left_comm (s : KC), mul_assoc (KC.phase _), mul_assoc]

variable [GenericTheory] [FourierTheory]

theorem hears (h : N 0 ≠ 0) :
    ∃ a, ∫ᶻ r in -2..2, ψ (a*r) * N r ≠ 0 := by
  let G v := ∫ᶻ s, χ s * N (v/s) ∂μ
  have ll {S : Set K} : LiftsOn (fun p => χ p.2 * N (p.1/p.2)) (S ×ˢ μ.set) := by
    refine .mul (LiftsOn.id.snd.post lifts_χ.ofK) (LiftsOn.post ?_ l)
    simp only [div_eq_mul_inv]
    exact .mul (.fst .id) (.inv (.snd .id) (fun _ hp => (pos hp.2).ne'))
  have lg : Lifts G := LiftsOn.integralZ_finite ll
  have supp v (h : G v ≠ 0) : v ∈ Set.Icc (-4) 4 := by
    obtain ⟨_,hs,ne⟩ := some_ne h
    exact (bound sp hs (right_ne_zero_of_mul ne)).2
  have ne : G 0 ≠ 0 := by
    simp only [G, zero_div, integralZ_mul_const_c]
    exact mul_ne_zero mass_ne h
  obtain ⟨a,ha⟩ := tone lg (by karith) supp ne
  refine ⟨a, ne_of_eq_of_ne ?_ ha⟩
  simp only [ψ, G, ← integralZ_mul_const_c, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite, integralZ_swap_finite (ν := μ)]
  · exact integralZ_congr fun s hs => (scale l sp a hs).symm
  · exact LiftsOn.mul (by zread) ll
  · unfold Function.uncurry; zread [l, lifts_g]

end Bandpass

/-! ## The cone delta and profile kernels by polar coordinates -/

section

variable [Zoom]

public theorem dot_z (q p : KS3) : q.val ⬝ᵥ p.val = KS3.z (p * q⁻¹) := by
  rw [dotProduct_comm, kdot_Q]
  change _ = KS3.z p * KS3.z q⁻¹ - KS3.xyz p ⬝ᵥ KS3.xyz q⁻¹
  rw [KS3.xyz_inv, KS3.z_inv, dotProduct_neg, sub_neg_eq_add, add_comm]
  rfl

public theorem lifts_qmul : Lifts (fun x : KS3 × KS3 => x.1 * x.2) :=
  ⟨fun x => x.1 * x.2, fun _ _ _ hx => hx.fst.ksph_val.mulQ hx.snd.ksph_val⟩

theorem lifts_cone : Lifts (fun x : KESU × KESU => cone x.1 x.2) := by
  unfold cone
  zread [@Reads.ksph_val, @Reads.kdot]

namespace Front

def clip (z : K) : K := max (-1) (min z 1)

theorem clip_id {z : K} (h : z ∈ Set.Icc (-1) 1) : clip z = z := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

def width (z : K) : K := K.sqrt (1-(clip z)^2)

def direction (z : K) (n : KS2) : KS3 :=
  ⟨packQ (width z • n.val) (clip z), by
    rw [dot_packQ, smul_dotProduct, dotProduct_smul, n.2, smul_eq_mul, smul_eq_mul,
      mul_one, ← sq, width, K.sq_sqrt]
    · karith
    · have h : clip z ∈ Set.Icc (-1) 1 :=
        ⟨le_max_left .., max_le (by karith) (min_le_right ..)⟩
      karith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]⟩

theorem lifts_clip : Lifts clip := by unfold clip; zread

theorem lifts_width : Lifts width :=
  .sqrt (.sub (.const _) (lifts_clip.pow _))

theorem lifts_dir : Lifts (fun x : K × KS2 => direction x.1 x.2) := by
  refine liftsOn_ksph_iff.mpr ?_
  dsimp only [direction]
  zread [@Reads.packQ, lifts_width, lifts_clip, @Reads.ksph_val]

theorem cos_range (s : K) : K.cos s ∈ Set.Icc (-1) 1 :=
  abs_le.mp (K.abs_cos_le_one _)

theorem width_cos {s : K} (hs : s ∈ Set.Icc 0 K.pi) : width (K.cos s) = K.sin s := by
  rw [width, clip_id (cos_range s),
    show 1 - s.cos^2 = s.sin^2 by karith [K.sin_sq_add_cos_sq s],
    K.sqrt_sq (K.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)]

theorem dir_cos {s : K} (hs : s ∈ Set.Icc 0 K.pi) (n : KS2) :
    direction (K.cos s) n = KS3.polar s n := by
  refine Subtype.ext ?_
  dsimp only [direction]
  rw [KS3.val_polar, width_cos hs, clip_id (cos_range s)]

theorem inside {z : K} (h : width z ≠ 0) : z ∈ Set.Ioo (-1) 1 := by
  have e : 1-(clip z)^2 ≠ 0 := fun eq => h (by rw [width, eq, K.sqrt_zero])
  constructor
  · by_contra! bad
    exact e (by rw [clip, max_eq_left (min_le_of_left_le bad)]; karith)
  · by_contra! bad
    exact e (by rw [clip, min_eq_right bad, max_eq_right (by karith)]; karith)

/-- Backward sample on a (possibly offset) light cone. -/
def spot (x : KESU) (s r : K) (n : KS2) : KESU :=
  (x.1 - s, direction (K.cos s - r) n * x.2)

/-- Cone density in the level variable r of the cone equation. -/
def wave (b : KESU → KC) (x : KESU) (s r : K) : KC :=
  width (K.cos s - r) • ∫ᶻ n, b (spot x s r n) ∂kArea2

theorem lifts_spot : Lifts (fun p : KESU × K × K × KS2 =>
    spot p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold spot
  zread [lifts_dir, lifts_qmul]

variable {b : KESU → KC} {x : KESU} {s r : K}

theorem inside_wave (h : wave b x s r ≠ 0) :
    K.cos s - r ∈ Set.Ioo (-1) 1 :=
  inside (left_ne_zero_of_smul h)

theorem wave_support (h : wave b x s r ≠ 0) :
    r ∈ Set.Icc (s.cos-1) (s.cos+1) ∧ r ∈ Set.Icc (-2) 2 := by
  obtain ⟨hl,hu⟩ := inside_wave h
  obtain ⟨cl,cu⟩ := cos_range s
  exact ⟨⟨by karith [hu], by karith [hl]⟩, by karith [hu,cl], by karith [hl,cu]⟩

theorem anchor (h : wave b x s 0 ≠ 0) :
    s ≠ 0 ∧ ∃ y : KESU, b y ≠ 0 ∧ x.1 - y.1 = s ∧ cone x y = 0 := by
  constructor
  · have := (inside_wave h).2
    rintro rfl
    rw [K.cos_zero, sub_zero] at this
    exact lt_irrefl _ this
  obtain ⟨n, _, hn⟩ := some_ne (right_ne_zero_of_smul h)
  refine ⟨_, hn, sub_sub_cancel _ _, ?_⟩
  simp only [cone, spot, dot_z, sub_sub_cancel, sub_zero, mul_inv_cancel_right]
  exact sub_eq_zero.mpr (clip_id (cos_range s)).symm

variable [GenericTheory] [KAreaRender]

theorem lifts_wave (lb : Lifts b) : Lifts (fun p : KESU × K × K =>
    wave b p.1 p.2.1 p.2.2) := by
  unfold wave
  refine .smul (by zread [lifts_width]) (LiftsOn.integralZ_finite ?_)
  unfold Function.uncurry
  exact ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
    (LiftsOn.id.fst.snd.snd.pair LiftsOn.id.snd))).post lifts_spot).post lb

variable [IntegrationTheory] [KAreaSym] [KAreaPolar] [ElemTheory]

/-- Polar coordinates identify the density. -/
theorem radial (lb : Lifts b) (x : KESU) (s : K) {P : K → KC} (lp : Lifts P) :
    (∫ᶻ r in -2..2, P r * wave b x s r) =
      ∫ᶻ q, b (x.1-s,q) * P (cone x (x.1-s,q)) ∂kArea3 := by
  let F r := P r * wave b x s r
  have lf : Lifts F := lp.mul ((LiftsOn.const x).pair ((LiftsOn.const s).pair .id) |>.post
    (lifts_wave lb))
  have sub := boxZ_subst (a := 0) (b := K.pi) lf
    ((LiftsOn.const s.cos).sub LiftsOn.id.cos) LiftsOn.id.sin fun u _ => by
      simpa only [mul_one, sub_neg_eq_add, zero_add] using
        (HasDifZ.const s.cos).sub (hasDifZ_cos u 1)
  rw [K.cos_zero, K.cos_pi, sub_neg_eq_add] at sub
  have sp r (h : F r ≠ 0) := wave_support (right_ne_zero_of_mul h)
  rw [← enclose_vol lf (by karith) (fun r h => (sp r h).2),
    enclose_vol lf (by karith) (fun r h => (sp r h).1), ← sub]
  have l : Lifts (fun q => b (x.1-s,q) * P (cone x (x.1-s,q))) := by
    zread [lb, lp, lifts_cone]
  rw [← kArea3_mul_right x.2 l, kArea3_polar
    (((LiftsOn.id.pair (.const _)).post lifts_qmul).post l)]
  refine integralZ_congr fun u hu => ?_
  rw [interval K.pi_pos.le] at hu
  have e n : cone x (x.1-s, KS3.polar u n * x.2) = s.cos-u.cos := by
    simp only [cone, sub_sub_cancel, dot_z, mul_inv_cancel_right, KS3.z_polar]
  simp only [F, wave, spot, sub_sub_cancel, width_cos hu, dir_cos hu, e,
    integralZ_mul_const_c]
  rw [mul_comm, smul_mul_assoc, smul_smul, sq]

end Front

open Front

/-- Short-range operator; `r` is normally zero. -/
def flight (μ : MeasureZ K) (h : K → KC) (b : KESU → KC) (r : K) (x : KESU) : KC :=
  ∫ᶻ s, h s * wave b x s r ∂μ

def kernel (h P : K → KC) (x y : KESU) : KC :=
  h (x.1-y.1) * P (cone x y)

/-- Short weight, for positive or negative times. -/
structure Short (h : K → KC) : Prop where
  lifts : Lifts h
  support (s : K) : h s ≠ 0 → s ∈ Set.Icc (-2) 2

variable {h P : K → KC} {b : KESU → KC}

theorem Short.mul (hh : Short h) (lp : Lifts P) :
    Short (fun s => h s * P s) :=
  ⟨hh.lifts.mul lp, fun _ ne => hh.support _ (left_ne_zero_of_mul ne)⟩

theorem lifts_kernel (lh : Lifts h) (lp : Lifts P) :
    Lifts (fun p : KESU × KESU => kernel h P p.1 p.2) :=
  ((LiftsOn.id.fst.fst.sub LiftsOn.id.snd.fst).post lh).mul (lifts_cone.post lp)

variable [IntegrationTheory]

public theorem box_reflect {f : K → KC} (lf : Lifts f) (a b t : K) :
    (∫ᶻ s in a..b, f (t-s)) = integralZ (boxZ (t-b) (t-a)) f := by
  let g s := f (s+t)
  have lg : Lifts g := (LiftsOn.id.add (.const t)).post lf
  have e := box_scale lg (-1) a b
  simp only [g, neg_one_smul, neg_one_mul, integralZ_neg] at e
  rw [boxZ_translate (lf.restrict _), boxZ_symm_k (lf.restrict _), neg_inj] at e
  simpa only [← sub_eq_neg_add] using e

/-- Whole interval (both branches). -/
abbrev whole := boxZ (-2:K) 2

variable [KAreaRender] [GenericTheory]

omit [IntegrationTheory] in
theorem lifts_flight (μ : MeasureZ K) [μ.Finite] (lh : Lifts h) (lb : Lifts b) :
    Lifts (fun p : K × KESU => flight μ h b p.1 p.2) :=
  LiftsOn.integralZ_finite ((LiftsOn.id.snd.post lh).mul
    ((LiftsOn.id.fst.snd.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.fst)).post (lifts_wave lb)))

variable [ElemTheory] [KAreaPolar] [KAreaSym]

theorem flight_kernel (hh : Short h) (lp : Lifts P) (lb : Lifts b) (x : KESU) :
    ∫ᶻ r, P r * flight whole h b r x ∂whole =
      ∫ᶻ y, b y * kernel h P x y ∂kVol := by
  simp only [flight, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite]
  swap
  · exact (LiftsOn.id.fst.post lp).mul ((LiftsOn.id.snd.post hh.lifts).mul
      (((LiftsOn.const x).pair (LiftsOn.id.snd.pair LiftsOn.id.fst)).post (lifts_wave lb)))
  let g t := ∫ᶻ q, b (t,q) * kernel h P x (t,q) ∂kArea3
  have lg : Lifts g := LiftsOn.integralZ_finite ((lb.mul
    (((LiftsOn.const x).pair .id).post (lifts_kernel hh.lifts lp))).restrict _)
  have sp t (ht : g t ≠ 0) : t ∈ Set.Icc (x.1-2) (x.1 - -2) := by
    obtain ⟨q,_,ne⟩ := some_ne ht
    obtain ⟨hl,hu⟩ := hh.support _ (left_ne_zero_of_mul (right_ne_zero_of_mul ne))
    dsimp at hl hu
    exact ⟨by karith [hu], by karith [hl]⟩
  rw [kVol, integralZ_prod, enclose_vol lg (by karith) sp, ← box_reflect lg]
  refine integralZ_congr fun s _ => ?_
  simp only [g, kernel, sub_sub_cancel, mul_left_comm _ (h s), integralZ_const_mul_c]
  rw [whole, radial lb x s lp]

end

open Front

section

variable [Zoom]

/-- The two branches. -/
def Branch (μ : MeasureZ K) : Prop := μ = boxZ 0 2 ∨ μ = boxZ (-2) 0

/-- A short weight also regular for packets. -/
structure Jacket (h : K → KC) : Prop extends Short h where
  hol : Hol h (tile K)

namespace Detector

variable {ξ : Patch} (d : Detector ξ) (X : Patch → KESU)

def listen (g : KESU → KC) : KC := ∫ᶻ u, d.w u * g (X u) ∂d.μ

variable {X} (lX : LiftsOn X (tile Patch))
include lX

theorem hears {g} (lg : Lifts g) (ne : d.listen X g ≠ 0) : WF (g ∘ X) ξ :=
  d.hear (lX.post lg) ne

variable [GenericTheory] {A R : Type} [Reps A R] {g : A → KESU → KC}

omit [GenericTheory] in
theorem integrand {s : Set A} (lg : Lifts (Function.uncurry g)) :
    LiftsOn (fun p => d.w p.2 * g p.1 (X p.2)) (s ×ˢ d.μ.set) :=
  (LiftsOn.id.snd.post d.lifts).mul ((LiftsOn.id.fst.pair
    (lX.comp (f := Prod.snd) (.snd .id) (fun _ hp => d.small hp.2))).post lg)

theorem lifts_listen (lg : Lifts (Function.uncurry g)) : Lifts (fun a => d.listen X (g a)) :=
  LiftsOn.integralZ_finite (d.integrand lX lg)

theorem swap (μ : MeasureZ A) [μ.Finite] {h : A → KC}
    (lh : Lifts h) (lg : Lifts (Function.uncurry g)) :
    ∫ᶻ a, h a * d.listen X (g a) ∂μ = d.listen X (fun x => ∫ᶻ a, h a * g a x ∂μ) := by
  simp only [listen, ← integralZ_const_mul_c, mul_left_comm (d.w _) (h _)]
  exact integralZ_swap_finite ((LiftsOn.id.fst.post lh).mul (d.integrand lX lg))

variable [KAreaRender] [IntegrationTheory] {h : K → KC} {b : KESU → KC}

omit [IntegrationTheory] in
theorem branch_value (μ : MeasureZ K) [μ.Finite] (lh : Lifts h) (lb : Lifts b) :
    d.listen X (flight μ h b 0) = ∫ᶻ s, h s * d.listen X (fun x => wave b x s 0) ∂μ :=
  (d.swap (g := fun s x => wave b x s 0) lX μ lh
    ((LiftsOn.id.snd.pair (LiftsOn.id.fst.pair (.const _))).post
    (lifts_wave lb))).symm

variable [ElemTheory] [FourierTheory] [KAreaPolar] [KAreaSym]

theorem smeared (hh : Short h) (lb : Lifts b) (ne : d.listen X (flight whole h b 0) ≠ 0) :
    ∃ (ψ : K → KC) (a : K), Profile ψ ∧
      WF (fun u => ∫ᶻ y, b y * kernel h (fun r => ψ (a*r)) (X u) y ∂kVol) ξ := by
  have lf : Lifts (Function.uncurry (flight whole h b)) := lifts_flight whole hh.lifts lb
  let N r := d.listen X (flight whole h b r)
  have sp r (hr : N r ≠ 0) : r ∈ Set.Icc (-2) 2 := by
    obtain ⟨_,_,h⟩ := some_ne hr
    obtain ⟨_,_,hs⟩ := some_ne (right_ne_zero_of_mul h)
    exact (wave_support (right_ne_zero_of_mul hs)).2
  obtain ⟨a, ha⟩ := Bandpass.hears (d.lifts_listen lX lf) sp ne
  refine ⟨_, a, Bandpass.profile, ?_⟩
  have lp := ((LiftsOn.const a).mul LiftsOn.id).post (U := Set.univ) Bandpass.profile.band.lifts
  rw [d.swap lX whole lp lf] at ha
  have wf := d.hears lX (LiftsOn.integralZ_finite ((LiftsOn.id.snd.post lp).mul
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post lf))) ha
  exact wf.congr fun _ _ => flight_kernel hh lp lb _

end Detector

variable [IntegrationTheory] {μ : MeasureZ K}

theorem Branch.finite (h : Branch μ) : μ.Finite := by
  rcases h with rfl | rfl <;> infer_instance

theorem Branch.all {f : K → KC} (h : Branch μ) (lf : Lifts f)
    (ne : integralZ μ f ≠ 0)
    (sep : ∀ s t, f s ≠ 0 → f t ≠ 0 → 0 < s*t) :
    integralZ whole f ≠ 0 := by
  obtain ⟨s, hs, hn⟩ := some_ne ne
  rw [whole, ← boxZ_add_k (b := 0) (lf.restrict _)]
  rcases h with rfl | rfl
  · have e : integralZ (boxZ (-2) 0) f = 0 := by
      by_contra! g
      obtain ⟨t, ht, he⟩ := some_ne g
      rw [interval (by karith)] at hs ht
      exact (mul_nonpos_of_nonneg_of_nonpos hs.1 ht.2).not_gt (sep s t hn he)
    rwa [e, zero_add]
  · have e : integralZ (boxZ 0 2) f = 0 := by
      by_contra! g
      obtain ⟨t, ht, he⟩ := some_ne g
      rw [interval (by karith)] at hs ht
      exact (mul_nonpos_of_nonpos_of_nonneg hs.2 ht.1).not_gt (sep s t hn he)
    rwa [e, add_zero]

namespace Cell

variable [FourierTheory] (c : Cell)

theorem both_sides {f : K → KC} (br : Branch μ) (lf : Lifts f)
    (ne : integralZ μ f ≠ 0) (g : ∀ s, f s ≠ 0 → ∃ w, c.Anchor w ∧ c.τ w = s) :
    (∃ w, c.Anchor w) ∧
    ∃ H : K → KC, Lifts H ∧ (c.OneSide → ∀ s, H s = 1) ∧
      ∫ᶻ s, H s * f s ∂whole ≠ 0 := by
  obtain ⟨s,_,hs⟩ := some_ne ne
  obtain ⟨_,hw,_⟩ := g s hs
  refine ⟨⟨_,hw⟩, ?_⟩
  by_cases side : c.OneSide
  · refine ⟨_, .const 1, fun _ _ => rfl, ?_⟩
    simp only [one_mul]
    refine br.all lf ne ?_
    intro u v hu hv
    obtain ⟨_,ha,rfl⟩ := g _ hu
    obtain ⟨_,hb,rfl⟩ := g _ hv
    exact lt_of_le_of_ne' (side _ ha.tile ha.cone _ hb.tile hb.cone)
      (mul_ne_zero ha.side hb.side)
  · have sp s (hs : f s ≠ 0) : s ∈ Set.Icc (-2) 2 := by
      obtain ⟨_,ha,rfl⟩ := g _ hs
      exact abs_le.mp ha.short
    obtain ⟨a,ha⟩ := tone lf (by karith) sp hs
    exact ⟨_, ((LiftsOn.const a).mul .id).phase, fun g => (side g).elim, ha⟩

variable [GenericTheory] [KAreaRender] [ChartTheory]
variable {h : K → KC} {ξ : Patch} {d : Detector ξ}

/-- Pass from the signed short flight to the two-sided flight
with a lifted branch weight. -/
theorem extend {b : KESU → KC} (br : Branch μ) (hh : Short h)
    (agree : Adj c.L c.p c.x c.y → c.x = c.y)
    (lb : Lifts b) (sp : ∀ y, b y ≠ 0 → Adj c.L c.p c.y y)
    (ne : d.listen (chart c.L c.p c.x) (flight μ h b 0) ≠ 0) :
    (∃ w, c.Anchor w) ∧
    ∃ H : K → KC, Lifts H ∧ (c.OneSide → ∀ s, H s = 1) ∧
      d.listen (chart c.L c.p c.x) (flight whole (fun s => h s * H s) b 0) ≠ 0 := by
  let := br.finite
  have l := c.lens_x.quiet.lifts
  rw [d.branch_value l μ hh.lifts lb] at ne
  let f s := h s * d.listen (chart c.L c.p c.x) (fun x => wave b x s 0)
  have lf : Lifts f :=
    hh.lifts.mul (d.lifts_listen (g := fun s x => wave b x s 0) l
      ((LiftsOn.id.snd.pair (LiftsOn.id.fst.pair (.const 0))).post (lifts_wave lb)))
  have g s (hs : f s ≠ 0) : ∃ w, c.Anchor w ∧ c.τ w = s := by
    obtain ⟨u,hu,hv⟩ := some_ne (right_ne_zero_of_mul hs)
    obtain ⟨sn,y,hy,et,ef⟩ := anchor (right_ne_zero_of_mul hv)
    have m := sp y hy
    let w := (u, inChart c.L c.p c.y y)
    have e : c.Y w = y := c.lens_y.right_patch m
    have eq : c.τ w = s := by rw [τ,e]; exact et
    refine ⟨w, ⟨⟨d.small hu, c.lens_y.maps_patch m⟩, ?_, eq.symm ▸ sn, ?_, agree⟩, eq⟩
    · rw [F,e]; exact ef
    · rw [eq]; exact abs_le.mpr (hh.support _ (left_ne_zero_of_mul hs))
  obtain ⟨a,H,lh,eh,n⟩ := c.both_sides br lf ne g
  refine ⟨a,H,lh,eh,?_⟩
  rw [d.branch_value l whole (hh.lifts.mul lh) lb]
  simpa only [f, mul_assoc, mul_left_comm (H _) (h _)] using n

variable [KAreaSym] [KAreaPolar] [ElemTheory] [WindowTheory] [LocalTheory]

/-- Local input signal. -/
theorem signal {b φ : KESU → KC} (br : Branch μ) (hh : Jacket h)
    (agree : Adj c.L c.p c.x c.y → c.x = c.y)
    (lb : Lifts b) (win : Window c.L c.p c.y φ)
    (ne : d.listen (chart c.L c.p c.x) (flight μ h (fun y => φ y * b y) 0) ≠ 0) :
    ∃ η, WF (b ∘ chart c.L c.p c.y) η ∧ c.Link ξ η := by
  have lb' := win.lifts.mul lb
  obtain ⟨⟨w,aw⟩,H,lh,eh,n⟩ := c.extend br hh.toShort agree lb'
    (fun _ h => win.adj (left_ne_zero_of_mul h)) ne
  have l := c.lens_x.quiet.lifts
  obtain ⟨ψ,a,g,wf⟩ := d.smeared l (hh.toShort.mul lh) lb' n
  let k u := kernel (fun s => h s * H s) (fun r => ψ (a*r)) (chart c.L c.p c.x u)
  have lk : LiftsOn (Function.uncurry k) (tile Patch ×ˢ patchSet c.L c.p c.y) :=
    ((l.comp (f := Prod.fst) (.fst .id) (fun _ h => h.1)).pair (.snd .id)).post
      (lifts_kernel (hh.lifts.mul lh) (((LiftsOn.const a).mul .id).post g.band.lifts))
  obtain ⟨η,we,wf'⟩ := c.lens_y.partner win (lb.restrict _) lk wf
  refine ⟨η,we,⟨w,aw⟩,ψ,H,a,g,lh,eh,?_⟩
  have m : Set.MapsTo c.τ (tile Duo) (tile K) := by
    have p := (show Price 0 (2:K) by zprice []).of_abs_le
      (aw.short.trans (le_abs_self _))
    exact fun _ hz => p.also (c.highτ (c.large aw.tile) (c.large hz)).price
  have t := c.tameτ.mono c.large
  refine WF.of_quiet_mul ?_ ⟨t.lifts.post hh.lifts, hh.hol.comp t.hol m⟩
  exact wf'.congr fun _ _ => mul_assoc ..

end Cell

end

/-! ## Localization on input -/

section

variable [Request] [Design] [Block] [IntegrationTheory] [GenericTheory]
  [KAreaRender] [WindowTheory]

variable {x : KESU} {ξ : Patch} {k p : ℝ} {μ : MeasureZ K}
  {h : K → KC} {b : KESU → KC}

omit [IntegrationTheory] in
theorem Detector.window (d : Detector ξ) {X : Patch → KESU} (l : LiftsOn X (tile Patch))
    {s : Strip} (hs : s.OK k) (hp : 0 < p) (x : KESU)
    [μ.Finite] (lh : Lifts h) (lb : Lifts b)
    (ne : d.listen X (flight μ h b 0) ≠ 0) :
    ∃ y φ, Window s.L p y φ ∧
      d.listen X (flight μ h (fun y => φ y * b y) 0) ≠ 0 ∧
      (Adj s.L p x y → x = y) := by
  let ν := d.μ.prod (μ.prod kArea2)
  let g (z : Patch × K × KS2) := spot (X z.1) z.2.1 0 z.2.2
  let w (z : Patch × K × KS2) := d.w z.1 * h z.2.1 * width (z.2.1.cos - 0)
  have lg : LiftsOn g ν.set :=
    ((l.comp (f := Prod.fst) (.fst .id) (fun _ h => d.small h.1)).pair
      (LiftsOn.id.snd.fst.pair ((LiftsOn.const _).pair LiftsOn.id.snd.snd))).post lifts_spot
  have lw : Lifts w :=
    ((LiftsOn.id.fst.post d.lifts).mul (LiftsOn.id.snd.fst.post lh)).mul
      (((LiftsOn.id.snd.fst.cos.sub (.const _)).post lifts_width).ofK)
  have e f : d.listen X (flight μ h f 0) = ∫ᶻ z, w z * f (g z) ∂ν := by
    simp only [ν, integralZ_prod, g, w, mul_assoc, Detector.listen, flight, wave,
      integralZ_const_mul_c, KC.smul_def]
  rw [e] at ne
  obtain ⟨y,φ,win,n⟩ := localize hs hp lg
    (((lw.restrict _).mul (lg.post lb)).integrableZ) ne
  have n' : d.listen X (flight μ h (fun y => φ y * b y) 0) ≠ 0 := by
    rw [e]
    simpa only [mul_assoc, mul_comm (b _) (φ _)] using n
  by_cases a : Adj s.L p x y
  · have wa := a.symm hs.width hp
    exact ⟨_,_, win.recenter hs.width hp wa, n', fun _ => rfl⟩
  · exact ⟨_,_, win, n', fun g => (a g).elim⟩

variable [KAreaSym] [KAreaPolar] [ElemTheory] [FourierTheory]
  [ChartTheory] [LocalTheory]

/-- Any output patch frequency has a signal back to
an input patch frequency. -/
theorem signal {s : Strip} (hs : s.OK k) (hp : 0 < p)
    (br : Branch μ) (hh : Jacket h) (lb : Lifts b)
    (wf : WF (flight μ h b 0 ∘ chart s.L p x) ξ) :
    ∃ y η, WF (b ∘ chart s.L p y) η ∧
      Cell.Link ⟨s.L,p,x,y,hs.width,hp⟩ ξ η := by
  let := br.finite
  have l := (chart_lens hs.width hp x).quiet.lifts
  obtain ⟨d,ne⟩ := detect (f := flight μ h b 0 ∘ chart s.L p x)
    (((LiftsOn.const 0).pair l).post (lifts_flight μ hh.lifts lb)) wf
  obtain ⟨y,_,win,n,a⟩ := d.window (μ := μ) l hs hp x hh.lifts lb ne
  exact ⟨y, Cell.signal ⟨s.L,p,x,y,hs.width,hp⟩ (d := d) br hh a lb win n⟩

end

/-! ## Split into short flights -/

section

variable [Zoom]

@[expose] public def anti (x : KESU) : KESU := (x.1, -x.2)
@[expose] public def fold (x : KESU) : KESU := (x.1-K.pi, -x.2)

public theorem lifts_anti : Lifts anti := by unfold anti; zread [@Reads.ksph_neg]
public theorem lifts_fold : Lifts fold := by unfold fold; zread [@Reads.ksph_neg]

public theorem ks_neg_mul (p q : KS3) : (-p)*q = -(p*q) := by
  refine Subtype.ext ?_
  change kmulQ (-p.val) q.val = -kmulQ p.val q.val
  rw [kmulQ, kmulQ, kimQ_neg, kreQ_neg, neg_dotProduct, neg_mul,
    neg_smul, smul_neg, neg_kcross3, ← neg_add, ← neg_add, ← neg_sub, kpackQ_neg,
    neg_sub_neg]

public theorem polar_flip (t : K) (n : KS2) :
    KS3.polar (t-K.pi) n = -KS3.polar t n := by
  refine Subtype.ext ?_
  change _ = -(KS3.polar t n).val
  rw [KS3.val_polar, KS3.val_polar, K.sin_sub_pi, K.cos_sub_pi, neg_smul, kpackQ_neg]

@[expose] public def ray (x : KESU) (t : K) (n : KS2) : KESU :=
  (x.1-t, KS3.polar (-t) n * x.2)

@[expose] public def echoPhase (t : K) := KC.phase (-2*t)

theorem phase_sub (t : K) : echoPhase (t-K.pi) = echoPhase t := by
  unfold echoPhase
  rw [show -2*(t-K.pi) = -2*t+(K.pi+K.pi) by karith, KC.phase_add, KC.phase_add,
    KC.phase_pi, neg_mul_neg, mul_one, mul_one]

/-- Integrand of pulse. -/
@[expose] public def beat (b : KESU → KC) (x : KESU) (t : K) : KC :=
  echoPhase t * (t.sin • ∫ᶻ n, b (ray x t n) ∂kProb2)

/-- Full cycle on a global input. -/
@[expose] public def siren (b : KESU → KC) (x : KESU) : KC :=
  (2*K.pi)⁻¹ • ∫ᶻ s in 0..2*K.pi, beat b x s

theorem beat_add (b : KESU → KC) (x : KESU) (t : K) :
    beat b x (t+K.pi) = -beat (b ∘ fold) x t := by
  have e n : ray x (t+K.pi) n = fold (ray x t n) := by
    simp only [ray, fold, ← sub_sub, show -(t+K.pi) = -t-K.pi by karith,
      polar_flip, ks_neg_mul]
  simp only [beat, ← phase_sub (t+K.pi), add_sub_cancel_right, K.sin_add_pi, e,
    Function.comp_apply, neg_smul, mul_neg]

public theorem lifts_ray : Lifts (fun p : KESU × K × KS2 => ray p.1 p.2.1 p.2.2) := by
  unfold ray; zread [@Reads.polar,lifts_qmul]

public theorem lifts_echoPhase : Lifts echoPhase := by unfold echoPhase; zread

namespace Wrap

def α (t : K) := K.smoothTransition ((t+2) / (4-K.pi))
def weight (t : K) : KC := (α t - α (t-K.pi) : K)

omit [Zoom] in
theorem pi_bound : Real.pi < 4 := by
  have h := Real.lt_tan (x := Real.pi/4) (by positivity) (by karith [Real.pi_pos])
  rw [Real.tan_pi_div_four] at h
  karith [h]

theorem pos : 0 < 4-K.pi := by
  simpa only [K.pi, map_ofNat, sub_pos] using K.real_strictMono pi_bound

theorem α_zero {t} (h : t ≤ -2) : α t = 0 :=
  K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by karith [h]) pos.le)

theorem α_one {t} (h : 2-K.pi ≤ t) : α t = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff₀ pos).mpr (by karith [h]))

theorem support {t} (h : weight t ≠ 0) : t ∈ Set.Ioo (-2) 2 := by
  constructor <;> by_contra! hh <;> apply h
  · rw [weight, α_zero hh, α_zero (by karith [hh, kpi_large]), sub_self, KC.ofK_zero]
  · rw [weight, α_one (by karith [hh,kpi_large]), α_one (by karith [hh]),
      sub_self, KC.ofK_zero]

theorem partition {t : K} (ht : t ∈ Set.Icc 0 K.pi) : weight t + weight (t-K.pi) = 1 := by
  rw [weight, weight, ← KC.ofK_add, sub_add_sub_cancel,
    α_one (by karith [ht.1,kpi_large]), α_zero (by karith [ht.2,kpi_large]),
    sub_zero, KC.ofK_one]

theorem lifts_weight : Lifts weight := by
  unfold weight α
  simp only [div_eq_mul_inv]; zread

def wrap (s : K) := weight s * echoPhase s

theorem jacket [ElemTheory] : Jacket wrap := by
  refine ⟨⟨lifts_weight.mul lifts_echoPhase,
    fun _ h => Set.Ioo_subset_Icc_self (support (left_ne_zero_of_mul h))⟩, ?_⟩
  have p : Price 0 (4-K.pi)⁻¹ := by
    simpa only [map_inv₀, map_sub, map_ofNat, K.pi] using Price.real (4-Real.pi)⁻¹
  intro f hf m
  have hp t ht : Price 0 (f t) := m ht
  unfold wrap weight α echoPhase
  simp only [div_eq_mul_inv]
  refine (Arc.ofK (Arc.sub (Arc.smoothTransition ((hf.add (.const _)).mul (.const _)) ?_)
    (Arc.smoothTransition (((hf.sub (.const _)).add (.const _)).mul (.const _)) ?_))).mul
    (Arc.phase ((Arc.const _).mul hf) ?_) <;>
    intro t ht <;> zprice [p, hp _ ht, hp _ zero_mem_delta, Price.real Real.pi]

end Wrap

variable [GenericTheory] [KAreaRender] {b : KESU → KC}

public theorem lifts_beat (lb : Lifts b) : Lifts (fun p : KESU × K => beat b p.1 p.2) :=
  (LiftsOn.id.snd.post lifts_echoPhase).mul
    (LiftsOn.id.snd.sin.smul (LiftsOn.integralZ_finite
      (((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post
        lifts_ray).post lb)))

variable [IntegrationTheory]

public theorem lifts_pulse (lb : Lifts b) : Lifts (pulse b) :=
  LiftsOn.integralZ_finite ((lifts_beat lb).restrict _)

public theorem siren_pulse (lb : Lifts b) (x : KESU) :
    siren b x = (2*K.pi)⁻¹ • (pulse b x - pulse (b ∘ fold) x) := by
  have l : Lifts (beat b x) := ((LiftsOn.const x).pair .id).post (lifts_beat lb)
  have e := boxZ_translate (a := 0) (b := K.pi) (t := K.pi) (l.restrict _)
  rw [zero_add, ← two_mul] at e
  simp only [beat_add, integralZ_neg] at e
  rw [siren, ← boxZ_add_k (b := K.pi) (l.restrict _), ← e, ← sub_eq_add_neg]
  rfl

namespace Wrap

omit [IntegrationTheory] [GenericTheory] in
theorem split [KAreaSym] (lb : Lifts b) (x : KESU) (t : K) (ht : t ∈ Set.Icc 0 K.pi) :
    beat b x t = kArea2.mass⁻¹ •
     (wrap t * wave b x t 0 + wrap (t-K.pi) * wave (b ∘ fold) x (t-K.pi) 0) := by
  have l : Lifts (fun n => b (ray x t n)) :=
    ((((LiftsOn.const x).pair ((LiftsOn.const t).pair .id)).post lifts_ray).post lb)
  let u := K.pi-t
  have hu : u ∈ Set.Icc 0 K.pi := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have e : (t-K.pi).cos = u.cos := by rw [← neg_sub K.pi t, K.cos_neg]
  have p n : spot x t 0 n = ray x t (-n) := by
    rw [spot, ray, sub_zero, dir_cos ht, ← KS3.polar_neg, neg_neg]
  have m n : fold (spot x (t-K.pi) 0 n) = ray x t n := by
    simp only [fold, spot, sub_zero, e, dir_cos hu, ← ks_neg_mul, ← polar_flip,
      show u - K.pi = -t by dsimp [u]; karith, ray, sub_sub, sub_add_cancel]
  rw [beat, kProb_integral l]
  simp only [wrap, phase_sub, wave, p, Function.comp_apply, m, e, sub_zero,
    width_cos ht, width_cos hu, show u.sin = t.sin from K.sin_pi_sub t]
  rw [kArea_neg l, ← add_mul, ← add_mul, partition ht, one_mul, ← mul_smul_comm,
    smul_comm t.sin]

omit [GenericTheory] [KAreaRender] in
theorem extend {f : K → KC} (lf : Lifts f) (h : ∀ t, f t ≠ 0 → t ∈ Set.Ioo (-2) 2) :
    integralZ (boxZ 0 2) f = integralZ (boxZ 0 K.pi) f ∧
    integralZ (boxZ (-2) 0) f = integralZ (boxZ (-K.pi) 0) f := by
  have hp : 2 ≤ K.pi := by karith [kpi_large]
  constructor
  · have e : integralZ (boxZ 2 K.pi) f = 0 := by
      by_contra! bad
      obtain ⟨s,hs,hn⟩ := some_ne bad
      rw [interval hp] at hs
      exact (h _ hn).2.not_ge hs.1
    exact (add_eq_left.mpr e).symm.trans (boxZ_add_k (lf.restrict _))
  · have e : integralZ (boxZ (-K.pi) (-2)) f = 0 := by
      by_contra! bad
      obtain ⟨s,hs,hn⟩ := some_ne bad
      rw [interval (neg_le_neg hp)] at hs
      exact (h _ hn).1.not_ge hs.2
    exact (add_eq_right.mpr e).symm.trans (boxZ_add_k (lf.restrict _))

theorem split_pulse [KAreaSym] [ElemTheory] (lb : Lifts b) (x : KESU) :
    pulse b x = kArea2.mass⁻¹ • (flight (boxZ 0 2) wrap b 0 x +
      flight (boxZ (-2) 0) wrap (b ∘ fold) 0 x) := by
  let f g s := wrap s * wave g x s 0
  have l {g} (lg : Lifts g) : Lifts (f g) :=
    jacket.lifts.mul
      (((LiftsOn.const x).pair (LiftsOn.id.pair (.const 0))).post (lifts_wave lg))
  have lm := l (g := b ∘ fold) (lifts_fold.post lb)
  have sp g t (h : f g t ≠ 0) : t ∈ Set.Ioo (-2) 2 :=
    support (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have e := boxZ_translate (a := 0) (b := K.pi) (t := -K.pi) (lm.restrict _)
  rw [zero_add, add_neg_cancel] at e
  rw [flight, flight, (extend (l lb) (sp _)).1, (extend lm (sp _)).2, ← e,
    ← integralZ_add, ← integralZ_smul]
  refine integralZ_congr fun t ht => ?_
  rw [interval K.pi_pos.le] at ht
  rw [← sub_eq_add_neg t K.pi]
  exact split lb x t ht

end Wrap
end

/-! ## Full wavefront rule on doubled cylinder -/

section
variable [Request] [Design] [Block] [Loom]

/-- Every full wavefront component has a certificate. -/
@[expose] public def Sparse (P : Plan) (ν : Phase) (b : KESU → KC) : Prop :=
  ∀ x ξ, WF (b ∘ chart P.s.L P.p x) ξ → Cert P ν x ξ

namespace Sparse

variable {P : Plan} {ν : Phase} {b c : KESU → KC} {k : ℝ}

public theorem add (h : Sparse P ν b) (g : Sparse P ν c) : Sparse P ν (fun x => b x + c x) :=
  fun x ξ wf => wf.of_add.elim (h x ξ) (g x ξ)

public theorem sub (h : Sparse P ν b) (g : Sparse P ν c) : Sparse P ν (fun x => b x - c x) :=
  fun x ξ wf => wf.of_sub.elim (h x ξ) (g x ξ)

public theorem smul (h : Sparse P ν b) (a : K) : Sparse P ν (fun x => a • b x) := by
  simp only [KC.smul_def]
  exact fun x ξ wf => h x ξ wf.of_const_mul

variable [SymmTheory]

public theorem symm {g} {c : Cov → Cov} {v} {m : KESU → Patch → Patch}
    (h : Sparse P ν b) (lb : Lifts b) (hm : ∀ x, Match P.s.L P.p x g (m x) c v)
    (e : ∀ x ξ, Core P.s.L x → (m x ξ).1 = ξ.1)
    (a : ∀ x w, Allow P (g x) ν (v w) → Allow P x ν w) :
    Sparse P ν (b ∘ g) := by
  intro x ξ wf
  have hc := h (g x) _ (((hm x).wf_iff (lb.restrict _) ξ).mp wf)
  constructor
  · intro hx
    simpa only [e x _ hx] using hc.core ((hm x).core_iff.mpr hx)
  · intro hx
    apply a
    rw [← (hm x).dual_eq]
    exact hc.polar (mt (hm x).core_iff.mp hx)

variable (hP : P.Valid k)
include hP

public theorem antipodal (h : Sparse P ν b) (lb : Lifts b) : Sparse P ν (b ∘ anti) := by
  have e : anti = KESU.mirror ∘ KESU.inversion := by
    funext x; simp only [anti, Function.comp_apply, KESU.mirror, KESU.inversion,
      KS3.mirror, inv_inv]
  rw [e]
  have im := match_inversion hP.width hP.pos
  refine h.symm lb (fun x => (im x).trans (match_mirror hP.width hP.pos _)) ?_ ?_
  · intro x ξ hx
    simp only [Function.comp_apply, mirrorPatch, ite_eq_left ((im x).core_iff.mpr hx),
      inversionPatch]
  · intro x w hw
    simpa only [Function.comp_apply, KESU.mirror, KESU.inversion, KS3.mirror_mirror,
      inv_inv, mirrorView_twice, inversionView_twice] using ((hw.mirror hP).inversion hP)

public theorem shifted (h : Sparse P ν b) (lb : Lifts b) {t} (ht : K.sin t = 0) :
    Sparse P ν (b ∘ KESU.shift t) := by
  refine h.symm lb (match_shift hP.width hP.pos ht) (fun _ _ _ => rfl) ?_
  intro x w hw
  have e : K.sin (-t) = 0 := by rw [K.sin_neg, ht, neg_zero]
  simpa only [KESU.shift, add_neg_cancel_right, id] using hw.shift hP e

public theorem folded (h : Sparse P ν b) (lb : Lifts b) : Sparse P ν (b ∘ fold) := by
  have e : K.sin (-K.pi) = 0 := by rw [K.sin_neg, K.sin_pi, neg_zero]
  have f : b ∘ fold = (b ∘ anti) ∘ KESU.shift (-K.pi) := by
    funext x; simp only [Function.comp_apply, fold, anti, KESU.shift, sub_eq_add_neg]
  rw [f]
  exact (h.antipodal hP lb).shifted hP (lifts_anti.post lb) e

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory]
  [KBridgeTheory] [WindowTheory] [LocalTheory] [ChartTheory] [Rays.Theory]

omit [SymmTheory] in
theorem short (h : Sparse P ν b) (lb : Lifts b)
    {μ : MeasureZ K} {f : K → KC} (br : Branch μ) (hf : Jacket f) :
    Sparse P ν (flight μ f b 0) := by
  intro x ξ wf
  obtain ⟨y,η,wy,r⟩ := signal hP.strip hP.pos br hf lb wf
  have hc := h y η wy
  exact hc.forward hP (r.route (hc.cost hP))

public theorem first (h : Sparse P ν b) (lb : Lifts b) : Sparse P ν (pulse b) := by
  rw [funext (Wrap.split_pulse lb)]
  exact ((h.short hP lb (.inl rfl) Wrap.jacket).add
    ((h.folded hP lb).short hP (lifts_fold.post lb) (.inr rfl) Wrap.jacket)).smul _

/-- Full wavefront propagation on a global input. -/
public theorem echo (h : Sparse P ν b) (lb : Lifts b) : Sparse P ν (siren b) := by
  rw [funext (siren_pulse lb)]
  exact ((h.first hP lb).sub ((h.folded hP lb).first hP (lifts_fold.post lb))).smul _

end Sparse
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
