module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab.Studio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Two-point jet generators

We combine two tests in Mp2. Both use two spectral spots on the
*same* k band, separated by a specified difference in transverse
frequency. Like the two-point tests in jet prescription, this lets
us probe a differential polynomial directly at a difference
frequency. And as in lens design, we take the spots skinny, so
their individual self-interactions give rank-one Hessians in the
limit. This also lets us do several limits of the jet prescription
at once: we only need bands going to infinity, since we can choose
differences independently.

In this file we prove the limiting jet formula and support and
lens-applicability properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

open scoped ComplexConjugate Real

/-- Frequency on a tangent plane. -/
def fringe (s d : V 2) := tx (s ⬝ᵥ d) d

def testValue (l : List (Fin 3)) (s d : V 2) (c : ℂ) : ℝ :=
  (symbol l (fringe s d) * c).re / rad d ^ 2

def selfValue (l : List (Fin 3)) (s u : V 2) : ℝ :=
  if l.length = 2 then testValue l s u 1 else 0

/-- limiting potential jet of the pair (up to a fixed factor). -/
def pattern (l : List (Fin 3)) (s u d : V 2) (c : ℂ) : ℝ :=
  (1 + ‖c‖^2) * selfValue l s u + 2 * testValue l s d (conj c)

lemma fringe_smul (s d : V 2) (r : ℝ) :
    fringe s (r • d) = r • fringe s d := by
  rw [fringe, fringe, dotProduct_smul, ← tx_smul]
  rfl

lemma symbol_smul {m} (l : List (Fin m)) (v : V m) (r : ℝ) :
    symbol l (r • v) = ↑(r ^ l.length) * symbol l v := by
  induction l with
  | nil => simp [symbol]
  | cons i l ih =>
    simp only [symbol, List.map_cons, List.prod_cons, List.length_cons, Pi.smul_apply,
      smul_eq_mul, pow_succ] at *
    rw [ih]
    push_cast; ring

lemma symbol_neg {m} (l : List (Fin m)) (v : V m) :
    symbol l (-v) = conj (symbol l v) := by
  induction l with
  | nil => simp [symbol]
  | cons i l ih =>
    simp only [symbol, List.map_cons, List.prod_cons] at *
    rw [ih, map_mul]
    congr 1; simp

lemma testValue_flip (l s d c) :
    testValue l s (-d) c = testValue l s d (conj c) := by
  have e : fringe s (-d) = -fringe s d := by rw [fringe, fringe, dotProduct_neg, tx_neg]
  rw [testValue, testValue, rad_neg, e, symbol_neg]
  simp

lemma testValue_real (l s d) (r : ℝ) :
    testValue l s d r = r * testValue l s d 1 := by
  simp [testValue]; ring

lemma testValue_one_short {l : List (Fin 3)} (h : l.length = 1) (s d) :
    testValue l s d 1 = 0 := by
  obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp h
  simp [testValue, symbol]

lemma testValue_smul {l : List (Fin 3)} (h : 2 ≤ l.length)
    {r : ℝ} (hr : r ≠ 0) (s d c) :
    testValue l s (r • d) c = r ^ (l.length-2) * testValue l s d c := by
  rw [testValue, testValue, fringe_smul, symbol_smul, mul_assoc, Complex.re_ofReal_mul,
    rad_smul, mul_pow, sq_abs]
  have e : r ^ l.length = r ^ (l.length-2) * r^2 := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [e]
  field_simp

lemma norm_fringe (s d) :
    ‖fringe s d‖ ≤ (1+rad s) * rad d := by
  rw [fringe, norm_tx, add_mul, one_mul]
  have hn := mul_nonneg (rad_nonneg s) (rad_nonneg d)
  exact max_le ((abs_dotProduct_le s d).trans (le_add_of_nonneg_left (rad_nonneg _)))
    ((norm_le_rad _).trans (le_add_of_nonneg_right hn))

lemma bound_test_one {l : List (Fin 3)} (hl : l ≠ []) (s d) :
    |testValue l s d 1| ≤ (1+rad s)^l.length * (rad d)^(l.length-2) := by
  have hs := rad_nonneg s
  have hd := rad_nonneg d
  rcases eq_or_ne l.length 1 with h|h
  · rw [testValue_one_short h, abs_zero]; positivity
  have hl2 : 2 ≤ l.length := by
    have : l.length ≠ 0 := by simpa
    omega
  rw [testValue, mul_one, abs_div, abs_of_nonneg (sq_nonneg (rad d))]
  rcases hd.eq_or_lt with hz|hz
  · rw [← hz, zero_pow (by decide), div_zero]; positivity
  rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hl2, ← mul_pow]
  exact (Complex.abs_re_le_norm _).trans ((norm_symbol_le ..).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fringe ..) _))

lemma test_cont (l c) {p : Pair} (hp : p.2 ≠ 0) :
    ContinuousAt (fun q : Pair => testValue l q.1 q.2 c) p := by
  have hf := (continuous_fst.dotProduct continuous_snd).tx continuous_snd
    (n := 2)
  exact (Complex.continuous_re.comp (((continuous_symbol l).comp hf).mul
    continuous_const)).continuousAt.div ((continuous_rad.comp continuous_snd).pow 2).continuousAt
      (pow_ne_zero _ (rad_eq_zero.not.mpr hp))

lemma test_measurable (l) :
    Measurable (fun v : V 2 × V 2 × ℂ => testValue l v.1 v.2.1 v.2.2) :=
  (Complex.continuous_re.comp (((continuous_symbol l).comp ((continuous_fst.dotProduct
    (continuous_fst.comp continuous_snd)).tx (continuous_fst.comp continuous_snd))).mul
    (continuous_snd.comp continuous_snd))).measurable.div
    ((continuous_rad.comp (continuous_fst.comp continuous_snd)).pow 2).measurable

def mid (x : Trio) := (2*x.1)⁻¹ • (x.2.1 + x.2.2)
def diff (x : Trio) := x.2.1 - x.2.2

lemma test_pair {f : Trio → ℂ} (l) (hf : Measurable f) :
    Measurable (fun v => testValue l (mid v) (diff v) (f v)) := by
  have m : Measurable mid := by unfold mid; fun_prop
  have d : Measurable diff := by unfold diff; fun_prop
  have t := (test_measurable l).comp (m.prodMk (d.prodMk hf))
  exact t

lemma integral_mp {X Y : Type*} [MeasureSpace X] [MeasurableSpace Y]
    {μ : Measure Y} {g : X → Y} (h : MeasurePreserving g volume μ)
    {f : Y → ℝ} (hf : Measurable f) :
    ∫ x, f (g x) = ∫ y, f y ∂μ := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

lemma jet_integral {b} (h : Pass b) {l : List (Fin 3)} (hl : l ≠ []) :
    pds l (slice (beam b)) 0 = 2 * π * ∫ x : Trio,
      testValue l (mid x) (diff x) (b x.1 x.2.1 * conj (b x.1 x.2.2)) := by
  have t := h.valid.pds hl 0
  have hm := h.cd.continuous.measurable
  have mp : MeasurePreserving (fun v : Trio => (v.1, v.2.2, v.2.2-v.2.1)) :=
    (MeasurePreserving.id _).prod mp_pairs
  rw [h.slice_beam, pds_const_mul, t.value]
  refine congrArg _ ((integral_re t.integrable).symm.trans ?_)
  refine (integral_congr_ae ?_).trans (integral_mp mp (test_pair l
    ((hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (Complex.continuous_conj.measurable.comp (hm.comp (measurable_fst.prodMk measurable_snd.snd))))))
  refine .of_forall fun ⟨k, d, y⟩ => ?_
  have e : pitch (·⁻¹) (k, d, y) = fringe (mid (k, y, y-d)) d := by
    simp only [pitch, fringe, mid, beat_eq, smul_dotProduct, add_dotProduct, sub_dotProduct,
      smul_eq_mul, dotProduct_comm y d]
    congr 1; ring
  simp only [dotProduct_zero, cis_zero, one_mul, e, diff, testValue, sub_sub_cancel, density,
    product, ← mul_div_assoc, ← Complex.ofReal_pow]
  exact Complex.div_ofReal_re ..

namespace Spot

def speck : ContDiffBump (0 : V 2) := ⟨1, 2, one_pos, by norm_num⟩
def blob := speck.normed volume

def thin (N : ℝ) := (max N 1)⁻¹

lemma thin_pos (N) : 0 < thin N := by unfold thin; positivity

lemma thin_lim : Tendsto thin atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun _ => le_max_left _ 1) tendsto_id).inv_tendsto_atTop

def stretch (u : V 2) (N : ℝ) : V 2 →ₗ[ℝ] V 2 where
  toFun y := thin N • (thin N • y + (u ⬝ᵥ y) • u)
  map_add' := by intros; simp only [dotProduct_add, smul_add, add_smul]; abel
  map_smul' := by intro c y; simp [dotProduct_smul, smul_comm (thin N) c, mul_smul]

lemma stretch_inj (u N) : Function.Injective (stretch u N) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  change thin N • (thin N • y + (u ⬝ᵥ y) • u) = 0 at hy
  rw [smul_eq_zero_iff_right (thin_pos N).ne'] at hy
  have e := congrArg (fun w => w ⬝ᵥ y) hy
  simp only [add_dotProduct, smul_dotProduct, ← rad_sq, zero_dotProduct, smul_eq_mul, ← sq] at e
  by_contra hn
  exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (thin_pos N)
    (sq_pos_of_pos (rad_pos_iff.mpr hn))) (sq_nonneg _)) e

def lens (u N) :=
  (LinearEquiv.ofInjectiveEndo (stretch u N) (stretch_inj ..)).toContinuousLinearEquiv

def locate (s u z : V 2) (N : ℝ) (y : V 2) := (N • s + z) + lens u N y

lemma locate_lim {I : Type*} {l : Filter I} {N} (hn : Tendsto N l atTop)
    {y : I → V 2} {v} (hy : Tendsto y l (𝓝 v)) (u) :
    Tendsto (fun i => lens u (N i) (y i)) l (𝓝 0) := by
  have ht := thin_lim.comp hn
  have h := ht.smul ((ht.smul hy).add ((tendsto_const_nhds (x := u) |>.dotProduct hy).smul
    (tendsto_const_nhds (x := u))))
  rw [zero_smul] at h
  exact h

def jac (u N) := |(LinearMap.det (stretch u N))⁻¹|

lemma det_ne (u N) : LinearMap.det (stretch u N) ≠ 0 :=
  (lens u N).toLinearEquiv.isUnit_det'.ne_zero

lemma jac_pos (u N) : 0 < jac u N := abs_pos.mpr (inv_ne_zero (det_ne u N))

lemma mp_locate (s u z N) :
    MeasurePreserving (locate s u z N) volume (ENNReal.ofReal (jac u N) • volume) :=
  (measurePreserving_add_left _ _).comp
    ⟨(lens u N).continuous.measurable, Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (det_ne u N)⟩

lemma angle_lim {I : Type*} {l : Filter I} {N} (hn : Tendsto N l atTop)
    {y : I → V 2} {v} (hy : Tendsto y l (𝓝 v))
    {t : I → ℝ} {a} (ht : Tendsto t l (𝓝 a)) (s u z) :
    Tendsto (fun i => (N i + t i)⁻¹ • locate s u z (N i) (y i)) l (𝓝 s) := by
  have hk : Tendsto (fun i => N i + t i) l atTop := hn.atTop_add ht
  have h := (tendsto_const_nhds (x := s)).add (hk.inv_tendsto_atTop.smul
    (((tendsto_const_nhds (x := z)).add (locate_lim hn hy u)).sub
      (ht.smul (tendsto_const_nhds (x := s)))))
  rw [zero_smul, add_zero] at h
  refine h.congr' ((hk.eventually (eventually_gt_atTop 0)).mono fun i hi => ?_)
  nth_rw 1 [← inv_smul_smul₀ hi.ne' s]
  simp only [Pi.inv_apply]
  rw [← smul_add, add_smul, locate]
  congr 1
  abel

def traceSpot (s u z : V 2) (N k : ℝ) (v : V 2) :=
  jac u N * shutter (k-N) * blob ((lens u N).symm (v - (N • s + z)))

lemma cd_trace (s u z N) : ContDiff ℝ ∞ (Function.uncurry (traceSpot s u z N)) :=
  (contDiff_const.mul (shutter.contDiff.comp (contDiff_fst.sub contDiff_const))).mul
    (speck.contDiff_normed.comp ((lens u N).symm.contDiff.comp
      (contDiff_snd.sub contDiff_const)))

lemma trace_nonneg (s u z N k v) : 0 ≤ traceSpot s u z N k v :=
  mul_nonneg (mul_nonneg (jac_pos ..).le shutter.nonneg) (speck.nonneg_normed _)

variable {s u d : V 2} {c : ℂ} {N : ℝ}

lemma trace_support {z k v} (h : traceSpot s u z N k v ≠ 0) :
    k-N ∈ Icc 0 1 ∧ ∃ y ∈ tsupport blob, v = locate s u z N y := by
  exact ⟨shutter_mem (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    _, subset_tsupport _ (right_ne_zero_of_mul h), by simp [locate]⟩

lemma trace_near {S} (hs : S ∈ 𝓝 s) (u z) :
    ∀ᶠ N in atTop, ∀ k v, traceSpot s u z N k v ≠ 0 → k⁻¹ • v ∈ S := by
  have h : ∀ᶠ N in atTop, ∀ p ∈ Icc 0 1 ×ˢ tsupport blob,
      (N + p.1)⁻¹ • locate s u z N p.2 ∈ S :=
    (isCompact_Icc.prod speck.hasCompactSupport_normed).eventually_all fun p _ =>
      (angle_lim tendsto_fst ((continuous_snd.tendsto p).comp tendsto_snd)
        ((continuous_fst.tendsto p).comp tendsto_snd) s u z).eventually hs
  filter_upwards [h] with N h
  intro k v hn
  obtain ⟨hk, y, hy, rfl⟩ := trace_support hn
  simpa using h (k-N, y) ⟨hk, hy⟩

def packet (s u d : V 2) (c : ℂ) (N : ℝ) : Sheet :=
  fun k v => traceSpot s u d N k v + c * traceSpot s u 0 N k v

lemma cases_packet {k y} (h : packet s u d c N k y ≠ 0) :
    traceSpot s u d N k y ≠ 0 ∨ traceSpot s u 0 N k y ≠ 0 := by
  by_contra! hn
  exact h (by simp [packet, hn])

lemma slot {k y} (h : packet s u d c N k y ≠ 0) : k ∈ Icc N (N+1) := by
  have hk := (cases_packet h).elim (fun h => (trace_support h).1) (fun h => (trace_support h).1)
  constructor <;> linarith [hk.1, hk.2]

lemma near {S} (hs : S ∈ 𝓝 s) (u d c) :
    ∀ᶠ N in atTop, ∀ k y, packet s u d c N k y ≠ 0 → k⁻¹ • y ∈ S := by
  filter_upwards [trace_near hs u d, trace_near hs u 0] with N h h' k y hn
    using (cases_packet hn).elim (h k y) (h' k y)

lemma pass (s u d c) : ∀ᶠ N in atTop, Pass (packet s u d c N) := by
  have hs := (continuous_rad.tendsto s).eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [near hs u d c, eventually_gt_atTop 0] with N h hn
  refine ⟨(Complex.ofRealCLM.contDiff.comp (cd_trace ..)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cd_trace ..))),
    N, hn, (N+1)*(rad s+1), fun k y hp => ?_⟩
  have ⟨lo, hi⟩ := slot hp
  have hk := hn.trans_le lo
  have hy : rad (k⁻¹ • y) ≤ rad s + 1 := h k y hp
  rw [rad_smul, abs_of_pos (inv_pos.mpr hk), inv_mul_le_iff₀ hk] at hy
  have := rad_nonneg s
  exact ⟨⟨lo, hi.trans (le_mul_of_one_le_right (by linarith) (by linarith))⟩,
    hy.trans (by gcongr)⟩

lemma support {S} (hs : aim s ∈ interior S) (u d c) :
    ∀ᶠ N in atTop, Support (beam (packet s u d c N)) S := by
  filter_upwards [pass s u d c,
    near (continuous_aim.continuousAt (mem_interior_iff_mem_nhds.mp hs)) u d c] with N hp ha
  exact hp.support fun k y hn => by rw [dir_mode (hp.pos hn)]; exact ha k y hn

open scoped ComplexOrder in
lemma aperture (hs : rad s < 1) (u d) :
    ∀ᶠ N in atTop, Aperture (packet s u d 0 N) := by
  filter_upwards [near (continuous_rad.continuousAt (ge_mem_nhds hs)) u d 0,
    pass s u d 0] with N h hp
  refine ⟨fun k y => by simp [packet, trace_nonneg], fun k y hn => ?_⟩
  have a : rad (k⁻¹ • y) ≤ 1 := h k y hn
  rw [rad_smul, abs_of_pos (inv_pos.mpr (hp.pos hn)), inv_mul_le_iff₀ (hp.pos hn),
    mul_one] at a
  exact a

/-! ## One pairing -/

def link (l : List (Fin 3)) (s u z w : V 2) (c : ℂ) (N : ℝ) (v : Trio) : ℝ :=
  testValue l (mid v) (diff v) c *
    (traceSpot s u z N v.1 v.2.1 * traceSpot s u w N v.1 v.2.2)

lemma meas_link (l s u z w c N) : Measurable (link l s u z w c N) := by
  have ma : Measurable (fun v : Trio => (v.1, v.2.1)) := by fun_prop
  have mb : Measurable (fun v : Trio => (v.1, v.2.2)) := by fun_prop
  have a := (cd_trace s u z N).continuous.measurable.comp ma
  have b := (cd_trace s u w N).continuous.measurable.comp mb
  have h := (test_pair l (measurable_const (a := c))).mul (a.mul b)
  exact h

def affine (s u z w : V 2) (N : ℝ) : Trio → Trio :=
  Prod.map (N + ·) (Prod.map (locate s u z N) (locate s u w N))

lemma mp_affine (s u z w N) :
    MeasurePreserving (affine s u z w N) volume (ENNReal.ofReal (jac u N ^ 2) • volume) := by
  have h := (measurePreserving_add_left volume N).prod
    ((mp_locate s u z N).prod (mp_locate s u w N))
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at h
  rw [ENNReal.ofReal_pow (jac_pos ..).le, sq]
  exact h

def pad (v : Trio) := shutter v.1 ^ 2 * (blob v.2.1 * blob v.2.2)

lemma pad_integrable : Integrable pad :=
  let h : Integrable blob := speck.continuous_normed.integrable_of_hasCompactSupport
    speck.hasCompactSupport_normed
  integrable_shutter.mul_prod (h.mul_prod h)

lemma pad_mass : ∫ v, pad v = exposure := by
  have h : ∫ y, blob y = 1 := speck.integral_normed
  refine (integral_prod_mul (μ := volume) (ν := volume.prod volume)
    (fun t => shutter t ^ 2) (fun p : Pair => blob p.1 * blob p.2)).trans ?_
  rw [integral_prod_mul blob blob, h, one_mul, mul_one]; rfl

lemma pad_box : ∃ K, IsCompact K ∧ Function.support pad ⊆ K := by
  have h : IsCompact (tsupport blob) := speck.hasCompactSupport_normed
  exact ⟨_, shutter_compact.prod (h.prod h), fun _ hv =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul hv),
      subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hv)),
      subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hv))⟩⟩

def score (l s u z w c N v) :=
  testValue l (mid (affine s u z w N v)) (diff (affine s u z w N v)) c

lemma relocate (l s u z w c N) :
    link l s u z w c N ∘ affine s u z w N =
      fun v => jac u N ^ 2 * (score l s u z w c N v * pad v) := by
  funext v
  rw [Function.comp_apply, link, ← score]
  simp [traceSpot, affine, locate, pad]
  ring

structure Collects (f : ℝ → Trio → ℝ) (r : ℝ) : Prop where
  int : ∀ᶠ N in atTop, Integrable (f N)
  tend : Tendsto (fun N => ∫ v, f N v) atTop (𝓝 r)

lemma Collects.add {f g a b} (hf : Collects f a) (hg : Collects g b) :
    Collects (fun N v => f N v + g N v) (a+b) where
  int := (hf.int.and hg.int).mono fun _ h => h.1.add h.2
  tend := (hf.tend.add hg.tend).congr'
    ((hf.int.and hg.int).mono fun _ h => (integral_add h.1 h.2).symm)

variable {l : List (Fin 3)} {z w : V 2}

lemma collect {r : ℝ}
    (hb : ∀ v, ∃ C, ∀ᶠ p : ℝ × Trio in atTop ×ˢ 𝓝 v,
      |score l s u z w c p.1 p.2| ≤ C)
    (ht : ∀ᵐ v, Tendsto (fun N => score l s u z w c N v) atTop (𝓝 r)) :
    Collects (link l s u z w c) (r * exposure) := by
  let f N v := score l s u z w c N v * pad v
  have hm N : AEStronglyMeasurable (f N) volume :=
    ((test_pair l (measurable_const (a := c))).comp
      (mp_affine s u z w N).measurable).aestronglyMeasurable.mul pad_integrable.1
  obtain ⟨K, hK, hs⟩ := pad_box
  obtain ⟨C, hC⟩ := hK.exists_uniform_le (f := fun p => |score l s u z w c p.1 p.2|)
    (fun v _ => hb v)
  have dom : ∀ᶠ N in atTop, ∀ᵐ v, ‖f N v‖ ≤ C * ‖pad v‖ := by
    filter_upwards [hC.all_of_nhdsSet] with N h
    refine .of_forall fun v => ?_
    by_cases e : pad v = 0
    · simp [f, e]
    unfold f; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h v (hs e)) (norm_nonneg _)
  constructor
  · filter_upwards [dom] with N h
    have hi := (pad_integrable.norm.const_mul C).mono' (hm N) h
    have ht := (mp_affine s u z w N).integrable_comp (meas_link l s u z w c N).aestronglyMeasurable
    rw [relocate, integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (pow_pos (jac_pos ..) _)).ne' ENNReal.ofReal_ne_top] at ht
    exact ht.mp (hi.const_mul _)
  · rw [← pad_mass, ← integral_const_mul]
    have h := tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
      dom (pad_integrable.norm.const_mul C)
      (f := fun v => r * pad v) (ht.mono fun v h => h.mul_const _)
    refine h.congr fun N => ?_
    have e := integral_mp (mp_affine s u z w N) (meas_link l s u z w c N)
    have hp := pow_pos (jac_pos u N) 2
    change ∫ v, (link l s u z w c N ∘ affine s u z w N) v = _ at e
    rw [relocate, integral_const_mul, integral_smul_measure, ENNReal.toReal_ofReal hp.le] at e
    exact mul_left_cancel₀ hp.ne' e

variable {I : Type*} {p : Filter I}

lemma affine_lim {N : I → ℝ} {X : I → Trio} {v}
    (hn : Tendsto N p atTop) (hv : Tendsto X p (𝓝 v)) (s u z w) :
    let Y i := affine s u z w (N i) (X i)
    Tendsto (fun i => (mid (Y i), diff (Y i))) p (𝓝 (s, z-w)) := by
  intro Y
  have ht := (continuous_fst.tendsto v).comp hv
  have hy := ((continuous_fst.comp continuous_snd).tendsto v).comp hv
  have hw := ((continuous_snd.comp continuous_snd).tendsto v).comp hv
  refine Tendsto.prodMk_nhds ?_ ?_
  · have h := (((angle_lim hn hy ht s u z).add
      (angle_lim hn hw ht s u w)).const_smul ((2:ℝ)⁻¹))
    rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h.congr fun _ => by
      rw [← smul_add, smul_smul, ← mul_inv]; rfl
  · have h := ((locate_lim hn hy u).const_add z).sub ((locate_lim hn hw u).const_add w)
    rw [add_zero, add_zero] at h
    exact h.congr fun _ => by simp [Y, diff, affine, locate, add_assoc]

lemma mixed (hne : z ≠ w) (l s u c) :
    Collects (link l s u z w c) (testValue l s (z-w) c * exposure) := by
  have h := test_cont l c (p := (s, z-w)) (sub_ne_zero.mpr hne)
  apply collect
  · intro v
    have t := affine_lim (p := atTop ×ˢ 𝓝 v) tendsto_fst tendsto_snd s u z w
    have b := (h.tendsto.comp t).abs.eventually (ge_mem_nhds (lt_add_one _))
    exact ⟨_, b⟩
  · refine .of_forall fun v => ?_
    have t := affine_lim tendsto_id (tendsto_const_nhds (x := v)) s u z w
    have a := h.tendsto.comp t
    exact a

lemma ae_line (hu : u ≠ 0) : ∀ᵐ v, u ⬝ᵥ diff v ≠ 0 := by
  let K := LinearMap.ker (covector u).toLinearMap
  have hn : K ≠ ⊤ := by
    intro e
    have t : u ∈ K := by rw [e]; trivial
    change u ⬝ᵥ u = 0 at t
    exact sq_pos_of_pos (rad_pos_iff.mpr hu) |>.ne' <| by rw [rad_sq, t]
  have ae : ∀ᵐ y, y ∉ K := by
    simpa [ae_iff] using (Measure.addHaar_submodule volume _ hn)
  have mp : Measure.QuasiMeasurePreserving diff volume volume :=
    Measure.quasiMeasurePreserving_snd.comp (mp_pairs.quasiMeasurePreserving.comp
      (Measure.measurePreserving_swap.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd))
  exact mp.ae ae

lemma diagonal_one (hl : l ≠ []) (hu : u ≠ 0) (s z) (v)
    (hv : u ⬝ᵥ diff v ≠ 0) :
    Tendsto (fun N => score l s u z z 1 N v) atTop (𝓝 (selfValue l s u)) := by
  rcases eq_or_ne l.length 1 with h|h
  · simp only [score, testValue_one_short h, selfValue, h]
    exact tendsto_const_nhds
  have hk : 2 ≤ l.length := by
    have : l.length ≠ 0 := by simpa
    omega
  let y N := thin N • diff v + (u ⬝ᵥ diff v) • u
  let d := (u ⬝ᵥ diff v) • u
  have hy : Tendsto y atTop (𝓝 d) := by
    simpa using ((thin_lim.smul (tendsto_const_nhds (x := diff v))).add_const d)
  have hm := (continuous_fst.tendsto _).comp
    (affine_lim tendsto_id (tendsto_const_nhds (x := v)) s u z z)
  have t := (test_cont l 1 (p := (s, d)) (smul_ne_zero hv hu)).tendsto.comp (hm.prodMk_nhds hy)
  have e : (0:ℝ)^(l.length-2) * testValue l s d 1 = selfValue l s u := by
    rw [selfValue]
    split
    · rw [testValue_smul hk hv]
      simp [‹l.length = 2›]
    · rw [zero_pow (by omega), zero_mul]
  rw [← e]
  have a := (thin_lim.pow (l.length-2)).mul t
  refine a.congr fun N => ?_
  have ed : diff (affine s u z z N v) = thin N • y N := by
    simp only [diff, affine, Prod.map_snd, Prod.map_fst, locate, add_sub_add_left_eq_sub,
      ← map_sub]
    rfl
  rw [score, ed, testValue_smul hk (thin_pos N).ne']
  rfl

lemma diagonal (hl : l ≠ []) (hu : u ≠ 0) (s z) (r : ℝ) :
    Collects (link l s u z z r) ((r * selfValue l s u) * exposure) := by
  apply collect
  · intro v
    have t := affine_lim (p := atTop ×ˢ 𝓝 v) tendsto_fst tendsto_snd s u z z
    have hc : Continuous (fun p : Pair => (1+rad p.1)^l.length * (rad p.2)^(l.length-2)) :=
      ((continuous_const.add (continuous_rad.comp continuous_fst)).pow _).mul
        ((continuous_rad.comp continuous_snd).pow _)
    have b := ((hc.tendsto _).comp t).eventually (ge_mem_nhds (lt_add_one _))
    refine ⟨|r| * ((1+rad s)^l.length * (rad (z-z))^(l.length-2) + 1), b.mono fun p hp => ?_⟩
    rw [score, testValue_real, abs_mul]
    exact mul_le_mul_of_nonneg_left ((bound_test_one hl ..).trans hp) (abs_nonneg _)
  · filter_upwards [ae_line hu] with v hv
    simp only [score, testValue_real]
    exact (diagonal_one hl hu s z v hv).const_mul r

lemma expand_test (P : ℂ) (c : ℂ) (x y z w : ℝ) :
    (P * ((x + c*z) * conj (y + c*w))).re =
      (P * (1:ℝ)).re * (x*y) + (P * ((‖c‖^2 : ℝ) : ℂ)).re * (z*w) +
      ((P * conj c).re * (x*w) + (P*c).re * (z*y)) := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

def brightness := 2 * π * exposure

lemma brightness_pos : 0 < brightness := mul_pos (by positivity) exposure_pos

lemma jet (hl : l ≠ []) (hu : u ≠ 0) (hd : d ≠ 0) (s c) :
    Tendsto (fun N => pds l (slice (beam (packet s u d c N))) 0)
      atTop (𝓝 (brightness * pattern l s u d c)) := by
  have t := ((diagonal hl hu s d 1).add (diagonal hl hu s 0 (‖c‖^2))).add
    ((mixed hd l s u (conj c)).add (mixed hd.symm l s u c))
  have ht := t.tend.const_mul (2 * π)
  rw [sub_zero, zero_sub, testValue_flip, show 2 * π * (_ + _) = brightness * pattern l s u d c by
    unfold brightness pattern; ring] at ht
  refine ht.congr' ?_
  filter_upwards [pass s u d c] with N h
  rw [jet_integral h hl]
  refine congrArg _ (integral_congr_ae (.of_forall fun v => ?_))
  simp only [link, packet, testValue]
  rw [expand_test]
  ring

end Spot

end

/-!
# Dual inequalities on the generators

This is the separation calculation of Mp2.1. Here we can already
scale the difference frequency in the *limiting* templates, and
read off purely quadratic behavior from boundedness under scaling.
-/

section

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

namespace Dual

open scoped ComplexConjugate

lemma recurrence {f : ℤ → ℝ} {r} (hr : 0 < r) (hne : r ≠ 1)
    (hf : ∀ n, f (n+1) = r * f n) {C} (hb : ∀ n, |f n| ≤ C) (n) : f n = 0 := by
  let A := ⨆ n, |f n|
  have le (i) : |f i| ≤ A := le_ciSup (f := fun i => |f i|) ⟨C, forall_mem_range.mpr hb⟩ i
  have h₁ : A ≤ A/r := ciSup_le fun i =>
    (le_div_iff₀' hr).mpr (by simpa [hf i, abs_mul, abs_of_pos hr] using le (i+1))
  have h₂ : A ≤ r * A := by
    apply ciSup_le
    intro i
    rw [← sub_add_cancel i 1, hf, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (le _) hr.le
  have h : A = 0 := by
    have : A = r * A := h₂.antisymm ((le_div_iff₀' hr).mp h₁)
    by_contra hz
    exact hne (mul_right_cancel₀ hz (by simpa using this.symm))
  exact abs_nonpos_iff.mp ((le n).trans_eq h)

variable {I : Type*}

lemma bounded_aux (r : I → ℝ) (hr : ∀ i, 0 < r i) (s : Finset I)
    (a : I → ℝ) (ha : ∀ i, r i = 1 → a i = 0)
    (h : ∃ C, ∀ n : ℤ, |∑ i ∈ s, r i ^ n * a i| ≤ C) (n : ℤ) :
    ∑ i ∈ s, r i ^ n * a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a n with
  | empty => simp
  | @insert i s hi ih =>
    by_cases e : r i = 1
    · simp only [Finset.sum_insert hi, ha i e, mul_zero, zero_add] at h ⊢
      exact ih a ha h n
    obtain ⟨C, hC⟩ := h
    let f (n : ℤ) := ∑ j ∈ insert i s, r j ^ n * a j
    let b j := (r j - r i) * a j
    have t n : f (n+1) - r i * f n = ∑ j ∈ s, r j ^ n * b j := by
      unfold f
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      trans ∑ j ∈ insert i s, r j ^ n * b j
      · exact Finset.sum_congr rfl fun j _ => by rw [zpow_add_one₀ (hr j).ne']; unfold b; ring
      simp [Finset.sum_insert hi, b]
    have hb : ∃ B, ∀ n : ℤ, |∑ j ∈ s, r j ^ n * b j| ≤ B := by
      refine ⟨C + |r i| * C, fun n => ?_⟩
      rw [← t]
      exact (abs_sub _ _).trans (add_le_add (hC _) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)))
    exact recurrence (hr i) e
      (fun n => sub_eq_zero.mp ((t n).trans (ih b (fun j he => by simp [b, ha j he]) hb n))) hC n

lemma dual_dot [DecidableEq I] [Fintype I] (q : (I → ℝ) →L[ℝ] ℝ) (x) :
    q x = ∑ i, x i * q (Pi.single i 1) := by
  have e : x = ∑ i, x i • Pi.single i (1:ℝ) := by funext; simp [Pi.single_apply]
  exact (congrArg q e).trans (by simp)

/-- If the diagonal orbit is bounded against a linear functional,
the functional sees only the fixed component. -/
lemma isolate [Fintype I] (q : (I → ℝ) →L[ℝ] ℝ)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (x : I → ℝ)
    (h : ∃ C, ∀ n : ℤ, |q (fun i => r i ^ n * x i)| ≤ C) :
    q x = q (fun i => if r i = 1 then x i else 0) := by
  classical
  let y i := if r i = 1 then x i else 0
  let a i := (x i - y i) * q (Pi.single i 1)
  have e (n : ℤ) :
      q (fun i => r i ^ n * x i) - q y = ∑ i, r i ^ n * a i := by
    rw [← map_sub, dual_dot]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [a, y]
    split
    · rw [‹r i = 1›]; simp
    · ring
  obtain ⟨C, hC⟩ := h
  have t := bounded_aux r hr Finset.univ a (fun i he => by simp [a, y, he])
    ⟨C+|q y|, fun n => by rw [← e]; exact (abs_sub ..).trans (add_le_add (hC n) le_rfl)⟩ 0
  simpa using sub_eq_zero.mp ((e 0).trans t)

variable {J : ℕ} {q : Shape J →L[ℝ] ℝ}

def template (J : ℕ) (s u d : V 2) (c : ℂ) : Shape J :=
  fun i => pattern i.val.toList s u d c

def cross (J : ℕ) (s d : V 2) (c : ℂ) : Shape J :=
  fun i => testValue i.val.toList s d c

def selfJet (J : ℕ) (s d : V 2) : Shape J :=
  fun i => selfValue i.val.toList s d

def weight (i : marks J) : ℝ := 2 ^ i.val.card / 2^2

lemma scale_cross (s d c) (n : ℤ) (i : marks J) :
    cross J s ((2^n:ℝ) • d) c i = weight i ^ n * cross J s d c i := by
  have e (k : ℕ) : (((2:ℝ)^n)^k) = (2^k)^n := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [cross, testValue, fringe_smul, symbol_smul, mul_assoc, Complex.re_ofReal_mul,
    rad_smul, mul_pow, sq_abs, weight, div_zpow, Multiset.length_toList, e, e]
  dsimp [cross, testValue]
  ring

lemma fixed_cross (s d c) (i : marks J) :
    (if weight i = 1 then cross J s d c i else 0) = (c.re • selfJet J s d) i := by
  have hw : weight i = 1 ↔ i.val.card = 2 := by
    rw [weight, div_eq_one_iff_eq (by norm_num)]
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.eq_iff
  simp only [hw, cross, Pi.smul_apply, selfJet, selfValue, testValue, Multiset.length_toList,
    Tiny.symbol_toList, smul_eq_mul]
  split
  · rw [‹i.val.card = 2›, Complex.I_sq]; simp; ring
  · simp

def Test (q : Shape J →L[ℝ] ℝ) (s : V 2) : Prop :=
  ∀ u : V 2, u ≠ 0 → ∀ d : V 2, d ≠ 0 → ∀ c, 0 ≤ q (template J s u d c)

variable {s u d : V 2}

lemma raw (h : Test q s) (hu : u ≠ 0) (hd : d ≠ 0) (c) :
    0 ≤ (1 + ‖c‖^2) * q (selfJet J s u) + 2 * q (cross J s d c) := by
  have t := h u hu d hd (conj c)
  have e : template J s u d (conj c) =
      (1+‖c‖^2) • selfJet J s u + (2:ℝ) • cross J s d c := by
    funext i; simp [template, pattern, selfJet, cross]
  rwa [e, map_add, map_smul, map_smul] at t

lemma bound (h : Test q s) (hu : u ≠ 0) (hd : d ≠ 0) (c) :
    |q (cross J s d c)| ≤ (1 + ‖c‖^2) * q (selfJet J s u) / 2 := by
  have t := raw h hu hd (-c)
  have e : cross J s d (-c) = -cross J s d c := by
    funext; simp only [cross, testValue, mul_neg, Complex.neg_re, neg_div, Pi.neg_apply]
  rw [e, map_neg, norm_neg] at t
  have t' := raw h hu hd c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma readout (h : Test q s) (hd : d ≠ 0) (c) :
    q (cross J s d c) = c.re * q (selfJet J s d) := by
  have t := isolate q weight (by intro i; unfold weight; positivity)
    (cross J s d c) ⟨_, fun n => by
      rw [← funext (scale_cross s d c n)]
      exact bound h hd (smul_ne_zero (by positivity) hd) c⟩
  rwa [funext (fixed_cross s d c), map_smul] at t

lemma self_bound (h : Test q s) (hu : u ≠ 0) (hd : d ≠ 0) :
    |q (selfJet J s d)| ≤ q (selfJet J s u) := by
  have t := bound h hu hd 1
  rw [readout h hd, Complex.one_re, one_mul, norm_one] at t
  exact t.trans (by linarith)

lemma self_eq (h : Test q s) (hu : u ≠ 0) (hd : d ≠ 0) :
    q (selfJet J s u) = q (selfJet J s d) :=
  ((le_abs_self _).trans (self_bound h hd hu)).antisymm
    ((le_abs_self _).trans (self_bound h hu hd))

lemma self_common {s' : V 2} (h : Test q s) (h' : Test q s') (hu : u ≠ 0) (hd : d ≠ 0) :
    q (selfJet J s u) = q (selfJet J s' d) := by
  rcases eq_or_ne s s' with rfl|hne
  · exact self_eq h hu hd
  let v := quarter (s-s')
  have hv : v ≠ 0 := rad_eq_zero.not.mp (by rw [rad_quarter]; exact rad_eq_zero.not.mpr (sub_ne_zero.mpr hne))
  have e : fringe s v = fringe s' v := by
    have t : (s-s') ⬝ᵥ v = 0 := by
      unfold v
      generalize s - s' = t
      simp [dotProduct, Fin.sum_univ_two, quarter, mul_comm]
    rw [sub_dotProduct, sub_eq_zero] at t
    rw [fringe, fringe, t]
  rw [self_eq h hu hv, self_eq h' hd hv]
  apply congrArg q
  funext i
  simp only [selfJet, selfValue, testValue, e]

def nail (J : ℕ) (x : V 3) (c : ℂ) : Shape J :=
  fun i => (symbol i.val.toList x * c).re

lemma unpack_zero {b : Shape J} {x : V 3} (h : Taylor.unpack b =ᶠ[𝓝 x] 0) (i) : b i = 0 := by
  have hp : Taylor.IsPoly J (Taylor.unpack b) :=
    Taylor.isPolyOn_unpack.mono (Finset.erase_subset ..)
  have he : Taylor.unpack b = fun _ => 0 := by
    funext y
    rw [← add_sub_cancel x y, hp.add_eq_sum]
    exact Finset.sum_eq_zero fun _ _ => by rw [(h.pds _).eq_of_nhds, pds_zero, smul_zero]
  exact (Taylor.coeff_unpack b i).symm.trans (by rw [he, Taylor.coeff_zero])

lemma nail_unique {x : V 3} (h : ∀ᶠ y in 𝓝 x, ∀ c, q (nail J y c) = 0) (j) : q j = 0 := by
  rw [dual_dot]
  refine Finset.sum_eq_zero fun i _ => ?_
  let c := (Complex.I ^ i.val.card)⁻¹
  let b : Shape J := fun k => (Taylor.fact k.val:ℝ) * (Complex.I ^ k.val.card * c).re
    * q (Pi.single k 1)
  have he y : Taylor.unpack b y = q (nail J y c) := by
    rw [dual_dot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, nail, Tiny.symbol_toList, mul_right_comm _ _ c,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Taylor.powMon_eq]
    dsimp [b]; ring
  have t := unpack_zero (b := b) (h.mono fun y h => (he y).trans (h c)) i
  dsimp [b, c] at t
  rw [mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), Complex.one_re, mul_one] at t
  have hp : 0 < (Taylor.fact i.val:ℝ) := by exact_mod_cast Taylor.fact_pos i.val
  rw [(mul_eq_zero.mp t).resolve_left hp.ne', mul_zero]

lemma fringe_open {S} (hs : S ∈ 𝓝 s) (hu : u ≠ 0) :
    ∀ᶠ x in 𝓝 (fringe s u), ∃ s' ∈ S, ∃ d, d ≠ 0 ∧ fringe s' d = x := by
  let f x := s + ((x 0 - s ⬝ᵥ sp x) / rad (sp x)^2) • sp x
  have hn := rad_eq_zero.not.mpr hu
  have t : Tendsto sp (𝓝 (fringe s u)) (𝓝 u) := continuous_sp.tendsto _
  have h : Tendsto f (𝓝 (fringe s u)) (𝓝 s) := by
    have r : Tendsto (fun x => x 0) (𝓝 (fringe s u)) (𝓝 (s ⬝ᵥ u)) :=
      (continuous_apply 0).tendsto _
    have ht := ((r.sub ((tendsto_const_nhds (x := s)).dotProduct t)).div
      (((continuous_rad.tendsto _).comp t).pow 2) (pow_ne_zero _ hn)).smul t
    simpa [f] using ht.const_add s
  filter_upwards [h.eventually hs, t.eventually (eventually_ne_nhds hu)] with x hx hd
  refine ⟨_, hx, _, hd, ?_⟩
  unfold f fringe
  rw [add_dotProduct, smul_dotProduct, ← rad_sq, smul_eq_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hd)), add_sub_cancel, tx_sp]

def trace (hJ : 2 ≤ J) : Shape J →L[ℝ] ℝ :=
  ∑ i : Fin 2, ContinuousLinearMap.proj
    ⟨{i.succ, i.succ}, mem_marks.mpr ⟨by simp, by simpa using hJ⟩⟩

lemma trace_eq (hJ : 2 ≤ J) (j) : trace hJ j = screenTrace hJ j := by
  simp [trace, screenTrace]

lemma trace_nail (hJ : 2 ≤ J) (s d c) :
    trace hJ (nail J (fringe s d) c) = -(rad d ^ 2 * c.re) := by
  rw [trace_eq, screenTrace, rad_sq, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [nail, Tiny.symbol_toList, fringe]

lemma nail_value (h : Test q s) (hd : d ≠ 0) (c) :
    q (nail J (fringe s d) c) = rad d ^ 2 * c.re * q (selfJet J s d) := by
  have e : nail J (fringe s d) c = (rad d ^ 2) • cross J s d c := by
    funext i
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hd))).symm
  rw [e, map_smul, readout h hd, smul_eq_mul, mul_assoc]

lemma classify (hJ : 2 ≤ J) (h : ∀ᶠ s' in 𝓝 s, Test q s') :
    ∃ a ≥ 0, ∀ j, q j = -(a * screenTrace hJ j) := by
  let u : V 2 := 1
  have hu : u ≠ 0 := one_ne_zero
  let a := q (selfJet J s u)
  have hs := h.self_of_nhds
  have hu' : 0 ≤ a := (abs_nonneg _).trans (self_bound hs hu hu)
  let f := q + a • trace hJ
  have hz : ∀ᶠ x in 𝓝 (fringe s u), ∀ c, f (nail J x c) = 0 := by
    filter_upwards [fringe_open h hu]
    rintro _ ⟨s', ht, d, hd, rfl⟩ c
    change Test q s' at ht
    change q _ + a * trace hJ _ = 0
    rw [nail_value ht hd, self_common ht hs hd hu, trace_nail]
    unfold a; ring
  refine ⟨a, hu', fun j => ?_⟩
  rw [← trace_eq]
  exact eq_neg_of_add_eq_zero_left (nail_unique hz j)

end Dual

/-! ## From separation to a finite realization -/

namespace Span

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strictly inside by duality. -/
def Inside {P : Type} (v : P → E) (x : E) :=
  ∀ q : E →L[ℝ] ℝ, (∀ p, 0 ≤ q (v p)) → q x ≤ 0 → q = 0

lemma section_of_inside {I : Type} [Fintype I] {v : I → E} {x : E}
    (hx : Inside v x) :
    ∃ f : E → I → ℝ, Continuous f ∧
      (∀ y, ∑ i, f y i • v i = y) ∧ ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ f y i := by
  classical
  let A : (I → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
  have applyA b : A b = ∑ i, b i • v i := by simp [A]
  have ae i : A (Pi.single i 1) = v i := by simp [applyA, Pi.single_apply]
  have surj : Function.Surjective A.toLinearMap := by
    refine LinearMap.dualMap_injective_iff.mp ((injective_iff_map_eq_zero _).mpr fun r hr => ?_)
    let q := r.toContinuousLinearMap
    have he i : q (v i) = 0 := by rw [← ae]; exact DFunLike.congr_fun hr _
    have hq : q = 0 := by
      rcases le_total (q x) 0 with h|h
      · exact hx q (fun i => (he i).ge) h
      · exact neg_eq_zero.mp (hx (-q) (by simp [he]) (by simpa))
    exact congrArg ContinuousLinearMap.toLinearMap hq
  obtain ⟨g, hg⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let U : Set (I → ℝ) := univ.pi (fun _ => Ioi 0)
  have ho : IsOpen U := isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioi
  have hv : Convex ℝ U := convex_pi fun _ _ => convex_Ioi _
  have hu : x ∈ A '' U := by
    by_contra h
    obtain ⟨q, hq⟩ := geometric_hahn_banach_point_open
      (show Convex ℝ (A '' U) from hv.linear_image A.toLinearMap) (A.isOpenMap surj U ho) h
    have ht : q x < q (A 1) := hq _ ⟨1, fun _ _ => (one_pos : (0:ℝ)<1), rfl⟩
    have hz (b) (hb : ∀ i, 0 ≤ b i) : q x ≤ q (A b) := by
      have hc : Continuous (fun t : ℝ => q (A (b + t • 1))) := by fun_prop
      have lim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [zero_smul, add_zero] at lim
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine (hq _ ⟨_, fun i _ => ?_, rfl⟩).le
      simpa using add_pos_of_nonneg_of_pos (hb i) (show 0 < t from ht)
    have hp i : 0 ≤ q (v i) := by
      by_contra! hn
      obtain ⟨t, h0, h1⟩ := exists_gt (max 0 (q x / q (v i))) |>.imp fun _ ht => max_lt_iff.mp ht
      have e := hz (t • Pi.single i 1) (by intro j; simp [Pi.single_apply]; split <;> simp [h0.le])
      rw [map_smul, ae, map_smul, smul_eq_mul] at e
      exact ((div_lt_iff_of_neg hn).mp h1).not_ge e
    have hzero := hx q hp (by simpa using hz 0 (by simp))
    simp [hzero] at ht
  obtain ⟨b, hb, he⟩ := hu
  have hc : Continuous (fun y => b + g (y-x)) := by fun_prop
  refine ⟨_, hc, fun y => ?_, ((hc.tendsto x).eventually (ho.mem_nhds (by simpa))).mono
    fun _ h i => le_of_lt (h i (mem_univ i))⟩
  rw [← applyA, map_add, he, show A (g (y-x)) = _ from DFunLike.congr_fun hg (y-x)]
  simp

variable {P : Type} {v : P → E} {x : E}

def polar (x : E) : Set (E →L[ℝ] ℝ) := Metric.sphere 0 1 ∩ {q | q x ≤ 0}

lemma polar_compact (x : E) : IsCompact (polar x) :=
  (isCompact_sphere ..).inter_right
    (isClosed_le (continuous_id.clm_apply continuous_const) continuous_const)

omit [FiniteDimensional ℝ E] in
lemma negative (h : Inside v x) {q} (hq : q ∈ polar x) :
    ∃ p, q (v p) < 0 := by
  by_contra! hn
  have e := hq.1
  rw [h q hn hq.2] at e
  simp at e

omit [FiniteDimensional ℝ E] in
lemma of_negative (h : ∀ q ∈ polar x, ∃ p, q (v p) < 0) : Inside v x := by
  intro q hp hn
  by_contra hq
  let t := ‖q‖⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨p, he⟩ := h (t • q) ⟨by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), mul_nonpos_of_nonneg_of_nonpos ht hn⟩
  exact he.not_ge (mul_nonneg ht (hp _))

lemma finite_selection (h : Inside v x) :
    ∃ S : Finset P, Inside (fun i : S => v i) x := by
  let U p : Set (E →L[ℝ] ℝ) := {q | q (v p) < 0}
  obtain ⟨S, hS⟩ := (polar_compact x).elim_finite_subcover U
    (fun p => isOpen_lt (continuous_id.clm_apply continuous_const) continuous_const)
    (fun _ hq => mem_iUnion.mpr (negative h hq))
  refine ⟨S, of_negative fun q hq => ?_⟩
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.mp (hS hq)
  exact ⟨⟨p, hp⟩, hpq⟩

lemma stable (h : Inside v x) {I : Type} {l : Filter I} {w : I → P → E}
    (ht : ∀ p, Tendsto (fun i => w i p) l (𝓝 (v p))) :
    ∀ᶠ i in l, Inside (w i) x := by
  refine ((polar_compact x).eventually_all (p := fun i q => ∃ p, q (w i p) < 0) ?_).mono
    fun _ h => of_negative h
  intro q hq
  obtain ⟨p, hp⟩ := negative h hq
  exact ((((continuous_fst.clm_apply continuous_snd).tendsto (q, v p)).comp
    (tendsto_snd.prodMk_nhds ((ht p).comp tendsto_fst))).eventually
    (gt_mem_nhds hp)).mono fun _ h => ⟨p, h⟩

end Span

namespace Realize

/-- Parameters of a limiting generator.
If `flag`, require the backward cone and no satellites, for aperture control. -/
structure Lamp (S : Set (V 3)) (flag : Prop) where
  s : V 2
  u : V 2
  d : V 2
  c : ℂ
  patch : aim s ∈ interior S
  hu : u ≠ 0
  hd : d ≠ 0
  back : flag → rad s < 1 ∧ c = 0

variable {J : ℕ} {S : Set (V 3)} {flag : Prop}

def Lamp.slot (p : Lamp S flag) : ℝ → Sheet := Spot.packet p.s p.u p.d p.c

def Lamp.target (p : Lamp S flag) (J : ℕ) : Shape J :=
  Dual.template J p.s p.u p.d p.c

lemma Lamp.lim (p : Lamp S flag) :
    Tendsto (fun N => shape J (beam (p.slot N)).slice)
      atTop (𝓝 (Spot.brightness • p.target J)) :=
  tendsto_pi_nhds.mpr fun i =>
    Spot.jet (by simpa using (mem_marks.mp i.property).1 :
      i.val.toList ≠ []) p.hu p.hd p.s p.c

lemma Lamp.ok (p : Lamp S flag) :
    ∀ᶠ N in atTop, Pass (p.slot N) ∧ (beam (p.slot N)).Support S ∧
      (flag → Aperture (p.slot N)) := by
  refine (Spot.pass ..).and ((Spot.support p.patch ..).and ?_)
  by_cases h : flag
  · rw [show p.slot = Spot.packet p.s p.u p.d 0 from by rw [slot, (p.back h).2]]
    exact (Spot.aperture (p.back h).1 p.u p.d).mono fun _ ha _ => ha
  · exact .of_forall fun _ h' => (h h').elim

variable [PotentialTheory]

lemma shape_mix {I : Type} [Fintype I] {B : I → Sheet} {c : I → ℝ}
    (h : ∀ i, Pass (B i)) (hs : Separate B) (hc : ∀ i, 0 ≤ c i) :
    shape J (mix B c).slice = ∑ i, c i • shape J (beam (B i)).slice := by
  rw [slice_mix h hs hc]
  funext j
  change pds j.val.toList _ _ = _
  rw [pds_sum, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun _ _ => pds_const_smul _
  · intro i _
    apply ((h i).good.cd_slice.const_smul (c i)).contDiffAt.of_le
    exact WithTop.coe_le_coe.mpr le_top

def Sharp (p : Profile) :=
  ∀ D, (∀ x y, d2 p.slice 0 (tx 0 x) (tx 0 y) = -bil D x y) → Focus p.slice D

/-- Interior targets in a linear image of jet space are realized exactly,
with a continuous section. -/
lemma select {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : E} (T : Shape J →L[ℝ] E)
    (h : Span.Inside (fun p : Lamp S flag => T (p.target J)) x) :
    ∃ P : E → Profile, ∃ t ∈ 𝓝 x, Family P t ∧
      ∀ y ∈ t, (P y).Support S ∧ T (shape J (P y).slice) = y ∧ (flag → Sharp (P y)) := by
  classical
  obtain ⟨I, hI⟩ := Span.finite_selection h
  have hI' : Span.Inside (fun i : I => T (Spot.brightness • i.val.target J)) x := by
    intro q hp
    refine hI q fun i => ?_
    simpa [mul_nonneg_iff_of_pos_left Spot.brightness_pos] using hp i

  obtain ⟨a, ha⟩ := (inferInstance : Countable I).exists_injective_nat
  let n i (t : ℝ) := t + 2 * (a i : ℝ)
  have ht i : Tendsto (n i) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  let B t (i : I) := i.val.slot (n i t)
  obtain ⟨t, inside, ok⟩ := ((Span.stable (w := fun t i => T (shape J (beam (B t i)).slice))
    hI' (fun i => (T.continuous.tendsto _).comp (i.val.lim.comp (ht i)))).and
    (eventually_all.mpr fun i => (ht i).eventually i.val.ok)).exists
  have pass i : Pass (B t i) := (ok i).1
  have sep : Separate (B t) := by
    intro i j k y z hi hj
    obtain ⟨hl, hr⟩ := Spot.slot hi
    obtain ⟨hl', hr'⟩ := Spot.slot hj
    have hlt : (a i : ℝ) < a j + 1 := by unfold n at hl hr'; linarith
    have hgt : (a j : ℝ) < a i + 1 := by unfold n at hl' hr; linarith
    norm_cast at hlt hgt
    exact ha (by omega)
  obtain ⟨f, hf, he, hpos⟩ := Span.section_of_inside inside
  refine ⟨_, _, hpos, family_mix pass hf.continuousOn, fun y hy =>
    ⟨support_mix (fun i => (ok i).2.1), ?_,
      fun hflag => focus_mix (fun i => (ok i).2.2 hflag) pass⟩⟩
  simp only [shape_mix pass sep hy, map_sum, map_smul, he]

omit [PotentialTheory] in
lemma impulse {w : V 3} (hu : rad w = 1) (hs : w ∈ interior S)
    (hJ : 2 ≤ J) {j} (hj : screenTrace hJ j < 0) :
    Span.Inside (fun p : Lamp S False => p.target J) j := by
  obtain ⟨s, h⟩ := aim_patch hu hs
  intro q hp hn
  have hall : ∀ᶠ s' in 𝓝 s, Dual.Test q s' := by
    filter_upwards [(continuous_aim.tendsto s).eventually (isOpen_interior.mem_nhds h)] with s' hs'
    exact fun u hu d hd c => hp ⟨s', u, d, c, hs', hu, hd, False.elim⟩
  obtain ⟨a, ha, he⟩ := Dual.classify hJ hall
  rcases ha.eq_or_lt with h | h
  · exact ContinuousLinearMap.ext fun x => by simp [he, ← h]
  · exact False.elim ((by rw [he]; exact neg_pos.mpr (mul_neg_of_pos_of_neg h hj) :
      0 < q j).not_ge hn)

end Realize

/-! ## Lens: project onto the transverse Hessian -/

namespace Lens

open Realize

abbrev Entries := ℝ × ℝ × ℝ

def readD (D : Mat 2 2) : Entries := (D 0 0, D 0 1, D 1 1)

def rank (x y : ℝ) : Entries := (x*x, x*y, y*y)

def schur (v : Entries) : ℝ := v.2.2 - v.2.1 * (v.2.1 / v.1)

lemma schur_pos {D : Mat 2 2} (h : D.PosDef) : 0 < schur (readD D) := by
  have a : D 0 0 ≠ 0 := h.diag_pos.ne'
  have e : D 1 0 = D 0 1 := h.isHermitian.apply _ _
  let v : V 2 := ![-(D 0 1 / D 0 0), 1]
  have t := h.dotProduct_mulVec_pos (show v ≠ 0 from fun h => one_ne_zero (congrFun h 1 : (1:ℝ) = 0))
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, e, mul_div_cancel₀ _ a,
    schur, readD, sub_eq_neg_add] using t

lemma split (v : Entries) (ha : v.1 ≠ 0) :
    v.1 • rank 1 (v.2.1 / v.1) + schur v • rank 0 1 = v := by
  ext <;> simp [rank, schur, ← mul_assoc, mul_div_cancel₀ _ ha]

lemma rank_dual {D : Mat 2 2} (h : D.PosDef) (q : Entries →L[ℝ] ℝ)
    (hpos : ∀ x y, 0 ≤ q (rank x y)) (hn : q (readD D) ≤ 0) : q = 0 := by
  have ha : 0 < (readD D).1 := h.diag_pos
  have hc : ContinuousAt schur (readD D) := by unfold schur; fun_prop (disch := exact ha.ne')
  refine IsLocalMin.hasFDerivAt_eq_zero (a := readD D) ?_ q.hasFDerivAt
  filter_upwards [hc.eventually (lt_mem_nhds (schur_pos h)),
    (continuous_fst.tendsto _).eventually (lt_mem_nhds ha)] with v hs ha
  refine hn.trans ?_
  rw [← split v ha.ne', map_add, map_smul, map_smul]
  exact add_nonneg (mul_nonneg ha.le (hpos ..)) (mul_nonneg hs.le (hpos ..))

def entry (i j : Fin 2) : Shape 2 →L[ℝ] ℝ :=
  - ContinuousLinearMap.proj
    ⟨{i.succ, j.succ}, mem_marks.mpr ⟨by simp, by simp⟩⟩

def readJ : Shape 2 →L[ℝ] Entries := (entry 0 0).prod ((entry 0 1).prod (entry 1 1))

lemma coefficient (i j : Fin 2) (s d : V 2) {u : V 2} (hu : u ≠ 0) :
    rad u ^ 2 * entry i j (Dual.template 2 s u d 0) = u i * u j := by
  have ht := pow_ne_zero 2 (rad_eq_zero.not.mpr hu)
  simp [entry, Dual.template, pattern, selfValue, testValue, Tiny.symbol_toList, fringe,
    mul_div_cancel₀ _ ht]

lemma inside {S : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior S) (ha : w 0 < 0)
    {D : Mat 2 2} (hd : D.PosDef) :
    Span.Inside (fun p : Lamp S True => readJ (p.target 2)) (readD D) := by
  have ho : IsOpen {x : V 3 | x 0 < 0} := isOpen_lt (continuous_apply _) continuous_const
  obtain ⟨s, h⟩ := aim_patch (S := S ∩ {x | x 0 < 0}) hu
    (by rw [interior_inter, ho.interior_eq]; exact ⟨hs, ha⟩)
  rw [interior_inter, ho.interior_eq] at h
  intro q hp
  have pos (u : V 2) : 0 ≤ q (rank (u 0) (u 1)) := by
    rcases eq_or_ne u 0 with rfl|hne
    · simp [rank, ← Prod.zero_eq_mk]
    let p : Lamp S True := ⟨s, u, u, 0, h.1, hne, hne, fun _ => ⟨backward h.2, rfl⟩⟩
    have e : rad u ^ 2 • readJ (p.target 2) = rank (u 0) (u 1) :=
      Prod.ext (coefficient _ _ s u hne)
        (Prod.ext (coefficient _ _ s u hne) (coefficient _ _ s u hne))
    rw [← e, map_smul]
    exact mul_nonneg (sq_nonneg _) (hp p)
  exact rank_dual hd q (fun x y => pos ![x, y])

lemma entry_comm (i j) : entry i j = entry j i := by
  simp only [entry, Multiset.pair_comm]

lemma entry_eq {D : Mat 2 2} (hs : D.IsSymm) {a : Shape 2} (e : readJ a = readD D)
    (i j : Fin 2) : entry i j a = D i j := by
  obtain ⟨e0, e12, e2⟩ : entry 0 0 a = D 0 0 ∧ entry 0 1 a = D 0 1 ∧ entry 1 1 a = D 1 1 :=
    Prod.mk.inj e |>.imp_right Prod.mk.inj
  have e21 : entry 1 0 a = D 1 0 := by rw [entry_comm, e12, hs.apply]
  fin_cases i <;> fin_cases j <;> assumption

lemma transverse {D : Mat 2 2} (hs : D.IsSymm) {F} (hf : ContDiffAt ℝ 2 F 0)
    (e : readJ (shape 2 F) = readD D) (x y : V 2) :
    d2 F 0 (tx 0 x) (tx 0 y) = -bil D x y := by
  let b (i : Fin 2) : V 3 := Pi.single i.succ (1 : ℝ)
  have hb i j : d2 F 0 (b i) (b j) = -D i j := by
    rw [d2, ← pd_pd_eq hf, ← entry_eq hs e]
    have t := Taylor.coeff_coe (l := [i.succ, j.succ]) (by simpa using hf)
    simp only [entry, neg_apply, neg_neg]; exact t.symm
  have exp (u : V 2) : tx 0 u = ∑ i, u i • b i := by
    funext k; cases k using Fin.cases <;> simp [b, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _)]
  rw [exp x, exp y]
  simp [hb, bil, Matrix.mulVec, dotProduct]
  ring

lemma continuous_readD : Continuous readD := by unfold readD; fun_prop

end Lens

open Realize Lens in
public theorem impulseDesign [PotentialTheory] : ImpulseDesign where
  impulse_jet hJ _ _ hu hs _ hj := by
    obtain ⟨p, t, ht, hf, h⟩ := select (.id ℝ _) (impulse hu hs hJ hj)
    exact ⟨p, t, ht, hf, fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩⟩
  lens hu hs ha _ hd := by
    obtain ⟨p, t, ht, hf, h⟩ := select readJ (inside hu hs ha hd)
    refine ⟨_, readD ⁻¹' t, continuous_readD.continuousAt ht,
      hf.comp continuous_readD.continuousOn (fun _ hh => hh), fun A hA => ?_⟩
    obtain ⟨sup, e, sharp⟩ := h _ hA
    have hc := (hf.good _ hA).cd_slice
    exact ⟨sup, fun hs => sharp trivial A
      (Lens.transverse hs (hc.contDiffAt.of_le (show 2 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) e)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Profile.Lab.impulseDesign

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
