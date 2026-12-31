module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.GaugeMoreValid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ForgetP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stationary
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp

/-!
# Classical tube estimate: the interface

Basic properties of data and solution estimates; the compact radial
range; and the quantitative stability bound (`Window`) which we'll
deduce from the nonstandard theorem. The bound works on each tube,
independently of duration. We also encode the initial bounds in
terms of error variables (second half of file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

open scoped Extensions.Matrix

set_option autoImplicit false

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

noncomputable section

open SmoothBranching
open SmoothBranching.CEFE

open Set

/-! ## Estimates -/

section

variable {j k : ℕ} {b c : ℝ} {f : V 4 → Raw}

public theorem Small.relax (h : Small k f b) (le : b ≤ c) : Small k f c :=
  ⟨fun z hz => (h.e z hz).trans le,
   fun z hz => (h.lam z hz).trans le,
   fun z hz => (h.gam z hz).trans le,
   fun z hz => (h.a z hz).trans le,
   fun z hz => (h.r z hz).trans le⟩

public theorem Small.zero (hb : 0 ≤ b) : Small k 0 b :=
  ⟨fun _ _ => bnorm_zero_fn.le.trans hb, fun _ _ => bnorm_zero_fn.le.trans hb,
   fun _ _ => bnorm_zero_fn.le.trans hb,
   fun _ _ => (mul_eq_zero_of_right _ bnorm_zero_fn).le.trans hb,
   fun _ _ => (mul_eq_zero_of_right _ bnorm_zero_fn).le.trans hb⟩

variable {s : Set (V 4)} {a : V 4 → Frm TAlg} {q : ℝ → V 4}

public theorem Estimate.displacement (h : Estimate s k a q b) (z : V 4) (hz : z ∈ s) :
    ‖q (z 0)‖ ≤ b := le_trans (le_max_left ..) (h.uniform z hz)

public theorem Estimate.lower (h : Estimate full k a q b) (le : j ≤ k) :
    Estimate full j a q b := by
  constructor
  · intro z hz
    refine le_trans ?_ (h.uniform z hz)
    have ht := hz.1
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max (bnorm_mono le) (bnorm2_mono le))
      (Real.rpow_nonneg (add_nonneg zero_le_one ht) _))
  · obtain ⟨e, e0, e2, he⟩ := h.blocks
    exact ⟨e, e0, e2, fun i z hz hi =>
      le_trans (mul_le_mul_of_nonneg_left
        (max_le_max (jnorm_mono le) (max_le_max (bnorm_mono le) (bnorm_mono le)))
        (Real.rpow_nonneg (add_nonneg zero_le_one hz.1) _))
        (he i z hz hi)⟩

private lemma item_bound {e : ℕ → ℝ} (hb : 0 ≤ b)
    (h : ∀ n, ∑ i ∈ Finset.range n, (e i) ^ 2 ≤ b ^ 2) (i : ℕ) : e i ≤ b :=
  le_of_sq_le_sq
    ((Finset.single_le_sum (f := fun j => (e j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (h (i + 1))) hb

public theorem Estimate.relax (h : Estimate s k a q b) (hb : 0 ≤ b) (le : b ≤ c) :
    Estimate s k a q c where
  uniform z hz := (h.uniform z hz).trans le
  blocks := by
    obtain ⟨e, hp, he, hf⟩ := h.blocks
    exact ⟨e, hp, fun n => (he n).trans (pow_le_pow_left₀ hb le 2), hf⟩

private lemma strip {t r u v : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h : (1 + t) ^ r * max u v ≤ b) : u ≤ b :=
  (le_max_left u v).trans ((le_mul_of_one_le_left
    (hu.trans (le_max_left ..)) (Real.one_le_rpow (by simpa) hr)).trans h)

public theorem Estimate.a_bound {z : V 4} (h : Estimate s k a q b)
    (hz : z ∈ s) (ht : 0 ≤ z 0) : bnorm k a z ≤ b := by
  have h' := h.uniform z hz
  rw [slow, max_le_iff] at h'
  exact strip ht (by norm_num) (jnorm_nonneg ..) h'.2

public theorem Estimate.fast_bound {z : V 4} (h : Estimate s k a q b)
    (hb : 0 ≤ b) (hz : z ∈ s) (ht : 0 ≤ z 0) : fast k a q z ≤ b := by
  obtain ⟨e, _, e2, he⟩ := h.blocks
  refine le_trans (he ⌊z 0 / 32⌋₊ z hz ⟨?_, ?_⟩) (item_bound hb e2 _)
  · exact (le_div_iff₀' (by norm_num)).mp (Nat.floor_le (by positivity))
  · have := (div_lt_iff₀' (by norm_num : (0 : ℝ) < 32)).mp (Nat.lt_floor_add_one (z 0 / 32))
    simpa only [mul_add, mul_one] using this.le

public theorem Estimate.deriv_bound {z : V 4} (h : Estimate s k a q b)
    (hb : 0 ≤ b) (hz : z ∈ s) (ht : 0 ≤ z 0) :
    jnorm k (deriv q) (z 0) ≤ b := by
  have hf := h.fast_bound hb hz ht
  unfold fast at hf
  exact strip ht (by norm_num) (jnorm_nonneg ..) hf

/-- The estimates are stable under exhaustion: even if the envelopes
differ, one can take a subsequential limit. -/
public theorem Estimate.exhaust {u : ℕ → Set (V 4)} (hb : 0 ≤ b)
    (h : ∀ n, Estimate (u n) k a q b)
    (hu : ∀ z ∈ s, ∀ᶠ n in atTop, z ∈ u n) :
    Estimate s k a q b := by
  constructor
  · intro z hz
    obtain ⟨n, hn⟩ := (hu z hz).exists
    exact (h n).uniform z hn
  · choose e pos sum bound using fun n => (h n).blocks
    have he : ∀ n, e n ∈ Icc 0 (fun _ => b) :=
      fun n => ⟨pos n, item_bound hb (sum n)⟩
    obtain ⟨l, hl, φ, hm, ht⟩ := isCompact_Icc.tendsto_subseq he
    have ht' := tendsto_pi_nhds.mp ht
    refine ⟨l, hl.1, fun n => le_of_tendsto'
      (tendsto_finsetSum _ fun i _ => (ht' i).pow 2)
      (fun j => sum (φ j) n), ?_⟩
    intro i z hz hi
    apply ge_of_tendsto (ht' i)
    exact (hm.tendsto_atTop.eventually (hu z hz)).mono fun j hj =>
      bound (φ j) i z hj hi

end

/-! ## Radial range -/

@[expose] public section

abbrev rangeX := Icc (0 : ℝ) 0.50001

lemma range_lt {t} (h : t ∈ rangeX) : t < 2 :=
  h.2.trans_lt (by norm_num)

lemma range_band {t} (h : t ∈ rangeX) : t ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩

/-! Compact set of spatial representatives. -/

def shell : Set (V 4) := {z | z 0 = 0 ∧ x z ∈ rangeX}

lemma compact_shell : IsCompact shell :=
  isCompact_time_x isCompact_singleton isCompact_Icc

end

/-! ## Tube estimate -/

/-- Attaching to the data at one point of the base. -/
public structure Start (p : V 4) (u : V 4 → Raw) (h : Hist) (z : V 4) : Prop where
  data : h.u =ᶠ[𝓝 z] u
  constant : h.p =ᶠ[𝓝 (z 0)] fun _ => p
  smooth : ContDiffAt ℝ ∞ u z
  smooth_a : ContDiffAt ℝ ∞ h.errA z
  smooth_w : ContDiffAt ℝ ∞ h.errW z

section
variable [Gauge.Ctrl]

/-- Attachment to data on the base of a slab. -/
public structure Sound (p : V 4) (u : V 4 → Raw) (h : Hist) (S : Set (V 4)) : Prop where
  valid : h.Valid S
  more : h.MoreValid S
  ref : h.ref = p
  start : ∀ z ∈ S, z 0 = 0 → Start p u h z

/-- A pair of histories, small on the base at scale `r` and close at scale `b`. -/
public structure Pair (N : ℕ) (r : ℝ) where
  tube : Tube
  T : ℝ
  fits : Local.Fits 0.50001 r tube T
  time : 0 < T
  p : V 4
  hp : ‖p‖ ≤ r
  u : V 4 → Raw
  v : V 4 → Raw
  h : Hist
  g : Hist
  left : Sound p u h (tube.dom T)
  right : Sound p v g (tube.dom T)
  hu : Small N (u - Model.raw p) r
  hv : Small N (v - Model.raw p) r
  b : ℝ
  hb : 0 < b
  hd : Small N (u - v) b

@[expose] public def Pair.Bound {N r} (s : Pair N r) (k : ℕ) (C : ℝ) : Prop :=
  Estimate (s.tube.dom s.T) k (s.h.errA - s.g.errA) (perr s.h - perr s.g) (C * s.b)

/-- Quantitative stability through order `k`, for sufficiently small data
and sufficiently far-out truncations. -/
public structure Window (k : ℕ) where
  N : ℕ
  le : k ≤ N
  C : ℝ
  pos : 0 < C
  r : ℝ
  rpos : 0 < r
  small : r ≤ 1 / 1000
  pair : ∀ s : Pair N r, s.Bound k C

variable {tube : Tube} {r T : ℝ} {p : V 4} {u : V 4 → Raw} {h : Hist}

public lemma Sound.attach {S} (valid : h.Valid S) (more : h.MoreValid S)
    (eq : h.p =ᶠ[𝓝 0] fun _ => p)
    (data : ∀ z ∈ S, z 0 = 0 → h.u =ᶠ[𝓝 z] u) :
    Sound p u h S where
  valid := valid
  more := more
  ref := eq.self_of_nhds
  start z hz e :=
    ⟨data z hz e, by rwa [e], (valid.cd hz).congr_of_eventuallyEq (data z hz e).symm,
      valid.cd_errA hz, valid.cd_errW hz⟩

omit [Gauge.Ctrl] in
public lemma dom_full (fits : Local.Fits 0.50001 r tube T) :
    tube.dom T ⊆ full :=
  fun _ hz => ⟨hz.1.1, fits.good.x_pos hz, hz.2.2.trans fits.inner.le⟩

omit [Gauge.Ctrl] in
public lemma fits_relax {r'} (fits : Local.Fits 0.50001 r tube T)
    (le : r ≤ r') : Local.Fits 0.50001 r' tube T :=
  ⟨fits.good, fits.inner, fits.outer.trans le⟩

variable [Model.Solution]

public lemma station (hp : ‖p‖ ≤ 1 / 1000) (good : tube.Good T) :
    Sound p (Model.raw p) (Hist.stationary p) (tube.dom T) :=
  Sound.attach (Hist.stationary_valid (hp.trans_lt (by norm_num)) (fun _ => good.band))
    (Hist.stationary_moreValid _ _) .rfl (fun _ _ _ => .rfl)

omit [Gauge.Ctrl] [Model.Solution] in
public lemma self_small {k : ℕ} (hr : 0 < r) :
    Small k (u - u) r := by
  rw [sub_self]
  exact Small.zero hr.le

public lemma Window.single {k : ℕ} (w : Window k)
    (fits : Local.Fits 0.50001 w.r tube T) (time : 0 < T)
    (hp : ‖p‖ ≤ w.r) (left : Sound p u h (tube.dom T))
    (hu : Small w.N (u - Model.raw p) w.r)
    {b : ℝ} (hb : 0 < b) (hd : Small w.N (u - Model.raw p) b) :
    Estimate (tube.dom T) k h.errA (perr h) (w.C * b) := by
  have e : perr (Hist.stationary p) = 0 := funext (fun _ => sub_self p)
  rw [← sub_zero h.errA, ← sub_zero (perr h), ← Hist.stationary_errA p, ← e]
  exact w.pair ⟨tube, T, fits, time, p, hp, u, _, h, _, left, station (hp.trans w.small) fits.good, hu,
    self_small w.rpos, b, hb, hd⟩

end

/-!
# Encoding initial bounds

Pack the five slots of `Small` into a single recentered weighted field
(holding the weights constant under differentiation). There is a smooth
change on the target producing precisely the three slots needed by the
estimates in error variables. Use uniform jet Lipschitz control of this
change near a compact family of reference states. Include the two
weights themselves as parameters so no regularity of the weights at zero
is needed.
-/

/-! ## A jet Lipschitz lemma -/

section

variable {T E F G : Type*}
variable [NormedAddCommGroup T] [NormedSpace ℝ T]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ}

open ContinuousLinearMap

lemma jnorm_slice {f : T × E → F} {t : T} (hf : ContDiffAt ℝ k f (t, 0)) :
    jnorm k (fun x => f (t, x)) 0 ≤ jnorm k f (t, 0) := by
  have hl : ‖inr ℝ T E‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp [Prod.norm_def]
  have hc : ContDiffAt ℝ k (fun x => f ((t, 0) + x)) (inr ℝ T E 0) :=
    ContDiffAt.comp _ (by simpa) (contDiffAt_const.add contDiffAt_id)
  have h := jnorm_comp_clm (inr ℝ T E) (y := 0) hc
  rw [jnorm_comp_add_left, max_eq_left hl, one_pow, one_mul] at h
  simpa using h

/-- Compare jets under a smooth transformation. Closeness to the model
is quantified by `d`, difference of the pair by `b`. -/
lemma jnorm_lip_near [ProperSpace F] [CompleteSpace G]
    {r : T → E → F} {L : F → G} {s : Set T} (hs : IsCompact s)
    (hr : ∀ t ∈ s, ContDiffAt ℝ k (Function.uncurry r) (t, 0))
    (hL : ∀ t ∈ s, ContDiffAt ℝ (k + 1) L (r t 0)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t ∈ s, ∀ d b : ℝ, d ≤ δ → ∀ f g : E → F,
      ContDiffAt ℝ k f 0 → ContDiffAt ℝ k g 0 →
      jnorm k (f - r t) 0 ≤ d → jnorm k (g - r t) 0 ≤ d →
      jnorm k (f - g) 0 ≤ b →
      jnorm k (L ∘ f - L ∘ g) 0 ≤ C * min b d := by
  obtain ⟨B, _, hB⟩ := jnorm_bound (hs.prod (isCompact_singleton (x := (0 : E))))
    (f := Function.uncurry r) (k := k)
    (by rintro ⟨t, x⟩ ⟨ht, (rfl : x = 0)⟩; exact hr t ht)
  let K := (fun t => r t 0) '' s
  have hK : IsCompact K := hs.image_of_continuousOn fun t ht =>
    ((hr t ht).continuousAt.comp (f := fun u => (u, 0))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨δ, pos, sub⟩ := hK.exists_cthickening_subset_open
    (t := {y | ContDiffAt ℝ (k + 1) L y})
    (isOpen_iff_mem_nhds.mpr fun _ hy => ContDiffAt.eventually hy (by simp))
    (by rintro _ ⟨t, ht, rfl⟩; exact hL t ht)
  obtain ⟨C, cp, hC⟩ := jnorm_comp_sub (E := E) (k := k)
    hK.cthickening (fun _ hy => sub hy) (δ + B)
  refine ⟨C * 2, δ, by positivity, pos, ?_⟩
  intro t ht d b hd f g hf hg bf bg bd
  have rt : ContDiffAt ℝ k (r t) 0 :=
    (hr t ht).comp (f := fun x => (t, x)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have br : jnorm k (r t) 0 ≤ B :=
    (jnorm_slice (hr t ht)).trans (hB _ ⟨ht, rfl⟩)
  have mem {u : E → F} (bu : jnorm k (u - r t) 0 ≤ d) :
      u 0 ∈ Metric.cthickening δ K :=
    Metric.mem_cthickening_of_dist_le _ (r t 0) _ _ ⟨t, ht, rfl⟩
      (by rw [dist_eq_norm]; exact (norm_le_jnorm k (u - r t) 0).trans (bu.trans hd))
  have bound {u : E → F} (hu : ContDiffAt ℝ k u 0) (bu : jnorm k (u - r t) 0 ≤ d) :
      jnorm k u 0 ≤ δ + B := by
    rw [← sub_add_cancel u (r t)]
    exact (jnorm_add (hu.sub rt) rt).trans (add_le_add (bu.trans hd) br)
  apply (hC hf hg (mem bf) (mem bg) (bound hf bf) (bound hg bg)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cp.le
  rcases le_total b d with h|h
  · rw [min_eq_left h, two_mul]
    exact bd.trans (le_add_of_nonneg_right ((jnorm_nonneg ..).trans bd))
  · rw [min_eq_right h, two_mul, ← sub_sub_sub_cancel_right f g (r t)]
    exact (jnorm_sub (hf.sub rt) (hg.sub rt)).trans (add_le_add bf bg)

end

/-! ## Weighting -/

public structure Seed (k : ℕ) (a : V 4 → Frm TAlg) (w : V 4 → Two LorAlg)
    (z : V 4) (b : ℝ) : Prop where
  a_bound : bnorm k a z ≤ b * x z ^ (-0.5 : ℝ)
  w_bound : bnorm k w z ≤ b * x z ^ (-1.5 : ℝ)
  rest : bnorm k (forgetP ∘ a) z ≤ b

namespace Packet
open scoped SmoothBranching.PolyFamily

abbrev Tri := Frm (V 4) × Frm ℝ × Frm LorAlg

def tri (u : Raw) : Tri :=
  (legs u.A, (fun i => (u.A i).lam), (fun i => (u.A i).γ))

def merge (t : Tri) : Frm TAlg :=
  fun i => (t.2.1 i, t.1 i, 0, t.2.2 i)

abbrev Inp := Tri × Frm TAlg × Two LorAlg
abbrev Out := Frm TAlg × Frm TAlg × Two LorAlg

def encode (s t : ℝ) (u : Raw) : Inp :=
  (tri u, s • u.A, t • u.r)

def decode (v : Inp) : Out :=
  (merge v.1, v.2.1, pull₂ (legsMat v.1.1)⁻¹ v.2.2)

lemma decode_encode (s t : ℝ) (u : Raw) :
    decode (encode s t u) = (forgetP u.A, s • u.A, t • weyl u) := by
  have lin : IsLinearMap ℝ (pull₂ u.cof⁻¹ : Two LorAlg → Two LorAlg) := by poly_fam
  exact Prod.ext rfl (Prod.ext rfl (lin.map_smul t u.r))

lemma encode_sub (s t : ℝ) (u v : Raw) :
    encode s t u - encode s t v = encode s t (u-v) := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · exact (smul_sub s u.A v.A).symm
  · exact (smul_sub t u.r v.r).symm

variable {n : ℕ∞ω}

lemma tri_cd {u : Raw} : ContDiffAt ℝ n tri u := by
  poly_fam

lemma decode_cd {v : Inp} (hv : (legsMat v.1.1).det ≠ 0) :
    ContDiffAt ℝ n decode v := by
  poly_fam
  exact hv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma encode_cd {s t : X → ℝ} {r : X → Raw} {q : X}
    (hs : ContDiffAt ℝ n s q) (ht : ContDiffAt ℝ n t q)
    (hr : ContDiffAt ℝ n r q) :
    ContDiffAt ℝ n (fun y => encode (s y) (t y) (r y)) q :=
  (tri_cd.comp q hr).prodMk ((hs.smul hr.snd.fst).prodMk (ht.smul hr.snd.snd))

/-! ## Input packets -/

def pack (z : V 4) (u : V 4 → Raw) : V 4 → Inp :=
  encode ((x z) ^ (0.5 : ℝ)) ((x z) ^ (1.5 : ℝ)) ∘ u

variable {z : V 4} {k : ℕ} {b : ℝ}

lemma prod_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : V 4 → X × Y} (hz : x z < 2) (hf : ContDiffAt ℝ k f z) :
    bnorm k f z = max (bnorm k (fun w => (f w).1) z) (bnorm k (fun w => (f w).2) z) :=
  jnorm_prod (contDiffAt_comp_recenter hz hf)

lemma smul_norm {s : ℝ} {f : V 4 → X} (hz : x z < 2)
    (hf : ContDiffAt ℝ k f z) (hs : 0 ≤ s) :
    bnorm k (fun w => s • f w) z = s * bnorm k f z := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg hs] using!
    jnorm_const_smul s (contDiffAt_comp_recenter hz hf)

lemma pack_cd {u : V 4 → Raw} (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (pack z u) z :=
  encode_cd contDiffAt_const contDiffAt_const hu

lemma small_pack {u : V 4 → Raw} (hu : ContDiffAt ℝ k u z) (hz : z ∈ base)
    (h : Small k u b) : bnorm k (pack z u) z ≤ b := by
  have lt : x z < 2 := hz.2.2.trans_lt (by norm_num)
  have hp := pack_cd hu
  rw [prod_norm lt hp, prod_norm lt hp.fst, prod_norm lt hp.fst.snd, prod_norm lt hp.snd]
  refine max_le (max_le (h.e z hz) (max_le (h.lam z hz) (h.gam z hz))) (max_le ?_ ?_)
  · exact le_of_eq_of_le (smul_norm lt hu.snd.fst (Real.rpow_nonneg hz.2.1.le _)) (h.a z hz)
  · exact le_of_eq_of_le (smul_norm lt hu.snd.snd (Real.rpow_nonneg hz.2.1.le _)) (h.r z hz)

def bundle (z : V 4) (u : V 4 → Raw) : BCoord → Inp :=
  pack z u ∘ recenter z

variable {u v : V 4 → Raw}

lemma bundle_cd (hz : x z < 2) (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (bundle z u) 0 :=
  contDiffAt_comp_recenter hz (pack_cd hu)

lemma bundle_sub (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z) (hz : z ∈ base)
    (h : Small k (u - v) b) : jnorm k (bundle z u - bundle z v) 0 ≤ b := by
  have e : bundle z u - bundle z v = bundle z (u - v) :=
    funext fun _ => encode_sub ..
  rw [e]
  exact small_pack (hu.sub hv) hz h

/-! ## Extracting output bounds -/

lemma weighted {f : V 4 → X} {s : ℝ}
    (hx : 0 < x z) (hz : x z < 2) (hf : ContDiffAt ℝ k f z)
    (h : bnorm k (fun y => (x z) ^ s • f y) z ≤ b) :
    bnorm k f z ≤ b * x z ^ (-s) := by
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos hx s),
    ← smul_norm hz hf (Real.rpow_nonneg hx.le s)]
  exact h

def output (z : V 4) (a : V 4 → Frm TAlg) (w : V 4 → Two LorAlg) (y : V 4) : Out :=
  (forgetP (a y), (x z) ^ (0.5 : ℝ) • a y, (x z) ^ (1.5 : ℝ) • w y)

lemma seed_output {a : V 4 → Frm TAlg} {w : V 4 → Two LorAlg}
    (hx : 0 < x z) (hz : x z < 2)
    (ha : ContDiffAt ℝ k a z) (hw : ContDiffAt ℝ k w z)
    (h : bnorm k (output z a w) z ≤ b) : Seed k a w z b := by
  have cd : ContDiffAt ℝ k (output z a w) z :=
    (forgetP.contDiff.comp_contDiffAt z ha).prodMk
      ((ha.const_smul _).prodMk (hw.const_smul _))
  rw [prod_norm hz cd, prod_norm hz cd.snd, max_le_iff, max_le_iff] at h
  exact ⟨weighted hx hz ha h.2.1, weighted hx hz hw h.2.2, h.1⟩

variable {p : V 4} {f g : Hist}

lemma decoded (hf : Start p u f z) (hg : Start p v g z) :
    decode ∘ pack z u - decode ∘ pack z v =ᶠ[𝓝 z]
      output z (f.errA - g.errA) (f.errW - g.errW) := by
  have he : f.model =ᶠ[𝓝 z] g.model := by
    have ht := (continuous_apply (0 : Fin 4)).continuousAt (x := z)
    filter_upwards [ht.eventually (hf.constant.trans hg.constant.symm)] with y hy
    rw [Hist.model, Hist.model, hy]
  filter_upwards [he, hf.data, hg.data] with y hm hu hv
  simp only [Pi.sub_apply, pack, Function.comp_apply, decode_encode, output, Hist.errA, Hist.errW,
    hm, hu, hv, sub_sub_sub_cancel_right, map_sub, smul_sub]
  rfl

lemma ninfty : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma seed_decoded (hf : Start p u f z) (hg : Start p v g z)
    (hx : 0 < x z) (hz : x z < 2)
    (h : jnorm k (decode ∘ bundle z u - decode ∘ bundle z v) 0 ≤ b) :
    Seed k (f.errA - g.errA) (f.errW - g.errW) z b := by
  apply seed_output hx hz ((hf.smooth_a.sub hg.smooth_a).of_le ninfty)
    ((hf.smooth_w.sub hg.smooth_w).of_le ninfty)
  exact (bnorm_congr (decoded hf hg)).symm.le.trans h

/-! ## Lipschitz comparison -/

abbrev Params := (V 4 × V 4) × ℝ × ℝ

def box : Set Params :=
  (Metric.closedBall 0 (1 / 1000) ×ˢ shell) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

lemma box_compact : IsCompact box :=
  ((isCompact_closedBall ..).prod compact_shell).prod (isCompact_Icc.prod isCompact_Icc)

def ref (P : Params) (q : BCoord) : Inp :=
  encode P.2.1 P.2.2 (Model.raw P.1.1 (recenter P.1.2 q))

lemma tight (hp : ‖p‖ ≤ 1 / 1000) : ‖p‖ < 1 / 100 :=
  hp.trans_lt (by norm_num)

lemma regular (P : Params) (h : P ∈ box) :
    ContDiffAt ℝ ∞ (Function.uncurry ref) (P, 0) ∧
    ContDiffAt ℝ ∞ decode (ref P 0) := by
  have hp : ‖P.1.1‖ < 1 / 100 := tight (by simpa using h.1.1)
  have hz := h.1.2.2
  constructor
  · have cre : ContDiffAt ℝ ∞ (fun y : Params × BCoord => recenter y.1.1.2 y.2) (P, 0) :=
      (contDiffAt_uncurry_recenter (range_lt hz)).comp
        (f := fun y => (y.1.1.2, y.2)) (P, 0) (contDiffAt_fst.fst.snd.prodMk contDiffAt_snd)
    refine encode_cd contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd ?_
    have hb : x (recenter P.1.2 0) ∈ Model.band := by rw [recenter_zero]; exact range_band hz
    exact (Model.contDiffAt_raw_joint hp hb).comp
      (f := fun y => (y.1.1.1, recenter y.1.1.2 y.2)) (P, 0) (contDiffAt_fst.fst.fst.prodMk cre)
  · rw [ref, recenter_zero]
    apply decode_cd
    exact Model.det_raw hp (range_band hz)

lemma param_mem (hz : z ∈ base) (hp : ‖p‖ ≤ 1 / 1000) :
    ((p, z), (x z) ^ (0.5 : ℝ), (x z) ^ (1.5 : ℝ)) ∈ box := by
  have wt {s : ℝ} (hs : 0 ≤ s) : (x z) ^ s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hz.2.1.le _, Real.rpow_le_one hz.2.1.le
      (hz.2.2.trans (by norm_num)) hs⟩
  exact ⟨⟨by simpa using hp, hz.1, hz.2.1.le, hz.2.2⟩, wt (by norm_num), wt (by norm_num)⟩

end Packet
open Packet

/-- Lipschitz passage from raw initial bounds to seeds in error variables. -/
theorem seed_from_small (k : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {p z : V 4}, ‖p‖ ≤ 1 / 1000 → z ∈ base →
    ∀ {d b : ℝ}, d ≤ δ →
    ∀ {u v : V 4 → Raw} {f g : Hist}, Start p u f z → Start p v g z →
      Small k (u - Model.raw p) d → Small k (v - Model.raw p) d →
      Small k (u - v) b →
      Seed k (f.errA - g.errA) (f.errW - g.errW) z (C * min b d) := by
  have le : (k : ℕ∞ω) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ninfty (k := k + 1))
  obtain ⟨C, δ, cp, dp, lip⟩ := jnorm_lip_near (k := k) (r := Packet.ref) (L := decode)
    box_compact (fun P h => (regular P h).1.of_le ninfty)
    (fun P h => (regular P h).2.of_le le)
  refine ⟨C, δ, cp, dp, ?_⟩
  intro p z hp hz d b hd u v f g hf hg hu hv h
  have hr : x z ∈ rangeX := ⟨hz.2.1.le, hz.2.2⟩
  have lt := range_lt hr
  have cf := hf.smooth.of_le (ninfty (k := k))
  have cg := hg.smooth.of_le (ninfty (k := k))
  have cm := (Model.contDiffAt_raw (tight hp) (range_band hr)).of_le (ninfty (k := k))
  apply seed_decoded hf hg hz.2.1 lt
  exact lip _ (param_mem hz hp) d b hd _ _ (bundle_cd lt cf) (bundle_cd lt cg)
    (bundle_sub cf cm hz hu) (bundle_sub cg cm hz hv) (bundle_sub cf cg hz h)

variable [Gauge.Ctrl]

public structure Initial {N r} (s : Pair N r) (L : ℝ) (z : V 4) : Prop where
  pair : Seed N (s.h.errA - s.g.errA) (s.h.errW - s.g.errW) z (L * min s.b r)
  second : Seed N s.g.errA s.g.errW z (L * r)

public theorem initial [Model.Solution] (N : ℕ) :
    ∃ L η : ℝ, 0 < η ∧
    ∀ {r : ℝ}, 0 < r → r ≤ 1 / 1000 → r ≤ η →
    ∀ s : Pair N r, ∀ z ∈ s.tube.dom s.T, z 0 = 0 → Initial s L z := by
  obtain ⟨L, η, _, ep, seed⟩ := seed_from_small N
  refine ⟨L, η, ep, ?_⟩
  intro r pos small tiny s z hz e
  have hp := s.hp.trans small
  have hb : z ∈ base := ⟨e, (dom_full s.fits hz).2⟩
  refine ⟨seed hp hb tiny (s.left.start z hz e) (s.right.start z hz e) s.hu s.hv s.hd, ?_⟩
  have h := seed hp hb tiny (s.right.start z hz e)
    ((station hp s.fits.good).start z hz e) s.hv (self_small pos) s.hv
  rwa [Hist.stationary_errA, Hist.stationary_errW, sub_zero, sub_zero, min_self] at h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
