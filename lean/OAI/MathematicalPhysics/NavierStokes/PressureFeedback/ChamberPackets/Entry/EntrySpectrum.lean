module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Tiles
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
import Mathlib.Analysis.Calculus.Taylor
import OAI.Analysis.Calculus.JetBounds.Mollify


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open VortexLayer Filter Set Function
open scoped FastNormed FastVector FastPacket ContDiff Topology RealInnerProductSpace Real

section

/-! ## Packet and probe accounting -/

variable {p : CostBounds} {c : Camera p} {l : Lens}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B K : ℝ}

/-- Static packet at entry, charged one cost (QC and carat). -/
abbrev LensPacket (c : Camera p) (N : ℕ) (g : World → E) (A : ℝ) :=
  Packet c 390 (caratW p) N (fun _ => g) A A

/-- Representing a sampled field, with accuracy relative to cost. -/
def Taken (c : Camera p) (f : R3 → E) (A : ℝ) : Prop :=
  ∃ g, LensPacket c p.M g A ∧ Lives g (c.C 160) ∧ Zoned g (c.W 100) ∧
    ∀ x, dist (f x) (g (x, 0)) ≤ A / p.x 1.18

/-! ### Carat

Above `p.N` the weight itself is at least exp(S^1.18). We'll discard
those input tones and charge them to the error.
-/

variable [p.Ready]

section
variable (p)

private lemma long (ha : 4 ≤ A) (n : ℕ) (hn : p.N ≤ n) :
    p.x 1.18 ≤ A ^ n := by
  apply p.x_le_pow _ (by spend [ha])
  norm_num; spend [show (p.N : ℝ) ≤ n from Nat.cast_le.mpr hn]

lemma carat_high (n : ℕ) (hn : p.N < n) : p.x 1.18 ≤ carat p n := by
  rw [carat, ite_eq_right (by omega)]
  exact le_max_of_le_left (long p (by spend []) n hn.le)

end

/-! ### Closure -/

lemma lens_smul [CompleteSpace E] {f : World → ℝ} {g : World → E} {m n N : ℕ}
    (hf : LensPacket c m f A) (hg : LensPacket c n g B)
    (hm : m + n ≤ N) (hn : N ≤ p.M) (hk : p.S ^ 501 * (A * B) ≤ K) :
    LensPacket c N (fun v => f v • g v) K :=
  ((hf.smul hg (carat_subrate _) (by omega) (by omega)).raise hm).weaken
    (carat_subrate _) (by spend [hf.nonneg, hg.nonneg, hk]) hk

lemma lens_price {N} {g : World → E} (h : LensPacket c N g A) (h' : A ≤ B) :
    LensPacket c N g B := h.weaken (carat_subrate _) h' h'

namespace Taken
variable {f g : R3 → E}

lemma small (h : ∀ x, ‖f x‖ ≤ A / p.x 1.18) : Taken c f A := by
  refine ⟨0, lens_price Packet.zero ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun x => by simpa using h x⟩
  simpa using (le_div_iff₀ (by spend [])).mp ((norm_nonneg _).trans (h 0))

lemma mono (hf : Taken c f A) (h : A ≤ B) : Taken c f B := by
  obtain ⟨w, pw, lw, zw, v⟩ := hf
  exact ⟨w, lens_price pw h, lw, zw, fun x => by spend [pw.nonneg, h, v x]⟩

variable [CompleteSpace E]

omit [p.Ready] in
lemma add (hf : Taken c f A) (hg : Taken c g B) :
    Taken c (fun x => f x + g x) (A + B) := by
  obtain ⟨w, pw, lw, zw, v⟩ := hf
  obtain ⟨y, py, ly, zy, h⟩ := hg
  refine ⟨_, pw.add py, lw.add ly, zw.add zy, fun x => ?_⟩
  rw [add_div]
  exact (dist_add_add_le ..).trans (add_le_add (v x) (h x))

lemma sum {ι : Type*} (s : Finset ι) (f : ι → R3 → E)
    (h : ∀ i ∈ s, Taken c (f i) A) :
    Taken c (fun x => ∑ i ∈ s, f i x) (s.card * A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact small fun _ => by simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [add_comm, add_mul, one_mul]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Taken

/-! ## Displaced oscillator -/

lemma Lens.Coated.size (h : l.Coated c) (x : R3) :
    ‖l.δ (x, 0)‖ ≤ (p.a 862)⁻¹ :=
  ((h.packet.ultra 0).eOn _ 0).norm_le (mem_strip_center p.V_pos x)

/-! ### Taylor series and accuracy -/

private lemma iter_cos (n : ℕ) :
    iteratedDeriv n Real.cos = fun t => Real.cos (t + n * (π / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((hasDerivAt_id' t).add_const _).cos.deriv]
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi_div_two, mul_one]

private lemma taylor_cos (n : ℕ) (t d : ℝ) :
    |Real.cos (t + d) -
      ∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℝ)⁻¹ * d ^ j) * Real.cos (t + j * (π / 2))| ≤
      |d| ^ (n + 1) := by
  by_cases h : t = t + d
  · have hd : d = 0 := by linarith
    subst d
    rw [Finset.sum_range_succ']
    simp
  obtain ⟨x, _, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := n) h Real.contDiff_cos.contDiffOn
  rw [taylor_within_apply, add_sub_cancel_left] at e
  simp_rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    Real.contDiff_cos.contDiffAt left_mem_uIcc, iter_cos, smul_eq_mul] at e
  rw [e, abs_div, abs_mul, abs_pow]
  spend [Real.abs_cos_le_one (x + (n + 1 : ℕ) * (π / 2)),
    show (1 : ℝ) ≤ (n + 1).factorial from Nat.one_le_cast.mpr (Nat.factorial_pos _),
    pow_nonneg (abs_nonneg d) (n + 1)]

namespace Tone

variable (q : Tone) (l : Lens) (c : Camera p)

/-- Sampled oscillation after horizontal displacement. -/
def shifted (α : ℝ) (x : R3) :=
  stamp l c q.a x * Real.cos (⟪q.ξ, hor (l.sample x)⟫ + α)

omit [p.Ready] in
lemma shifted_le (hc : c.Ok) (α x) : |q.shifted l c α x| ≤ 1 := by
  rw [shifted, abs_mul]
  exact ProductBound.le_one (stamp_bound hc ..) (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Expand the cosine in the displacement. For the Taylor coefficients,
which are still oscillatory, use the packet oscillator (putting in angular
frequencies; no change on the zero slice). -/
def term (α : ℝ) (j : ℕ) (v : World) : ℝ :=
  ((j.factorial : ℝ)⁻¹ * (q.freq (l.δ v)) ^ j) * q.osc l c (α + j * (π / 2)) v

def series (α : ℝ) (v : World) : ℝ :=
  ∑ j ∈ Finset.range (p.N + 1), q.term l c α j v

lemma series_lives (hc : c.Ok) (α) : Lives (q.series l c α) (c.C 160) := by
  intro x hx b
  exact Finset.sum_eq_zero fun _ _ => by rw [term, q.lives hc _ x (fun h => hx h.1), mul_zero]

variable {q l c}

lemma Tuned.series_zone (h : q.Tuned l c) (hc : c.Ok) (hd : l.Coated c) (α) :
    Zoned (q.series l c α) (c.W 100) := by
  intro x hx b b'
  unfold series term
  exact Finset.sum_congr rfl fun _ _ => by
    rw [hd.zone x hx b b', h.zone hc _ x hx b b']

lemma Tuned.series_close (h : q.Tuned l c) (hc : c.Ok) (hd : l.Coated c) (α x) :
    |q.shifted l c α x - q.series l c α (x, 0)| ≤ (p.x 1.18)⁻¹ := by
  let t := q.freq (l.origin x) + α
  let d := q.freq (l.δ (x, 0))
  have e : ⟪q.ξ, hor (l.sample x)⟫ + α = t + d := by
    rw [← freq_eq, Lens.sample, hor_put, ContinuousLinearMap.map_add]
    exact add_right_comm ..
  have e' (β) : θ l q.freq q.ang (α + β) (x, 0) = t + β := by simp [θ, t, add_assoc]
  simp_rw [shifted, e, series, term, osc, e', mul_left_comm _ (stamp l c q.a x)]
  rw [← Finset.mul_sum, ← mul_sub, abs_mul]
  have db : |d| ≤ (4 : ℝ)⁻¹ :=
    (q.freq.le_opNorm _).trans (by spend [h.size, hd.size x])
  apply (mul_le_of_le_one_left (abs_nonneg _) (stamp_bound hc ..)).trans
  apply (taylor_cos p.N t d).trans
  apply (pow_le_pow_left₀ (abs_nonneg _) db _).trans
  rw [inv_pow]
  exact inv_anti₀ (by spend []) (long p le_rfl _ (by omega))

/-! ### Series packet cost -/

lemma Tuned.osc_packet (h : q.Tuned l c) (hc : c.Ok) (hl : l.Frame c) (α) :
    LensPacket c q.m (q.osc l c α) (p.a 819 * carat p q.m) := by
  have hu := h.ultra hc hl α
  have hs := hu.smooth
  have cw := q.wave hs.continuous
  have hm := one_le_carat p q.m
  refine Packet.of_waveform (carat_subrate _) (by spend [hm]) le_rfl (.of_contDiff hs)
    (fun _ => q.cyclic _) (fun _ => cw)
    (fun _ z b => (hu.eOn z b).weaken ?_) (fun _ => hu.weaken (by spend [hm]))
  unfold caratW; spend [hm]

private lemma bandwidth (p : CostBounds) [p.Ready] :
    p.N * p.minor + p.N ≤ p.M := by
  have h : (p.minor : ℝ) < p.S ^ (0.001 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by spend [])
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  spend [h]

/-- Powers of the phase displacement. Small packet price of the
displacement is more than enough to pay multiplication at every step,
even including the angle weights. -/
private lemma power (h : q.Tuned l c) (hd : l.Coated c) (j : ℕ) (hj : j ≤ p.N) :
    LensPacket c (j * p.minor) (fun v => (q.freq (l.δ v)) ^ j) 1 := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact lens_price (Packet.const (carat_subrate _) 1) (by simp)
  | succ j ih =>
    simp only [pow_succ]
    have hm : (j + 1) * p.minor ≤ p.M :=
      (Nat.mul_le_mul_right _ hj).trans ((Nat.le_add_right ..).trans (bandwidth p))
    exact lens_smul (ih (by omega)) (hd.packet.map q.freq) (by rw [Nat.succ_mul]) hm
      (by spend [h.size])

lemma Tuned.series_packet (h : q.Tuned l c) (hc : c.Ok) (hl : l.Frame c)
    (hd : l.Coated c) (hm : q.m ≤ p.N) (α) :
    LensPacket c p.M (q.series l c α) (p.a 821 * carat p q.m) := by
  have u (j) (hj : j ∈ Finset.range (p.N + 1)) :
      LensPacket c p.M (q.term l c α j) (p.a 820 * carat p q.m) := by
    have le : j ≤ p.N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have os := h.osc_packet hc hl (α + j * (π / 2))
    have fac : (1 : ℝ) ≤ j.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    exact lens_smul ((power h hd j le).const_smul (carat_subrate _) (j.factorial : ℝ)⁻¹) os
      ((Nat.add_le_add (Nat.mul_le_mul_right _ le) hm).trans (bandwidth p)) le_rfl
      (by spend [fac, one_le_carat p q.m])
  apply lens_price (Packet.sum_apply (f := fun j _ => q.term l c α j) u)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  spend [one_le_carat p q.m]

end Tone

/-! ### Vertical modulation -/

variable [CompleteSpace E]

/-- One displaced tone with coefficient. Tuning needed only at
retained modes (purely physical comparison at higher modes). -/
lemma Tone.take {q : Tone} (hc : c.Ok) (hl : l.Frame c) (hd : l.Coated c)
    (h : q.m ≤ p.N → q.Tuned l c)
    {f : ℝ → E} (ha : 0 < A)
    (hf : JetBoundOn 400 1 p.V⁻¹ f univ (A / carat p q.m))
    (α) :
    Taken c (fun x => q.shifted l c α x • f (x 2)) (p.a 830 * A) := by
  rcases lt_or_ge p.N q.m with hm | hm
  · refine Taken.small fun x => ?_
    rw [norm_smul]
    spend [ha, carat_high p _ hm, (hf.everywhere (x 2)).norm_le, q.shifted_le l c hc α x]
  -- Smooth the vertical profile with negligible cost. It contributes
  -- a blank packet: no probe weight, just the inverse-caratted price.
  replace h := h hm
  have h1 := one_le_carat p q.m
  obtain ⟨δ, hδ, herr⟩ := (eventually_mem_nhdsWithin.and
    (hf.eventually_mollify_error (k := 399) (by spend [])
      (show 0 < A / p.x 1.18 by spend [ha]))).exists
  let g := mollify δ f
  have close x : dist (g x) (f x) ≤ A / p.x 1.18 := by
    rw [dist_eq_norm]; exact (herr.everywhere x).norm_le
  have sg : ContDiff ℝ ∞ g := by
    have := secondCountableTopologyEither_of_left ℝ E
    exact contDiff_mollify hδ hf.contDiff.continuous.locallyIntegrable
  have hg : JetBoundOn 400 1 p.V⁻¹ g univ (A / carat p q.m) := hf.mollify_univ hδ
  have pk : LensPacket c 0 (fun v => g (v.1 2)) (392 * (A / carat p q.m)) := by
    apply Packet.static_blank (f := fun x => g (x 2)) (carat_subrate _)
    refine ultra_pixels (by spend [h1, ha]) isClosed_univ (fun _ h => (h trivial).elim)
      fun x _ z _ => pixel_vertical _ sg ?_
    exact (hg.everywhere _).precomp (coor 2) (by spend [coor_norm (2 : Fin 3)])
  refine ⟨_, lens_smul (h.series_packet hc hl hd hm α) pk le_rfl le_rfl (by spend [ha, h1]),
    (q.series_lives l c hc α).smul _, (h.series_zone hc hd α).smul (fun _ _ _ _ => rfl),
    fun x => ?_⟩
  apply (dist_triangle _ (q.shifted l c α x • g (x 2)) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, norm_smul,
    ← dist_eq_norm, dist_comm]
  spend [q.shifted_le l c hc α x, h.series_close hc hd α x, close (x 2),
    (hg.everywhere (x 2)).norm_le, h1, ha]

end

/-! ## Sampling -/

open LayerGeneration

/-- Shared compatibility facts of the two banks at an ordinary scale. -/
structure Color (p : ChamberPackets.CostBounds) (b : LayerGeneration.TierBudgets) : Prop where
  V : b.V = p.V
  κ : b.κ = p.κ
  Λ : b.Λ = p.G
  Rf : b.Rf = p.a 870
  reg : b.reg = p.a 880
  geom : b.geom = p.low 211
  Rs : b.Rs = p.small 920
  loose : b.loose = p.big 928
  err : b.err ≤ (p.x 1.19)⁻¹

variable {p : ChamberPackets.CostBounds} [p.Ready] {b : LayerGeneration.TierBudgets} {P : Plan}
  {Λ : Carriers} {k : ℕ}
  {c : Camera p} {l : Lens}

/-- Setting for the single sampling operation. -/
structure Sampling (c : Camera p) (b : LayerGeneration.TierBudgets) (P : Plan)
    (Λ : Carriers) (k : ℕ) (l : Lens) : Prop where
  color : Color p b
  plan : P.OK b
  high : 500 ≤ k
  cam : c.Ok
  frame : l.Frame c
  coat : l.Coated c
  aim : l.Aimed c b P Λ
  sample : MapsTo l.sample (c.C 200) P.core

namespace Sampling

variable (H : Sampling c b P Λ k l)
include H

/-! ### Tuning criterion -/

private lemma angle {q : Tone} {r : ℝ} (hr : r ∈ Λ.sums b.rows)
    (hn : q.n = l.modes r) (hm : q.m ≤ p.N) (i) :
    |q.ang (Pi.single i (p.ra i))| ≤ (p.a 700.03)⁻¹ := by
  rw [q.ang_single, abs_mul, abs_mul _ (p.ra _), abs_of_pos (p.ra_pos i)]
  have hp : |2 * π| ≤ 8 := by spend [Real.pi_pos, Real.pi_le_four]
  by_cases hi : i = probe
  · subst i
    have h : |(q.n probe : ℝ)| ≤ p.N := by
      simpa [Tone.m] using (Nat.cast_le (α := ℝ)).mpr hm
    spend [hp, h]
  rw [hn]
  spend [hp, H.aim.earlier r hr i hi]

private lemma lane {q : Tone} {r : ℝ} (hr : r ∈ Λ.sums b.rows)
    (hn : q.n = l.modes r)
    (hq : cylinder q.a ⊆ P.B → r = 0)
    {x} (hx : x ∈ c.C 200) (ha : dist (l.origin x) q.a ≤ 1 / 4) :
    (x ∉ c.W 100 → q.ang = 0) ∧
    ∀ z, x ∈ strip p z → ∀ j : Fin 2,
      |r * l.L (x 2) (unitVec j) 0 -
        q.ang (c.phase (c.lane z) (unitVec j.castSucc))| ≤ p.κ ^ (0.992 : ℝ) := by
  rcases H.aim.lane _ hx with hs | ⟨hw, hs⟩
  · have e := hq fun y hy => hs ((dist_triangle _ q.a _).trans
      ((add_le_add hy ((dist_comm ..).trans_le ha)).trans (by norm_num)))
    subst r
    have hz : q.ang = 0 := by
      ext b
      simp [Tone.ang_eq, hn, H.aim.zero]
    refine ⟨fun _ => hz, fun _ _ _ => ?_⟩
    rw [hz, zero_apply]; spend []
  · refine ⟨fun h => (h hw).elim, fun z hz j => ?_⟩
    have he := H.cam.lane (H.cam.W.mono (by norm_num) hw)
      (z := z) (by rw [abs_sub_comm]; exact le_trans hz (by spend []))
    rw [he, q.ang_eq, hn]
    exact hs r hr j

/-- Verification of tuning for one tone under ledger hypotheses.
Horizontal directions use alignment plus detuning, with the quiet rule
on footprints in quiet cylinders. Pure angle directions need the
probe-mode cap `hm`. -/
lemma tune {q : Tone} {r : ℝ} (hr : r ∈ Λ.sums b.rows)
    (hn : q.n = l.modes r)
    (hq : cylinder q.a ⊆ P.B → r = 0)
    (hd : ‖q.ξ - !₂[r, 0]‖ ≤ b.κ ^ (0.990 : ℝ))
    (hm : q.m ≤ p.N) : q.Tuned l c := by
  have e : !₂[r, 0] = r • (unitVec 0 : R2) := by ext i; fin_cases i <;> simp
  rw [H.color.κ, e] at hd
  constructor
  · rw [Tone.freq, innerSL_apply_norm]
    apply (norm_le_norm_sub_add _ (r • unitVec 0)).trans
    rw [norm_smul, norm_unitVec]
    spend [hd, H.aim.freq _ hr]
  rintro x ⟨hx, ha⟩
  replace hx : x ∈ c.C 200 := H.cam.C.mono (by norm_num) hx
  obtain ⟨h0, he⟩ := H.lane hr hn hq hx ha
  refine ⟨h0, fun z hz j => ?_⟩
  cases j with
  | inr i =>
    rw [Camera.gen, slope]
    simpa only [ContinuousLinearMap.map_zero, zero_add] using H.angle hr hn hm i
  | inl j =>
    have vh : hor (unitVec j.castSucc) = unitVec j := by
      ext i; fin_cases i <;> fin_cases j <;> rfl
    simp only [Camera.gen, slope, ← Camera.phaseL_apply, ContinuousLinearMap.map_neg,
      ContinuousLinearMap.map_smul, vh, smul_eq_mul]
    rw [Camera.phaseL_apply, ← sub_eq_add_neg, ← mul_sub]
    let v := l.L (x 2) (unitVec j)
    have d : |q.freq v - r * v 0| ≤ p.κ ^ (0.992 : ℝ) := by
      have e : q.freq v - r * v 0 = ⟪q.ξ - r • unitVec 0, v⟫ := by
        rw [inner_sub_left, real_inner_smul_left, Tone.freq_eq, ← dot_eq_inner (unitVec _) _,
          dot_unitVec_left]
      have hv : ‖v‖ ≤ p.κ ^ (0.001 : ℝ) :=
        ((l.L _).le_opNorm _).trans (by simpa using H.frame.lip x hx)
      rw [e]
      exact (abs_real_inner_le_norm ..).trans (by spend [hd, hv])
    rw [abs_mul]
    spend [show _ ≤ _ from (abs_sub_le _ (r * v 0) _).trans (add_le_add d (he z hz j))]

/-! ### Pricing on the cylinder -/

private lemma depth_scale :
    p.V⁻¹ ≤ p.a 871 * P.d b := by
  unfold Plan.d
  have ht := H.plan.timeline
  have h := H.plan.depth.one _ (right_mem_Icc.mpr (ht.2.1.trans ht.2.2.1))
  spend [H.color.V, H.color.Rf, H.color.geom, h, H.plan.at_f.1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A K B : ℝ}

/-- One ledger wave (coefficient is a cosine/quadrature pair).
Change vertical units on the coefficient once; then price is governed
by how well the cost prefactor `K` and input probe weight `A^m`
trade off against the carat weight (`gain`). -/
private lemma pair {ξ : R2} {r : ℝ} {a : R2}
    (hr : r ∈ Λ.sums b.rows)
    (hq : cylinder a ⊆ P.B → r = 0)
    (hd : ‖ξ - !₂[r, 0]‖ ≤ b.κ ^ (0.990 : ℝ))
    (hb : 1 ≤ B) (gain : ∀ m, K / A ^ m ≤ B / carat p m)
    {f : ℝ → E × E}
    (hf : JetBoundOn k 1 (P.d b) f univ (K / A ^ (Λ.probe r).natAbs / (1 + ‖ξ‖) ^ k)) :
    Taken c (fun x => stamp l c a x •
      (Real.cos ⟪ξ, hor (l.sample x)⟫ • (f (l.sample x 2)).1 +
      Real.cos (⟪ξ, hor (l.sample x)⟫ + π / 2) • (f (l.sample x 2)).2)) (p.a 873 * B) := by
  let q : Tone := ⟨a, ξ, l.modes r⟩
  have ht := H.tune (q := q) hr rfl hq hd
  have em : q.m = (Λ.probe r).natAbs := H.aim.probe_ok r hr
  rw [← em] at hf
  have hf' : JetBoundOn 400 1 (P.d b) f univ (B / carat p q.m) := by
    refine (hf.order ((by decide : 400 ≤ 500).trans H.high)).weaken
      ((div_le_iff₀ (by positivity)).mpr ((gain _).trans ?_))
    exact le_mul_of_one_le_right (by spend [hb, one_le_carat p q.m])
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hj : JetBoundOn 400 1 p.V⁻¹ (fun z => f (l.off + z)) univ
      (p.a 872 * B / carat p q.m) :=
    ((((hf'.shift _).scale (by spend [])).shrink H.depth_scale).weaken
      (by spend [hb, one_le_carat p q.m]))
  have ht₁ := Tone.take H.cam H.frame H.coat ht (by spend [hb]) hj.fst 0
  have ht₂ := Tone.take H.cam H.frame H.coat ht (by spend [hb]) hj.snd (π / 2)
  have e (x) : l.sample x 2 = l.off + x 2 := by rw [Lens.sample, put_2, add_comm]
  simpa only [Tone.shifted, q, add_zero, smul_add, mul_smul, e] using
    (ht₁.add ht₂).mono (B := p.a 873 * B) (by spend [hb])

omit [CompleteSpace E] in
/-- Exponential remainder on the cylinder. Here we use support of
the stamp to justify sampling, on both the ledger core and the tile. -/
private lemma cylinder_error {f : R3 → E} (a : R2)
    (hf : DJetOn k (P.d b) f (P.core ∩ cylinder a) b.err) :
    Taken c (fun x => stamp l c a x • f (l.sample x)) 1 := by
  refine Taken.small fun x => ?_
  by_cases h : stamp l c a x = 0
  · rw [h, zero_smul]; spend []
  obtain ⟨hx, ht⟩ := stamp_active H.cam h
  replace hx : x ∈ c.C 200 := H.cam.C.mono (by norm_num) hx
  have ha : l.sample x ∈ cylinder a := by
    apply (dist_triangle _ (l.origin x) _).trans
    rw [Lens.sample, hor_put, dist_eq_norm, add_sub_cancel_left]
    exact (add_le_add ((H.coat.size x).trans (show _ ≤ 1 / 4 by spend []))
      ht).trans (by norm_num)
  rw [norm_smul]
  spend [(hf _ ⟨H.sample hx, ha⟩).norm_le.trans H.color.err,
    stamp_bound (l := l) H.cam a x]

private lemma localized {f : R3 → E} (a : R2) (hb : 1 ≤ B)
    (gain : ∀ m, K / A ^ m ≤ B / carat p m)
    (hf : Bands b P Λ k A K f) :
    Taken c (fun x => stamp l c a x • f (l.sample x))
      (p.a 874 * B) := by
  obtain ⟨s, w, v, hn, hf, hq, _, hw, he⟩ := hf a
  have h := Taken.sum s _ fun i hi =>
    H.pair (hf i hi).1 (fun hy => hq hy i hi) (hf i hi).2 hb gain (hw i hi)
  simp_rw [← Finset.smul_sum] at h
  have t := ((H.cylinder_error a he).add h).mono (B := p.a 874 * B)
    (by spend [hb, hn, H.color.Rf])
  simpa only [Pi.sub_apply, WaveTable.synth, ← smul_add, sub_add_cancel] using t

private lemma sample_band {f : R3 → E} (hb : 1 ≤ B)
    (gain : ∀ m, K / A ^ m ≤ B / carat p m)
    (hf : Bands b P Λ k A K f) :
    Taken c (fun x => c.C.cut 155 x • f (l.sample x)) (p.a 875 * B) := by
  obtain ⟨ι, _, a, hn, hs⟩ := stamp_partition H.cam H.frame
  have t := (Taken.sum Finset.univ _ fun i _ => H.localized (a i) hb gain hf).mono
    (B := p.a 875 * B) (by rw [Finset.card_univ]; spend [hb, hn])
  simpa only [← Finset.sum_smul, hs] using t

/-- Sample a sharp line; price `p.a 880.01`. -/
lemma sharp {f : R3 → E} (hf : LayerGeneration.Sharp b P Λ k f) :
    Taken c (fun x => c.C.cut 155 x • f (l.sample x)) (p.a 880.01) := by
  apply (H.sample_band (B := b.reg) (by spend [H.color.reg]) _ hf).mono
    (by spend [H.color.reg])
  intro m
  rw [H.color.Λ]
  spend [one_le_carat p m, carat_sharp p m, H.color.reg]

/-- Sample a basic line; use more generous price,
absorbing a carat upgrade on probe mode 1. -/
lemma basic {f : R3 → E} (hf : BasicBand b P Λ k f) :
    Taken c (fun x => c.C.cut 155 x • f (P.T.F P.f (l.sample x))) (p.big 928.01) := by
  apply (H.sample_band (B := p.G * b.loose) (by spend [H.color.loose]) _ hf.spectrum).mono
    (by spend [H.color.loose])
  intro m
  rw [H.color.Λ]
  spend [one_le_carat p m, carat_basic p m, H.color.loose, carat_base_one p m]

end Sampling
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
