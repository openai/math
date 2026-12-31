module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BoreAverage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation

/-!
# Pair slips and their estimates through the first averaging

Paper II A11. With `Scene` data apply the two-corrector estimate. We need
the structure of the resulting slip, distinguishing the K and D bands.

* Pair formulas. Also applies to the second averaging.
* `Scene.studio`; `first_price` offers the hypotheses of `discrepancy_bound`.
* D-slip: replacing by the two plate film modes.
* K-slip: transverse savings, via a skew-divergence trick on stationary
  brackets.
-/

open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

variable {p : BX}

/-! ## Pair formulas -/

section Pairs

variable {r M N : ℝ} {v w : Mode}

/-- One ordered pair's slip (at resonance). -/
def kick (ω : 𝓡) (v w : Mode) (p : BX) :=
  -re (μ ω • diff v p (w p))

open Classical in
/-- Only stationary kicks contribute. -/
def echoPair (ω η : 𝓡) (v w : Mode) : Flow :=
  if ω + η = 0 then kick ω v w else fun _ => 0

def slipSum {ι : Type} (s : Finset ι) (ω : ι → 𝓡) (v : ι → Mode) (p : BX) :=
  ∑ i ∈ s, ∑ j ∈ s, echoPair (ω i) (ω j) (v i) (v j) p

theorem dx_prim (hv : RegularAt v p) (ω : 𝓡) (k) :
    dx k (prim ω v) p = μ ω • dx k v p := by
  have h := (Asymptotic.CDAt.b_mul (HasRegularDerivAlongAt.const (μ ω))
    (hv.cdat (0, asymptoticUnitVec k))).eqn
  rw [zero_smul, zero_add] at h
  exact h

theorem diff_prim (hv : RegularAt v p) (ω : 𝓡) (h) :
    diff (prim ω v) p h = μ ω • diff v p h := by
  simp only [diff_eq, dx_prim hv, Finset.smul_sum, smul_comm _ (μ ω)]

variable {ι : Type}

theorem Studio.Sound.slip_sum {s : Studio ι} {S : Set BX} (hs : s.Sound S) (hp : p ∈ S) :
    s.slip p = slipSum s.modes s.ω s.v p := by
  rw [hs.slip_eq, slipSum]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  unfold stationary echoPair
  split
  · unfold Studio.pair Studio.χ kick
    rw [diff_prim ((hs.reg_v i hi).regAt (hs.isOpen.mem_nhds hp))]
  · simp

theorem echoPair_off {ω η : 𝓡} (h : ω + η ≠ 0) (p : BX) :
    echoPair ω η v w p = 0 := by rw [echoPair, ite_eq_right h]

theorem jet_kick (hv : JetBound (box r) v p M) (hw : JetBound (box r) w p N) (hr : 0 < r)
    (ω) : JetBound (box r) (kick ω v w) p (‖μ ω‖ * (N * (M * r))) := by
  unfold kick
  simp only [diff_eq]
  refine (Asymptotic.CJet.b_re (Asymptotic.CJet.b_mul (JetBound.const _) (JetBound.sum ?_ ?_))).neg
  · exact mul_nonneg hw.nonneg (mul_nonneg hv.nonneg hr.le)
  · exact fun i _ => Asymptotic.CJet.b_mul (hw.apply i) (Asymptotic.CJet.box_dx hv hr i)

theorem kick_sub {v' w' : Mode} (hv : RegularAt v p) (hv' : RegularAt v' p) (ω) :
    kick ω v w p - kick ω v' w' p =
      kick ω (fun q => v q - v' q) w p + kick ω v' (fun q => w q - w' q) p := by
  simp only [kick, diff_eq, dx, hv.cdr.dirDerivWithin_sub hv'.cdr]
  simp only [Pi.sub_apply, sub_smul, smul_sub, Finset.sum_sub_distrib, map_sub]
  abel

/-- Lipschitz estimate for the echo of one pair. -/
theorem echoPair_error {v' w' : Mode}
    (hv : JetBound (box r) v p M)
    (hw : JetBound (box r) w p M)
    (hv' : JetBound (box r) (fun q => v q - v' q) p N)
    (hw' : JetBound (box r) (fun q => w q - w' q) p N)
    (hr : 0 < r) (he : N ≤ M) (ω η) :
    JetBound (box r) (fun q => echoPair ω η v w q - echoPair ω η v' w' q)
      p (‖μ ω‖ * (M * (N * r))) := by
  have h : JetBound (box r) v' p M :=
    Asymptotic.CJet.b_eq (hv.sub_same (hv'.mono he)) fun _ => (sub_sub_cancel ..).symm
  unfold echoPair
  split
  · refine ((jet_kick hv' hw hr ω).add_same
      ((jet_kick h hw' hr ω).mono (by rw [mul_left_comm N]))).congr ?_
    filter_upwards [hv.reg.eventually, h.reg.eventually] with q h1 h2
    exact kick_sub h1 h2 ω
  · simp only [sub_self]
    exact .zero (by trop [hr, hv.nonneg, hv'.nonneg])

/-! ### Splitting -/

theorem slipSum_union [DecidableEq ι] {s t : Finset ι} {ω : ι → 𝓡}
    (h : Disjoint s t) (hoff : ∀ i ∈ s, ∀ j ∈ t, ω i + ω j ≠ 0)
    (v : ι → Mode) (p : BX) :
    slipSum (s ∪ t) ω v p = slipSum s ω v p + slipSum t ω v p := by
  simp only [slipSum, Finset.sum_union h]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact add_eq_left.mpr (Finset.sum_eq_zero fun j hj => echoPair_off (hoff i hi j hj) p)
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact add_eq_right.mpr (Finset.sum_eq_zero fun j hj =>
      echoPair_off ((add_comm ..).trans_ne (hoff j hj i hi)) p)

/-! ### Conjugate pair -/

def conj (v : Mode) (p : BX) := star (v p)

theorem diff_conj (hv : RegularAt v p) (h : CV) :
    diff (conj v) p (star h) = star (diff v p h) := by
  unfold conj
  simp only [diff_eq, dx, (Asymptotic.CDAt.b_star (hv.cdat _)).eqn, star_sum]
  simp only [star_smul]
  rfl

theorem kick_conj (hv : RegularAt v p) (ω : 𝓡) :
    kick (-ω) (conj v) v p = kick ω v (conj v) p := by
  unfold kick
  have hμ : μ (-ω) = star (μ ω) := by simp [μ, div_neg, neg_div]
  rw [hμ, show v p = star (conj v p) by simp [conj], diff_conj hv,
    ← star_smul, re_star]

theorem slipSum_subset {s t : Finset ι} (h : s ⊆ t) {v : ι → Mode}
    (hv : ∀ i ∈ t, i ∉ s → v i = fun _ => 0) (ω : ι → 𝓡) (p) :
    slipSum s ω v p = slipSum t ω v p := by
  unfold slipSum
  symm
  rw [← Finset.sum_subset h]
  · refine Finset.sum_congr rfl fun i _ => Eq.symm (Finset.sum_subset h ?_)
    intro j hj hjs
    unfold echoPair; split
    · simp [hv j hj hjs, kick, diff_eq]
    · rfl
  · intro i hi his
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold echoPair; split
    · rw [hv i hi his]
      simp [kick, diff_eq, dx, dirDerivWithin_const]
    · rfl

/-- Net slip from one mode and its conjugate. -/
theorem slipSum_two {s : Finset ι} {ω : ι → 𝓡} {v : ι → Mode}
    {i j} (hi : i ∈ s) (hj : j ∈ s) (hω : ω j = -ω i) (hne : ω i ≠ 0)
    (hc : i ≠ j → v j = conj (v i))
    (hz : ∀ k ∈ s, k ≠ i → k ≠ j → v k = fun _ => 0)
    (hv : RegularAt (v i) p) :
    slipSum s ω v p = (2 : 𝓡) • kick (ω i) (v i) (conj (v i)) p := by
  classical
  have hs : ({i, j} : Finset ι) ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hd : ω i + ω i ≠ 0 := by rwa [← two_mul, mul_ne_zero_iff, and_iff_right two_ne_zero]
  have hij : i ≠ j := fun hij => hd (by nth_rw 2 [hij]; rw [hω]; simp)
  have hd' : -ω i + -ω i ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.mpr hd
  specialize hc hij
  rw [← slipSum_subset hs]
  · simp [slipSum, hij, hω, echoPair, hd, hd', hc, kick_conj hv, two_smul]
  · intro k hk h
    simp at h
    exact hz k hk h.1 h.2

/-! ### Amplitude correction for conjugate modes -/

def tinted (c : BX → 𝓡) (v : AsymptoticVector3 → CV) (p : BX) := c p • v p.2

def streak (c : BX → 𝓡) (v : AsymptoticVector3 → CV) (p : BX) : CV :=
  c p • ∑ j, star (v p.2) j • (dx j c p • v p.2)

/-- Correction due to spatial dependence of the amplitude. -/
def border (ω : 𝓡) (c : BX → 𝓡) (v : AsymptoticVector3 → CV) (p : BX) :=
  -(2 : 𝓡) • re (μ ω • streak c v p)

section Tinted
variable {c : BX → 𝓡} {v : AsymptoticVector3 → CV}

private theorem diff_tint (hc : RegularAt c p) (hv : RegularAt v p.2) :
    diff (tinted c v) p (conj (tinted c v) p) =
      (c p ^ 2) • der v p.2 (star (v p.2)) + streak c v p := by
  have hd (j) : dx j (tinted c v) p =
      dx j c p • v p.2 + c p • dirDerivWithin univ (asymptoticUnitVec j) v p.2 := by
    exact ((hc.cdat (0, asymptoticUnitVec j)).smul (HasRegularDerivAlongAt.id.snd.after v hv)).eqn
  rw [diff_eq, der, streak, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd, conj, tinted, star_smul, star_trivial, Pi.smul_apply,
      smul_assoc, smul_add, smul_add, smul_comm _ (c p), ← mul_smul, sq, add_comm]

/-- Exact drift and modulation correction. -/
theorem kick_tint (hc : RegularAt c p) (hv : RegularAt v p.2) (ω) :
    (2 : 𝓡) • kick ω (tinted c v) (conj (tinted c v)) p =
      (c p ^ 2 / ω) • Cap.drift v p.2 + border ω c v p := by
  let d := der v p.2 (star (v p.2))
  have e : Cap.drift v p.2 = (2 : 𝓡) • re ((-cI) • d) := rfl
  have he : μ ω • d = ω⁻¹ • cI • d := by
    rw [← algebraMap_smul 𝓒 ω⁻¹, ← mul_smul, map_inv₀, mul_comm, μ, div_eq_mul_inv]
  rw [kick, diff_tint hc hv, smul_add, map_add, smul_neg, ← neg_smul, smul_add,
      smul_comm _ (c p ^ 2), he, map_smul, map_smul, e, neg_smul cI, map_neg]
  congr 1
  rw [div_eq_mul_inv, smul_neg, smul_neg, neg_smul, mul_smul, smul_comm _ (c p ^ 2),
      smul_comm _ ω⁻¹]

theorem border_zero (h : ∀ j, dx j c p = 0) (ω) :
    border ω c v p = 0 := by simp [border, streak, h]

theorem border_jet {P : Set BX} {G : ℝ} (hc : JetBound P c p M)
    (hv : JetBound P (fun q => v q.2) p N) (hg : ∀ j, JetBound P (dx j c) p G) (ω) :
    JetBound P (border ω c v) p (‖μ ω‖ * M * G * N ^ 2) := by
  have h : JetBound P (streak c v) p (M * (N * (G * N))) := by
    unfold streak
    exact hc.smul (.sum (by trop [hv.nonneg, (hg 0).nonneg]) fun j _ =>
      Asymptotic.CJet.b_mul ((Asymptotic.CJet.b_star hv).apply j) ((hg j).smul hv))
  unfold border
  jets [h]
  trop [hc.nonneg, hv.nonneg, (hg 0).nonneg]

end Tinted

end Pairs

/-! ## Scene -/

variable {x : AsymptoticVector3} {i j : Label}

abbrev firstA := Real.exp 0.571
abbrev firstB := Real.exp (-0.429)

open Classical in
/-- Spatial derivative rate through the first averaging; costs K only in the wall zone. -/
def firstR (x : AsymptoticVector3) := if wall x then ‖K‖ else dRate

@[scoped trop_rule]
theorem firstR_bounds (x : AsymptoticVector3) :
    Trop.Trigger (firstR x) (dRate ≤ firstR x ∧ firstR x ≤ ‖K‖) := by
  unfold Trop.Trigger firstR
  split <;> constructor <;> trop

theorem firstR_shift (hx : x ∈ bore) {v} (hv : ‖v‖ ≤ firstB) :
    firstR (x + v) = firstR x := by
  unfold firstR
  classical
  exact if_congr (wall_shift hx (by trop [hv])) rfl rfl

/-! ### Carrier facts -/

theorem freq_add (i j) : freq (i + j) = freq i + freq j := by simp [freq, mul_add]

theorem freq_zero : freq i = 0 ↔ Label.low i := by
  simp [freq, (cpowN_pos Ex.T).ne']

theorem freq_K (hi : Label.isK i) : ‖freq i‖ = ‖emissionTimescale‖ * ‖K‖ := by
  rw [freq, norm_mul, hi.norm_ω]

theorem freq_D (hi : Label.isD i) : ‖freq i‖ = ‖emissionTimescale‖ * ‖kd‖ := by
  rw [freq, norm_mul, hi.norm_ω]

theorem μ_freq (i) : ‖μ (freq i)‖ ≤ ‖emissionTimescale‖⁻¹ := by
  by_cases h : Label.low i
  · rw [freq_zero.mpr h, norm_μ, norm_zero, inv_zero]
    trop
  · unfold freq
    trop [Label.le_norm_ω h]

theorem kShift_le (i) : ‖kShift i‖ ≤ ‖K‖ := by
  have he : Label.k i = kShift i + fixed (Label.h i) := rfl
  have h := Label.norm_k_le i
  rw [he] at h
  trop [h]

theorem kShift_lock (hf : freq i + freq j = 0) : kShift i + kShift j = 0 := by
  rw [← freq_add, freq_zero, Label.low] at hf
  unfold kShift
  rw [← map_add, ← map_add, hf, map_zero]

/-! ### Demodulating K modes -/

def bare (i) (v : Mode) := demod (freq i) 0 v

theorem bare_eq (i) (v : Mode) : bare i v = play (-freq i) v :=
  funext fun _ => by simp [bare, demod, play]

theorem play_bare (i) (v : Mode) (p) : play (freq i) (bare i v) p = v p := by
  simp [play, bare, demod, ← mul_smul, ← wave_add]

theorem wave_k (i) :
    JetBound (box ‖K‖) (fun q => wave (kShift i * q.2 2)) p 1 := by
  have h := pane_coord (p := p) (τ := je (-100)) (r := ‖K‖) (norm_nonneg _) 2
  refine JetBound.comp (f := fun q : BX => kShift i • q.2 2) (cjet_wave _)
    (h.const_smul (kShift i) ?_)
  intro v hv
  simp only [mem_ofPred_eq] at hv ⊢
  trop [hv, kShift_le i]

theorem KBand.bare_jet {v} (hv : KBand i v) (hp : p ∈ near) :
    JetBound (box (firstR p.2)) (bare i v) p (‖emissionTimescale * A‖ * kGain p.2) := by
  unfold firstR
  split
  · refine Asymptotic.CJet.b_eq
      ((Asymptotic.CJet.b_mul (wave_k i) ((hv.size hp).mono_set k_box)).mono (one_mul _).le) ?_
    intro q
    unfold bare demod
    rw [← mul_smul, ← wave_add]
    congr 2
    ring
  · rename_i ho
    refine (JetBound.zero (by trop)).congr ?_
    filter_upwards [op_near.mem_nhds hp, op_nonwall.mem_nhds ho] with q hq hq'
    have h := (hv.size hq).norm
    rw [gain_out hq', mul_zero, norm_le_zero_iff] at h
    unfold demod at h
    rw [smul_eq_zero, or_iff_right (wave_ne_zero _)] at h
    simp [bare, demod, h]

/-! ### Setting up the studio -/

variable {quiet : Set 𝓡} {back : Flow} {film : Mode} {V : Flow}

namespace Scene

variable (c : Scene quiet back film V)

def studio : Studio Label where
  modes := c.modes
  ω := freq
  base := c.base
  v i := bare i (c.v i)

theorem studio_high (p) : c.studio.high p = ∑ i ∈ c.modes, c.v i p := by
  simp [Studio.high, studio, play_bare]

theorem studio_old : c.studio.old = projection c.modes c.v c.base := by
  funext p
  rw [Studio.old, studio_high]
  rfl

theorem sound : c.studio.Sound near where
  isOpen := op_near
  ne i hi := freq_zero.not.mpr (c.high i hi)
  reg_base := c.reg_base
  reg_v i hi := by
    change RegularOn (bare _ _) _
    rw [bare_eq]
    exact Asymptotic.RegOn.b_play (c.reg_v i hi) _
  real p hp := by rw [studio_high]; exact c.real hp

theorem cases_band (hi : i ∈ c.modes) : Label.isK i ∨ Label.isD i := by
  simpa only [or_iff_left (c.high i hi)] using Label.cases i

private theorem box_inc (x : AsymptoticVector3) : box (firstR x) ⊆ box dRate :=
  box_sub (by trop) (by trop)

private theorem pulse_jet (hp : p ∈ near) (hi : i ∈ c.modes) :
    JetBound (box (firstR p.2)) (c.studio.v i) p firstA ∧
    ∀ j, JetBound (box (firstR p.2)) (dx j (c.studio.χ i)) p firstB := by
  rcases c.cases_band hi with hk | hd
  · have hv := (c.k i hi hk).bare_jet hp
    exact ⟨hv.mono (by trop), fun j =>
      (Asymptotic.CJet.box_dx (Asymptotic.CJet.b_prim hv (freq i))
        (by trop) j).mono (by trop [freq_K hk])⟩
  · have hv := (c.d i hi hd).size hp
    exact ⟨(hv.mono_set (box_inc _)).mono (by trop), fun j =>
      ((Asymptotic.CJet.box_dx (Asymptotic.CJet.b_prim hv (freq i))
        (by trop) j).mono_set (box_inc _)).mono
        (by trop [freq_D hd])⟩

/-- First averaging parameters given a mild bound on the low field. -/
theorem first_price (hp : p ∈ near) (hb : JetBound (box 1) c.base p (Real.exp 0.2)) :
    c.studio.Price p (firstR p.2) firstA firstB := by
  have inc : pane (firstR p.2 * firstB * firstA)⁻¹ (firstR p.2) ⊆ box (firstR p.2) :=
    pane_sub (by trop) le_rfl (by trop)
  have hμ (i) : ‖μ (freq i)‖ * firstA ≤ firstB := by trop [μ_freq i]
  exact {
    rate := by trop
    amplitude := Real.exp_pos _
    primitive := Real.exp_pos _
    small := by trop
    base := (hb.mono_set (inc.trans (box_sub (by trop) zero_lt_one))).mono (by trop)
    mode := fun _ hi => (c.pulse_jet hp hi).1.mono_set inc
    dx := fun _ hi j => ((c.pulse_jet hp hi).2 j).mono_set inc
    one := fun i _ => hμ i
    two := fun i _ j _ => by simpa only [freq_add, studio] using hμ (i + j)
  }

open Classical in
def kModes := c.modes.filter Label.isK

open Classical in
def dModes := c.modes.filter Label.isD

def kSlip := slipSum c.kModes freq c.studio.v

def dSlip := slipSum c.dModes freq c.studio.v

open Classical

theorem k_mem : i ∈ c.kModes ↔ i ∈ c.modes ∧ Label.isK i := Finset.mem_filter

theorem d_mem : i ∈ c.dModes ↔ i ∈ c.modes ∧ Label.isD i := Finset.mem_filter

theorem slip_split (hp : p ∈ near) :
    c.studio.slip p = c.kSlip p + c.dSlip p := by
  have h : c.studio.modes = c.kModes ∪ c.dModes := by
    ext i
    rw [Finset.mem_union, k_mem, d_mem, ← and_or_left]
    exact ⟨fun hi => ⟨hi, c.cases_band hi⟩, And.left⟩
  have hd : Disjoint c.kModes c.dModes :=
    Finset.disjoint_left.mpr fun _ hi hj => (c.k_mem.mp hi).2.not_isD (c.d_mem.mp hj).2
  rw [c.sound.slip_sum hp, h]
  refine slipSum_union hd (ω := freq) ?_ c.studio.v p
  intro i hi j hj hf
  trop [freq_K (c.k_mem.mp hi).2, freq_D (c.d_mem.mp hj).2,
    show ‖freq i + freq j‖ = 0 by rw [hf, norm_zero]]

/-! ## D slip, to high precision -/

/-- Bare-film prediction of the D slip, before evaluating the drift. -/
def printSlip (film : Mode) (p : BX) :=
  (2 : 𝓡) • kick (freq Label.plate) film (conj film) p

theorem slip_exposed (p : BX) (hv : RegularAt film p) :
    slipSum c.dModes freq (exposure film) p = printSlip film p := by
  have hi := c.d_mem.mpr ⟨c.plate, Label.isD_plate⟩
  have hj := c.d_mem.mpr ⟨c.neg_plate, Label.isD_neg.mpr Label.isD_plate⟩
  have hneg : freq (-Label.plate) = -freq Label.plate := by simp [freq]
  have hn := freq_zero.not.mpr Label.isD_plate.not_low
  have e : exposure film Label.plate = film := by simp [exposure]
  rw [slipSum_two hi hj hneg hn, e]
  · rfl
  · intro h
    rw [e, exposure, ite_eq_right h.symm, ite_eq_left rfl]
    rfl
  · intro k _ hk hk'
    rw [exposure, ite_eq_right hk, ite_eq_right hk']
    rfl
  · rwa [e]

theorem print_error (hp : p ∈ near) (hf : RegularAt film p) :
    JetBound (box dRate) (fun q => c.dSlip q - printSlip film q) p hush := by
  have h : JetBound (box dRate) (fun q => c.dSlip q - slipSum c.dModes freq (exposure film) q)
      p hush := by
    unfold dSlip slipSum
    simp only [← Finset.sum_sub_distrib]
    refine .sum (Real.exp_pos _).le fun i hi => .sum (Real.exp_pos _).le fun j hj => ?_
    obtain ⟨hi, hi'⟩ := c.d_mem.mp hi
    obtain ⟨hj, hj'⟩ := c.d_mem.mp hj
    have di := c.d i hi hi'
    have dj := c.d j hj hj'
    exact (echoPair_error (di.size hp) (dj.size hp) (di.approx hp) (dj.approx hp)
      (by trop) (by trop) _ _).mono (by trop [μ_freq i])
  refine h.congr ?_
  filter_upwards [hf.eventually] with q hq
  rw [c.slip_exposed q hq]

end Scene

variable {v w : Mode}

/-! ## Symmetrization as brackets -/

variable {ι : Type}

/-- Sign chosen here to have the first derivative on the first field. -/
def bracket (v w : Mode) (p) := diff v p (w p) - diff w p (v p)

open Classical in
/-- Symmetric contribution of an ordered pair. -/
def duet (ω η : 𝓡) (v w : Mode) (p) :=
  if ω + η = 0 then -re ((μ ω / 2) • bracket v w p) else (0 : AsymptoticVector3)

theorem duet_add (ω η : 𝓡) (p) :
    duet ω η v w p + duet ω η v w p =
      echoPair ω η v w p + echoPair η ω w v p := by
  unfold duet echoPair
  rw [add_comm η]
  split
  · rename_i h
    rw [show η = -ω by exact eq_neg_of_add_eq_zero_right h]
    rw [← neg_add, ← map_add, ← add_smul, add_halves]
    simp only [kick, bracket, smul_sub, map_sub, μ_neg, neg_smul, map_neg]
    abel
  · rfl

theorem slipSum_duet (s : Finset ι) (ω : ι → 𝓡) (v : ι → Mode) (p) :
    slipSum s ω v p = ∑ i ∈ s, ∑ j ∈ s, duet (ω i) (ω j) (v i) (v j) p := by
  symm
  apply smul_right_injective _ (show (2 : 𝓡) ≠ 0 by norm_num)
  change (2 : 𝓡) • _ = (2 : 𝓡) • _
  rw [two_smul, two_smul]
  simp only [← Finset.sum_add_distrib, duet_add]
  simp only [Finset.sum_add_distrib, slipSum]
  exact congrArg (_ + ·) Finset.sum_comm

/-! ## Transverse saving for potential flows

For stationary K pairs, products (including ones with an angular derivative
on one factor) are slow after phase cancellation. For transverse output we
can bound the bracket by these without paying a transverse derivative.

* Tangential output: by symmetry the derivative falls in a tangential direction.
* Radial output: write the bracket as divergence of a skew tensor; even here,
  transverse derivatives are collected into tangential ones.
-/

theorem diff_play (hv : RegularAt v p) (ω) (h) :
    diff (play ω v) p h = wave (-ω * p.1) • diff v p h := by
  have e (j) : dx j (play ω v) p = wave (-ω * p.1) • dx j v p :=
    pd_play hv ω (asymptoticUnitVec j)
  simp only [diff_eq, e, Finset.smul_sum, smul_comm _ (wave _)]

theorem bracket_play (hv : RegularAt v p) (hw : RegularAt w p) {ω η} (h : ω + η = 0) :
    bracket (play ω v) (play η w) p = bracket v w p := by
  rw [bracket, bracket, diff_play hv, diff_play hw]
  simp only [play, map_smul, ← mul_smul]
  rw [mul_comm (wave (-η * p.1)), ← wave_add, ← add_mul, ← neg_add, h]
  simp

structure PotentialAt (p : BX) (v : Mode) : Prop where
  reg : RegularAt v p
  div : ∑ j, dx j v p j = 0
  symm : ∀ i j, dx i v p j = dx j v p i

def skew (v w : Mode) (i j : Fin 3) (p) :=
  v p i * w p j - w p i * v p j

def tangential (v : Mode) (p : BX) :=
  p.2 0 • v p 1 - p.2 1 • v p 0

def radial (v : Mode) (p : BX) :=
  p.2 0 • v p 0 + p.2 1 • v p 1

section
variable (hv : PotentialAt p v) (hw : PotentialAt p w)
include hv hw

theorem dx_skew (i j k) :
    dx k (skew v w i j) p =
      (dx k v p i * w p j + v p i * dx k w p j) -
      (dx k w p i * v p j + w p i * dx k v p j) := by
  have hv' := hv.reg.cdat (0, asymptoticUnitVec k)
  have hw' := hw.reg.cdat (0, asymptoticUnitVec k)
  exact (((hv'.apply i).mul (hw'.apply j)).sub
    ((hw'.apply i).mul (hv'.apply j))).eqn

theorem bracket_div (i) :
    bracket v w p i = ∑ j, dx j (skew v w i j) p := by
  simp only [dx_skew hv hw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hv.div, hw.div, mul_zero, add_zero, bracket, diff_eq, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [mul_comm]

theorem bracket_tangent :
    tangential (bracket v w) p = ∑ j,
      (turn v p j * w p j - turn w p j * v p j) := by
  simp only [tangential, bracket, diff_eq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv.symm j 1, hw.symm j 1, hv.symm j 0, hw.symm j 0]
  simp only [turn, Pi.sub_apply, Pi.smul_apply]
  simp only [Algebra.smul_def]
  ring

theorem turn_skew (i j) :
    turn (skew v w i j) p =
      (turn v p i * w p j + turn w p j * v p i) -
      (turn w p i * v p j + turn v p j * w p i) := by
  simp only [turn, dx_skew hv hw, Pi.sub_apply, Pi.smul_apply]
  simp only [Algebra.smul_def]
  ring

theorem bracket_radial :
    radial (bracket v w) p =
      turn (skew v w 0 1) p +
      p.2 0 • dx 2 (skew v w 0 2) p + p.2 1 • dx 2 (skew v w 1 2) p := by
  have diag (i) : dx i (skew v w i i) p = 0 := by rw [dx_skew hv hw]; ring
  have neg : dx 0 (skew v w 1 0) p = - dx 0 (skew v w 0 1) p := by
    rw [dx_skew hv hw, dx_skew hv hw]
    ring
  simp only [radial, bracket_div hv hw, Fin.sum_univ_three, diag, zero_add, add_zero,
    neg, smul_add, smul_neg, turn]
  abel

end

/-- Slow products between paired modes. -/
structure Interlock (p : BX) (v w : Mode) (M : ℝ) : Prop where
  potential : ∀ᶠ q in 𝓝 p, PotentialAt q v ∧ PotentialAt q w
  base : ∀ i j, JetBound kbox (fun q => v q i * w q j) p M
  left : ∀ i j, JetBound kbox (fun q => turn v q i * w q j) p M
  right : ∀ i j, JetBound kbox (fun q => turn w q i * v q j) p M

variable {M : ℝ}

namespace Interlock

variable (h : Interlock p v w M)
include h

theorem nonneg : 0 ≤ M := (h.base 0 0).nonneg

theorem skew_jet (i j) : JetBound kbox (skew v w i j) p M :=
  (h.base i j).sub_same (Asymptotic.CJet.b_eq (h.base j i) (fun _ => mul_comm ..))

theorem full : JetBound kbox (bracket v w) p (M * ‖K‖) := by
  have hn := mul_nonneg h.nonneg (norm_nonneg K)
  refine JetBound.pi hn fun i => (JetBound.sum (s := Finset.univ) hn
    (fun j _ => Asymptotic.CJet.k_dx (h.skew_jet i j) j)).congr ?_
  filter_upwards [h.potential] with q hq
  exact bracket_div hq.1 hq.2 i

theorem tangent : JetBound kbox (tangential (bracket v w)) p M := by
  refine (JetBound.sum (s := Finset.univ) h.nonneg
    (fun j _ => (h.left j j).sub_same (h.right j j))).congr ?_
  filter_upwards [h.potential] with q hq
  exact bracket_tangent hq.1 hq.2

theorem turn_jet (i j) : JetBound kbox (turn (skew v w i j)) p M := by
  refine (((h.left i j).add_same (h.right j i)).sub_same
    ((h.right i j).add_same (h.left j i))).congr ?_
  filter_upwards [h.potential] with q hq
  exact turn_skew hq.1 hq.2 i j

omit h in
private theorem coord_jet (hp : p.2 ∈ bore) (i) (hi : i ≠ 2) :
    JetBound kbox (fun q => q.2 i) p 1 := by
  have hh := pane_coord (p := p) (τ := je (-100)) zero_le_one i
  rw [inv_one] at hh
  exact (hh.cjet (Cap.norm_coord hp hi)).mono_set k_box_one

theorem normal (hp : p.2 ∈ bore) : JetBound kbox (radial (bracket v w)) p M := by
  have hz (i) (hi : i ≠ 2) : JetBound kbox (fun q => q.2 i • dx 2 (skew v w i 2) q) p M :=
    (coord_jet hp i hi).smul_one_left ((h.skew_jet i 2).cd k_vertical)
  refine (((h.turn_jet 0 1).add_same (hz 0 (by decide))).add_same (hz 1 (by decide))).congr ?_
  filter_upwards [h.potential] with q hq
  exact bracket_radial hq.1 hq.2

omit h in
private theorem of_mul {f : BX → 𝓒} {g : BX → 𝓡}
    (hf : JetBound kbox (fun q => g q • f q) p M) (hg : JetBound kbox g p 1) (hn : ‖g p‖ = 1) :
    JetBound kbox f p M := by
  have hne : g p ≠ 0 := norm_pos_iff.mp (by simp [hn])
  refine ((hg.inv_unit hn).smul_one_left hf).congr ?_
  filter_upwards [hg.reg.diff.continuousAt.eventually_ne hne] with q hq
  exact (inv_smul_smul₀ hq _).symm

theorem transverse (hp : p.2 ∈ bore) (hl : M = 0 ∨ ‖area p.2‖ = 1)
    (i) (hi : i ≠ 2) : JetBound kbox (fun q => bracket v w q i) p M := by
  rcases hl with hzero | ha
  · exact (h.full.apply i).mono (by simp [hzero])
  let g (q : BX) := q.2 0 ^ 2 + q.2 1 ^ 2
  have hx := coord_jet hp 0 (by decide)
  have hy := coord_jet hp 1 (by decide)
  have hg : JetBound kbox g p 1 := ((hx.pow 2).add (hy.pow 2)).mono (by simp)
  refine of_mul ?_ hg (by simpa [area] using ha)
  -- Solve from normal and tangent projections (g: transverse radius squared).
  fin_cases i
  · refine Asymptotic.CJet.b_eq
      ((hx.smul_one_left (h.normal hp)).sub_same (hy.smul_one_left h.tangent)) fun q => ?_
    change g q • bracket v w q 0 = _
    simp only [radial, tangential, g]
    module
  · refine Asymptotic.CJet.b_eq
      ((hy.smul_one_left (h.normal hp)).add_same (hx.smul_one_left h.tangent)) fun q => ?_
    change g q • bracket v w q 1 = _
    simp only [radial, tangential, g]
    module
  · contradiction

end Interlock

/-! ## K slip -/

private theorem lock_products {ω k η l : 𝓡} {M N : ℝ}
    (hv : JetBound kbox (demod ω k v) p M)
    (hw : JetBound kbox (demod η l w) p N)
    (hf : ω + η = 0) (hk : k + l = 0) (i j) :
    JetBound kbox (fun q => v q i * w q j) p (M * N) := by
  refine Asymptotic.CJet.b_eq ((hv.apply i).mul (hw.apply j)) fun q => ?_
  simp only [demod, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm (wave _), ← wave_add, sub_add_sub_comm, ← add_mul, ← add_mul, hf, hk]
  simp

theorem KBand.potential (hv : KBand i v) (hp : p ∈ near) (h : RegularOn v near) :
    PotentialAt p v where
  reg := h.regAt (op_near.mem_nhds hp)
  div := hv.div hp
  symm := hv.symm hp

theorem KBand.interlock (hv : KBand i v) (hw : KBand j w)
    (rv : RegularOn v near) (rw : RegularOn w near)
    (hp : p ∈ near) (hf : freq i + freq j = 0) :
    Interlock p v w ((‖emissionTimescale * A‖ * kGain p.2) ^ 2) := by
  have hk := kShift_lock hf
  rw [sq]
  exact {
    potential := by
      filter_upwards [op_near.mem_nhds hp] with q hq
      exact ⟨hv.potential hq rv, hw.potential hq rw⟩
    base := lock_products (hv.size hp) (hw.size hp) hf hk
    left := lock_products (hv.angular hp) (hw.size hp) hf hk
    right := lock_products (hw.angular hp) (hv.size hp)
      ((add_comm ..).trans hf) ((add_comm ..).trans hk)
  }

abbrev kPrice (p : BX) := kGain p.2 ^ 2

/-- K slip field estimates in the first coordinates. Large only in its axial
component, slow in the axial derivative; tiny (or exactly vanishing) outside
its wall zone. -/
structure Gust (p : BX) (f : Flow) : Prop where
  full : JetBound kbox f p (‖K‖ * kPrice p)
  perp : ∀ i, i ≠ 2 → JetBound kbox (fun q => f q i) p (kPrice p)

theorem Gust.zero : Gust p (fun _ => 0) :=
  ⟨.zero (by trop), fun _ _ => .zero (by trop)⟩

theorem Gust.sum {ι : Type} {s : Finset ι} {f : ι → Flow}
    (h : ∀ i ∈ s, Gust p (f i)) :
    Gust p (fun q => ∑ i ∈ s, f i q) where
  full := .sum (by trop) fun i hi => (h i hi).full
  perp j hj := by
    simp only [Finset.sum_apply]
    exact .sum (by trop) fun i hi => (h i hi).perp j hj

theorem Gust.congr {f g : Flow} (h : Gust p f) (he : g =ᶠ[𝓝 p] f) : Gust p g :=
  ⟨h.full.congr he, fun _ hi => (h.perp _ hi).congr (by
    filter_upwards [he] with q hq
    rw [hq])⟩

theorem KBand.gust (hv : KBand i v) (hw : KBand j w) (hi : Label.isK i)
    (rv : RegularOn v near) (rw : RegularOn w near) (hp : p ∈ near) :
    Gust p (duet (freq i) (freq j) (bare i v) (bare j w)) := by
  unfold duet
  by_cases hf : freq i + freq j = 0
  · simp only [ite_eq_left hf]
    have h := hv.interlock hw rv rw hp hf
    let z := μ (freq i) / 2
    have full := (Asymptotic.CJet.b_re (Asymptotic.CJet.b_mul (JetBound.const z) h.full)).neg
    have hs : (‖emissionTimescale * A‖ * kGain p.2) ^ 2 = 0 ∨ ‖area p.2‖ = 1 := by
      by_cases hh : wall p.2
      · exact .inr (wall_area hh)
      · exact .inl (by simp [gain_out hh])
    have gust : Gust p (fun q => -re (z • bracket v w q)) := by
      refine ⟨full.mono (by trop [freq_K hi]), fun k hk => ?_⟩
      exact ((JetBound.const z).mul (h.transverse hp.1.2 hs k hk)).cre.neg.mono
        (by trop [freq_K hi])
    rw [bare_eq, bare_eq]
    refine gust.congr ?_
    filter_upwards [h.potential] with q hq
    rw [bracket_play hq.1.reg hq.2.reg (by rw [← neg_add, hf, neg_zero])]
  · simp only [ite_eq_right hf]
    exact .zero

namespace Scene

variable (c : Scene quiet back film V)

theorem gust (hp : p ∈ near) : Gust p c.kSlip := by
  unfold kSlip
  rw [funext (slipSum_duet c.kModes freq c.studio.v)]
  refine .sum fun i hi => .sum fun j hj => ?_
  obtain ⟨hi, hi'⟩ := c.k_mem.mp hi
  obtain ⟨hj, hj'⟩ := c.k_mem.mp hj
  exact (c.k i hi hi').gust (c.k j hj hj') hi' (c.reg_v i hi) (c.reg_v j hj) hp

end Scene

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
