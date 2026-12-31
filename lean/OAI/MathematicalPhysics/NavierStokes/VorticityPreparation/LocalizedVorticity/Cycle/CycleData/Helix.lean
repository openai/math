module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.CycleData


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle.CycleData
open scoped FastNormed FastVector

/-! ## Helix calculation -/

section

open scoped Real

/-- Amplitudes of first and last two displacements.
The latter are the high-frequency helical pair. -/
abbrev spark (p : CycleData) := p.κ ^ᵣ -0.5
abbrev amp (p : CycleData) := p.ℓ ^ᵣ -0.5 * p.κ ^ᵣ -0.25

/-- Spatial sine and cosine waves. -/
def wave (i : Fin 3) (w : ℝ) (x : R3) := Real.sin (w * x i)
def beat (i : Fin 3) (w : ℝ) (x : R3) := Real.cos (w * x i)

/-- Insert a double-frequency oscillation: multiply by `2 cos²`. -/
def osc (i : Fin 3) (w : ℝ) (F : VF) (x) :=
  F x + beat i (2 * w) x • F x

/-- Shape budget for slow 1D profiles. -/
abbrev shapeMax (p : CycleData) := p.H ^ᵣ 1e7

structure ShapeOK (p : CycleData) (i : Fin 3) (X : ℝ → ℝ) : Prop where
  per : Function.Periodic X (p.d.stride i)
  cost : Cost p.shapeMax X

structure MaskOK (p : CycleData) (m : R3 → ℝ) : Prop extends Sine.Mask p.q m where
  plateau (x) : 2 ≤ p.gear x → m x = 1

/-- Profiles along the three axes (in a given ordering)
and aperture mask for the helical kick. -/
structure Helix (p : CycleData) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  X : ℝ → ℝ
  Y : ℝ → ℝ
  Z : ℝ → ℝ
  okX : ShapeOK p i X
  okY : ShapeOK p j Y
  okZ : ShapeOK p k Z
  mask : R3 → ℝ
  okMask : MaskOK p mask

variable {p : CycleData}

namespace Helix
variable (h : Helix p)

/-- Template giving the shear its two waves and slow modulation. -/
def pulse (i j k : Fin 3) (freq phase w φ c : ℝ) (f : ℝ → ℝ) : Sine :=
  ⟨i, j, k, freq, phase, 4 * p.d.pitch, fun t => c * (Real.sin (w * t + φ) * f t), h.mask⟩

/-- Write j into i with a modulated κ-carrier. -/
def start : Sine := h.pulse h.i h.j h.k p.κ 0 p.ν (π / 2) p.spark h.Z

/-- Write back into j with high amplification using the ℓ-wave in i. -/
def swell : Sine := h.pulse h.j h.k h.i p.ν (π / 2) p.ℓ 0 p.amp h.X

/-- Finishing transverse oscillation along k, in quadrature with
`swell` at the highest frequency. Produces the surviving flux. -/
def finish : Sine := h.pulse h.k h.i h.j p.ℓ (π / 2) p.κ (π / 2) (8 * p.amp) h.Y

/-- Full model helix effect. -/
def run (o : R3) (W : VF) : VF :=
  filterK p.N p.postHeat (h.finish.push o (h.swell.push o (h.start.push o W)))

def dir : C3 := cross (unitVec h.k) (unitVec h.j)

def coef (o x : R3) :=
  h.mask o ^ 3 * h.X (x h.i) * h.Y (x h.j) * h.Z (x h.k)

/-- The potential whose curl the helix effectively adds. -/
def top (o : R3) (V : VF) (x : R3) :=
  h.coef o x • V x h.j • h.dir

/-- Leading term in the last-shear flux, averaging to `top`. -/
def lead (o : R3) (V : VF) :=
  osc h.i p.ℓ (osc h.j p.κ (osc h.k p.ν (h.top o V)))

end Helix

/-- Data for a local estimate of helix effect on W close to slow V. -/
structure Nearby (p : CycleData) (W V : VF) (y : R3) (A : ℝ) : Prop where
  sol : Sol W
  smooth : Sm V
  jet (x) : ‖x - y‖ ≤ p.L ^ᵣ -10 → CJ 3 V x A
  err (x) : ‖x - y‖ ≤ p.L ^ᵣ -10 → ‖W x - V x‖ ≤ p.L ^ᵣ -300 * A

/-! ### Waves and profiles -/

@[scoped trop_rule] theorem wave_le (i w x) : ‖wave i w x‖ ≤ 1 := sin_rule _
@[scoped trop_rule] theorem beat_le (i w x) : ‖beat i w x‖ ≤ 1 := cos_rule _

theorem sm_wave (i w) : Sm (wave i w) :=
  sm_axis i (contDiff_const.mul contDiff_id).sin

theorem sm_beat (i w) : Sm (beat i w) :=
  sm_axis i (contDiff_const.mul contDiff_id).cos

theorem jet_beat (i) {w : ℝ} (hw : 1 ≤ w) (x) :
    CJ 1 (beat i w) x (w * 3) := by
  refine jet_axis i (g := fun y => Real.cos (w * y)) ?_
  simpa [Real.sin_add_pi_div_two] using jet_unit (jet_sin_phase (by pay : ‖w‖ * w⁻¹ ≤ 1)
    (π / 2) 1 (x i)) (by pay) (by pay)

theorem pd_wave (i w j x) :
    partialDeriv j (wave i w) x = if i = j then beat i w x * w else 0 := by
  unfold wave
  rw [pd_axis (f := fun y => Real.sin (w * y)) (by fun_prop)]
  have hd : HasDerivAt (fun y => w * y) w (x i) := by
    simpa using (hasDerivAt_id' (x i)).const_mul w
  rw [hd.sin.deriv]
  rfl

variable {i : Fin 3} {f : ℝ → ℝ} {W V : VF}

theorem ShapeOK.smooth (h : ShapeOK p i f) : Sm f := h.cost.sm

theorem ShapeOK.norm_le (h : ShapeOK p i f) (x) :
    ‖f x‖ ≤ p.shapeMax :=
  (h.cost 0 x).norm_le

theorem ShapeOK.spatial (h : ShapeOK p i f) :
    Sm (fun x : R3 => f (x i)) :=
  sm_axis i h.smooth

theorem ShapeOK.jet (h : ShapeOK p i f) {k} (hk : k ≤ 4) (x : R3) :
    CJ k (fun y : R3 => f (y i)) x (p.H ^ᵣ 1e8) :=
  jet_axis i (((h.cost.jet (by pay) 4 _).order hk).weaken (by pay))

namespace Helix
variable (h : Helix p)

@[scoped trop_rule] theorem mask_le (o) : ‖h.mask o‖ ≤ 1 := by
  have ha := h.okMask.mask o
  pay [ha.1, ha.2]

@[scoped trop_rule] theorem dir_le : ‖h.dir‖ ≤ 1 := by unfold dir; pay

/-! ### Properties of top -/

theorem sm_coef (o) : Sm (h.coef o) :=
  ((contDiff_const.mul h.okX.spatial).mul h.okY.spatial).mul h.okZ.spatial

theorem sm_top (o) (hv : Sm V) : Sm (h.top o V) :=
  (h.sm_coef o).fun_smul ((sm_coord h.j hv).fun_smul contDiff_const)

theorem jet_top (o) {k x A} (hk : k ≤ 4) (hv : CJ k V x A) :
    CJ k (h.top o V) x (p.H ^ᵣ 1e9 * A) := by
  have hc := (((JetBoundAt.const (h.mask o ^ 3)).mul (h.okX.jet hk x)).mul
    (h.okY.jet hk x)).mul (h.okZ.jet hk x)
  refine (hc.smul ((hv.coord h.j).smul (JetBoundAt.const h.dir))).weaken ?_
  pay [hv.nonneg]

theorem curl_top_i (o) (hv : Sm V) (x) : curl (h.top o V) x h.i = 0 := by
  let f z := h.coef o z • V z h.j
  have hf : Sm f := (h.sm_coef o).fun_smul (sm_coord h.j hv)
  have he : h.top o V = fun z => cross (unitVec h.k) (f z • unitVec h.j) := by
    funext z
    rw [cross_smul_right, top, dir]
    exact (smul_assoc _ _ _).symm
  rw [he, curl_axis (hf.fun_smul contDiff_const),
    partialDeriv_smul _ (dd hf) (differentiableAt_const _)]
  simp [unitVec_apply, h.ki.symm, h.ij]

end Helix

/-! ### Periods and readiness -/

theorem stride_per (i : Fin 3) (hf : Function.Periodic f p.d.pitch) :
    Function.Periodic f (p.d.stride i) := by
  unfold Design.stride
  split
  · exact hf
  · simpa using hf.nat_mul 4

private theorem common_per (hf : Function.Periodic f (p.d.stride i)) :
    Function.Periodic f (4 * p.d.pitch) := by
  unfold Design.stride at hf
  split at hf
  · simpa using hf.nat_mul 4
  · exact hf

private theorem lattice_per (hf : Function.Periodic f (p.d.stride i)) {q}
    (hq : p.d.Lattice q) :
    Function.Periodic f (q i) := by
  obtain ⟨n, hn⟩ := hq i
  rw [hn]
  exact hf.int_mul n

private theorem sin_per {w} (hw : Tuned p.d.pitch w) (φ) :
    Function.Periodic (fun x => Real.sin (w * x + φ)) p.d.pitch := by
  obtain ⟨n, hn⟩ := hw
  intro x
  dsimp only
  rw [mul_add, hn, add_right_comm, Real.sin_add_int_mul_two_pi]

namespace Helix
variable (h : Helix p)

private theorem ready_pulse {i j k} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {freq} (ht : Tuned p.d.pitch freq) (hf : 1 ≤ freq) (hf' : freq ≤ p.q) (phase)
    {w} (hw : Tuned p.d.pitch w) (hw' : ‖w‖ ≤ p.q) (φ)
    (hok : ShapeOK p k f) (c : ℝ) (hc : ‖c‖ ≤ p.L ^ᵣ -1001) :
    Ready p (h.pulse i j k freq phase w φ c f) := by
  let g (t : ℝ) := c * (Real.sin (w * t + φ) * f t)
  have hg : Function.Periodic g (p.d.stride k) :=
    fun x => congrArg (c * ·) ((stride_per k (sin_per hw φ)).mul hok.per x)
  exact {
    good := {
      move_key := hij
      move_aux := hik
      key_aux := hjk
      freq := show freq ∈ _ from ⟨by pay [hf], hf'⟩
      period := show 4 * p.d.pitch ∈ _ from ⟨by pay, by pay⟩
      commensurate := by
        obtain ⟨n, hn⟩ := ht
        refine ⟨4 * n, ?_⟩
        change freq * (4 * p.d.pitch) = _
        rw [mul_left_comm, hn]
        push_cast
        ring
      per := common_per hg
      cost := by
        intro n x
        have hs := jet_sin_phase (by pay [hw'] : ‖w‖ * p.q⁻¹ ≤ 1) φ n x
        exact ((hs.mul ((hok.cost n x).shrink (by pay))).const_smul c).weaken (by pay [hc])
      toMask := h.okMask.toMask
    }
    lattice o q hq x := by
      have hs := lattice_per (stride_per j (sin_per ht phase)) hq (x j)
      dsimp only at hs
      change h.mask o * _ * g _ = h.mask o * _ * g _
      simp [pulse, hs, lattice_per hg hq (x k)]
    small o x := by
      simp only [pulse, Sine.disp]
      pay [hc, hok.norm_le (x k)]
    plateau := h.okMask.plateau
  }

theorem ready_start : Ready p h.start :=
  h.ready_pulse h.ij h.ki.symm h.jk (p.tuned _) (by pay) (by pay) _
    (p.tuned _) (by pay) _ h.okZ _ (by pay)

theorem ready_swell : Ready p h.swell :=
  h.ready_pulse h.jk h.ij.symm h.ki (p.tuned _) (by pay) (by pay) _
    (p.tuned _) (by pay) _ h.okX _ (by pay)

theorem ready_finish : Ready p h.finish :=
  h.ready_pulse h.ki h.jk.symm h.ij (p.tuned _) (by pay) (by pay) _
    (p.tuned _) (by pay) _ h.okY _ (by pay)

theorem nice_run (o) : Nice p.d (h.run o) :=
  (p.ker.nice_filt p.d _).comp ((h.ready_finish.nice o).comp
    ((h.ready_swell.nice o).comp (h.ready_start.nice o)))

end Helix

/-! ### Further estimates for the close encounter -/

variable {y : R3} {A : ℝ}

namespace Nearby
variable (n : Nearby p W V y A)
include n

theorem nonneg : 0 ≤ A := (n.jet y (by pay)).nonneg

theorem filt_close :
    ‖filterK p.N p.postHeat W y - V y‖ ≤ p.L ^ᵣ -198 * A := by
  have h₁ : ‖filterK p.N p.postHeat W y - filterK p.N p.postHeat V y‖ ≤ p.L ^ᵣ -300 * A := by
    rw [← congrFun (p.ker.filt_sub n.sol.cont n.smooth.continuous _)]
    exact p.ker.filt_le (by pay) (fun x hx => n.err x (by pay [hx]))
  have h₂ := p.ker.filt_error (r := p.postHeat) (by pay) n.smooth.continuous (y := y)
    (fun x hx => (n.jet x (by pay [hx])).order (by decide))
  exact err_chain h₁ h₂ (by pay [n.nonneg])

theorem test_top (h : Helix p) (o) :
    ‖p.test y (h.top o V) - curl (h.top o V) y‖ ≤ p.L ^ᵣ -198 * A := by
  have hs := h.sm_top o n.smooth
  rw [test, p.ker.op_filt curl_op.restrict hs]
  exact (p.ker.filt_error (by pay) (sm_curl hs).continuous (fun x hx =>
    (h.jet_top o (show 3 ≤ 4 by decide) (n.jet x (by pay [hx]))).curl (k := 2)
      zero_lt_one)).trans (by pay [n.nonneg])

end Nearby

/-! ### Averaging the leading flux -/

private theorem pd_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {x} (h : CJ 1 f x A) (i) : ‖partialDeriv i f x‖ ≤ A := by
  simpa [pdCost] using (h.partialDeriv (k := 0) i zero_lt_one).norm_le

/-- Nonstationary phase estimate for a cosine wave.
Move a derivative to the test; only local bounds needed. -/
private theorem test_beat {F : VF} (hf : Sm F)
    (hb : ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 → CJ 1 F x A)
    (i) {w} (hw : 0 < w) :
    ‖p.test y (fun x => beat i w x • F x)‖ ≤ p.L ^ 202 * w⁻¹ * A := by
  let G (H : VF) (x : R3) := w⁻¹ • wave i w x • H x
  have hg {H} (hh : Sm H) : Sm (G H) := ((sm_wave i w).fun_smul hh).const_smul _
  have he : (fun x => beat i w x • F x) =
      fun x => partialDeriv i (G F) x - G (partialDeriv i F) x := by
    funext x
    unfold G
    rw [partialDeriv_const_smul, partialDeriv_smul _ (dd (sm_wave _ _)) (dd hf), pd_wave,
      ite_eq_left rfl, smul_add, add_sub_cancel_right, smul_smul,
      mul_comm _ w, inv_mul_cancel_left₀ hw.ne']
  rw [he, test_sub p (sm_pd i (hg hf)) (hg (sm_pd i hf))]
  have h₁ := p.test_pd_bound (hg hf) (A := w⁻¹ * A) (y := y)
    (fun x hx => by unfold G; pay [(hb x hx).norm_le, hw]) i
  have h₂ := p.test_bound (hg (sm_pd i hf)) (A := w⁻¹ * A) (y := y)
    (fun x hx => by unfold G; pay [pd_le (hb x hx) i, hw])
  pay [hw, (hb y (by pay [])).nonneg, h₁, h₂]

private theorem osc_step {F : VF} (hf : Sm F)
    (hb : ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 → CJ 1 F x A)
    (i) {w} (hw : 1 ≤ w) :
    Sm (osc i w F) ∧
    (∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 → CJ 1 (osc i w F) x (16 * w * A)) ∧
    ‖p.test y (osc i w F) - p.test y F‖ ≤ p.L ^ 202 * (2 * w)⁻¹ * A := by
  have hs := (sm_beat i (2 * w)).fun_smul hf
  refine ⟨hf.add hs, fun x hx => ?_, ?_⟩
  · have j := hb x hx
    exact (j.add ((jet_beat i (by pay) x).smul j)).weaken (by pay [j.nonneg, hw])
  · unfold osc
    rw [p.test_add hf hs, add_sub_cancel_left]
    exact test_beat hf hb i (by pay)

theorem Helix.averaged (h : Helix p) (o) (n : Nearby p W V y A) :
    Sm (h.lead o V) ∧
    ‖p.test y (h.lead o V) - p.test y (h.top o V)‖ ≤ p.L ^ᵣ -500 * A := by
  obtain ⟨s, j, a⟩ := osc_step (p := p) (y := y) (h.sm_top o n.smooth)
    (fun x hx => h.jet_top o (by decide) ((n.jet x (by pay)).order (by decide)))
    h.k (by pay : 1 ≤ p.ν)
  obtain ⟨s, j, b⟩ := osc_step s j h.j (by pay : 1 ≤ p.κ)
  obtain ⟨s, _, c⟩ := osc_step s j h.i (by pay : 1 ≤ p.ℓ)
  exact ⟨s, err_chain c (err_link b a) (by pay [n.nonneg])⟩

/-! ### Two stretches

In the first shear we stretch into direction i from j, and in the
second into j from i. We track only the large term after each push.
Since the third shear is the one giving the useful flux, we also
need to predict out to distances of order `amp` along its axis k. -/

/-- Local comparison accounting for growth. -/
private def Match (p : CycleData) (u v : C3) (A : ℝ) : Prop :=
  ‖v‖ ≤ A ∧ ‖u - v‖ ≤ p.L ^ᵣ -300 * A

private theorem Match.size {u v} (h : Match p u v A) : ‖u‖ ≤ 4 * A :=
  norm_via v (by pay [h.1, h.2])

private theorem Nearby.match0 (n : Nearby p W V y A)
    {x} (hx : ‖x - y‖ ≤ p.L ^ᵣ -20) {z} (hz : ‖z - x‖ ≤ p.L ^ᵣ -500) :
    Match p (W z) (V x) (4 * A) := by
  have hx' : ‖x - y‖ ≤ p.L ^ᵣ -10 := by pay
  have hz' : ‖z - y‖ ≤ p.L ^ᵣ -10 := err_chain hz hx (by pay)
  have hl := JetBoundOn.norm_sub_le_unit (fun t ht => n.jet t ht) (by decide)
    (convex_closedBall y _) hz' hx'
  exact ⟨(n.jet _ hx').norm_le.trans (by pay [n.nonneg]),
    err_chain (n.err z hz') hl (by pay [hz, n.nonneg])⟩

/-- Prediction: just one matrix entry survives the stretch,
the one differentiating the fast wave (on axis l). -/
private def write (i l : Fin 3) (a w : ℝ) (P : R3 → ℝ) (x : R3) (u : C3) :=
  ((a * (beat l w x * w * P x)) • u l) • (unitVec i : C3)

open scoped DiffRules in
private theorem stretch {s : Sine} (hs : Ready p s)
    {a w : ℝ} (hw : p.κ ≤ w) (hg : p.κ ^ᵣ 0.4 ≤ a * w)
    {P : R3 → ℝ} (hj : ∀ x, CJ 1 P x (p.ν ^ 2)) (hb : ∀ x, ‖P x‖ ≤ p.F)
    {l o} (he : s.disp o = fun x => a * (wave l w x * P x))
    {x z} (hz : ‖z - x‖ ≤ p.ℓ ^ᵣ -0.4)
    (hbeat : ‖beat l w z - beat l w x‖ ≤ p.ℓ ^ᵣ -0.3)
    {v} (h : Match p (W (s.pre o z)) v A) :
    Match p (s.push o W z) (write s.move l a w P x v) (a * w * p.L * A) := by
  let u := W (s.pre o z)
  have hA : 0 ≤ A := (norm_nonneg _).trans h.1
  have ha : 0 ≤ a := by pay [hg, hw]
  let err j := (a * (wave l w z * partialDeriv j P z)) • u j
  have hp := (hj z).smooth.differentiableAt (by decide)
  have entry j :
      partialDeriv j (s.disp o) z • u j =
        (if l = j then (a * (beat l w z * w * P z)) • u l else 0) + err j := by
    rw [he]
    change partialDeriv j (fun t => a • (wave l w t * P t)) z • u j = _
    rw [partialDeriv_const_smul, partialDeriv_mul _ (dd (sm_wave _ _)) hp, pd_wave,
      smul_eq_mul, mul_add, add_smul]
    by_cases hj' : l = j <;> simp [hj', err]

  have eq : s.push o W z =
      (u + (∑ j, err j) • unitVec s.move) + write s.move l a w P z u := by
    rw [hs.push_formula]
    change u + (∑ j, partialDeriv j (s.disp o) z • u j) • _ = _
    simp_rw [entry, Finset.sum_add_distrib]
    rw [add_smul, ← add_assoc, add_right_comm]
    simp [write]

  have e : ‖s.push o W z - write s.move l a w P z u‖ ≤ a * w * p.L ^ᵣ -300 * A := by
    rw [eq, add_sub_cancel_right, Fin.sum_univ_three]
    pay [hA, h.size, pd_le (hj z) 0, pd_le (hj z) 1, pd_le (hj z) 2, hw, hg, ha]
  have m : ‖write s.move l a w P z u - write s.move l a w P x v‖ ≤
      a * w * p.L ^ᵣ -299.5 * A := by
    unfold write
    pay [h.1, h.2, hz, hbeat, jet_lip hj z x, hb z, hb x, ha, hw]
  refine ⟨?_, err_chain e m (by pay [hA, ha, hw])⟩
  unfold write
  pay [hb x, h.1, ha, hw]

namespace Helix
variable (h : Helix p) (o : R3)

/-- Lower-frequency factor including the mask. -/
private def slow (i : Fin 3) (f : ℝ → ℝ) (x : R3) :=
  h.mask o * beat h.k p.ν x * f (x i)

private theorem jet_slow (hf : ShapeOK p i f) (x) :
    CJ 1 (h.slow o i f) x (p.ν ^ 2) :=
  (((jet_beat h.k (show 1 ≤ p.ν by pay) x).const_smul (h.mask o)).mul
    (hf.jet (by decide) x)).weaken (by pay)

private theorem slow_le (hf : ShapeOK p i f) (x) :
    ‖h.slow o i f x‖ ≤ p.F := by
  unfold slow
  pay [hf.norm_le (x i)]

private theorem disp_start :
    h.start.disp o = fun x => p.spark * (wave h.j p.κ x * h.slow o h.k h.Z x) := by
  funext
  simp [start, Sine.disp, pulse, Real.sin_add_pi_div_two, wave, slow, beat]
  ring

private theorem disp_swell :
    h.swell.disp o = fun x => p.amp * (wave h.i p.ℓ x * h.slow o h.i h.X x) := by
  funext
  simp [swell, Sine.disp, pulse, Real.sin_add_pi_div_two, wave, slow, beat]
  ring

private theorem swell_le (x) : ‖h.swell.disp o x‖ ≤ p.F * p.amp := by
  rw [h.disp_swell]
  pay [h.slow_le o h.okX x]

private theorem finish_le (x) : ‖h.finish.disp o x‖ ≤ p.F * p.amp := by
  simp only [Sine.disp, finish, pulse]
  pay [h.okY.norm_le (x h.j)]

/-- Predictions (the large terms). -/
private def first (V : VF) (x) :=
  write h.i h.j p.spark p.κ (h.slow o h.k h.Z) x (V x)

private def second (V : VF) (x) :=
  write h.j h.i p.amp p.ℓ (h.slow o h.i h.X) x (h.first o V x)

private theorem osc_eq (i w) (F : VF) (x) :
    osc i w F x = (2 * beat i w x ^ 2) • F x := by
  have he : beat i (2 * w) x = 2 * beat i w x ^ 2 - 1 := by
    rw [beat, beat, mul_assoc, Real.cos_two_mul]
  rw [osc, he, sub_smul, one_smul]
  abel

/-- Combining the three: the stroke phases now occur in squares. -/
private theorem lead_eq (V : VF) (x) :
    h.finish.disp o x • cross (unitVec h.k) (h.second o V x) = h.lead o V x := by
  have e : h.finish.disp o x =
      h.mask o * beat h.i p.ℓ x * (8 * p.amp * (beat h.j p.κ x * h.Y (x h.j))) := by
    simp [finish, Sine.disp, pulse, Real.sin_add_pi_div_two, beat]
  rw [e, second, write, cross_smul_right, lead, osc_eq, osc_eq, osc_eq, first, write, top, dir]
  have axial (c : ℂ) : (c • unitVec h.i : C3) h.i = c := by simp
  rw [axial]
  simp only [smul_assoc, smul_smul]
  congr 1
  have gain : p.amp * p.amp * p.spark * p.κ * p.ℓ = 1 := by pay
  conv_rhs => rw [← one_mul (_ * _ : ℝ), ← gain]
  unfold slow coef
  ring

variable (n : Nearby p W V y A)
include n

private theorem after_start {x} (hx : ‖x - y‖ ≤ p.L ^ᵣ -20)
    {z} (hz : ‖z - x‖ ≤ p.ℓ ^ᵣ -0.4) :
    Match p (h.start.push o W z) (h.first o V x) (p.spark * p.κ * p.L * (4 * A)) := by
  refine stretch h.ready_start le_rfl (by pay)
    (h.jet_slow o h.okZ) (h.slow_le o h.okZ) (h.disp_start o) hz ?_
    (n.match0 hx (err_chain (h.ready_start.pre_small o z) hz (by pay)))
  exact (jet_lip (jet_beat h.j (by pay)) z x).trans (by pay)

private theorem finish_flux {x} (hx : ‖x - y‖ ≤ p.L ^ᵣ -20) {t} (ht : t ∈ Icc 0 1) :
    ‖h.finish.disp o x • cross (unitVec h.finish.move)
      (h.swell.push o (h.start.push o W) (foot h.finish o t x)) -
      h.lead o V x‖ ≤ p.L ^ᵣ -296 * A := by
  let z := foot h.finish o t x
  have hz := (foot_dist ht o x).trans (h.finish_le o x)
  have hk : h.finish.move = h.k := rfl
  have hi : z h.i = x h.i := by simp [z, foot, hk, unitVec_apply, h.ki.symm]
  have ht' : ‖h.swell.pre o z - z‖ ≤ p.F * p.amp := by
    simpa [Sine.pre, norm_smul] using h.swell_le o z
  -- The finest wave is unshifted at z.
  have m := stretch h.ready_swell (x := x) (z := z) (by pay) (by pay)
    (h.jet_slow o h.okX) (h.slow_le o h.okX) (h.disp_swell o)
    (hz.trans (by pay))
    (by unfold beat; rw [hi]; pay)
    (h.after_start o n hx (err_chain ht' hz (by pay)))
  change Match p _ (h.second o V x) _ at m
  rw [← h.lead_eq, hk, ← smul_sub, ← cross_sub_right]
  pay [h.finish_le o x, m.2, n.nonneg]

/-- Helix acts to high accuracy as adding a curl.
Local estimate starting with W near slow V. -/
theorem effective :
    ‖h.run o W y - (V y + curl (h.top o V) y)‖ ≤ p.L ^ᵣ -180 * A := by
  let ε := p.L ^ᵣ -296 * A
  -- Each of the first two swept fluxes is small.
  have a := h.ready_start.quiet n.sol (o := o) (A := ε) (y := y) (fun t ht x hx => by
    have d := h.ready_start.small o x
    have m := n.match0 hx ((foot_dist ht o x).trans (d.trans (by pay)))
    pay [m.size, d, n.nonneg])
  have clean := (h.ready_start.nice o).sol n.sol
  have b := h.ready_swell.quiet clean (o := o) (A := ε) (y := y) (fun t ht x hx => by
    have d := h.swell_le o x
    have m := h.after_start o n hx ((foot_dist ht o x).trans (d.trans (by pay)))
    pay [m.size, d, n.nonneg])
  obtain ⟨sm, avg⟩ := h.averaged o n
  have c := h.ready_finish.test_push ((h.ready_swell.nice o).sol clean) sm
    (fun t ht x hx => h.finish_flux o n hx ht)
  -- Through post-heat: swept flux tests, averaging, smooth-data comparison.
  refine err_chain c (b := p.L ^ᵣ -181 * A) ?_ (by pay [n.nonneg])
  rw [add_sub_add_comm]
  pay [err_link b (err_link a n.filt_close), err_link avg (n.test_top h o), n.nonneg]

end Helix

end

/-! ## Pairing two helices

We use the two effective curls in an arrangement in which the
one does not interact with the other, allowing us in particular to
form a skew combination. This is essential for having an effective
transport by a vector field instead of a general induction effect.

The pair is also the useful unit of comparison between physical
evolution and the model, since it always begins with a heat.
-/

/-- Locality window used in a single pair. -/
abbrev win (p : CycleData) := p.F ^ᵣ -4

structure Duo (p : CycleData) where
  heat : ℝ
  α : Helix p
  β : Helix p
  compat : β.j = α.i
  range : heat ∈ Icc p.driftHeat p.kickHeat

variable {p : CycleData} {W : VF} {A : ℝ}

@[scoped trop_rule] theorem heat_rule (d : Duo p) :
    Tropical.Trop.Trigger d.heat (p.driftHeat ≤ d.heat ∧ d.heat ≤ p.kickHeat) :=
  d.range

namespace Duo
variable (d : Duo p)

/-- Model pair: two model helices preceded by a preheat. -/
def run (o : R3) (W : VF) :=
  d.β.run o (d.α.run o (filterK p.N d.heat W))

/-- Effective potential for the pair. -/
def pot (o : R3) (w : VF) (x) :=
  d.α.top o w x + d.β.top o w x

def predict (o : R3) (W : VF) : VF :=
  let w := filterK p.N d.heat W
  fun x => w x + curl (d.pot o w) x

def pulse : ℕ → Op
  | 0 => .heat d.heat
  | 1 => .sine d.α.start
  | 2 => .sine d.α.swell
  | 3 => .sine d.α.finish
  | 4 => .heat p.postHeat
  | 5 => .sine d.β.start
  | 6 => .sine d.β.swell
  | 7 => .sine d.β.finish
  | _ => .heat p.postHeat

theorem nice (o) : Nice p.d (d.run o) :=
  (d.β.nice_run o).comp ((d.α.nice_run o).comp (p.ker.nice_filt p.d _))

private theorem helix_plateau (h : Helix p) {o} (ho : 2 ≤ p.gear o) :
    h.run o = h.run 0 := by
  funext W
  simp only [Helix.run, h.ready_start.push_plateau ho, h.ready_swell.push_plateau ho,
    h.ready_finish.push_plateau ho]

theorem plateau {o} (ho : 2 ≤ p.gear o) :
    d.run o = d.run 0 := by
  funext W
  simp only [run, helix_plateau _ ho]

private theorem pot_cancel (o) (hw : Sm W) :
    d.β.top o (fun x => W x + curl (d.α.top o W) x) = d.β.top o W := by
  funext x
  simp [Helix.top, d.compat, d.α.curl_top_i _ hw]

/-- The two curls add. Although the first helix incurs an error
(in part from its post-heat), the accuracy has been designed for
using the calculation on a nearby field through the second helix. -/
theorem effective (o) (hW : Sol W) {y}
    (hb : ∀ x, ‖x - y‖ ≤ p.win → ‖W x‖ ≤ A) :
    ‖d.run o W y - d.predict o W y‖ ≤ p.G ^ᵣ -1000 * A := by
  have ha := (norm_nonneg _).trans (hb y (by pay))
  let w := filterK p.N d.heat W
  let V := fun x => w x + curl (d.α.top o w) x
  have hw : Sol w := (p.ker.nice_filt p.d _).sol hW
  have jw x (hx : ‖x - y‖ ≤ p.L ^ᵣ -5) : CJ 4 w x (p.G ^ 200 * A) :=
    (jet_unit (p.ker.jet_filt hW.smooth (by pay)
      (fun _ hz => hb _ (err_chain hz hx (by pay))) 4) (by pay) (by pay)).weaken (by pay [ha])
  have α x (hx : ‖x - y‖ ≤ p.L ^ᵣ -10) :
      Nearby p w w x (p.G ^ 200 * A) := {
    sol := hw
    smooth := hw.smooth
    jet := fun _ hz => (jw _ (err_chain hz hx (by pay))).order (by decide)
    err := fun _ _ => by pay [ha]
  }
  have htop := d.α.sm_top o hw.smooth
  -- Trade some accuracy from α to enlarge the Nearby budget
  -- for β: p.L^-180 times (at most) p.G^200 can be absorbed by
  -- p.L^-300 times p.L^122; can still afford the resulting
  -- p.L^-180 times p.L^122 at the end.
  have β : Nearby p (d.α.run o w) V y (p.L ^ 122 * A) := {
    sol := (d.α.nice_run o).sol hw
    smooth := hw.smooth.add (sm_curl htop)
    jet := by
      intro x hx
      have j := jw x (by pay [hx])
      exact ((j.order (by decide)).add
        ((d.α.jet_top o le_rfl j).curl (k := 3) zero_lt_one)).weaken (by pay [ha])
    err := fun x hx => (d.α.effective o (α x hx)).trans (by pay [ha])
  }
  have he : d.predict o W y = V y + curl (d.β.top o V) y := by
    change w y + curl (fun x => d.α.top o w x + d.β.top o w x) y = _
    unfold V
    rw [curl_op.add (dd htop) (dd (d.β.sm_top o hw.smooth)), d.pot_cancel o hw.smooth, add_assoc]
  rw [he]
  exact (d.β.effective o β).trans (by pay [ha])

end Duo

/-! ### Comparing nine pulses -/

private def Eligible (p : CycleData) : Op → Prop
  | .heat r => r ∈ Icc p.q⁻¹ p.kickHeat
  | .sine a => Ready p a

private def model (p : CycleData) (o : R3) : Op → VF → VF
  | .heat r => filterK p.N r
  | .sine a => a.push o

private theorem Eligible.sol {a : Op} (h : Eligible p a) (o) (hw : Sol W) :
    Sol (model p o a W) := by
  cases a with
  | heat => exact p.ker.sol_filt hw _
  | sine => exact (Ready.nice h o).sol hw

namespace Duo
variable (d : Duo p)

private theorem eligible (i) : Eligible p (d.pulse i) := by
  have hp : Eligible p (.heat p.postHeat) := ⟨by pay, by pay⟩
  unfold pulse
  split
  · exact ⟨by pay, by pay⟩
  · exact d.α.ready_start
  · exact d.α.ready_swell
  · exact d.α.ready_finish
  · exact hp
  · exact d.β.ready_start
  · exact d.β.ready_swell
  · exact d.β.ready_finish
  · exact hp

theorem good (i) : Op.Good p.q (d.pulse i) := by
  have h := d.eligible i
  generalize d.pulse i = a at *
  cases a with
  | heat => exact ⟨h.1, h.2.trans (by pay)⟩
  | sine => exact Ready.good h

private def series (o : R3) (W : VF) : ℕ → VF
  | 0 => W
  | i + 1 => model p o (d.pulse i) (series o W i)

private theorem series_end (o) (W : VF) : d.series o W 9 = d.run o W := rfl

end Duo

namespace Stage
variable (s : Stage p)

/-- Frozen mask location when testing near the given center. -/
def knob (z : R3) := s.R⁻¹ • z

/-- A test point y near an interior center z. -/
def Near (z y : R3) : Prop :=
  ‖z‖ ≤ s.S ∧ ‖y - z‖ ≤ s.E ^ᵣ 0.5

theorem room {z y x} (hy : s.Near z y) (hx : ‖x - y‖ ≤ p.win) :
    ‖x‖ ≤ 1.1 * s.S ∧ ‖z - x‖ ≤ s.E := by
  have h := err_chain hx hy.2 (by pay [] : _ ≤ s.E)
  constructor
  · refine norm_via z ((add_le_add h hy.1).trans ?_)
    have : s.E ≤ 0.1 * s.S := by pay []
    linarith
  · rwa [norm_sub_rev]

/-- A primitive at these scales. -/
abbrev Step :=
  Primitive p.N s.E p.q s.D s.R s.S

/-! #### Propagating errors

Bounds measured with a common weight L: value and (after
the first pulse) two jets of the model controlled by L,
and physical error by L times the negative-power accuracy.
-/

private structure Close (W Z : VF) (x : R3) (L : ℝ) : Prop where
  size : ‖Z x‖ ≤ L
  err : ‖W x - Z x‖ ≤ s.E ^ᵣ -2.99 * L

variable {M L : ℝ} {x z : R3} {W' Z : VF}

private theorem heat_step {r} (hr : r ∈ Icc p.q⁻¹ p.kickHeat)
    (step : s.Step (.heat r) W W')
    (hw : Sm W) (hz : Sm Z) (hb : SupLe W M)
    (hl : 0 ≤ L)
    (ht : negligible p.N * M ≤ s.E ^ᵣ -2.99 * L)
    (hx : ‖x‖ ≤ 1.1 * s.S)
    (near : ∀ y, ‖y - x‖ ≤ p.F ^ᵣ -6 → Close s W Z y L) :
    CJ 2 (filterK p.N r Z) x (p.q ^ 1000 * L) ∧
    ‖W' x - filterK p.N r Z x‖ ≤ s.E ^ᵣ -2.99 * (p.q ^ 1000 * L) := by
  obtain ⟨lo, hi⟩ := hr
  constructor
  · exact (jet_unit (p.ker.jet_filt hz (by pay [lo])
      (fun y hy => (near y (by pay [lo, hi, hy])).size) _)
      (by pay [lo]) (by pay [hi])).weaken (by pay [lo, hl])
  · have close y (hy : ‖y - x‖ ≤ radius p.N * r) :=
      near y (by pay [hy, lo, hi])
    have hd : ‖filterK p.N r W x - filterK p.N r Z x‖ ≤ s.E ^ᵣ -2.99 * L := by
      rw [← congrFun (p.ker.filt_sub hw.continuous hz.continuous r)]
      exact p.ker.filt_le (by pay [lo]) (fun y hy => (close y hy).err)
    have hn y (hy : ‖y - x‖ ≤ radius p.N * r) : ‖W y‖ ≤ 4 * L :=
      norm_via (Z y) (by pay [(close y hy).size, (close y hy).err])
    exact err_chain (step.heat rfl hb x hx hn) hd (by pay [hl, ht])

private theorem propagate {a} (ha : Eligible p a) (step : s.Step a W W')
    (hw : Sm W) (hz : Sm Z) (hb : SupLe W M)
    (hl : 0 ≤ L)
    (ht : negligible p.N * M ≤ s.E ^ᵣ -2.99 * L)
    (hx : ‖x‖ ≤ 1.1 * s.S) (hd : ‖z - x‖ ≤ s.E)
    (near : ∀ y, ‖y - x‖ ≤ p.F ^ᵣ -6 →
      Close s W Z y L ∧ ((∃ b, a = .sine b) → CJ 2 Z y L)) :
    CJ 2 (model p (s.knob z) a Z) x (p.q ^ 1000 * L) ∧
    ‖W' x - model p (s.knob z) a Z x‖ ≤ s.E ^ᵣ -2.99 * (p.q ^ 1000 * L) := by
  cases a with
  | heat => exact s.heat_step ha step hw hz hb hl ht hx (fun y hy => (near y hy).1)
  | sine b =>
    change Ready p b at ha
    have hf := ha.pre_small (s.knob z) x
    constructor
    · exact (ha.jet_push ((near _ (hf.trans (by pay []))).2 ⟨_, rfl⟩)).weaken (by pay [hl])
    · refine (step.sine rfl hb x hx z hd hz (L := 9 * L) (δ := s.E ^ᵣ -2.99 * L)
        (fun y hy => ?_)).trans (by pay [hl, ht])
      have h := near y (err_chain hy hf (by pay []))
      exact ⟨lower2 (h.2 ⟨_, rfl⟩), h.1.err⟩

private def band (p : CycleData) (i : ℕ) :=
  p.win / 4 ^ i

private theorem band_bounds {i : ℕ} (hi : i ≤ 9) :
    p.F ^ᵣ -6 ≤ band p i ∧ band p i ≤ p.win := by
  have hlo : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by pay)
  have hup : (4 : ℝ) ^ i ≤ 4 ^ 9 := pow_le_pow_right₀ (by pay) hi
  unfold band
  exact ⟨by pay, by pay⟩

private theorem band_step {i : ℕ} (hi : i < 9) :
    p.F ^ᵣ -6 + band p (i + 1) ≤ band p i := by
  have he : band p (i + 1) = band p i / 4 := by
    unfold band
    rw [pow_succ, div_mul_eq_div_div]
  pay [he, (band_bounds (p := p) (i := i + 1) hi).1]

/-- Comparison of physical pair and frozen pair at an interior point. -/
theorem discrepancy (d : Duo p) (W : ℕ → VF)
    (step : ∀ i, i < 9 → s.Step (d.pulse i) (W i) (W (i + 1)))
    (hw : ∀ i, i < 9 → Sol (W i))
    (glob : ∀ i, i < 9 → SupLe (W i) M)
    {y} (hy : s.Near z y)
    (locality : ∀ x, ‖x - y‖ ≤ p.win → ‖W 0 x‖ ≤ A) :
    ‖W 9 y - d.run (s.knob z) (W 0) y‖ ≤
      s.E ^ᵣ -2.98 * A + fee p.N ^ 50 * M := by
  let Z := d.series (s.knob z) (W 0)
  let a := A + fee p.N ^ 60 * M
  let L (i : ℕ) := (p.q ^ 1000) ^ i * a
  have hm := (glob 0 (by decide)).nonneg
  have ha := (norm_nonneg _).trans (locality y (by pay []))
  have low i : a ≤ L i := by
    have hh : 1 ≤ (p.q ^ 1000) ^ i := one_le_pow₀ (by pay [])
    pay [hm, ha, hh]
  suffices aux : ∀ i, i ≤ 9 → Sol (Z i) ∧ ∀ x, ‖x - y‖ ≤ band p i →
      s.Close (W i) (Z i) x (L i) ∧ (i ≠ 0 → CJ 2 (Z i) x (L i)) by
    have hb := (band_bounds (p := p) (i := 9) le_rfl).1
    rw [← d.series_end]
    exact ((aux 9 le_rfl).2 y (by pay [hb])).1.err.trans (by pay [hm, ha])
  intro i
  induction i with
  | zero =>
    have hz : Z 0 = W 0 := rfl
    rw [hz]
    refine fun _ => ⟨hw 0 (by decide), fun x hx =>
      ⟨⟨?_, ?_⟩, fun hn => absurd rfl hn⟩⟩
    · exact (locality x (by simpa [band] using hx)).trans (by pay [hm, ha, low 0])
    · pay [hm, ha, low 0]
  | succ i ih =>
    intro hi
    obtain ⟨hzi, hf⟩ := ih (Nat.le_of_succ_le hi)
    have hz : Z (i + 1) = model p (s.knob z) (d.pulse i) (Z i) := rfl
    have hl : L (i + 1) = p.q ^ 1000 * L i := by unfold L; rw [pow_succ', mul_assoc]
    rw [hz, hl]
    have he := d.eligible i
    refine ⟨he.sol _ hzi, ?_⟩
    intro x hx
    obtain ⟨room, dist⟩ := s.room hy (hx.trans (band_bounds hi).2)
    obtain ⟨jet, err⟩ := s.propagate he (step i hi) (hw i hi).smooth hzi.smooth (glob i hi)
      (L := L i) (by pay [low i, hm, ha]) (by pay [low i, hm, ha])
      room dist (fun t ht => by
        obtain ⟨hc, hj⟩ := hf t (err_chain ht hx (band_step hi))
        refine ⟨hc, fun ⟨_, heq⟩ => hj ?_⟩
        intro hn
        subst i
        cases heq)
    exact ⟨⟨jet.norm_le, err⟩, fun _ => jet⟩

end Stage
end VorticityPreparation.LocalizedVorticity.Cycle.CycleData

end

end OAI.MathematicalPhysics.NavierStokes
