module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Render
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Sleeve

/-!
# Resonant operator in the reversal band

We build the operator from cubic secular coefficients, not just by
representing an arbitrary lift of the resonant equation. This way we
get an exact identity to use in time windows: the Jacobi response
is a function of the *same* cubic coefficients.

* Clock: time shifts and the wall criterion
* Pulse: cubic selection and the leakage band
* Pairing: reading the cubic response against waves using the quartic
* Meter: rough-band Hamiltonian, a Rotor as in the rendering lemma
* Prices and analyticity required by the rendering lemma, from pump
  data regularity

Thus this is the B component for the secular splice, in the
construction of ADS passive readout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean

/-!
## Time shift conventions for secular coefficients
-/

section

open ADS.Tree (cis)
open Ward GMode

private theorem adv_wall [TT.Theory] {x y} (hx : Rapid x) (hy : Rapid y) (s : ℝ)
    (h : ∀ i : GMode, coeff y i = cis (-(i.freq : ℝ) * s) * coeff x i)
    (t : ℝ) (n : S2) : Grav.wall x (t+s,n) = Grav.wall y (t,n) := by
  suffices e : ∀ p : S3, graviton x (t+s,p) = graviton y (t,p) from by
    simp only [Grav.wall, TT.trace, e]
  intro p
  apply (Pi.hasSum.mp (TT.Theory.hasSum_graviton hx) _).unique
  refine (Pi.hasSum.mp (TT.Theory.hasSum_graviton hy) _).congr_fun ?_
  intro i
  simp only [Pi.smul_apply, TT.Theory.graviton_fock, ← coeff_apply, h, smul_smul]
  rw [mul_comm _ (coeff x i), mul_assoc (coeff x i), cis, ← Complex.exp_add]
  push_cast
  congr 3
  rw [mul_add, add_comm]
  simp only [neg_mul, mul_neg, mul_assoc]

private theorem adv_exists [SchAPI] [OscAPI] {x} (hx : Rapid x) (s : ℝ) :
    ∃ y, Grav.State y ∧ ∀ i : GMode, coeff y i = cis (-(i.freq : ℝ) * s) * coeff x i := by
  have hr := rapid_coeff hx
  have a : RapidSeq weight (fun i => cis (-(i.freq : ℝ) * s) * coeff x i) :=
    ⟨hr.one_le, fun k => by simpa only [norm_mul, Tree.norm_cis, one_mul] using hr.bound k⟩
  exact ⟨_, state_synth a, congrFun (coeff_synth a)⟩

section
variable [SchAPI] [OscAPI] [TT.Theory]

private theorem adv_pair {a : GravPair} (ha : a.State) (s : ℝ) :
    ∃ b : GravPair, b.State ∧ StepT s a b ∧
      ∀ i : Tone, chord i.data b = cis (i.freq * s) * chord i.data a := by
  obtain ⟨y,hy,ey⟩ := adv_exists ha.pos.rapid s
  obtain ⟨z,hz,ez⟩ := adv_exists ha.neg.rapid s
  refine ⟨(y, star z), ⟨hy, ?_⟩, ?_, ?_⟩
  · simpa only [star_star]
  · funext ⟨t,n⟩
    simp only [RSec.wallShift, TT.Theory.wall_eq, TT.bar, Pi.add_apply, star_star,
      adv_wall ha.pos.rapid hy.rapid s ey, adv_wall ha.neg.rapid hz.rapid s ez]
  · rintro ⟨_ | _,i⟩
    · simp only [chord_pos, star_star, ← coeff_apply, ez i, map_mul, Tree.conj_cis,
        neg_mul, neg_neg, Tone.freq, Tone.vol, Int.cast_natCast]
    · simp only [chord_neg, ← coeff_apply, ey i, Tone.freq, Tone.vol,
        Int.cast_neg, Int.cast_natCast]

theorem stepT_iff {a b : GravPair} (ha : a.State) (hb : b.State) (s : ℝ) :
    StepT s a b ↔ ∀ i : Tone, chord i.data b = cis (i.freq * s) * chord i.data a := by
  obtain ⟨u,hu,step,eq⟩ := adv_pair ha s
  constructor
  · intro h
    rwa [TT.Theory.wall_inj hb hu ((Eq.symm h).trans step)]
  · intro h
    rwa [chord_ext hb hu fun i => (h i).trans (eq i).symm]

end

lemma Tone.cis_pi (i : Tone) : cis (i.freq * Real.pi) = -(i.parity : ℂ) := by
  rcases i with ⟨_ | _, i⟩
  · simp only [Tone.freq, Tone.vol, GMode.freq, Tone.parity,
      Int.cast_natCast, Tree.cis_nat_mul, Tree.cis_pi, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, pow_add]
    rw [show (-1 : ℂ) ^ 3 = -1 by norm_num, mul_neg_one]
  · simp only [Tone.freq, Tone.vol, GMode.freq, Tone.parity,
      Int.cast_neg, Int.cast_natCast, neg_mul, ← Tree.conj_cis,
      Tree.cis_nat_mul, Tree.cis_pi, map_mul, map_pow, map_neg, map_one, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, pow_add]
    rw [show (-1 : ℂ) ^ 3 = -1 by norm_num, mul_neg_one]

namespace Tune
variable [Request] [Design] [Moment]

def advance (s : ℝ) : Op := diag fun i => cis (i.freq * s)

theorem stepT_data [SchAPI] [OscAPI] [TT.Theory] (s : ℝ) (x : Tune) :
    StepT s (data x) (data (advance s x)) := by
  rw [stepT_iff (data_state _) (data_state _)]
  intro i
  rw [chord_eq, chord_eq]
  split
  · rfl
  · rw [mul_zero]

theorem advance_pi (x : Tune) : advance Real.pi x = - inv x := by
  have h (i : Cal) : cis (i.freq * Real.pi) = -(i.parity : ℂ) := i.tone.cis_pi
  ext i
  change cis _ * _ = -(_ * _)
  rw [h i, neg_mul]

end Tune

end

/-!
## The cubic response and frequency selection
-/

section

namespace Tune
open Ward Ward.MetricTheory
open ADS.Tree (cis)

variable [Request] [Design] [Moment] [SecMetric]

def surge (x y z : Tune) : GravPair := sec3 (data x) (data y) (data z)

variable [SecNorm] [MetricTheory] [OscAPI]

theorem surge_state (x y z : Tune) : (surge x y z).State :=
  state4 (data_state x) (data_state y) (data_state z)

theorem surge_rev (x y z : Tune) : (surge x y z).flip = surge (rev x) (rev y) (rev z) := by
  rw [surge, surge, rev_data, rev_data, rev_data,
    flip4 (data_state _) (data_state _) (data_state _)]

theorem surge_swap (x y z : Tune) : surge x y z = surge y x z :=
  swap4 (data_state x) (data_state y) (data_state z)

theorem surge_cycle (x y z : Tune) : surge x y z = surge y z x :=
  cycle4 (data_state x) (data_state y) (data_state z)

theorem surge_add (x u y z : Tune) : surge (x+u) y z = surge x y z + surge u y z := by
  rw [surge, map_add, add4 (data_state _) (data_state _) (data_state _) (data_state _)]; rfl

theorem surge_smul (c : ℂ) (x y z : Tune) : surge (c • x) y z = c • surge x y z := by
  rw [surge, map_smul, smul4 c (data_state _) (data_state _) (data_state _)]; rfl

variable [SchAPI]

/-- Full-cycle secular coefficient contracted with the background
twice. Derivative normalization: here `sec3`, without factorials.
The clip discards output spilling past the medium cutoff. -/
def pulse (v : Tune) : Op := LinearMap.toContinuousLinearMap {
  toFun x := clip (surge x v v)
  map_add' _ _ := by rw [surge_add, clip_add (surge_state ..) (surge_state ..)]
  map_smul' _ _ := by rw [surge_smul, clip_smul]; rfl }

theorem pulse_apply (v x : Tune) : pulse v x = clip (surge x v v) := rfl

theorem pulse_rev (v x : Tune) : rev (pulse v x) = pulse (rev v) (rev x) := by
  rw [pulse_apply, ← clip_flip, surge_rev]; rfl

section
variable [TT.Theory]

theorem chord_advance (i : Tone) (s : ℝ) (x y z : Tune) :
    chord i.data (surge (advance s x) (advance s y) (advance s z)) =
      cis (i.freq * s) * chord i.data (surge x y z) :=
  (stepT_iff (surge_state x y z) (surge_state ..) _).mp
    (time4 (data_state x) (data_state y) (data_state z) (data_state _) (data_state _)
      (data_state _) (stepT_data _ _) (stepT_data _ _) (stepT_data _ _)) i

theorem pulse_advance (v : Tune) (s : ℝ) (x : Tune) :
    advance s (pulse v x) = pulse (advance s v) (advance s x) := by
  ext i; exact (chord_advance i.tone s x v v).symm

end

omit [SchAPI] in
theorem surge_neg (x y z : Tune) : surge (-x) y z = -surge x y z := by
  simpa only [neg_one_smul] using surge_smul (-1) x y z

theorem pulse_neg (v x : Tune) : pulse (-v) x = pulse v x := by
  rw [pulse_apply, pulse_apply, surge_cycle, surge_neg, surge_cycle, surge_neg, neg_neg, surge_cycle]

theorem pulse_inv [TT.Theory] (v x : Tune) : inv (pulse v x) = pulse (inv v) (inv x) := by
  simpa only [advance_pi, pulse_neg, map_neg, neg_inj] using pulse_advance v Real.pi x

/-- Reduce nonvanishing to some mode in the first argument. -/
private theorem spill {i : Tone} {x y z : Tune} (h : chord i.data (surge x y z) ≠ 0) :
    ∃ j : Cal, x j ≠ 0 ∧ chord i.data (surge y z (one j)) ≠ 0 := by
  let f : Tune →ₗ[ℂ] ℂ := {
    toFun u := chord i.data (surge u y z)
    map_add' _ _ := by
      rw [surge_add, chord_add i.state_data (surge_state ..) (surge_state ..)]
    map_smul' _ _ := by rw [surge_smul, chord_smul]; rfl }
  change f x ≠ 0 at h
  rw [← sum_one x, map_sum] at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff] at hj
  exact ⟨j, by rwa [← surge_cycle]⟩

end Tune

private theorem freq_of_cis {u v : ℝ} (h : ∀ s : ℝ, Tree.cis (u*s) = Tree.cis (v*s)) :
    u = v := by
  by_contra ne
  let s := Real.pi / (u-v)
  have : u*s - v*s = Real.pi := by rw [← sub_mul]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
  have hh := congrArg Tree.cis this
  rw [Tree.cis_sub, h s, div_self (Tree.cis_ne_zero _), Tree.cis_pi] at hh
  norm_num at hh

private theorem tone_mag (i : Tone) : |(i.freq : ℝ)| = i.vol := by
  rcases i with ⟨_ | _, i⟩ <;> simp [Tone.freq]

variable [Request] [Design] [Moment]

private theorem amp_mag {x : Tune} {p : ℝ} (hx : Tune.cut p x = x)
    {i : Cal} (h : x i ≠ 0) : |(i.freq : ℝ)| ≤ p := by
  rw [Cal.freq, tone_mag]
  by_contra hn
  change ¬ (i.vol : ℝ) ≤ p at hn
  rw [← hx, Tune.cut_apply, ite_eq_right hn] at h
  exact h rfl

namespace Tune
variable [SecMetric] [SecNorm] [Ward.MetricTheory] [SchAPI] [OscAPI] [TT.Theory]

theorem surge_moves {p : ℝ} {v : Tune} (hv : cut p v = v)
    {i : Tone} {j : Cal} (h : chord i.data (surge (one j) v v) ≠ 0) :
    |(i.freq : ℝ) - j.freq| ≤ 2*p := by
  rw [surge_cycle] at h
  obtain ⟨k,hk,h2⟩ := spill h
  obtain ⟨l,hl,h3⟩ := spill h2
  have he : (i.freq : ℝ) = j.freq + k.freq + l.freq := by
    refine freq_of_cis fun s => mul_right_cancel₀ h3 ?_
    rw [← chord_advance]
    simp only [advance, diag_one, add_mul, Tree.cis_add]
    rw [surge_smul, surge_cycle, surge_smul, surge_cycle, surge_smul, surge_cycle]
    simp only [chord_smul, mul_assoc]
  rw [he, add_assoc, add_sub_cancel_left, two_mul]
  exact (abs_add_le ..).trans (add_le_add (amp_mag hv hk) (amp_mag hv hl))

theorem pulse_narrow {v : Tune} {p : ℝ} (hv : cut p v = v) (hp : 2*p ≤ low) :
    Narrow (pulse v) := by
  intro i j h
  by_contra ne
  exact not_lt_of_ge ((surge_moves hv (i := i.tone) (j := j) ne).trans hp) h

/-- Interior sub-band has no secular leakage. -/
theorem data_pulse {p q : ℝ} {v x : Tune} (hv : cut p v = v) (hx : cut q x = x)
    (gap : 2*p + q ≤ mid) : data (pulse v x) = surge x v v := by
  apply chord_ext (data_state _) (surge_state ..)
  intro i
  rw [chord_eq]
  split
  · rfl
  rename_i hi
  symm
  by_contra ne
  obtain ⟨j,hj,h2⟩ := spill ne
  rw [← surge_cycle] at h2
  apply hi
  rw [← tone_mag, ← sub_add_cancel (i.freq : ℝ) (j.freq : ℝ)]
  exact (abs_add_le ..).trans
    ((add_le_add (surge_moves hv h2) (amp_mag hx hj)).trans gap)

end Tune

end

/-!
## Pairing the resonant term
-/

section

namespace Tune
open Ward

variable [Request] [Design] [Moment]

section
variable [SecNorm]

def quad (x y z w : Tune) : ℂ := actualB (data x).1 (data y).1 (data z).1 (data w).1

variable [BulkTheory] [OscAPI]

omit [SecNorm] [BulkTheory] in
private theorem rd (x : Tune) : Rapid (data x).1 := (data_state x).pos.rapid

theorem quad_swap (x y z w : Tune) : quad x y z w = quad y x z w :=
  BulkTheory.quartic.swap (rd x) (rd y) (rd z) (rd w)

theorem quad_herm (x y z w : Tune) : quad x y z w = conj (quad z w x y) :=
  BulkTheory.quartic.herm (rd x) (rd y) (rd z) (rd w)

theorem quad_last (x y z w : Tune) : quad x y z w = quad x y w z := by
  rw [quad_herm, quad_swap z w, ← quad_herm]

theorem quad_add (x u y z w : Tune) :
    quad (x+u) y z w = quad x y z w + quad u y z w := by
  rw [quad, map_add]
  exact BulkTheory.quartic.add (rd x) (rd u) (rd y) (rd z) (rd w)

end

theorem real.apo_eq {x : Tune} (hx : real x) : apo (data x).1 = data x := by
  refine Prod.ext rfl ?_
  change star _ = _
  rw [← hx.back, star_star]

private theorem polar (F : Tune → Tune → Tune → ℂ)
    (cyc : ∀ x y z, F x y z = F y z x)
    (add : ∀ x u y z, F (x+u) y z = F x y z + F u y z)
    (diag : ∀ x, real x → F x x x = 0)
    {x y : Tune} (hx : real x) (hy : real y) : F x y y = 0 := by
  have ad (v u : Tune) (hv : real v) (hu : real u) : real (v+u) := by rw [real, map_add, hv, hu]
  have pair {v : Tune} (hv : real v) : F v y y + F y v v = 0 := by
    have e := diag _ (ad _ _ hv hy)
    rw [add, ← cyc, ← cyc _ y (v+y), add, add,
      ← cyc (v+y) v v, ← cyc (v+y) y v, ← cyc (v+y) v y, ← cyc (v+y) y y,
      add, add, add, add, diag _ hv, diag _ hy,
      ← cyc v y y, cyc y v y, ← cyc y v v, cyc v y v] at e
    linear_combination e/3
  have e := pair (ad _ _ hx hx)
  rw [add, cyc y, add, cyc x (x+x), add, cyc x y x] at e
  linear_combination 2 * (pair hx) - e/2

variable [SecNorm] [SecMetric] [BulkTheory] [MetricTheory] [OscAPI] [SchAPI]

theorem ip_surge {x v : Tune} (hx : real x) (hv : real v) (w : Tune) :
    ip2 (data w).1 (surge x v v).1 =
      4 * Complex.I * (2 * quad x v v w + quad v v x w) := by
  let F (x y z : Tune) := ip2 (data w).1 (surge x y z).1 -
    4 * Complex.I * (quad x y z w + quad y z x w + quad z x y w)
  suffices F x v v = 0 by
    dsimp only [F] at this
    rw [quad_swap v x, add_right_comm, ← two_mul, sub_eq_zero] at this
    exact this
  refine polar F ?_ ?_ ?_ hx hv
  · intro a b c
    dsimp only [F]
    rw [surge_cycle, add_assoc, add_comm (quad a b c w)]
  · intro a u b c
    dsimp only [F]
    rw [surge_add, Prod.fst_add,
      (rd w).ip2_add_right (surge_state ..).pos.rapid (surge_state ..).pos.rapid,
      quad_add, quad_herm b c (a+u), quad_add, map_add, ← quad_herm, ← quad_herm,
      quad_swap c (a+u), quad_add, quad_swap a c, quad_swap u c]
    rw [add_add_add_comm (quad a b c w), add_add_add_comm _ _ (quad c a b w),
      mul_add, add_sub_add_comm]
  · intro a ha
    have e := MetricTheory.diagonal (data_state a).pos (data_state w).pos
    rw [ha.apo_eq] at e
    change ip2 _ (surge a a a).1 = _ * quad a a w a at e
    dsimp only [F]
    rw [e, quad_last a a w a]
    ring

omit [BulkTheory] in
theorem inner_pulse {v x w : Tune} (hv : real v) (hx : real x) (hw : real w) :
    ⟪w, pulse v x⟫_ℂ = ((2 * (ip2 (data w).1 (surge x v v).1).re : ℝ) : ℂ) := by
  have e : star (surge x v v).2 = (surge x v v).1 :=
    congrArg Prod.fst (show (surge x v v).flip = _ by rw [surge_rev, hx, hv])
  rw [pulse_apply, inner_clip (surge_state ..), chord, hw.back, e, Complex.add_conj]

theorem half_pulse {v x w : Tune} (hv : real v) (hx : real x) (hw : real w) :
    half w (pulse v x) = (4 * Complex.I * (2 * quad x v v w + quad v v x w)).re := by
  rw [half, inner_pulse hv hx hw, ip_surge hx hv, Complex.ofReal_re]
  rarith

theorem inner_Jpulse {v x w : Tune} (hv : real v) (hx : real x) (hw : real w) :
    ⟪w, J (pulse v x)⟫_ℂ =
      ((8 * (2 * quad x v v w + quad v v x w).re : ℝ) : ℂ) := by
  rw [← neg_neg ⟪w, _⟫_ℂ, ← J_inner, inner_pulse hv hx hw.J,
    J_data, ip2_smul_left, map_neg, Complex.conj_I, neg_neg,
    ip_surge hx hv, ← Complex.ofReal_neg, Complex.I_mul_re,
    mul_comm (4:ℂ) Complex.I, mul_assoc, Complex.I_mul_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    mul_neg, neg_neg, ← mul_assoc, show (2:ℝ)*4=8 by norm_num]

omit [SecNorm] [SecMetric] [BulkTheory] [MetricTheory] [OscAPI] [SchAPI] in
private theorem via_real {A : Op}
    (h : ∀ {x y}, real x → real y → ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ)
    (x y : Tune) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  have a {z : Tune} (hz : real z) : ⟪A x, z⟫_ℂ = ⟪x, A z⟫_ℂ := by
    rw [← re_im x, im, map_add, map_smul A, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, h (real_re _) hz, h (real_re _) hz]
  rw [← re_im y, im, map_add, map_smul A, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, a (real_re _), a (real_re _)]

theorem proper_Jpulse [TT.Theory] {v : Tune} (hv : real v) (he : inv v = v) :
    Proper (J.comp (pulse v)) where
  symm := via_real fun {x y} hx hy => by
    rw [← inner_conj_symm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_Jpulse hv hx hy, inner_Jpulse hv hy hx, Complex.conj_ofReal,
      quad_herm x, quad_swap v y, quad_last y, quad_last v v x y]
    simp
  rev x := by
    change rev (J (pulse v x)) = _
    rw [rev_J, pulse_rev, hv]; rfl
  inv x := by
    change inv (J (pulse v x)) = _
    rw [inv_J, pulse_inv, he]; rfl

end Tune
end

/-!
## The medium-band Hamiltonian before smoothing
-/

section

open Tune

variable [Request] [Design]

section
variable [Moment]

/-- Raw data for the medium-band operator at an observation time. -/
structure Meter where
  rate : ℝ
  d0 : ℝ
  «ω» : V 3
  wave : Tune

namespace Meter
variable (m : Meter)

structure Nice : Prop where
  real : real m.wave
  even : inv m.wave = m.wave
  band : cut (low/2) m.wave = m.wave

def rotate : Op := cardLie m.d0 m.ω

open ContinuousLinearMap (comp_apply)

private theorem proper_rotate [CombTheory] : Proper (J.comp m.rotate) where
  symm x y := by
    rw [rotate, comp_apply, J_inner, cardLie_inner, neg_neg, comp_apply, cardLie_J]
  rev x := by rw [comp_apply, comp_apply, rotate, cardLie_rev, rev_J]
  inv x := by rw [comp_apply, comp_apply, rotate, cardLie_inv, inv_J]

private theorem narrow_rotate : Narrow m.rotate := by
  intro i j h
  apply cardLie_of_ne
  intro eq
  rw [eq, sub_self, abs_zero] at h
  exact low_pos.not_gt h

private theorem narrow_J {A : Op} (h : Narrow A) : Narrow (J.comp A) :=
  fun i j d => by rw [comp_apply, J_apply, h _ _ d, mul_zero]

variable [OptNorm] [SecNorm] [SecMetric] [Ward.MetricTheory] [OscAPI] [SchAPI]

/-- Hamiltonian. The generator of past evolution is `J` times this.
The secular contribution has a minus sign in the past generator. -/
def motor : Op :=
  m.rate • ((8 * qOpt)⁻¹ • J.comp (pulse m.wave) - J.comp m.rotate)

theorem J_motor (x : Tune) :
    J (m.motor x) = m.rate • (m.rotate x - (8 * qOpt)⁻¹ • pulse m.wave x) := by
  rw [motor, smul_apply, sub_apply, smul_apply, J.map_smul_of_tower, map_sub,
    J.map_smul_of_tower, comp_apply, comp_apply, J_J, J_J, smul_neg, neg_sub_neg]

variable {m} [TT.Theory]

theorem Nice.proper [Ward.BulkTheory] [CombTheory] (h : Nice m) : Proper m.motor :=
  properSub.smul_mem _ (properSub.sub_mem
    (properSub.smul_mem _ (proper_Jpulse h.real h.even)) m.proper_rotate)

theorem Nice.narrow (h : Nice m) : Narrow m.motor :=
  narrowSub.smul_mem _ (narrowSub.sub_mem
    (narrowSub.smul_mem _ (narrow_J (pulse_narrow h.band (by rarith)))) (narrow_J m.narrow_rotate))

end Meter
end

open Ultra ZoomCalc Pack

variable [Block] [OptNorm]

namespace Staff

def drift (f : Staff) (y : WallOsc) : WallOsc := KC.I • (f.d0 • wEnergy y + wAng f.ω y)

variable [SecNorm]

def cubic (x y : WallOsc) : WallOsc := KC.I • ((2 : K) • G3 y x x + G3 x x y)

theorem rhs_eq (f : Staff) (t : K) (y : WallOsc) :
    f.rhs t y = f.rate • (f.drift y - cubic (f.wave t) y) := by
  rw [Staff.rhs, smul_comm, neg_smul, smul_sub, smul_sub,
    neg_sub, sub_sub_eq_add_sub, add_comm]
  rw [drift, cubic, ← smul_add]

theorem ip_cubic [QuarticTheory] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y)
    (hz : SoftZ z) : kip2 z (cubic x y) = KC.I * (2 * B y x x z + B x x y z) := by
  rw [cubic, kip2_smul_right, two_smul, kip2_add_right, kip2_add_right,
    kip2_G3 hy hx hx hz, kip2_G3 hx hx hy hz, two_mul]

theorem ip_rhs (f : Staff) (t : K) (x y : WallOsc) :
    ipR x (f.rhs t y) =
      f.rate * (ipR x (f.drift y) - ipR x (cubic (f.wave t) y)) := by
  rw [rhs_eq, ipR, kip2_real_right, kip2_sub_right, KC.smul_re, KC.sub_re]
  rfl

end Staff

/-- Rough data playing the sector in zoom. -/
structure Pilot (f : Staff) (m : ∀ [UIdx], ℝ → Meter) : Prop where
  nice [UIdx] (t) : (m t).Nice
  wave {t} {s : Hy ℝ} : Reads t s → Sings (f.wave t) (m s).wave
  rate {t : K} {s : Hy ℝ} : Reads t s → Reads f.rate (m s).rate
  d0 {t : K} {s : Hy ℝ} : Reads t s → Reads f.d0 (m s).d0
  omega {t : K} {s : Hy ℝ} : Reads t s → Reads f.ω (m s).ω

variable [SecNorm] [SecMetric] [Ward.MetricTheory] [OscAPI] [SchAPI]
variable [BridgeTheory] [QuarticTheory] [Ward.BulkTheory]

omit [Request] [Design] [Block] [SecNorm] [SecMetric] [Ward.MetricTheory] [OscAPI]
  [SchAPI] [BridgeTheory] [QuarticTheory] [Ward.BulkTheory] in
private theorem scale (a b : ℂ) :
    (Complex.I * (2 * (a / (2 * qOpt)) + b / (2 * qOpt))).re =
      (8*qOpt)⁻¹ * (4 * Complex.I * (2 * a + b)).re := by
  rw [← mul_div_assoc, ← add_div, ← mul_div_assoc,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_re]
  rw [mul_assoc, Complex.mul_re (4:ℂ), Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, div_eq_mul_inv, mul_inv, mul_inv]
  rarith

theorem reads_cubic {x y z : WallOsc} {v w r : BTune} (hx : Sings x v)
    (hy : Sings y w) (hz : Sings z r) :
    Reads (ipR z (Staff.cubic x y)) (r.half ((8 * qOpt)⁻¹ • pulse v w)) := by
  rw [ipR, Staff.ip_cubic hx.soft hy.soft hz.soft]
  refine (Reads.I.mul (((Reads.ofNat 2).mul (reads_B hy.lift hx.lift hx.lift hz.lift)).add
    (reads_B hx.lift hx.lift hy.lift hz.lift))).re.congr ?_
  filter_upwards [hx.real,hy.real,hz.real] with _ a b c
  rw [scale, half_mul, half_pulse a b c]; rfl

theorem Pilot.rotor [PianoTheory] [TT.Theory] [CombTheory]
    {f : Staff} {m : ∀ [UIdx], ℝ → Meter} (h : Pilot f m) :
    Score.Rotor f (fun t => (m t).motor) where
  proper t := (h.nice t).proper
  band t := (h.nice t).narrow
  weak {t s x v y w} ht hx hy := by
    have a : Sings (f.drift y) ((m s).rotate w) := {
      real := by
        filter_upwards [hy.real] with _ hw
        exact hw.cardLie ..
      lift := lift_cardLie hy.real hy.lift (h.d0 ht) (h.omega ht) }
    rw [Staff.ip_rhs]
    refine ((h.rate ht).mul ((hx.half a).sub (reads_cubic (h.wave ht) hy hx))).congr ?_
    refine .of_forall ?_
    intro
    rw [Meter.J_motor, half_mul _ _ (m s).rate]
    simp only [half, inner_sub_right, Complex.sub_re, ← mul_sub]

end

/-!
## Operator estimates
-/

open Ultra ZoomCalc Pack Tune

variable [Request] [Design] [Block]

theorem c_low_height : (c 175 : ℝ) < height := by unfold height Years.chi; price []

theorem height_small : 10^100 * height < s 600 := by unfold height Years.chi; price []

theorem height_pos : 0 < height := (show 0 < (c 175 : ℝ) by price []).trans c_low_height

variable [Loom] [OptNorm]
namespace Fabric

/-- Assemble the parameters for the secular splice from the
pump data and a target rate. -/
def staff (f : Fabric) (r : K) : Staff := ⟨f.α, f.σ.d0, f.σ.Ω, f.wave, r⟩

def kick (f : Fabric) : K := (f.staff 0).rate

theorem speed_eq (f : Fabric) : f.speed = f.kick • f.σ := rfl

namespace Good

variable {f : Fabric} (h : f.Good)
include h

theorem reads_kick : Reads f.kick (M * Real.pi⁻¹) := by
  refine (((h.glow.pow 2).mul ((Reads.ofNat 2).mul (Reads.real qOpt))).div
    (Reads.real Real.pi) K.pi_ne_zero).congr (.of_forall ?_)
  intro
  have a := M_pos
  have b := OptNorm.pos
  rw [WStable.glow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity),
    div_eq_mul_inv]

theorem kick_price : Price (s 600) f.kick := by
  refine (reads_price h.reads_kick).mpr ?_
  have hm : RPrice (s 600) M := (RPrice.step _).congr (.of_forall (by
    intro; rw [M, stepR_eq]; rfl))
  simpa only [add_zero] using hm.mul (RPrice.const Real.pi⁻¹)

theorem sigma_price : Price (-(c 130 : ℝ)) f.σ :=
  let ⟨_,hp,hf⟩ := h.free
  hf.speed_price.mono (neg_le_neg hp)

theorem speed_price : Price ((s 600 : ℝ) - c 130) f.speed :=
  h.kick_price.smul h.sigma_price

theorem nu_price : Price ((s 600 : ℝ) - c 130) f.speed.ν :=
  (Speed.price_iff.mp h.speed_price).2.2

theorem wave_band (t : K) : Band (c 130) (f.wave t) :=
  let ⟨_,hp,hf⟩ := h.free
  (hf.wave_band _).mono hp hp

theorem wave_price (t : K) : Price (-(c 130 : ℝ)) (f.wave t) :=
  let ⟨_,hp,hf⟩ := h.free
  (hf.wave_price.mono (neg_le_neg hp)).apply _

theorem wave_hol (t) : Hol f.wave (disc Score.discFee t) := by
  obtain ⟨p,hp,hf⟩ := h.free
  intro r hr hdr
  have ph : Arc (fun u => (-r u) • f.speed.ν) :=
    Phase.arc_iff.mpr fun i => hr.neg.smul (.const (f.speed.ν i))
  have small : p ≤ Score.discFee + ((s 600 : ℝ) - c 130) := hp.trans (by
    unfold Score.discFee; price [])
  intro z
  refine hf.wave_hol ((-t) • f.speed.ν) z ph ?_
  intro u hu
  have d : High Score.discFee (r u - t) := hdr hu
  change High p (_ - _)
  rw [← sub_smul, neg_sub_neg, ← neg_sub]
  exact (d.neg.smul_price h.nu_price).mono small

end Good
end Fabric

section
variable [SecNorm] [QuarticTheory] [IntegrationTheory] [KIPTheory]
omit [Loom]

omit [QuarticTheory] [IntegrationTheory] [KIPTheory] in
private theorem poly (x y z : WallOsc) :
    ipR x (Staff.cubic z y) =
      (KC.I * (2 * kip2 x (G3 y z z) + kip2 x (G3 z z y))).re := by
  rw [Staff.cubic, ipR, kip2_smul_right, two_smul,
    kip2_add_right, kip2_add_right, two_mul]

private theorem arc_cubic {x y : WallOsc} {z : K → WallOsc}
    (hx : Band height x) (hy : Band height y) (hz : ∀ t, Band height (z t))
    (h : Arc z) : Arc (fun t => ipR x (Staff.cubic (z t) y)) := by
  simp only [poly]
  have ix := hx.softZ.integrableZ
  apply Arc.re
  refine .mul (.const _) (.add (.mul (.const _) ?_) ?_)
  · exact arc_kip2 (.const _)
      (arc_G3 (fun _ _ => hy) (fun _ _ => hz _) (fun _ _ => hz _) (.const _) h h)
      (fun _ _ => ix)
      (fun _ _ => (band_G3 height_pos.le hy (hz _) (hz _)).softZ.integrableZ)
  · exact arc_kip2 (.const _)
      (arc_G3 (fun _ _ => hz _) (fun _ _ => hz _) (fun _ _ => hy) h h (.const _))
      (fun _ _ => ix)
      (fun _ _ => (band_G3 height_pos.le (hz _) (hz _) hy).softZ.integrableZ)

private theorem cubic_part {x y z w : WallOsc}
    (hx : Band height x) (hy : Band height y)
    (hz : Band height z) (hw : Band height w)
    (px : Price (-14*height) x) (py : Price (-14*height) y)
    (pz : Price (-14*height) z) (pw : Price (-14*height) w) :
    Price (-200*height) (kip2 w (G3 x y z)) := by
  have hc : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card (Sigma (fun _ : Fin 4 => Unit)) = _
    simp [Nat.card_eq_fintype_card]
  have hb := band_G3 height_pos.le hx hy hz
  have hp := price_G3 height_pos.le hx hy hz px py pz
  refine (hw.softZ.integrableZ.price_kip2 hb.softZ.integrableZ
    (hw.price_knorm2 pw) (hb.price_knorm2 hp)).mono ?_
  rw [hc, Nat.cast_ofNat]
  rarith [height_pos]

private theorem price_cubic {x y z : WallOsc}
    (hx : Band height x) (hy : Band height y) (hz : Band height z)
    (px : Price (-14*height) x) (py : Price (-14*height) y)
    (pz : Price (-14*height) z) :
    Price (-200*height) (ipR x (Staff.cubic z y)) := by
  have l := cubic_part hy hz hz hx py pz pz px
  have r := cubic_part hz hz hy hx pz pz py px
  rw [poly, two_mul]
  simpa only [zero_add] using (Price.I.mul ((l.add l).add r)).re

end

section
omit [Loom] [OptNorm]

theorem RPrice.lie [CombTheory] {v : BTune} {t : Hy ℝ} {w : Hy (V 3)} {p q : ℝ}
    (hv : RPrice p v) (ht : RPrice q t) (hw : RPrice q w) :
    RPrice (p+q-10*height) (cardLie t w v) := by
  have z := price_mid.add ((RPrice.const (1:ℝ)).mono (neg_nonpos.mpr height_pos.le))
  refine ((((z.pow 10).mul (ht.norm.add hw.norm)).mul hv.norm).of_le_real
    (.of_forall ?_)).mono (by rw [Nat.cast_ofNat]; rarith)
  intro
  simpa only [cut_all_mid, Real.norm_eq_abs]
    using norm_cardLie_cut_le t w mid_pos.le v

theorem RPrice.half {v w : BTune} {p q : ℝ}
    (hv : RPrice p v) (hw : RPrice q w) : RPrice (p+q) (v.half w) := by
  apply (hv.norm.mul hw.norm).of_le_real
  refine .of_forall ?_
  intro
  rw [Tune.half, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)]
  have e := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm v w (𝕜:=ℂ))
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans e

end

namespace Fabric.Good

variable {f : Fabric} (h : f.Good)
include h

variable [PianoTheory] [CombTheory] [OscAPI] [SchAPI] [BridgeTheory]

private theorem drift_price (r : K) {x y} {v w : BTune}
    (hx : Sings x v) (hy : Sings y w) (hv : RPrice 0 v) (hw : RPrice 0 w) :
    Price (-200*height) (ipR x ((f.staff r).drift y)) := by
  have rt := Reads.rep f.σ.d0
  have ro := Reads.rep f.σ.Ω
  have z : Sings ((f.staff r).drift y) (cardLie (rep f.σ.d0) (rep f.σ.Ω) w) := {
    real := by
      filter_upwards [hy.real] with _ hr; exact hr.cardLie ..
    lift := lift_cardLie hy.real hy.lift rt ro }
  refine (reads_price (hx.half z)).mpr ?_
  have p := Speed.price_iff.mp h.sigma_price
  refine (hv.half (hw.lie (rt.price_norm_iff.mp p.1) (ro.price_norm_iff.mp p.2.1))).mono ?_
  unfold height Years.chi; price []

variable [SecNorm] [QuarticTheory] [IntegrationTheory] [KIPTheory]

theorem swift (r : K) : Score.Swift (f.staff r) := by
  have e : (c 130 : ℝ) ≤ height := by unfold height Years.chi; price []
  have band := fun t => (h.wave_band t).mono e e
  constructor
  · intro t x v y w hx hy
    simp only [Staff.ip_rhs]
    intro a ha hd
    exact .mul (.const _) (.sub (.const _) (arc_cubic hx.band hy.band
      (z := fun u => f.wave (a u)) (fun u => band _) (h.wave_hol t ha hd)))
  · intro t x v y w hx hy hv hw
    rw [Staff.ip_rhs]
    have px := hx.price hv
    have py := hy.price hw
    rw [zero_sub, ← neg_mul] at px py
    refine (h.kick_price.mul ((drift_price h r hx hy hv hw).sub
      (price_cubic hx.band hy.band (band t) px py
        ((h.wave_price t).mono (by rarith [height_pos, e]))))).mono ?_
    unfold Score.liftFee height Years.chi
    price []

end Fabric.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
