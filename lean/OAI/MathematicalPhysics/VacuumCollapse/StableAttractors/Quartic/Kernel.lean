module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Quartets
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Quartet kernel for the device (V K6)

Combines the scalar kernels for the squares. Two numerators: the
soft contact term, and the hard exchange term with minus sign and
division by the wave denominator. Also their smoothness, collinear
computation, cancellation in pair spectra.

* `law`: definition of the device.
* `Channel.hard_lit`: the small-transfer evaluation on a center pair.
* `Trial.settle`: matching with the physical terms of the quartic action
  identity, assuming some spectral facts. See Incident for the application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Set ER
open scoped Accelerate ComplexConjugate Real

/-! ## The quartet kernel -/

/-- A first-column jet spectrum on the directions. -/
abbrev Sky := Dir → Slots ℂ

/-- Plane coefficient normalization. -/
def lamp (a : Ten ℂ) := (Complex.I / (2 * π)) • a

def light (g : Ten ℝ) (d : X 3) (a : Ten ℂ) : Slots ℂ :=
  planeJet (cq g d) Complex.I (lamp a)

/-- The sky spectrum for incoming H. -/
def dawn (g : Ten ℝ) (H : Low.Amp) : Sky :=
  fun d => light g d (H d)

namespace Channel

/-- Sign choices producing this harmonic. -/
def weight : Channel → ℝ
  | plus => 1
  | minus => 2

variable (s : Channel)

/-- Pair amplitude for a quadratic form and two jet amplitudes. -/
def sound (b : Square) (x y : Slots ℂ) : ℂ :=
  s.weight • b.pol x (s.bar ∘ y)

def note (a : Sky) (b : Square) (p : Pair) : ℂ := s.sound b (a p.1) (a p.2)

def score (b : Square) (x y z t : Slots ℂ) : ℝ :=
  (conj (s.sound b x y) * s.sound b z t).re

def soft (g : Ten ℝ) (x y z t : Slots ℂ) : ℝ :=
  (lapse2 g / 2) * ∑ r, contactCoef g r * s.score (contact r) x y z t

def hard (g : Ten ℝ) (x y z t : Slots ℂ) : ℝ :=
  (lapse2 g ^ 2 / 2) * ∑ r, fac g r * s.score (exchange g r) x y z t

/-- Contact minus exchange/denominator. -/
def weak (g : Ten ℝ) (a : Sky) (q : Quad) : ℝ :=
  s.soft g (a q.l.1) (a q.l.2) (a q.r.1) (a q.r.2)
    - s.hard g (a q.l.1) (a q.l.2) (a q.r.1) (a q.r.2) / s.denom q.w

def gap {E : Type*} [AddCommGroup E] [Module ℝ E] (y : X 3 → E) (q : Quad) : E :=
  s.phase y q.l - s.phase y q.r

end Channel

/-- The full kernel, including the quartet differences of the tests. -/
def fee (g : Ten ℝ) (a : Sky) (y z : X 3 → ℝ) (s : Channel) (q : Quad) : ℝ :=
  s.weak g a q * s.gap y q * s.gap z q

/-- The device functional at a vertex time. -/
def law (g : Ten ℝ) (H : Low.Amp) (y z : X 3 → ℝ) : ℝ :=
  tally (fee g (dawn g H) y z)

/-! ## Kernel properties

### Polarization -/

namespace Form2

variable {ι : Type} [Fintype ι] (q : Form2 ι)
variable (x y : ι → ℂ)

lemma pol_eq :
    q.pol x y = ∑ i : ι × ι, ↑(q i) * ((x i.1 * y i.2 + x i.2 * y i.1)/2) := by
  simp only [pol, actC, cross, Pi.add_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma pol_scale (c d : ℝ) :
    q.pol (c • x) (d • y) = (c*d) • q.pol x y := by
  simp only [pol_eq, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma actC_sub :
    q.actC (x-y) = q.actC x + q.actC y - 2*q.pol x y := by
  simp only [actC, pol_eq, cross, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Quadratic gain by polarization. -/
lemma pol_small (hx : q.actC x = 0) (hy : q.actC y = 0) :
    ‖q.pol x y‖ ≤ ((∑ i, |q i|)/2) * ‖x-y‖^2 := by
  let z := x-y
  have e : ‖q.actC z‖ ≤ (∑ i, |q i|) * ‖z‖^2 := by
    rw [actC, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [cross, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
    gcongr <;> exact norm_le_pi_norm z _
  unfold z at e
  rw [actC_sub, hx, hy, add_zero, zero_sub, norm_neg, norm_mul, Complex.norm_ofNat] at e
  linarith only [e]

end Form2

/-! ### Scaling and locality -/

namespace Channel
variable (s : Channel)

lemma sound_scale (b x y) (u v : ℝ) :
    s.sound b (u • x) (v • y) = (u*v) • s.sound b x y := by
  have e : s.bar ∘ (v • y) = v • (s.bar ∘ y) := by
    funext i; simp [Complex.real_smul]
  rw [sound, sound, e, Form2.pol_scale, smul_comm]

lemma score_scale (b x y z t) (u v w r : ℝ) :
    s.score b (u • x) (v • y) (w • z) (r • t) = (u*v * (w*r)) * s.score b x y z t := by
  rw [score, score, sound_scale, sound_scale, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma weak_scale (g : Ten ℝ) (a : Sky) (b : Dir → ℝ) (q) :
    s.weak g (fun d => b d • a d) q = patch b b q * s.weak g a q := by
  simp only [weak, soft, hard, score_scale, patch, doublet]
  generalize b q.l.1 * b q.l.2 * (b q.r.1 * b q.r.2) = c
  simp only [mul_left_comm _ c, ← Finset.mul_sum, mul_sub c, ← mul_div_assoc c]

end Channel

lemma light_scale (g d a) (t : ℝ) : light g d (t • a) = t • light g d a := by
  have h : lamp (t • a) = t • lamp a := smul_comm _ _ _
  rw [light, light, h]
  funext i
  cases i <;> simp only [planeJet, Pi.smul_apply, mul_smul_comm]

lemma dawn_scale (g) (H H' : Low.Amp) (b : Dir → ℝ)
    (h : ∀ d : Dir, H' d = b d • H d) :
    dawn g H' = fun d => b d • dawn g H d := by
  funext d; rw [dawn, dawn, h, light_scale]

lemma law_smul (g) (h : ℝ) (H) (y z) : law g (h • H) y z = h^4 * law g H y z := by
  simp only [law, tally, dawn_scale g H (h • H) (fun _ => h) (fun _ => rfl), fee,
    Channel.weak_scale, patch, doublet, show h*h*(h*h) = h^4 by ring, mul_assoc,
    integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma law_congr (g) {H H' : Low.Amp} {y y' z z' : X 3 → ℝ}
    (h : EqOn H H' (shell 3))
    (hy : ∀ d ∈ shell 3, H d ≠ 0 → y d = y' d)
    (hz : ∀ d ∈ shell 3, H d ≠ 0 → z d = z' d) :
    law g H y z = law g H' y' z' := by
  classical
  have he : dawn g H = dawn g H' := funext fun d => congrArg (light _ _) (h d.property)
  rw [law, law, ← he]
  refine congrArg tally (funext fun s => funext fun q => ?_)
  let b (d : Dir) : ℝ := if H d = 0 then 0 else 1
  have self := dawn_scale g H H b (fun _ => by unfold b; split <;> rename_i k <;> simp [k])
  rw [fee, fee, self, s.weak_scale]
  by_cases ep : patch b b q = 0
  · simp [ep]
  have eb (d : Dir) : b d ≠ 0 ↔ H d ≠ 0 := by simp [b]
  simp only [patch, doublet, mul_ne_zero_iff, eb] at ep
  have eq {f f'} (k : ∀ d ∈ shell 3, H d ≠ 0 → f d = f' d) :
      s.gap (E := ℝ) f q = s.gap f' q := by
    unfold Channel.gap Channel.phase
    rw [k _ q.l.1.property ep.1.1, k _ q.l.2.property ep.1.2, k _ q.r.1.property ep.2.1,
      k _ q.r.2.property ep.2.2]
  rw [eq hy, eq hz]

/-! ### Regularity of the numerators and jets -/

section Regular
open scoped Est

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {g : E → Ten ℝ}

private lemma unpack_reg (hg : CAt ⊤ g x) : CAt ⊤ (fun x => unpack (g x)) x := by
  unfold unpack
  est

lemma lapse2_reg (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x))) :
    CAt ⊤ (fun x => lapse2 (g x)) x :=
  (CAt.thenPost (unpack_reg hg) ht.lapse_reg).pow _

lemma cq_reg (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
    {d : E → X 3} (hd : CAt ⊤ d x) :
    CAt ⊤ (fun x => cq (g x) (d x)) x := by
  have h : CAt ⊤ (fun x => Mat.skyQ (unpack (g x)) (d x)) x :=
    CAt.thenPost ((unpack_reg hg).prodMk hd) (Oriented.skyQ_reg ht _)
  unfold cq
  est

lemma lamp_reg {a : E → Ten ℂ} (ha : CAt ⊤ a x) :
    CAt ⊤ (fun x => lamp (a x)) x := by unfold lamp; est

lemma light_reg (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
    {d : E → X 3} {a : E → Ten ℂ}
    (hd : CAt ⊤ d x) (ha : CAt ⊤ a x) :
    CAt ⊤ (fun x => light (g x) (d x) (a x)) x := by
  have h := cq_reg hg ht hd
  have k := lamp_reg ha
  apply contDiffAt_pi.mpr
  intro i
  change CAt ⊤ (fun x => light (g x) (d x) (a x) i) x
  cases i <;> dsimp only [light, planeJet] <;> est

namespace Channel
variable (s : Channel) {a b c d : E → Slots ℂ} {f : E → Square}

lemma sound_reg (hf : CAt ⊤ f x) (ha : CAt ⊤ a x) (hb : CAt ⊤ b x) :
    CAt ⊤ (fun x => s.sound (f x) (a x) (b x)) x := by
  have h (z) : CAt ⊤ s.bar z := by
    cases s
    · exact contDiffAt_id
    · exact Complex.conjCLE.contDiff.contDiffAt
  simp only [sound, Form2.pol_eq, Function.comp_apply]
  est

lemma score_reg (hf : CAt ⊤ f x) (ha : CAt ⊤ a x) (hb : CAt ⊤ b x)
    (hc : CAt ⊤ c x) (hd : CAt ⊤ d x) :
    CAt ⊤ (fun x => s.score (f x) (a x) (b x) (c x) (d x)) x := by
  unfold score
  est [s.sound_reg hf ha hb, s.sound_reg hf hc hd]
  exact Complex.conjCLE.contDiff.contDiffAt

lemma soft_reg (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
    (ha : CAt ⊤ a x) (hb : CAt ⊤ b x) (hc : CAt ⊤ c x) (hd : CAt ⊤ d x) :
    CAt ⊤ (fun x => s.soft (g x) (a x) (b x) (c x) (d x)) x := by
  refine ((lapse2_reg hg ht).div_const _).mul (.sum fun r _ =>
    (contactCoef_reg hg ht r).mul
      (s.score_reg contDiffAt_const ha hb hc hd))

lemma hard_reg (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
    (ha : CAt ⊤ a x) (hb : CAt ⊤ b x) (hc : CAt ⊤ c x) (hd : CAt ⊤ d x) :
    CAt ⊤ (fun x => s.hard (g x) (a x) (b x) (c x) (d x)) x :=
  (((lapse2_reg hg ht).pow 2).div_const _).mul (.sum fun r _ =>
    (fac_reg hg ht r).mul (s.score_reg (exchange_reg hg ht r) ha hb hc hd))

end Channel

end Regular

/-! ### Small-transfer evaluation -/

structure Lit (g : Ten ℝ) (d : X 3) (a : Ten ℂ) : Prop where
  circular : Circular g d a
  normalized : intensity g (lamp a) (lamp a) = 2

namespace Channel

open ER.Raw

variable {g : Ten ℝ} {d e : X 3} {a b : Ten ℂ}

lemma sound_lit (ht : Temporal (unpack g)) (hd : d ∈ shell 3)
    (ha : Lit g d a) (r : Exc) :
    minus.sound (exchange g r) (light g d a) (light g d a) =
      -read r (symMul (cq g d) (cq g d)) := by
  rw [sound, ← beat_read]
  have h : Circular g d (lamp a) := ha.circular.smul _
  have he := beat_conj ht hd h
  change beat g (light g d a) (minus.bar ∘ light g d a) = _ at he
  rw [he, ha.normalized]
  simp only [read, Pi.smul_apply, weight, Complex.real_smul, smul_eq_mul]
  split <;> push_cast <;> ring

lemma hard_lit (ht : Temporal (unpack g))
    (hd : d ∈ shell 3) (he : e ∈ shell 3) (ha : Lit g d a) (hb : Lit g e b) :
    minus.hard g (light g d a) (light g d a) (light g e b) (light g e b) =
      len (d-e)^4 / 8 := by
  let dd := symMul (cq g d) (cq g d)
  let ee := symMul (cq g e) (cq g e)
  have hs (r : Exc) : conj (read r dd) = read r dd := by
    rw [map_read]
    exact congrArg (read r) star_sqQ
  dsimp only [dd] at hs
  have hc :
      minus.hard g (light g d a) (light g d a) (light g e b) (light g e b) =
      (lapse2 g ^ 2 / 2) * (deWitt (cup g) dd ee).re := by
    rw [hard, dw_split_complex, Complex.re_sum]
    refine congrArg ((lapse2 g ^ 2 / 2) * ·) ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [score, sound_lit ht hd ha, sound_lit ht he hb, map_neg, hs, neg_mul_neg,
      Complex.mul_re (fac g r : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [dd, ee] at hc
  have eq : -1 + d ⬝ᵥ e = -(len (d-e)^2)/2 := by
    simp only [len_sq_dot, sub_dotProduct, dotProduct_sub, dotProduct_comm e d]
    rw [← len_sq_dot d, ← len_sq_dot e, len_of_mem_shell hd, len_of_mem_shell he]
    ring
  rw [hc, null_pair (sky_null ht hd), sky_bil ht, ← Complex.ofReal_pow, Complex.ofReal_re, eq]
  have := lapse2_pos ht
  field_simp; ring

end Channel

/-! ## Scattering trial

Add a probe test z to a through-focus run. Transactions in the
quartic identity are controlled by the scalar pairing law.
-/

structure Trial extends Run where
  z : X 3 → ℝ
  z_smooth : COn ⊤ z (shell 3)

lemma Run.y_smooth (r : Run) : COn ⊤ r.y (shell 3) := by
  unfold Run.y
  split
  · exact r.leading.test
  · exact fun _ _ => contDiffAt_const

namespace Channel

lemma note_cont (s : Channel) (b) {a} (ha : Continuous a) :
    Continuous (s.note a b) := by
  have h : Continuous (fun p : Slots ℂ × Slots ℂ => s.sound b p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (s.sound_reg contDiffAt_const contDiffAt_fst contDiffAt_snd).continuousAt
  have hc : Continuous (fun p : Pair => (a p.1, a p.2)) := by fun_prop
  exact (h.comp hc :)

end Channel

namespace Trial
open Channel

variable (t : Trial)

def sky := dawn t.g t.H

lemma sky_smooth : COn ⊤ (fun d => light t.g d (t.H d)) (shell 3) :=
  fun d hd => light_reg contDiffAt_const t.solved.temporal contDiffAt_id
    (t.leading.radiation.smooth d hd)

lemma continuous_sky : Continuous t.sky := sky_cont t.sky_smooth

lemma exchange_zero (r : Exc) (d : Dir) :
    (exchange t.g r).actC (t.sky d) = 0 := by
  rw [exchange_actC, sky, dawn, light]
  have hc := t.leading.circular d d.property
  rw [circular_self t.solved.temporal d.property (show Circular _ _ (lamp (t.H d))
    from hc.smul _)]
  simp [read]

/-- Key cancellation at the second harmonic. Since the square
is dark on each sky jet (circularity), polarization gives a quadratic
gain near collinearity, paying for the wave denominator. -/
lemma plus_gain (r : Exc) :
    plus.Gain plus.denom (plus.note t.sky (exchange t.g r)) := by
  refine ⟨plus.note_cont _ t.continuous_sky, ?_⟩
  obtain ⟨C, hC, e⟩ := sky_lip t.sky_smooth
  change ∀ p : Pair, ‖t.sky p.1 - t.sky p.2‖ ≤ C*sep p at e
  let M := (∑ i, |exchange t.g r i|)/2
  have hp : 0 ≤ M := by unfold M; positivity
  refine ⟨M*C^2, by positivity, fun p => ?_⟩
  rw [note, sound, weight, one_smul, denom_mom, sign, neg_one_mul, abs_neg,
    abs_of_nonneg (sq_nonneg _), mul_assoc, ← mul_pow]
  exact ((exchange t.g r).pol_small _ _ (t.exchange_zero ..) (t.exchange_zero ..)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (e p) _) hp)

/-- Pair symbol of a square-form rate at a selected variation and probe order. -/
def stamp (b : Square) (s : Channel) (v e : Bool) : Pair → ℂ :=
  (if v then tap (s.phase t.y) else id)
    ((if e then tap (s.phase t.z) else id) (s.note t.sky b))

lemma stamp_gain {s : Channel} {b H} (h : s.Gain H (s.note t.sky b)) (v e) :
    s.Gain H (t.stamp b s v e) := by
  have h1 : s.Gain H ((if e then tap (s.phase t.z) else id) (s.note t.sky b)) := by
    split
    · exact h.tap_right (s.phase_cont t.z_smooth)
    · exact h
  unfold stamp
  split
  · exact h1.tap_right (s.phase_cont t.y_smooth)
  · exact h1

lemma stamp_cont (b s v e) : Continuous (t.stamp b s v e) :=
  (t.stamp_gain (s.gain_one (s.note_cont _ t.continuous_sky)) ..).cont

lemma minus_tap (b) : minus.Gain len (t.stamp b minus false true) :=
  (minus_phase_gain t.z_smooth).tap_left (minus.note_cont _ t.continuous_sky)

/-- Spectrum for a selected pair harmonic. -/
def signal (b : Square) (s : Channel) (v e : Bool) : Profile3 :=
  s.dens (t.stamp b s v e)

lemma plus_div (r v e) :
    MemLp (fun w => t.signal (exchange t.g r) plus v e w / plus.denom w) 2 :=
  (t.stamp_gain (t.plus_gain r) v e).mem plus.continuous_denom

/-! ### Matching the trial

`matched_contact`, `matched_exchange`: using spectral information
for a field pair and a probe pair, show the quartet fee for each
square matches a physical-space integral. The exchange contribution
uses Helmholtz division; in the minus channel, cancellation from
test differences instead of polarization. See Quartets.
-/

def coupling (u g : Channel → Bool → ℂ) : ℝ :=
  ∑ s, s.mult * twine (u s) (g s)

def contactFee (r : Contact) (s : Channel) : Quad → ℝ :=
  charge 1 1 (s.note t.sky (contact r)) (s.phase t.y) (s.phase t.z)

def exchangeFee (r : Exc) (s : Channel) : Quad → ℝ :=
  charge s.denom (-2*lapse2 t.g) (s.note t.sky (exchange t.g r)) (s.phase t.y) (s.phase t.z)

variable {u : Channel → Bool → ℝ → Profile3}
variable {g : Channel → Bool → Profile3}

lemma matched_contact (r : Contact)
    (hu : ∀ s v, Resolvent (u s v) 1 (t.signal (contact r) s v false))
    (hg : ∀ s v, Spec (g s v) (t.signal (contact r) s v true)) :
    Matched (fun R x => coupling (fun s v => u s v R x) (fun s v => g s v x))
      (t.contactFee r) := by
  refine Matched.by_channel (p := fun s R x => twine (fun v => u s v R x) (fun v => g s v x))
    fun s => ?_
  refine Channel.scalar_device ?_ ?_ (hg s false) (hg s true) (one_mul 1).symm
    (.inl rfl) (s.gain_one (s.phase_cont t.y_smooth))
    (s.note_cont _ t.continuous_sky) (s.gain_one (t.stamp_cont (contact r) s false true))
  · rw [one_smul]; exact hu s false
  · rw [one_smul]; exact hu s true

lemma matched_exchange (r : Exc)
    (hu : ∀ s v, Resolvent (u s v) s.denom
      ((-2*lapse2 t.g) • t.signal (exchange t.g r) s v false))
    (hdu : GradBound (u minus true))
    (hg : ∀ s v, Spec (g s v) (t.signal (exchange t.g r) s v true)) :
    Matched (fun R x => coupling (fun s v => u s v R x) (fun s v => g s v x))
      (t.exchangeFee r) := by
  refine Matched.by_channel (p := fun s R x => twine (fun v => u s v R x) (fun v => g s v x))
    fun s => ?_
  cases s
  · exact Channel.scalar_device (hu plus false) (hu plus true) (hg plus false) (hg plus true)
      (one_mul _).symm (.inl rfl)
      (plus.gain_one (plus.phase_cont t.y_smooth))
      (plus.note_cont _ t.continuous_sky)
      (t.stamp_gain (t.plus_gain r) false true)
  · exact Channel.scalar_device (hu minus false) (hu minus true) (hg minus false) (hg minus true)
      denom_minus (.inr ⟨rfl, hdu⟩) (minus_phase_gain t.y_smooth)
      (minus.note_cont _ t.continuous_sky)
      (t.minus_tap (exchange t.g r))

/-- Combining the contact and exchange terms according to the action identity. -/
def combine (g : Ten ℝ) (c : Contact → ℝ) (e : Exc → ℝ) : ℝ :=
  -(lapse2 g / 2) *
    ((∑ r, contactCoef g r * (2*c r)) + ∑ r, fac g r * e r)

lemma fee_eq (s q) :
    fee t.g t.sky t.y t.z s q =
      combine t.g (fun r => t.contactFee r s q) (fun r => t.exchangeFee r s q) := by
  simp only [fee, gap, combine, weak, soft, hard, contactFee, exchangeFee, charge, note, score, Pi.one_apply]
  rw [sub_mul, sub_mul, sub_eq_add_neg, mul_add]
  refine congrArg₂ (·+·) ?_ ?_
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma settle {c : Contact → ℝ → X 3 → ℝ} {e : Exc → ℝ → X 3 → ℝ}
    (hc : ∀ r, Matched (c r) (t.contactFee r))
    (he : ∀ r, Matched (e r) (t.exchangeFee r)) :
    Closing volume (fun R x => combine t.g (fun r => c r R x) (fun r => e r R x))
      (law t.g t.H t.y t.z) := by
  have h := Matched.sum fun r => ((hc r).mul 2).mul (contactCoef t.g r)
  have k := Matched.sum fun r => (he r).mul (fac t.g r)
  exact (((h.add k).mul (-(lapse2 t.g/2))).congr (fun _ _ => rfl)
    (fun s q => (t.fee_eq s q).symm)).close

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
