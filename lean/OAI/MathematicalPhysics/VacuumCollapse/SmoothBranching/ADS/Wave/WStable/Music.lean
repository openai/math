module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Piano
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseState
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTRotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.RPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The oscillator dictionary for the readout

This file relates the reversal band amplitudes to the graviton modes
used in the forward construction. In particular it checks conventions
for the complex and spatial rotation generators. See ADS detuning
term in the splicing generator. We'll use this both to construct the
raw generator (via the cubic secular action) and to read it in zoom.

Two levels:

* Real analysis. Frequency cutoffs exactly respected here, even if the
  size of the cutoff is huge. Finite-dimensional amplitudes.
* In the block. `Sings`: a chiral packet reads a real band amplitude.
  A packet can itself have large bandwidth and price; what matters
  quantitatively is how large these can be compared to the medium band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-!
## Reading oscillator coefficients on the reversal band
-/

section

namespace Tune

variable [Request] [Design] [Moment]

/-- Work on basis vectors. -/
@[elab_as_elim]
theorem induction {motive : Tune → Prop} (x : Tune)
    (zero : motive 0)
    (one : ∀ i : Cal, motive (one i))
    (add : ∀ u v : Tune, motive u → motive v → motive (u + v))
    (smul : ∀ (c : ℂ) (u : Tune), motive u → motive (c • u)) : motive x := by
  rw [← sum_one x]
  exact Finset.sum_induction _ motive add zero (fun i _ => smul _ _ (one i))

theorem rev_one (i : Cal) : rev (one i) = one i.flip := by
  ext j
  simp only [rev_apply, one_apply, (show Function.Involutive Cal.flip from Cal.flip_flip).eq_iff]
  simp

theorem rev_data (x : Tune) : data (rev x) = (data x).flip := by
  induction x using induction with
  | zero => simp [GravPair.flip]; rfl
  | one i => rw [rev_one, data_one, data_one, Cal.tone_flip, Tone.data_flip]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    simp only [GravPair.flip, Prod.snd_add, Prod.fst_add, star_add]; rfl
  | smul c x hx =>
    rw [rev_smul, map_smul, hx, map_smul]
    simp only [GravPair.flip, Prod.smul_snd, Prod.smul_fst, star_smul]; rfl

theorem diag_one (d : Cal → ℂ) (i : Cal) :
    diag d (one i) = d i • one i := by
  ext j
  change _ = d i * one i j
  rw [diag_apply, one_apply]
  split
  · subst i; rfl
  · rw [mul_zero, mul_zero]

theorem J_data (x : Tune) : (data (J x)).1 = -Complex.I • (data x).1 := by
  induction x using induction with
  | zero => simp
  | one i =>
    rw [J, diag_one, map_smul, data_one, Prod.smul_fst]
    rcases i with ⟨⟨s, i⟩, hi⟩
    cases s
    · change (_ : ℂ) • (0 : GravOsc) = _
      rw [smul_zero]
      exact (smul_zero ..).symm
    · change (Complex.I * ((-1 : ℝ) : ℂ)) • _ = _
      rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one]
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy, smul_add]
  | smul c x hx => rw [map_smul, map_smul, Prod.smul_fst, hx, smul_comm, map_smul]; rfl

end Tune

/-- Sesquilinear pairing on signed data. -/
def chord (a b : GravPair) : ℂ :=
  ip2 a.1 b.1 + conj (ip2 (star a.2) (star b.2))

theorem chord_conj (a b : GravPair) : conj (chord a b) = chord b a := by
  simp only [chord, map_add, ip2_conj]

theorem chord_smul (c : ℂ) (a b : GravPair) : chord a (c • b) = c * chord a b := by
  rw [chord, Prod.smul_fst, Prod.smul_snd, star_smul, ip2_smul_right, ip2_smul_right, map_mul,
    show conj (star c) = c by exact star_star c, ← mul_add]; rfl

theorem chord_zero (a : GravPair) : chord a 0 = 0 := by
  simpa only [zero_smul, zero_mul] using chord_smul 0 a a

theorem chord_flip (a b : GravPair) : chord a.flip b.flip = conj (chord a b) := by
  simp only [chord, GravPair.flip, star_star, map_add, starRingEnd_self_apply, add_comm]

theorem chord_add [SchAPI] {a b c : GravPair} (ha : a.State) (hb : b.State) (hc : c.State) :
    chord a (b + c) = chord a b + chord a c := by
  rw [chord, Prod.fst_add, Prod.snd_add, star_add,
    ha.pos.rapid.ip2_add_right hb.pos.rapid hc.pos.rapid,
    ha.neg.rapid.ip2_add_right hb.neg.rapid hc.neg.rapid, map_add, add_add_add_comm]; rfl

private theorem ip2_0 (a : GravOsc) : ip2 a 0 = 0 := by simp [ip2]
private theorem ip2_0' (a : GravOsc) : ip2 0 a = 0 := by simp [ip2]

theorem chord_neg (i : GMode) (a : GravPair) :
    chord (Tone.data (.neg, i)) a = ip2 i.fock a.1 := by
  simp only [chord, Tone.data, star_zero, ip2_0', map_zero, add_zero]

theorem chord_pos (i : GMode) (a : GravPair) :
    chord (Tone.data (.pos, i)) a = conj (ip2 i.fock (star a.2)) := by
  simp only [chord, Tone.data, star_star, ip2_0', zero_add]

namespace Tone

theorem state_data [OscAPI] (i : Tone) : i.data.State := by
  rcases i with ⟨s, i⟩
  cases s
  · exact ⟨.zero, by simp only [data, star_star]; exact i.state_fock⟩
  · exact ⟨i.state_fock, by simp only [data, star_zero]; exact .zero⟩

theorem chord_data [OscAPI] (i j : Tone) : chord i.data j.data = if i = j then 1 else 0 := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  cases s <;> cases t <;> simp [chord, data, ip2_0', ip2_0, GMode.ip2_fock]

end Tone

namespace Tune

variable [Request] [Design] [Moment]

theorem data_state [OscAPI] (x : Tune) : (data x).State := by
  induction x using induction with
  | zero => rw [map_zero]; exact .zero
  | one i => rw [data_one]; exact i.tone.state_data
  | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul _ _ hx => rw [map_smul]; exact hx.smul _

/-- Medium projection. -/
def clip (a : GravPair) : Tune := WithLp.toLp 2 fun i => chord i.tone.data a

theorem clip_apply (a : GravPair) (i : Cal) : clip a i = chord i.tone.data a := rfl

theorem clip_zero : clip 0 = 0 := by
  ext i
  exact chord_zero _

theorem clip_smul (c : ℂ) (a : GravPair) : clip (c • a) = c • clip a := by
  ext i
  exact chord_smul ..

theorem clip_flip (a : GravPair) : clip a.flip = rev (clip a) := by
  ext i
  rw [rev_apply, clip_apply, clip_apply, Cal.tone_flip, Tone.data_flip, ← chord_flip,
    GravPair.flip_flip]

variable [SchAPI] [OscAPI]

theorem clip_add {a b : GravPair} (ha : a.State) (hb : b.State) :
    clip (a + b) = clip a + clip b := by
  ext i
  exact chord_add i.tone.state_data ha hb

theorem clip_data (x : Tune) : clip (data x) = x := by
  induction x using induction with
  | zero => rw [map_zero, clip_zero]
  | one i =>
    ext j
    simp only [clip_apply, data_one, Tone.chord_data, one_apply, Cal.tone_inj]
  | add x y hx hy => rw [map_add, clip_add (data_state _) (data_state _), hx, hy]
  | smul _ _ hx => rw [map_smul, clip_smul, hx]

theorem inner_clip {a : GravPair} (ha : a.State) (x : Tune) :
    ⟪x, clip a⟫_ℂ = chord (data x) a := by
  rw [← chord_conj]
  induction x using induction with
  | zero => rw [inner_zero_left, map_zero, chord_zero, map_zero]
  | one i => rw [inner_one_left, chord_conj, data_one, clip_apply]
  | add x y hx hy =>
    rw [inner_add_left, hx, hy, map_add, chord_add ha (data_state _) (data_state _), map_add]
  | smul _ _ hx => rw [inner_smul_left, hx, map_smul, chord_smul, map_mul]

theorem inner_eq_chord (x y : Tune) : ⟪x, y⟫_ℂ = chord (data x) (data y) := by
  rw [← inner_clip (data_state y), clip_data]

omit [SchAPI] [OscAPI] in
theorem real.back {x : Tune} (hx : real x) : star (data x).2 = (data x).1 := by
  rw [show star (data x).2 = (data (rev x)).1 by rw [rev_data]; rfl, hx]

theorem inner_real_data {x y : Tune} (hx : real x) (hy : real y) :
    ⟪x, y⟫_ℂ = ((2 * (ip2 (data x).1 (data y).1).re : ℝ) : ℂ) := by
  rw [inner_eq_chord, chord, hx.back, hy.back, Complex.add_conj]

theorem chord_eq (x : Tune) (i : Tone) :
    chord i.data (data x) = if h : (i.vol : ℝ) ≤ mid then x ⟨i, h⟩ else 0 := by
  split
  · rw [← clip_data x]
    rw [clip_apply, clip_data]
  rename_i hi
  induction x using induction with
  | zero => rw [map_zero, chord_zero]
  | one j => rw [data_one, Tone.chord_data, ite_eq_right (by rintro rfl; exact hi j.le)]
  | add x y hx hy =>
    rw [map_add, chord_add i.state_data (data_state _) (data_state _), hx, hy, zero_add]
  | smul _ _ hx => rw [map_smul, chord_smul, hx, mul_zero]

end Tune

theorem chord_ext [OscAPI] {a b : GravPair} (ha : a.State) (hb : b.State)
    (h : ∀ i : Tone, chord i.data a = chord i.data b) : a = b := by
  apply Prod.ext
  · apply GMode.coeff_ext ha.pos hb.pos
    intro i
    rw [GMode.coeff_apply, GMode.coeff_apply, ← chord_neg, ← chord_neg, h]
  · apply star_injective
    apply GMode.coeff_ext ha.neg hb.neg
    intro i
    rw [GMode.coeff_apply, GMode.coeff_apply]
    apply (starRingEnd ℂ).injective
    rw [← chord_pos, ← chord_pos, h]

end

/-!
## Striking the oscillator modes

Frequency information and rapid-function estimates.
-/

section

namespace Tune

variable [SchAPI] [OscAPI]

section
variable [Request] [Design] [Moment]

omit [SchAPI] [OscAPI] in
theorem cut_all_mid (x : Tune) : cut mid x = x := by
  ext i
  rw [cut_apply, ite_eq_left (show (i.vol : ℝ) ≤ mid from i.le)]

theorem data_coeff (x : Tune) (i : GMode) :
    GMode.coeff (data x).1 i =
      if h : (i.freq : ℝ) ≤ mid then x ⟨(.neg, i), h⟩ else 0 := by
  rw [GMode.coeff_apply, ← chord_neg]
  exact chord_eq ..

end

theorem spn_data_one (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Request] [Design] [Moment] {q : ℝ}, 0 ≤ q → ∀ {x : Tune},
      cut q x = x → spn n (data x).1 ≤ C * (q^(n+14) * ‖x‖) := by
  obtain ⟨C,hC,h⟩ := GMode.spn_from_coeff_est n
  refine ⟨C,hC, fun {_} {_} {_} q hq x hx => h (data_state x).pos fun i => ?_⟩
  rw [← hx, data_coeff]
  split
  · rw [cut_apply]
    split
    · rename_i hi
      rw [hx]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi _) (PiLp.norm_apply_le x _)
        (norm_nonneg _) (by positivity)
    · rw [norm_zero, mul_zero]; positivity
  · rw [norm_zero, mul_zero]; positivity

theorem spn_data (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Request] [Design] [Moment] {q : ℝ}, 0 ≤ q → ∀ {x : Tune},
      cut q x = x →
      spn n (data x).1 + spn n (data x).2 ≤ C * (q^(n+14) * ‖x‖) := by
  obtain ⟨C,hC,h⟩ := spn_data_one n
  refine ⟨C+C,by positivity, ?_⟩
  intro _ _ _ q hq x hx
  rw [add_mul]
  refine add_le_add (h hq hx) ?_
  have e := h hq (x := rev x) (by rw [← rev_cut, hx])
  have s : (data x).2 = fun z => conj ((data (rev x)).1 z) := by rw [rev_data]; exact (star_star (data x).2).symm
  rwa [s, (data_state (rev x)).pos.rapid.spn_conj, ← norm_rev x]

variable [Request] [Design] [Moment]

theorem norm_real_sq {x : Tune} (hx : real x) :
    ‖x‖^2 = 2 * norm2 (data x).1 ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, inner_real_data hx hx, ip2_self]
  rfl

theorem strike_energy (t : ℝ) (x : Tune) :
    (data (cardLie t 0 x)).1 = Complex.I • (t • Grav.energy (data x).1) := by
  have s : t • Grav.energy (data x).1 = (t : ℂ) • Grav.energy (data x).1 := by
    ext; exact (Complex.real_smul ..)
  have hp := (data_state x).pos
  rw [s, smul_smul]
  apply GMode.coeff_ext (data_state _).pos ((Grav.state_energy hp).csmul _)
  intro i
  rw [data_coeff, GMode.coeff_apply, ip2_smul_right, ← GMode.coeff_apply,
    GMode.coeff_energy hp.rapid, data_coeff]
  split
  · rw [cardLie_time]
    change -Complex.I * ((-(i.freq : ℤ) : ℤ) : ℂ) * _ * _ = _
    push_cast
    ring
  · rw [mul_zero, mul_zero]

theorem strike_inv (x : Tune) : (data (inv x)).1 = SFT (data x).1 := by
  induction x using induction with
  | zero =>
    rw [map_zero, map_zero, Prod.fst_zero]
    exact rapOp_SFT.zero.symm
  | one i =>
    rw [inv, diag_one, map_smul, Prod.smul_fst, data_one]
    rcases i with ⟨⟨s, i⟩, hi⟩
    cases s
    · change (_ : ℂ) • (0 : GravOsc) = _
      rw [smul_zero]
      exact rapOp_SFT.zero.symm
    · change ((((-1 : ℝ) ^ i.1) : ℝ) : ℂ) • i.fock = SFT i.fock
      rw [GMode.SFT_fock]
      push_cast; rfl
  | add x y h k =>
    rw [map_add, map_add, Prod.fst_add, map_add, Prod.fst_add, h, k]
    exact (rapOp_SFT.add (data_state x).pos.rapid (data_state y).pos.rapid).symm
  | smul _ _ h =>
    rw [map_smul, map_smul, Prod.smul_fst, map_smul, Prod.smul_fst, SFT_smul, h]

end Tune
end

/-!
## Finite rotations of tunes

`swivel` is pullback on both signs. Characterize the rotation
and its derivative `cardLie` using negative-signed blocks and reality.
-/

section

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

namespace Tune
variable [Request] [Design] [Moment]

@[ext] structure Level where
  val : ℕ
  le : ((val + 3 : ℕ) : ℝ) ≤ mid

noncomputable instance : Fintype Level := by
  classical
  haveI : Finite Level :=
    Finite.of_injective
      (fun l => (⟨l.1, lt_of_lt_of_le (by omega : l.val < l.val + 3) (Nat.le_floor l.2)⟩
        : Fin ⌊mid⌋₊))
      (fun _ _ h => Level.ext (congrArg Fin.val h))
  exact Fintype.ofFinite _

def key (l : Level) (i : GMode.SpatialIx l.1) : Cal :=
  ⟨(.neg, ⟨l.1, i⟩), l.2⟩

def layer (l : Level) (x : Tune) : Spin.Pair 4 l.1 :=
  Matrix.of fun i j => x (key l (i, j))

@[elab_as_elim]
theorem keys {motive : Cal → Prop} (i : Cal)
    (forward : ∀ (l : Level) (i : GMode.SpatialIx l.1), motive (key l i))
    (backward : ∀ (l : Level) (i : GMode.SpatialIx l.1), motive (key l i).flip) : motive i := by
  rcases i with ⟨⟨s, n, i⟩, h⟩
  cases s
  · exact backward ⟨n, h⟩ i
  · exact forward ⟨n, h⟩ i

theorem key_inj (l : Level) : Function.Injective (key l) := by
  intro i j h
  simpa only [key, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] using congrArg Cal.tone h

private theorem mem_key (l : Level) (i : GMode.SpatialIx l.1) {j : Cal}
    (h : (key l i).freq = j.freq) : j ∈ Set.range (key l) := by
  rcases j with ⟨⟨s, n, j⟩, hn⟩
  rcases Tone.freq_inj.mp h with ⟨hs, he⟩
  obtain rfl : Sense.neg = s := hs
  obtain rfl : l.1 = n := he
  exact ⟨j, rfl⟩

theorem layer_cardLie (l : Level) (w : V 3) (x : Tune) :
    layer l (cardLie 0 w x) = TT.rotLie l.1 w (layer l x) := by
  ext i k
  rw [layer, Matrix.of_apply, cardLie_apply, GMode.rotLie_eq_sum _ _ _ (i, k)]
  symm
  apply Fintype.sum_of_injective (key l) (key_inj l)
  · intro j hj
    rw [Tone.lie_of_ne _ _ (mt (mem_key _ _) hj), zero_mul]
  · intro j
    rw [Tone.lie, Complex.ofReal_zero, mul_zero, ite_self, zero_add]; rfl

theorem peek (x : Tune) (l : Level) (i : GMode.SpatialIx l.1) :
    x (key l i) = layer l x i.1 i.2 := rfl

theorem peek_flip (x : Tune) (l : Level) (i : GMode.SpatialIx l.1) :
    x (key l i).flip = conj (layer l (rev x) i.1 i.2) :=
  (starRingEnd_self_apply _).symm

private theorem by_layer {x y : Tune} (h : ∀ l, layer l x = layer l y)
    (h' : ∀ l, layer l (rev x) = layer l (rev y)) : x = y := by
  ext i
  induction i using keys with
  | forward => rw [peek, peek, h]
  | backward => rw [peek_flip, peek_flip, h']

def swivel (r : S3) (x : Tune) : Tune := WithLp.toLp 2 fun
  | ⟨⟨.neg, n, i, j⟩, h⟩ => TT.rot n r (layer ⟨n, h⟩ x) i j
  | ⟨⟨.pos, n, i, j⟩, h⟩ => conj (TT.rot n r (layer ⟨n, h⟩ (rev x)) i j)

theorem layer_swivel (l : Level) (r : S3) (x : Tune) :
    layer l (swivel r x) = TT.rot l.1 r (layer l x) := rfl

theorem layer_rev_swivel (l : Level) (r : S3) (x : Tune) :
    layer l (rev (swivel r x)) = TT.rot l.1 r (layer l (rev x)) := by
  ext
  exact starRingEnd_self_apply _

theorem rev_swivel (r : S3) (x : Tune) :
    rev (swivel r x) = swivel r (rev x) := by
  apply by_layer
  · intro; rw [layer_rev_swivel, layer_swivel]
  · intro; rw [rev_rev, layer_swivel, layer_rev_swivel, rev_rev]

theorem swivel_one (x : Tune) : swivel 1 x = x := by
  apply by_layer
  · intro; rw [layer_swivel, TT.rot_one]
  · intro; rw [layer_rev_swivel, TT.rot_one]

private theorem layer_deriv {f : ℝ → Tune} {y : Tune} {t : ℝ}
    (h : ∀ l, HasDerivAt (fun s => layer l (f s)) (layer l y) t)
    (h' : ∀ l, HasDerivAt (fun s => layer l (rev (f s))) (layer l (rev y)) t) :
    HasDerivAt f y t := by
  have hc : HasDerivAt (fun s => (f s).ofLp) y.ofLp t := by
    apply hasDerivAt_pi.mpr
    intro i
    induction i using keys with
    | forward l j => exact Spin.hasDerivAt_matrix.mp (h l) j.1 j.2
    | backward l j =>
      simp only [peek_flip]
      exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
        (Spin.hasDerivAt_matrix.mp (h' l) j.1 j.2)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Cal => ℂ)).symm.hasFDerivAt.comp_hasDerivAt t hc

theorem swivel_hasDerivAt {r : ℝ → S3} {t : ℝ} {w : V 3}
    (hr : HasDerivAt (fun s => (r s).1) (mulQ (r t).1 (packQ ((2 : ℝ)⁻¹ • w) 0)) t) (x : Tune) :
    HasDerivAt (fun s => swivel (r s) x) (cardLie 0 w (swivel (r t) x)) t := by
  apply layer_deriv
  · intro l
    rw [layer_cardLie, layer_swivel]
    exact TT.hasDerivAt_rot _ hr _
  · intro l
    simp only [← cardLie_rev, layer_cardLie, layer_rev_swivel]
    exact TT.hasDerivAt_rot _ hr _

end Tune
end

/-!
## On both signs, rotation reads as physical pullback

Decompose the positive-frequency free field into its spatial levels,
then rotate. Using either `x` or `rev x` reads both signs.
-/

section

namespace Tune

open TT
open scoped Matrix

section

variable [Request] [Design] [Moment]

private def phase (l : Level) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((l.1 + 3 : ℕ) : ℂ) * t)

private theorem layer_single (l : Level) (i : GMode.SpatialIx l.1) :
    layer l (one (key l i)) = Matrix.single i.1 i.2 1 := by
  ext j k
  simp only [layer, Matrix.of_apply, one_apply, (key_inj l).eq_iff, Matrix.single_apply]
  simp only [eq_comm, Prod.ext_iff]

private theorem layer_ne {l l' : Level} (h : l ≠ l') (i : GMode.SpatialIx l'.1) :
    layer l (one (key l' i)) = 0 := by
  ext j k
  rw [layer, Matrix.of_apply, one_apply, ite_eq_right]
  · rfl
  · exact fun e => h (Level.ext (congrArg (fun z : Cal => z.tone.2.1) e))

private theorem layer_flip (l l' : Level) (i : GMode.SpatialIx l'.1) :
    layer l (one (key l' i).flip) = 0 := by
  ext j k
  rw [layer, Matrix.of_apply, one_apply, ite_eq_right]
  · rfl
  · intro e
    exact Sense.noConfusion (congrArg Cal.sign e)

variable [TT.Theory]

private theorem decompose_one (c : Cal) (t : ℝ) (p : S3) :
    graviton (data (one c)).1 (t,p) =
      ∑ l : Level, phase l t • harmonicL l.1 p (layer l (one c)) := by
  rw [data_one]
  induction c using keys with
  | forward l i =>
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _), layer_single]
    · exact Theory.graviton_fock (k := ⟨l.1, i⟩) (t,p)
    · intro j _ hj
      rw [layer_ne hj, map_zero, smul_zero]
  | backward =>
    simp only [layer_flip, map_zero, smul_zero, Finset.sum_const_zero]
    exact congrFun Theory.graviton_zero _

variable [OscAPI]

private theorem decompose (x : Tune) (t : ℝ) (p : S3) :
    graviton (data x).1 (t,p) =
      ∑ l : Level, phase l t • harmonicL l.1 p (layer l x) := by
  induction x using induction with
  | zero =>
    simp only [map_zero, Prod.fst_zero, Theory.graviton_zero, Pi.zero_apply,
      show ∀ l, layer l 0 = 0 from fun _ => rfl, smul_zero, Finset.sum_const_zero]
  | one c => exact decompose_one ..
  | add x y h k =>
    rw [map_add, Prod.fst_add,
      Theory.graviton_add (data_state x).pos.rapid (data_state y).pos.rapid, Pi.add_apply, h, k]
    simp only [show ∀ l, layer l (x + y) = layer l x + layer l y from fun _ => rfl,
      map_add, smul_add, Finset.sum_add_distrib]

  | smul c x h =>
    rw [map_smul, Prod.smul_fst, Theory.graviton_smul c (data_state x).pos.rapid,
      Pi.smul_apply, h, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [show layer l (c • x) = c • layer l x by rfl, map_smul, smul_comm]

open Spin in
theorem graviton_swivel (r : S3) (x : Tune) (t : ℝ) (p : S3) :
    graviton (data (swivel r x)).1 (t,p) =
      turn r⁻¹ (graviton (data x).1 (t, r * p * r⁻¹)) := by
  rw [decompose, decompose, ← turnL_apply, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, layer_swivel, harmonicL_apply, harmonic_rot]; rfl

end

open Spin ATF

private theorem turn_atf (r : S3) (n : V 3) (A : CM 3) :
    turn r (atf n A) = atf (S3.rotate r *ᵥ n) (turn r A) := by
  have hs (a b : CM 3) : turn r (a - b) = turn r a - turn r b := map_sub (turnL r) ..
  have hp : turn r (tang (algebraMap ℝ ℂ ∘ n)) =
      tang (algebraMap ℝ ℂ ∘ (S3.rotate r *ᵥ n)) := by
    have ho : turn r 1 = 1 := by rw [turn, Matrix.mul_one, rot3_orthogonal']
    have he : rot3 r *ᵥ (algebraMap ℝ ℂ ∘ n) = _ := rot3_mulVec_cast r n
    rw [tang, hs, turn_vecMulVec, ho, he]; rfl
  dsimp only [atf]
  rw [hs, turn_smul, ← hp, transpose_turn, ← turn_add, ← turn_smul _ (A + Aᵀ),
    ← turn_mul_mat, ← turn_mul_mat, trace_turn]

variable [Request] [Design] [Moment] [TT.Theory] [OscAPI]
variable (r : S3) (x : Tune) (t : ℝ) {v w : S2}

theorem turn_wall (h : S3.rotate r *ᵥ v.1 = w.1) :
    turn r⁻¹ (Grav.wall (data x).1 (t,w)) = Grav.wall (data (swivel r x)).1 (t,v) := by
  have he : r * S3.equator v * r⁻¹ = S3.equator w :=
    Subtype.ext (show S3.adj r (packQ v.1 0) = packQ w.1 0 by rw [S3.adj_pure, h])
  dsimp only [Grav.wall, TT.trace]
  rw [turn_smul, turn_atf, graviton_swivel, he, ← h, Matrix.mulVec_mulVec,
    S3.rotate_inv, S3.rotate_transpose_mul, Matrix.one_mulVec]

omit [OscAPI] in
private theorem both_wall (v : S2) :
    (data x).wall (t,v) = Grav.wall (data x).1 (t,v) +
      (Grav.wall (data (rev x)).1 (t,v)).map (starRingEnd ℂ) := by
  rw [Theory.wall_eq, rev_data]; rfl

theorem wall_swivel (h : S3.rotate r *ᵥ v.1 = w.1) :
    (rot3 r)ᵀ * (data x).wall (t,w) * rot3 r = (data (swivel r x)).wall (t,v) := by
  have he (A : CM 3) : turn r⁻¹ A = (rot3 r)ᵀ * A * rot3 r := by
    rw [turn, rot3_inv, Matrix.transpose_transpose]
  rw [← he, both_wall, turn_add, turn_conj, turn_wall _ _ _ h, turn_wall _ _ _ h,
    both_wall, rev_swivel]

end Tune
end

/-!
## Uniform spin paths
-/

section

namespace Tune

variable [Request] [Design] [Moment]

def orbit (w : V 3) (x : Tune) (t : ℝ) : Tune :=
  swivel (S3.exp (t • (2 : ℝ)⁻¹ • w)) x

theorem orbit_zero (w : V 3) (x : Tune) : orbit w x 0 = x := by
  rw [orbit, zero_smul, S3.exp_zero, swivel_one]

theorem orbit_hasDerivAt (w : V 3) (x : Tune) (t : ℝ) :
    HasDerivAt (orbit w x) (cardLie 0 w (orbit w x t)) t := by
  refine swivel_hasDerivAt ?_ x
  set v := (2 : ℝ)⁻¹ • w
  apply (S3.hasDerivAt_exp_smul t v).congr_deriv
  simp only [S3.basisAt, S3.exp, mulQ, imQ_packQ, reQ_packQ, add_comm, mul_comm,
    dotProduct_comm, cross3_smul, smul_cross3, cross3_self]

variable [CombTheory]

theorem norm_orbit (w : V 3) (x : Tune) (t : ℝ) : ‖orbit w x t‖ = ‖x‖ := by
  have e (s) : HasDerivAt (fun u => ⟪orbit w x u, orbit w x u⟫_ℂ) 0 s := by
    refine ((orbit_hasDerivAt w x s).inner ℂ (orbit_hasDerivAt w x s)).congr_deriv ?_
    rw [cardLie_inner, add_neg_cancel]
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  have h := is_const_of_deriv_eq_zero (fun s => (e s).differentiableAt) (fun s => (e s).deriv) t 0
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, orbit_zero, inner_self_eq_norm_sq]

theorem norm_cardLie_axis (w : V 3) (x : Tune) :
    ‖cardLie 0 w x‖ ≤ ((mid + 1)^10 * ‖w‖) * ‖x‖ := by
  simpa only [cut_all_mid, abs_zero, zero_add] using norm_cardLie_cut_le 0 w mid_pos.le x

theorem orbit_taylor (w : V 3) (x : Tune) (t : ℝ) :
    let B := (mid + 1)^10 * ‖w‖
    ‖orbit w x t - x - t • cardLie 0 w x‖ ≤ B^2 * ‖x‖ * |t|^2 := by
  intro B
  have hB : 0 ≤ B := by unfold B; positivity
  have first (s) : ‖orbit w x s - x‖ ≤ B * ‖x‖ * |s| := by
    have h (u) : ‖cardLie 0 w (orbit w x u)‖ ≤ B * ‖x‖ := by
      simpa only [norm_orbit] using norm_cardLie_axis w (orbit w x u)
    simpa only [sub_zero, orbit_zero, Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (orbit_hasDerivAt w x u).hasDerivWithinAt)
        (fun u _ => h u) (Set.mem_univ 0) (Set.mem_univ s)
  have hd (s) : HasDerivAt (fun u => orbit w x u - u • cardLie 0 w x)
      (cardLie 0 w (orbit w x s - x)) s := by
    rw [map_sub]
    have h := (orbit_hasDerivAt w x s).sub
      ((hasDerivAt_id' s).smul_const (cardLie 0 w x))
    rw [one_smul] at h; exact h
  have hb (s) (hs : s ∈ Set.Icc (-|t|) |t|) : ‖cardLie 0 w (orbit w x s - x)‖ ≤ B^2 * ‖x‖ * |t| := by
    rw [sq, mul_assoc B B, mul_assoc]
    exact (norm_cardLie_axis ..).trans <| mul_le_mul_of_nonneg_left
      ((first s).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))) hB
  have h := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb
    (show 0 ∈ _ from abs_le.mp (by rw [abs_zero]; exact abs_nonneg _)) (abs_le.mp (le_refl |t|))
  rw [sub_right_comm, sq |t|, ← mul_assoc]
  simpa only [orbit_zero, zero_smul, sub_zero, Real.norm_eq_abs] using h

end Tune
end

/-!
## When an oscillator reads a tune

Estimates, symbolic algebra, rapid representatives.
-/

section

open Ultra ZoomCalc Pack Tune

variable [Request] [Design] [Block]

abbrev BTune := ∀ [UIdx], Tune

/-- Read the amplitude on the medium band, in a fixed block. -/
structure Sings (x : WallOsc) (v : BTune) : Prop where
  real : Ev (Tune.real v)
  lift : RapLift x (data v).1

/-- Exponent of the medium cutoff. -/
def height : ℝ := s 600 * Years.chi

theorem price_mid : RPrice (-height) mid := by
  have h [UIdx] : mid = stepR (-height) := by
    rw [mid, M, ← Real.rpow_mul d_pos.le, mul_neg, stepR_eq]; rfl
  simp only [h]
  exact RPrice.step _

variable [OscAPI] [SchAPI]

variable {x y : WallOsc} {v u : BTune} {p a : ℝ} {q : Hy ℝ}

theorem RPrice.data_first (hv : RPrice a v) (hq : RPrice (-p) q)
    (hz : Ev (0 ≤ q)) (hc : Ev (cut q v = v)) (n : ℕ) :
    RPrice (a - 14*p - n*p) (spn n (data v).1) := by
  obtain ⟨C,_,h⟩ := spn_data_one n
  have z := (RPrice.const C).mul ((hq.pow (n+14)).mul hv.norm)
  rw [show a - 14*p - n*p = 0 + (((n+14 : ℕ) : ℝ)* -p + a) by push_cast; ring]
  refine z.of_le_real ?_
  filter_upwards [hz, hc] with _ hq' hc'
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact h hq' hc'

theorem tameRap_data (hv : Moderate ‖v‖) : TameRap (data v).1 := by
  obtain ⟨_,ha⟩ := RPrice.exists_of_moderate hv
  refine ⟨.of_forall (data_state v).pos.rapid, fun n => ?_⟩
  exact .of_thin (ha.data_first price_mid (.of_forall mid_pos.le) (.of_forall (cut_all_mid v)) n).real

namespace Sings

private theorem scale (z : Sings x v) :
    Ev (‖v‖ = Real.sqrt 2 * norm2 (data v).1) := by
  filter_upwards [z.real] with _ h
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm2_nonneg _)),
    norm_real_sq h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem moderate (h : Sings x v) : Moderate ‖v‖ := by
  have hn : Moderate (norm2 (data v).1) := by
    obtain ⟨C,_,hC⟩ := norm2_est (E := V 4)
    exact ((Moderate.const C).mul (h.lift.mod _)).of_bound
      (.of_le (.of_forall (norm2_nonneg _)) (.of_forall (hC (data_state v).pos.rapid)))
  exact ((Moderate.const _).mul hn).congr (h.scale.mono Eq.symm)

theorem price (h : Sings x v) (hv : RPrice a v) : Price (a - 14*height) x := by
  apply h.lift.price_iff.mpr
  simpa only [Nat.cast_zero, zero_mul, sub_zero] using
    (hv.data_first price_mid (.of_forall mid_pos.le) (.of_forall (cut_all_mid _)) 0).real

variable [BridgeTheory]

theorem shadow (hv : Ev (Tune.real v)) (hm : Moderate ‖v‖) :
    Sings (shadowZ _ _ (data v).1) v :=
  ⟨hv, (tameRap_data hm).rapLift_shadow⟩

theorem band_cut (h : Sings x v) (hq : RPrice (-p) q)
    (hz : Ev (0 ≤ q)) (hc : Ev (cut q v = v)) : Band p x :=
  let ⟨_,ha⟩ := RPrice.exists_of_moderate h.moderate
  h.lift.band_of_spn (fun n => (ha.data_first hq hz hc n).real)

theorem band (h : Sings x v) : Band height x :=
  h.band_cut price_mid (.of_forall mid_pos.le) (.of_forall (cut_all_mid _))

theorem soft (h : Sings x v) : SoftZ x := ⟨_,h.band⟩

theorem pos [FockTheory] (h : Sings x v) : Pos x :=
  pos_of_state h.soft h.lift (.of_forall (data_state _).pos)

theorem norm (h : Sings x v) : Reads (K.sqrt 2 * knorm2 x) ‖v‖ :=
  ((Reads.ofNat 2).sqrt.mul (h.lift.reads_knorm2 h.soft)).congr (h.scale.mono Eq.symm)

theorem ip (hx : Sings x v) (hy : Sings y u) :
    Reads (2 * (kip2 x y).re) (⟪v, u⟫_ℂ).re := by
  refine ((Reads.ofNat 2).mul (hx.lift.reads_kip2 hy.lift hx.soft hy.soft).re).congr ?_
  filter_upwards [hx.real, hy.real] with _ h k
  rw [inner_real_data h k]
  rfl

omit [SchAPI] [OscAPI] [BridgeTheory]

theorem uniq (hx : Sings x v) (hy : Sings y v) : x = y := hx.lift.uniq hy.lift

theorem add (hx : Sings x v) (hy : Sings y u) : Sings (x + y) (v + u) where
  real := by
    filter_upwards [hx.real, hy.real] with _ h k
    rw [Tune.real, map_add, h, k]
  lift := by
    simp only [map_add, Prod.fst_add]
    exact hx.lift.add hy.lift

theorem sub (hx : Sings x v) (hy : Sings y u) : Sings (x - y) (v - u) where
  real := by
    filter_upwards [hx.real, hy.real] with _ h k
    rw [Tune.real, map_sub, h, k]
  lift := by
    simp only [map_sub, Prod.fst_sub]
    exact hx.lift.sub hy.lift

theorem smul (hx : Sings x v) {t : K} {T : Hy ℝ} (ht : Reads t T) :
    Sings (t • x) (T • v) where
  real := by
    filter_upwards [hx.real] with _ h
    rw [Tune.real, map_smul, h]
  lift := by
    simp only [LinearMap.map_smul_of_tower, Prod.smul_fst]
    exact hx.lift.smul ht

theorem J (hx : Sings x v) : Sings ((-KC.I) • x) (Tune.J v) where
  real := hx.real.mono Tune.real.J
  lift := by
    simp only [J_data]
    exact hx.lift.smul Reads.I.neg

end Sings
end

/-!
## Reading angular differentiation from the action

If a K motion intertwines the finite rotation, read its generator.
-/

section

open Ultra ZoomCalc Pack Tune

variable [Request] [Design] [Block]

variable {W : Hy (V 3)} {v : BTune}

variable [CombTheory]

omit [CombTheory] in
private theorem mass_price (h : Moderate ‖W‖) :
    ∃ p, RPrice p ((mid+1)^10 * ‖W‖) := by
  obtain ⟨_,hw⟩ := RPrice.exists_of_moderate h
  refine ⟨_, (((price_mid.mono (min_le_left _ 0)).add
    ((RPrice.const 1).mono (min_le_right _ _))).pow 10).mul hw.norm⟩

theorem moderate_axis (hv : Moderate ‖v‖) (hw : Moderate ‖W‖) :
    Moderate ‖cardLie 0 W v‖ :=
  let ⟨_,hp⟩ := mass_price hw
  let ⟨_,hq⟩ := RPrice.exists_of_moderate hv
  ((hp.mul hq.norm).of_le_real (.of_forall (norm_cardLie_axis W v))).moderate

theorem moderate_orbit (hv : Moderate ‖v‖) (W : Hy (V 3)) (T : Hy ℝ) :
    Moderate ‖orbit W v T‖ := by
  simpa only [norm_orbit]

private theorem remainder (hv : Moderate ‖v‖) (hw : Moderate ‖W‖) :
    ∃ p, ∀ (r : ℝ) (T : Hy ℝ), RPrice r T →
      RPrice (p+r) (T⁻¹ • (orbit W v T - v - T • cardLie 0 W v)) := by
  obtain ⟨_,hp⟩ := mass_price hw
  obtain ⟨_,hq⟩ := RPrice.exists_of_moderate hv
  refine ⟨_, fun r T ht => ((((hp.pow 2).mul hq.norm).mul ht.norm).of_le_real ?_)⟩
  apply Ev.of_forall
  intro _
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left (orbit_taylor W v T) (by positivity)).trans ?_
  rw [mul_left_comm, sq |T|, inv_mul_eq_div, mul_self_div_self]

variable [SchAPI] [OscAPI]

theorem hasDifZ_orbit {y : WallOsc} {f : K → WallOsc} (hx : Sings (f 0) v)
    (hw : Moderate ‖W‖) (hy : Sings y (cardLie 0 W v))
    (hf : ∀ {t : K} {T : Hy ℝ}, Reads t T → Sings (f t) (orbit W v T)) :
    HasDifZ f 0 1 y := by
  obtain ⟨p,h⟩ := remainder hx.moderate hw
  intro q
  refine ⟨q + 14*height - p, fun t pt nt => ?_⟩
  obtain ⟨T,r⟩ := exists_reads t
  have z := (((hf r).sub hx).sub (hy.smul r)).smul (r.inv nt)
  have hb := z.price (h _ _ (r.price_iff.mp pt).abs)
  rw [show p + (q + 14*height - p) - 14*height = q by ring, smul_sub,
    inv_smul_smul₀ nt] at hb
  rwa [smul_eq_mul, mul_one, zero_add]

end

/-!
## Rotating in zoom
-/

section

open Ultra ZoomCalc Pack Tune Matrix

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory]
variable [CombTheory] [TT.Theory] [TT.KTheory] [InstallTheory] [WallMotionTheory]

namespace Sings

variable [Request] [Design] [Block] {x : WallOsc} {v : BTune}
variable {w : Fin 3 → K} {W : Hy (V 3)} {t : K} {T : Hy ℝ}

omit [CombTheory] in
private theorem spin {r : KS3} {R : Hy S3} (hx : Sings x v) (hr : Reads r R)
    (hm : Moderate ‖swivel R v‖) :
    Sings (wspin r⁻¹ x) (swivel R v) := by
  have hre : Ev (Tune.real (swivel R v)) := by
    filter_upwards [hx.real] with _ h
    rw [Tune.real, rev_swivel, h]
  have hy := shadow hre hm
  refine (show wspin r⁻¹ x = shadowZ _ _ (data (swivel R v)).1 from ?_) ▸ hy
  apply TT.KTheory.wall_inj ((osc_laws.spin r⁻¹).pos hx.pos) hy.pos
  funext ⟨t,n⟩
  rw [kWall_wspin hx.soft]
  simp only [inv_inv]
  have hw := TT.KTheory.models_wall hx.lift (Set.mem_univ _) <|
    (Reads.rep t).pair (hr.ks2_rotate (.rep n))
  have ho : Reads (r⁻¹.rotate.map KC.ofK) (Spin.rot3 R⁻¹) :=
    fun i j => (hr.ks3_inv.rotate_entry i j).ofK
  have ht : Reads (r⁻¹.rotate.map KC.ofK)ᵀ (Spin.rot3 R⁻¹)ᵀ := fun i j => ho j i
  exact ((ho.matMul hw).matMul ht).eq
    (TT.KTheory.models_wall hy.lift (Set.mem_univ _) <| (Reads.rep t).pair (.rep n))
    (.of_forall (turn_wall _ _ _ rfl))

theorem spin_path (hx : Sings x v) (hw : Reads w W) (ht : Reads t T) :
    Sings (wspin (KS3.exp ((t/2) • w)) x) (orbit (-W) v T) := by
  have hr : Reads (KS3.exp (-((t/2) • w))) (S3.exp (T • (2 : ℝ)⁻¹ • (-W))) := by
    rw [div_eq_mul_inv, mul_smul, ← smul_neg, ← smul_neg]
    exact (ht.smul (((Reads.ofNat 2).inv two_ne_zero).smul hw.neg)).ks3_exp
  have z := hx.spin hr (moderate_orbit hx.moderate (-W) T)
  rwa [KS3.exp_neg, inv_inv] at z

private theorem spin_deriv (hx : Sings x v) (hw : Reads w W) :
    Sings ((-KC.I) • wAng w x) (cardLie 0 (-W) v) := by
  have hr : Ev (Tune.real (cardLie 0 (-W) v)) := by
    filter_upwards [hx.real] with _ h
    exact h.cardLie ..
  have hm := hw.neg.moderate_norm
  have hy := shadow hr (moderate_axis hx.moderate hm)
  have he := osc_laws.hasDifZ_wspin hx.soft w
  refine he.uniq (hasDifZ_orbit ?_ hm hy (fun ht => hx.spin_path hw ht)) ▸ hy
  rw [zero_div, zero_smul, KS3.exp_zero, osc_laws.wspin_one hx.soft]
  exact hx

variable [RawTheory]

omit [CombTheory] [TT.Theory] [TT.KTheory] [BridgeTheory] [FockTheory]
    [InstallTheory] [WallMotionTheory] in
theorem energy (hx : Sings x v) (ht : Reads t T) :
    Sings (KC.I • (t • wEnergy x)) (cardLie T 0 v) where
  real := by
    filter_upwards [hx.real] with _ h
    exact h.cardLie ..
  lift := by
    simp only [strike_energy]
    exact ((hx.lift.wEnergy).smul ht).smul Reads.I

theorem lie (hx : Sings x v) (ht : Reads t T) (hw : Reads w W) :
    Sings (KC.I • (t • wEnergy x + wAng w x)) (cardLie T W v) := by
  have eqn [UIdx] : cardLie T W v = cardLie T 0 v - cardLie 0 (-W) v := by
    rw [eq_sub_iff_add_eq, ← _root_.add_apply, ← cardLie_add, add_zero,
      add_neg_cancel]
  simp only [eqn]
  have h := (hx.energy ht).sub (hx.spin_deriv hw)
  rwa [neg_smul, sub_neg_eq_add, ← smul_add] at h

end Sings

theorem piano [RawTheory] : PianoTheory where
  data_J := J_data
  data_rev := rev_data
  state_data := data_state
  inner_data := inner_real_data
  lift_cardLie hv hx ht hw := (Sings.lie ⟨hv,hx⟩ ht hw).lift

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.piano

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
