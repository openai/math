module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pulse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Binding
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Score
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.PressureMismatch
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.Spec
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative

/-!
# Resonant pulses and comparison

Tools for working with the tuned K waves (Paper II A.9):
* amplitudes from the resonance score;
* K-supported packets in a given width class; their cost including
  the startup factor; building and verifying such packets using only
  one half of the labels;
* precise tuning signature for later spin analysis;
* frozen comparison at active pressure.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField
open scoped FastPack

/-! ## Amplitudes -/

section

variable [Scale] {r : FrequencyGraph} {i j : r.Idx}

lemma As_pos : 0 < As := by tfast
lemma As_ne : As ≠ 0 := As_pos.ne'

lemma norm_As : ‖As‖ = ‖A‖ * Real.exp (Ex.g / 2) := by
  rw [As, norm_mul, norm_cpowN (Ex.g / 2)]

lemma amp_eq {t} (ht : t ∈ timeTile.dom) : (amp t : 𝓒) = As • Time.alpha t := by
  rw [amp, map_mul, Time.alpha_apply ht, Algebra.smul_def]

lemma norm_amp {t} (ht : t ∈ timeTile.dom) : ‖amp t‖ = ‖As‖ * ‖Time.alpha t‖ := by
  rw [amp, norm_mul, Time.alpha_apply ht, norm_algebraMap']

lemma norm_amp_le (t) : ‖amp t‖ ≤ ‖As‖ := by
  rw [amp, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Time.alphaStep_norm _)

lemma pref_symm (i j : r.Idx) : pref i j = pref j i := by
  rw [pref, pref, r.coupling_symm]

lemma norm_pref (h : r.Adj i j) : ‖pref i j‖ = ‖drive‖ := by
  rw [pref, norm_div, norm_fixed h.coupling_ne, div_one]

lemma mul_pref (h : r.Adj i j) : Coupling.factor i j * pref i j = jump := by
  unfold Coupling.factor
  have hne : (fixed (r.coupling i j) : 𝓡) ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_fixed h.coupling_ne).trans_ne one_ne_zero)
  have hkd : (K / D) ^ 2 ≠ 0 := by tfast
  rw [pref, mul_assoc, mul_div_cancel₀ _ hne, drive,
    ← inv_div K D, inv_pow, mul_left_comm, mul_inv_cancel₀ hkd, mul_one]

end

/-! ## K-beams and their cost -/

section

variable [Scale]

/-- Legal K-packet. -/
structure Beam (w : Width) (p : Skt) : Prop where
  good : Packet.Good w p
  kp : Packet.kp p = p

/-- Packet size including charge. -/
abbrev Fee (p : Skt) (r : ℝ) :=
  Packet.WOver p tWeight Set.univ (.const r)

variable {w : Width} {p q : Skt} {r r' : ℝ}

/-- Bound on a fixed line, with startup. -/
def Fair (l : Label) (t : 𝓡) (u : TrigonometricField slab) (r : ℝ) :=
  ∀ z, ‖u (t, z)‖ ≤ (rampWeight t).eval l * r

lemma fee_iff : Fee p r ↔ ∀ l, ∀ t ∈ timeTile.dom, Fair l t (p l) r := by
  constructor
  · intro h l t ht z
    have v := h (t, z) ⟨ht, trivial⟩ trivial l
    rw [Cost.eval_const] at v
    exact v
  · rintro h ⟨t, z⟩ ht - l
    rw [Cost.eval_const]
    exact h l t ht.1 z

lemma fair (h : Fee p r) (l) {t} (ht : t ∈ timeTile.dom) : Fair l t (p l) r :=
  fee_iff.mp h l t ht

variable {l : Label} {t : 𝓡} {u : TrigonometricField slab}

lemma Fair.mono (h : Fair l t u r) (hr : r ≤ r') : Fair l t u r' :=
  fun z => (h z).trans (mul_le_mul_of_nonneg_left hr (Wt.nonneg_eval ..))

lemma loosen (h : Fee p r) (hr : r ≤ r') : Fee p r' :=
  h.le hr

lemma scale_fee {p : Skt} {m m' : ℝ} (hp : Fee p m) {a : 𝓡}
    (ha : ‖a‖ * m ≤ m') : Fee (a • p) m' :=
  loosen (hp.smul a) ha

lemma Fair.zero (hr : 0 ≤ r) : Fair l t 0 r := by
  intro z
  rw [TrigonometricField.zero_apply, norm_zero]
  exact mul_nonneg (Wt.nonneg_eval ..) hr

lemma Fair.star (h : Fair l t u r) : Fair (-l) t (star u) r := by
  intro z
  rw [TrigonometricField.star_apply, norm_star, Wt.neg_label]
  exact h z

lemma Fair.charge (h : Fair l t u r) (ht : t ∈ timeTile.dom) (hl : Label.charge l ≠ 0)
    (z) : ‖u (t, z)‖ ≤ ‖Time.alpha t‖ * r := by
  rw [norm_alpha_eq ht, ← Wt.charged _ hl]
  exact h z

lemma mirror (h : star p = p) (l) : p (-l) = star (p l) := by
  calc
    p (-l) = star p (-l) := by rw [h]
    _ = _ := by rw [Pack.star_apply, neg_neg]

namespace Beam

lemma add (hp : Beam w p) (hq : Beam w q) : Beam w (p + q) :=
  ⟨hp.good.add hq.good, by rw [map_add, hp.kp, hq.kp]⟩

lemma sub (hp : Beam w p) (hq : Beam w q) : Beam w (p - q) :=
  ⟨hp.good.sub hq.good, by rw [map_sub, hp.kp, hq.kp]⟩

lemma smul (hp : Beam w p) (a : 𝓡) : Beam w (a • p) :=
  ⟨hp.good.smul a, by rw [ContinuousLinearMap.map_smul_of_tower, hp.kp]⟩

lemma pulse (hp : Beam w p) (hl : Label.isK l) : Pulse w (demod l (p l)) :=
  hp.good.macro.pulse_demod hl

open Frozen Binding

lemma disp [Frozen.Data] [Frozen.Moves] (hp : Beam w p) : Beam w (disp p) :=
  ⟨⟨Moves.disp_macro hp.good.macro, Moves.disp_silent hp.good.silent,
    by rw [← Moves.disp_star, hp.good.real]⟩, Moves.disp_kp hp.kp⟩

variable [Capacity] [Binding.Data]

lemma undo [Binding.Law] (hp : Beam w p) : Beam w (undo p) :=
  ⟨Law.good_undo hp.good, Law.kp_undo p⟩

lemma disp_coeff [Frozen.Data] [Binding.Inverse] (hp : Beam w p) (l) :
    Frozen.disp p l = push l (p l) :=
  Inverse.disp hp.good.macro hp.kp _

end Beam

variable {ι : Type} {k : ι → Label}

/-- A packet on some set of labels (keys) and their negatives. -/
structure Foot (k : ι → Label) (p : Skt) : Prop where
  real : star p = p
  off {l : Label} : (∀ i, l ≠ k i ∧ l ≠ -(k i)) → p l = 0

namespace Foot

lemma check (h : Foot k p) {P : Label → Prop}
    (zero : ∀ l, p l = 0 → P l)
    (neg : ∀ l, p (-l) = star (p l) → P l → P (-l))
    (pos : ∀ i, P (k i)) (l) : P l := by
  by_cases hk : ∃ i, l = k i ∨ l = -(k i)
  · obtain ⟨i, rfl | rfl⟩ := hk
    · exact pos _
    · exact neg _ (mirror h.real _) (pos _)
  · push Not at hk
    exact zero _ (h.off hk)

lemma fee (h : Foot k p) (hr : 0 ≤ r)
    (pos : ∀ i t, t ∈ timeTile.dom → Fair (k i) t (p (k i)) r) :
    Fee p r := by
  rw [fee_iff]
  refine h.check ?_ ?_ pos
  · intro l hl t _
    rw [hl]
    exact .zero hr
  · intro l hl h t ht
    rw [hl]
    exact (h t ht).star

lemma at_zero (h : Foot k p) {x} (pos : ∀ i, p (k i) x = 0) : ∀ l, p l x = 0 := by
  refine h.check ?_ ?_ pos
  · intro l hl
    rw [hl, TrigonometricField.zero_apply]
  · intro l hl he
    rw [hl, TrigonometricField.star_apply, he, star_zero]

lemma beam (h : Foot k p)
    (hk : ∀ i, Label.isK (k i))
    (pulse : ∀ i, Pulse w (demod (k i) (p (k i))))
    (wait : ∀ i t, t ∈ timeTile.dom → t ≤ -(3 * emissionTimescale) → ∀ z, p (k i) (t, z) = 0) :
    Beam w p := by
  have pulses : ∀ l, Pulse w (demod l (p l)) := by
    refine h.check ?_ ?_ pulse
    · intro l hl
      rw [hl, map_zero]
      exact .zero
    · intro l hl hp
      rw [hl, demod_star, neg_neg]
      exact hp.star
  refine ⟨⟨Packet.macro_of_pulse p pulses ?_, ?_, h.real⟩, ?_⟩
  · intro _ l t z ht he
    exact h.at_zero (fun i => wait i _ ht (cut_era he) z) l
  · rintro l ⟨t, z⟩ ht (he : Early t)
    have ht' : t ≤ -(3 * emissionTimescale) := le_of_not_gt (fun h => Time.not_early₃ (he.mono h.le))
    exact h.at_zero (fun i => wait i _ ht.1 ht' z) l
  · refine Coupling.kp_of_off (fun l hl => h.off (fun i => ?_))
    constructor <;> rintro rfl
    · exact hl (hk _)
    · exact hl (by simpa using hk i)

lemma smul (h : Foot k p) (a : 𝓡) : Foot k (a • p) where
  real := by rw [star_smul, star_trivial, h.real]
  off hn := by rw [Pack.smul_apply, h.off hn, smul_zero]

lemma dispersed [Capacity] [Binding.Data] [Frozen.Data] [Frozen.Moves] [Binding.Inverse]
    (h : Foot k p) (hp : Beam w p) : Foot k (Frozen.disp p) where
  real := hp.disp.good.real
  off hn := by rw [hp.disp_coeff, h.off hn, map_zero]

end Foot

lemma foot_both (h : ∀ l, (∀ i, l ≠ k i) → p l = 0) : Foot k (Rectification.both p) where
  real := Rectification.star_both p
  off {l} hn := by
    rw [Rectification.both, Pack.add_apply, Pack.star_apply, h l (fun i => (hn i).1),
      h (-l) (fun i e => (hn i).2 (neg_eq_iff_eq_neg.mp e)), star_zero, add_zero]

lemma both_eq (h : p (-l) = 0) : Rectification.both p l = p l := by
  rw [Rectification.both, Pack.add_apply, Pack.star_apply, h, star_zero, add_zero]

end

/-!
## Resonance certificate for spin analysis

The signature left by our tuning on the narrow solution, needed
in computing spin (Paper II A.9–A.10).
-/

section

variable [Scale]

/-- Off-resonant pressure budget. -/
def small := ‖A‖ * Real.exp (-0.144)

variable [Capacity] [Binding.Data]

/-- Calibration for direct strike envelope. -/
def knock (i : trios.Idx) (t z : 𝓡) : 𝓒 :=
  (amp t : 𝓒) * jump * Binding.θ i (t, z)

variable [Frozen.Data]

/-- Certificate for spin. Pure-active leading pressure `pa` agrees with
K pressure `p` at resonances. Its direct strikes there are calibrated
to sharp impulses, with relative error. -/
structure Wave (p b pa : Skt) : Prop where
  active : Coupling.ActiveField trios .narrow pa
  grating : Coupling.ActiveField trios .narrow b
  close : Fee (p - pa) small
  exact {l} : trios.Resonant l → p l = pa l
  calibrated {t i j} (ht : t ∈ timeTile.dom) (h : trios.Adj i j) (z) :
    ‖env (Coupling.strike pa i (trios.m i.1) 0 j) (trios.primary i) (t, z) -
      trios.chord i j * knock i t z‖ ≤ ‖FrequencyGraph.breaker‖ * ‖knock i t z‖
  selected {t l} (ht : t ∈ timeTile.dom) (hl : trios.Selected l) :
    Coupling.Charge pa b t l ‖amp t‖
  cost {t i j} (ht : t ∈ timeTile.dom) (h : trios.Adj i j) :
    Coupling.Charge pa b t (trios.ctrl i j) ‖drive‖
  dark {l} : trios.Selected l → b l = 0

variable [Certificate]

class WaveLaw : Prop where
  cert {p b} : Shining p b ↔ ∃ pa, Wave p b pa

end

theorem buildCertificate : WStep (Binding.Data Frozen.Data) (Certificate : WaveLaw) := by
  filter_upwards with _
  intros
  let c : Certificate := ⟨fun p b => ∃ pa, Wave p b pa⟩
  exact ⟨c, ⟨Iff.rfl⟩⟩

end HarmonicTransfer.ResonanceTuning

/-!
## Frozen comparison at active input

We truncate the trial pressure when evaluating the quadratic mismatch.
For spin we can truncate further (in narrow class).
-/

namespace HarmonicTransfer.Frozen

open Analysis.AsymptoticField Packet ElasticDrive ResonanceTuning
open scoped FastPack

variable [Scale]

private abbrev cost := ‖D‖ * ‖A‖

private lemma kg {w b} (hb : Grating w b) :
    Fee (K • kp b) cost := by
  have h : Fee (kp b) ‖A * J / K‖ :=
    hb.size.kp_only.mono ⟨norm_nonneg _, norm_nonneg _, le_rfl⟩
  exact scale_fee h (by tfast)

lemma active_fee {p pa : Skt} (hp : Fee p (‖D‖ * ‖A‖)) (he : Fee (p - pa) small) :
    Fee pa (‖D‖ * ‖A‖) := by
  rw [← sub_sub_self p pa]
  exact hp.sub_same (loosen he (by tfast))

lemma pair_fee {p p' : Skt} {r r' : ℝ} (hp : Fee p r) (hp' : Fee p' r') {t}
    (ht : t ∈ timeTile.dom) (i) : PairAt p p' t i ((rampWeight t).eval i * (r * r')) := by
  have hp0 := (norm_nonneg _).trans hp.norm_const
  have hp0' := (norm_nonneg _).trans hp'.norm_const
  rintro j k rfl x x'
  refine (mul_le_mul (fair hp j ht x) (fair hp' k ht x') (norm_nonneg _)
    (mul_nonneg (Wt.nonneg_eval ..) hp0)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (Wt.mul_le_add ..) (mul_nonneg hp0 hp0')

variable [Data] [Sizes]

lemma bil_fee {p b p'} {w} (hm : Macro w b) (hk : kp b = b)
    {r r'} (hp : Fee p r) (hb : Fee (K • b) r) (hp' : Fee p' r') :
    Fee (bil (p, b) p') (‖D‖ ^ 20 * ‖K‖ ^ 2 * (r * r')) := by
  rw [fee_iff]
  intro i t ht z
  rw [mul_left_comm]
  refine Sizes.bil_at hm hk ht ?_ z
  intro j k he x y
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine max_le (pair_fee hp hp' ht i j k he x y) ?_
  simpa only [Pack.smul_apply, TrigonometricField.smul_apply,
    norm_smul] using pair_fee hb hp' ht i j k he x y

namespace Match

variable [Vacuum] [Elastic] [DirectMap] [Match] {μ w} {s : State}

/-- Quadratic size suffices here: linear approximation to the mismatch. -/
lemma rough (hs : s.Core μ w) :
    Fee (s.psi - (disp s.Pk + K • kp s.gr)) (‖A‖ * Real.exp (-0.149)) := by
  have hi := hs.trial.input
  have he := bil_fee hi.gr.macro.kp (kp_kp _) hi.pk_le (kg hi.gr) hi.pk_le
  rw [← sub_add_cancel (s.psi - _) (quad s.Pk (kp s.gr)), sub_sub]
  exact (loosen (approx hs) (by tfast)).add_same (loosen he (by tfast))

omit [Data] [Sizes] [Vacuum] [Elastic] [DirectMap] [Match] in
private lemma shuffle {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓒 E]
    (B : Bilin (E × E) E E) (y p q a b : E) :
    y - (a + B (q, b) q) =
      y - (a + B (p, b) p) + B (p - q, 0) p + B (q, b) (p - q) := by
  rw [show (p - q, 0) = (p, b) - (q, b) by simp, B.map_sub,
    (B (q, b)).map_sub, sub_apply]
  symm
  rw [← sub_sub, ← add_sub_assoc, ← add_sub_assoc,
    sub_add_cancel, sub_add_cancel, sub_sub]

/-- Upgrade if given an approximation `pa` to the pressure. Compute
quadratic mismatch only at `pa`, leaving the linear term exact. -/
lemma active (hs : s.Core μ w) {pa} (he : Fee (s.Pk - pa) small) :
    Fee (s.psi - (disp s.Pk + K • kp s.gr + quad pa (kp s.gr))) err := by
  have hi := hs.trial.input
  have hp : Fee pa cost := active_fee hi.pk_le he
  let b := kp s.gr
  have h₁ : Fee (bil (s.Pk - pa, 0) s.Pk) err := loosen
    (bil_fee (Macro.zero (w := w)) (ContinuousLinearMap.map_zero _) he (by
      rw [smul_zero]
      exact loosen WOver.zero (by tfast)) hi.pk_le) (by tfast)
  have h₂ : Fee (bil (pa, b) (s.Pk - pa)) err :=
    loosen (bil_fee hi.gr.macro.kp (kp_kp _) hp (kg hi.gr) he) (by tfast)
  rw [quad, shuffle _ _ s.Pk]
  exact ((approx hs).add_same h₁).add_same h₂

end HarmonicTransfer.Frozen.Match

end

end OAI.MathematicalPhysics.NavierStokes
