module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Profile
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
public import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff
import OAI.Analysis.AsymptoticField.Ratio

/-!
# Tones

The single-focus center system, in *material* edge coordinates. The center
is the limit in which each edge has zero width; in the actual kernel the
edges are smooth but the center generator intertwines with edge averaging
to high accuracy.

Carrier detuning is allowed here for response estimates; $m$ controls
the growth schedule, $m_{eff}$ the actual phase.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open scoped FastCol

section

variable [Scale] [p : Params]

abbrev Edge := 𝓒 × 𝓒

def J (f : Focus) := burst / f.D

def gap (f : Focus) := (mu * f.r)⁻¹

/-- Tone: `(focus, pair taper, m, effective m)`. -/
abbrev Tone := Focus × 𝓡 × 𝓡 × 𝓡

namespace Tone

def f (d : Tone) := d.1
def χ (d : Tone) := d.2.1
def m (d : Tone) := d.2.2.1
def eff (d : Tone) := d.2.2.2

def k (d : Tone) (s : State) := d.eff * height d.f s

def phase (d : Tone) (s : State) :=
  d.eff / d.f.r * (s.η + (d.χ * J d.f - d.f.L) * s.T)

def amp (d : Tone) (s : State) := s.D * d.χ * J d.f / 2

end Tone

def off (k : 𝓡) := Δ * cexp (1 - k)

def matrix (A k φ : 𝓡) (z : Edge) : Edge :=
  A • (a₁ • z.1 - off k • (wave (-φ) * z.2),
    off k • (wave φ * z.1) - a₂ • z.2)

namespace Tone

def H (d : Tone) (s : State) := matrix (d.amp s) (d.k s) (d.phase s)

def gen (d : Tone) (s : 𝓡 → State) (fog : 𝓡 → 𝓡) (t : 𝓡) (z : Edge) :=
  (-cI) • d.H (s t) z - fog t • z

/-- Hermitian form (signature (1,1)). -/
def pairing (z y : Edge) := star z.1 * y.1 - star z.2 * y.2

/-- Forward launch at cutL: oriented for growth in
phase-corrected coordinates. -/
def launchPlus (d : Tone) (s : 𝓡 → State) : Edge :=
  (1, wave (d.phase (s (cutL d.f.time))) * (-cI))

/-- Similarly for backward launch at cutR. -/
def launchMinus (d : Tone) (s : 𝓡 → State) : Edge :=
  (1, wave (d.phase (s (cutR d.f.time))) * cI)

/-- Amplification tariff: grows only for the fundamental in the core window. -/
def boost (d : Tone) (t : 𝓡) : ℝ :=
  if d.m = 1 then ‖rise d.f.time t‖ else 1

def cost (d : Tone) (a b : 𝓡) := d.boost (max a b) / d.boost (min a b)

structure OK (d : Tone) : Prop where
  focus : d.f.OK
  carrier : d.m = 1 ∨ 2 ≤ d.m
  cap : ‖d.m‖ ≤ ‖sp 1.4‖
  tune : ‖d.eff - d.m‖ ≤ ‖sp (-0.1)‖
  taper : d.χ ∈ Icc 0 1

/-- Charge a damping weight on growing harmonics, allowing us to
bound all of them by the same tariff. Clear fundamentals. -/
inductive Fog (d : Tone) : (𝓡 → 𝓡) → Prop
  | clear : ‖d.m‖ ≤ 1 → Fog d 0
  | high : 2 ≤ d.m → Fog d (damp d.m d.f.time)

/-- Allowed time orientation. -/
def Travel (fog : 𝓡 → 𝓡) (a b : 𝓡) := a ≤ b ∨ fog = 0

/-- Setup for propagation. See `Central` for stability and gain. -/
structure Ready (d : Tone) (s : 𝓡 → State) (fog : 𝓡 → 𝓡) (a b : 𝓡) : Prop where
  ok : d.OK
  focused : Focused d.f s (uIcc a b)
  short : |b - a| ≤ 10000
  foggy : d.Fog fog
  travel : Travel fog a b

end Tone

/-! ### Interval bookkeeping -/

variable {f : Focus} {s : 𝓡 → State} {I K : Set 𝓡} {a b t : 𝓡}

lemma Profile.mono (h : Profile f s I) (hk : K ⊆ I) : Profile f s K := by
  refine ⟨h.focus, h.ni.mono hk, fun t ht => h.late t (hk ht),
    fun t ht => (h.clock t (hk ht)).mono hk, ?_⟩
  intro t ht
  obtain ⟨_, _, x, y, z⟩ := h.rates t (hk ht)
  exact ⟨_, _, x.mono hk, y.mono hk, z⟩

lemma Focused.mono (h : Focused f s I) (hk : K ⊆ I) : Focused f s K :=
  let ⟨s₀, h₀, close⟩ := h.close
  ⟨h.ni.mono hk, s₀, h₀.mono hk, fun t ht => close t (hk ht)⟩

omit [Params] in
lemma short_norm (h : |b - a| ≤ 10000) : ‖b - a‖ ≤ 1 := by trop [norm_le_of_abs_le h]

namespace Tone

variable {d : Tone} {fog : 𝓡 → 𝓡}

omit [Params] in
lemma Travel.split (h : Travel fog a b) (ht : t ∈ uIcc a b) :
    Travel fog a t ∧ Travel fog t b := by
  rcases h with h | h
  · rw [uIcc_of_le h] at ht; exact ⟨.inl ht.1, .inl ht.2⟩
  · exact ⟨.inr h, .inr h⟩

lemma Ready.sub (h : d.Ready s fog a b) {x y}
    (sub : uIcc x y ⊆ uIcc a b) (ht : Travel fog x y) : d.Ready s fog x y :=
  ⟨h.ok, h.focused.mono sub, (abs_sub_le_of_uIcc_subset_uIcc sub).trans h.short, h.foggy, ht⟩

lemma Ready.left (h : d.Ready s fog a b) (ht : t ∈ uIcc a b) : d.Ready s fog a t :=
  h.sub (uIcc_subset_uIcc_left ht) (h.travel.split ht).1

lemma Ready.right (h : d.Ready s fog a b) (ht : t ∈ uIcc a b) : d.Ready s fog t b :=
  h.sub (uIcc_subset_uIcc_right ht) (h.travel.split ht).2

variable (d)

lemma boost_one (t) : 1 ≤ d.boost t := by
  unfold boost; split
  · exact one_le_norm_rise ..
  exact le_rfl

lemma boost_mono : Monotone d.boost := by
  intro a b h
  unfold boost; split
  · exact monotone_norm_rise _ h
  exact le_rfl

lemma boost_pos (t) : 0 < d.boost t := zero_lt_one.trans_le (d.boost_one t)

lemma cost_one (a b) : 1 ≤ d.cost a b :=
  (one_le_div (d.boost_pos _)).mpr (d.boost_mono min_le_max)

lemma cost_pos (a b) : 0 < d.cost a b := zero_lt_one.trans_le (d.cost_one a b)

lemma cost_comm (a b) : d.cost a b = d.cost b a := by
  unfold cost; rw [min_comm, max_comm]

lemma cost_le (h : a ≤ b) : d.cost a b = d.boost b / d.boost a := by
  rw [cost, min_eq_left h, max_eq_right h]

lemma cost_comp (h : t ∈ uIcc a b) : d.cost a t * d.cost t b = d.cost a b := by
  rw [mul_comm]; exact ratio_chain _ h (d.boost_pos t).ne'

lemma cost_sub {x y} (sub : uIcc x y ⊆ uIcc a b) : d.cost x y ≤ d.cost a b := by
  refine div_le_div₀ (d.boost_pos _).le (d.boost_mono ?_) (d.boost_pos _) (d.boost_mono ?_)
  · exact (sub (show max x y ∈ uIcc x y from ⟨min_le_max, le_rfl⟩)).2
  · exact (sub (show min x y ∈ uIcc x y from ⟨le_rfl, min_le_max⟩)).1

lemma cost_eq_one (h : d.m ≠ 1) (a b) : d.cost a b = 1 := by simp [cost, boost, h]

variable {d}

lemma Fog.nonneg (h : d.Fog fog) (t) : 0 ≤ fog t := by
  cases h
  · exact le_rfl
  exact damp_nonneg ..

lemma Fog.ni (h : d.Fog fog) : NearlyInternalOn fog I := by
  cases h with
  | clear => exact NearlyInternalOn.const _
  | high hi => exact ni_damp hi ..

lemma Fog.zero (h : d.Fog fog) (hm : d.m = 1) : fog = 0 := by
  cases h
  · rfl
  exfalso; tiny_linarith (α := 𝓡)

end Tone

namespace Estimates
lemma cost_range (d : Tone) (a b) :
    Trop.Trigger (d.cost a b) (1 ≤ d.cost a b ∧ d.cost a b ≤ cap 900) := by
  refine ⟨d.cost_one a b, ?_⟩
  unfold Tone.cost Tone.boost
  split
  · trop []
  trop [lin% p.B_pos 900]
attribute [scoped trop_rule] cost_range
end Estimates

end

/-! ### Estimates and regularity of center coefficients -/

open scoped Estimates

variable [Scale]

lemma state_r_pos {s : State} (hs : s.1.Pos) : 0 < s.r := div_pos hs.1 hs.2

lemma state_mul_r {s : State} (hs : s.1.Pos) : s.D * s.r = s.Q :=
  mul_div_cancel₀ _ hs.2.ne'

namespace Estimates

scoped instance : IsUltrametricDist Edge := ModelVectorSpace.ultraDist

lemma state_r_norm (s : State) : ‖s.r‖ = ‖s.Q‖ / ‖s.D‖ := norm_div _ _

lemma state_D_sub (x y : State) : ‖x.D - y.D‖ ≤ ‖x - y‖ := by
  change ‖(x - y).1.2‖ ≤ _; trop []

lemma state_Q_sub (x y : State) : ‖x.Q - y.Q‖ ≤ ‖x - y‖ := by
  change ‖(x - y).1.1.1‖ ≤ _; trop []

lemma state_η_sub (x y : State) : ‖x.η - y.η‖ ≤ ‖x - y‖ := by
  change ‖(x - y).1.1.2‖ ≤ _; trop []

lemma state_T_sub (x y : State) : ‖x.T - y.T‖ ≤ ‖x - y‖ := by
  change ‖(x - y).2‖ ≤ _; trop []

lemma state_r_sub (x y : State) : ‖x.r - y.r‖ = ‖x.Q / x.D - y.Q / y.D‖ := rfl

attribute [scoped trop_rule] state_r_norm state_D_sub state_Q_sub state_η_sub
  state_T_sub state_r_sub

end Estimates

variable [p : Params]

lemma gap_pos {f : Focus} (h : f.OK) : 0 < gap f := inv_pos.mpr (mul_pos mu_pos h.r_pos)

lemma J_pos {f : Focus} (h : f.OK) : 0 < J f := div_pos burst_pos h.D_pos

namespace Estimates

lemma norm_gap (f : Focus) : ‖gap f‖ = (‖mu‖ * ‖f.r‖)⁻¹ := by unfold gap; trop []

lemma norm_J (f : Focus) : ‖J f‖ = ‖burst‖ / ‖f.D‖ := norm_div _ _

attribute [scoped trop_rule] norm_gap norm_J
end Estimates

lemma Focus.OK.norm {f : Focus} (h : f.OK) :
    (‖sp (-0.001)‖ ≤ ‖f.D‖ ∧ ‖f.D‖ ≤ ‖sp 0.001‖) ∧
    (‖B‖ ^ 2 / cap 728 ≤ ‖f.r‖ ∧ ‖f.r‖ ≤ ‖B‖ ^ 2 * cap 728) ∧ ‖f.L‖ ≤ ‖sp 1.002‖ :=
  ⟨⟨h.D_lo, h.D_bound⟩, ⟨h.r_lo, h.r_bound⟩, h.L_bound⟩

lemma LateOK.norm {s} (h : LateOK s) :
    ((cap 728)⁻¹ ≤ ‖s.D‖ ∧ ‖s.D‖ ≤ ‖sp 0.003‖) ∧
    (‖B‖ ^ 2 / cap 728 ≤ ‖s.r‖ ∧ ‖s.r‖ ≤ ‖B‖ ^ 2 * cap 728) ∧
    ‖s.η‖ ≤ ‖B‖ ^ 2 * cap 728 ∧ ‖s.T‖ ≤ ‖B‖ ^ 2 * cap 728 :=
  ⟨⟨h.D_lo, h.D_bound⟩, ⟨h.r_lo, h.r_bound⟩, h.eta_bound, h.T_bound⟩

lemma LateOK.close [Separated p] {x y} (h : LateOK y)
    (hxy : ‖x - y‖ ≤ (cap 800.1)⁻¹) : LateOK x := by
  have d : ‖x.D - y.D‖ < ‖y.D‖ := by trop [hxy, h.norm]
  have q : ‖x.Q - y.Q‖ < ‖y.Q‖ := by trop [hxy, h.norm]
  have nd : ‖x.D‖ = ‖y.D‖ := by trop [d]
  have nr : ‖x.r‖ = ‖y.r‖ := by trop [nd, q]
  refine ⟨⟨col_pos h.pos.1.le q, col_pos h.pos.2.le d⟩, nd ▸ h.D_bound,
    nd ▸ h.D_lo, nr ▸ h.r_bound, nr ▸ h.r_lo, ?_, ?_⟩
  · trop [hxy, h.norm, Estimates.state_η_sub x y]
  · trop [hxy, h.norm, Estimates.state_T_sub x y]

lemma Focused.late [Separated p] {f s I} (h : Focused f s I) (t) (ht : t ∈ I) :
    LateOK (s t) :=
  let ⟨_, h₀, close⟩ := h.close
  (h₀.late t ht).close (close t ht)

lemma Focused.focus {f s I} (h : Focused f s I) : f.OK :=
  let ⟨_, h₀, _⟩ := h.close
  h₀.focus

lemma off_nonneg (k) : 0 ≤ off k := mul_nonneg Δ_pos.le (cexp_nonneg _)

lemma norm_off {k} (hk : 0 ≤ k) : ‖off k‖ ≤ ‖Δ‖ := by
  unfold off
  trop [DiffRules.norm_cexp_le_one (sub_le_self 1 hk)]

lemma off_lip {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖off x - off y‖ ≤ ‖Δ‖ * ‖x - y‖ := by
  rw [off, off, ← mul_sub]
  have h := DiffRules.cexp_lip (sub_le_self 1 hx) (sub_le_self 1 hy)
  rw [sub_sub_sub_cancel_left, norm_sub_rev y] at h
  trop [h]

lemma off_one : off 1 = Δ := by simp [off]

lemma off_alt {k} (hk : 0 ≤ k) : off k = csqrt a₁ * csqrt a₂ * cexp (-k) := by
  rw [jumps, mul_assoc, ← cexp_add DiffRules.exp_one_ok
    (ExpOK.of_nonpos (neg_nonpos.mpr hk))]
  rfl

namespace Tone

def Nearby (d : Tone) (s : State) (d' : Tone) (s' : State) : Prop :=
  ‖d'.amp s' - d.amp s‖ ≤ (cap 740)⁻¹ ∧
  ‖d'.phase s' - d.phase s‖ ≤ (cap 740)⁻¹ ∧
  ‖d'.k s' - d.k s‖ ≤ (cap 740)⁻¹

open scoped DiffRules

namespace OK
variable {d : Tone} (h : d.OK)
include h

lemma norm_χ : ‖d.χ‖ ≤ 1 := by trop [norm_mono h.taper.1 h.taper.2]
lemma m_ge : 1 ≤ d.m := h.carrier.elim (fun e => e.ge) (one_le_two.trans ·)

variable [Separated p]

lemma eff_pos : 0 < d.eff :=
  col_pos (zero_le_one.trans h.m_ge)
    (by trop [h.tune, norm_mono zero_le_one h.m_ge])

lemma norm_freq : (1 ≤ ‖d.m‖ ∧ ‖d.m‖ ≤ ‖sp 1.4‖) ∧ ‖d.eff‖ = ‖d.m‖ := by
  have lo : 1 ≤ ‖d.m‖ := by trop [norm_mono zero_le_one h.m_ge]
  exact ⟨⟨lo, h.cap⟩, by trop [lo, h.tune]⟩

lemma k_pos {s : State} (hs : s.1.Pos) : 0 < d.k s :=
  mul_pos h.eff_pos (div_pos (state_r_pos hs) h.focus.r_pos)

omit [Separated p] in
lemma amp_nonneg {s : State} (hs : s.1.Pos) : 0 ≤ d.amp s :=
  div_nonneg (mul_nonneg (mul_nonneg hs.2.le h.taper.1)
    (J_pos h.focus).le) zero_le_two

lemma amp_le {s} (hs : LateOK s) : ‖d.amp s‖ ≤ ‖sp 1.03‖ := by
  unfold amp
  trop [h.norm_χ, h.focus.norm, hs.norm]

lemma nearby {x y} (hy : LateOK y) (hc : ‖x - y‖ ≤ (ShearAmplifier.cap 800.1)⁻¹) :
    Nearby d y d x := by
  simp only [Nearby, phase, k, height, amp, ← max_le_iff]
  trop [hc, hy.norm, (hy.close hc).norm, h.norm_freq, h.focus.norm, h.norm_χ]

end OK

lemma Nearby.gen_small [Separated p] {d d' : Tone} {s s' : 𝓡 → State} {t}
    (h : Nearby d (s t) d' (s' t)) (ok : d.OK) (ok' : d'.OK)
    (l : LateOK (s t)) (l' : LateOK (s' t)) (fog z) :
    ‖d'.gen s' fog t z - d.gen s fog t z‖ ≤ (cap 730)⁻¹ * ‖z‖ := by
  have a := (ok.k_pos l.pos).le
  have b := (ok'.k_pos l'.pos).le
  rw [gen, gen, sub_sub_sub_cancel_right, ← smul_sub, norm_smul, norm_neg, norm_cI, one_mul]
  unfold H matrix
  unfold Nearby at h
  trop [h, ok'.amp_le l', norm_off a, norm_off b, off_lip b a]

end Tone

/-! Regularity. -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}

lemma ni_off {x : X → 𝓡} (hx : NearlyInternalOn x D) (hp : ∀ i ∈ D, 0 ≤ x i) :
    NearlyInternalOn (fun i => off (x i)) D :=
  NearlyInternalOn.mul (.const _) (((NearlyInternalOn.const _).sub hx).cexp (fun i hi =>
    DiffRules.exp_one_ok.mono (sub_le_self 1 (hp i hi))))

lemma hasDerivAt_off {x} (hx : 0 ≤ x) : HasDerivAt off (-off x) x := by
  simpa [off] using! (((hasDerivAt_cexp
    (DiffRules.exp_one_ok.mono (sub_le_self 1 hx))).comp x
      ((hasDerivAt_id' x).const_sub _)).const_mul Δ)

omit [Params] in
lemma ni_state_r {s : X → State} (hs : NearlyInternalOn s D) (hp : ∀ i ∈ D, (s i).1.Pos) :
    NearlyInternalOn (fun i => (s i).r) D :=
  hs.fst.fst.fst.div hs.fst.snd (fun i hi => (hp i hi).2.ne')

lemma ni_J {f : X → Focus} (h : NearlyInternalOn f D) (hp : ∀ i ∈ D, (f i).OK) :
    NearlyInternalOn (fun i => J (f i)) D :=
  (NearlyInternalOn.const _).div h.snd.fst (fun i hi => (hp i hi).D_pos.ne')

namespace Tone
variable {d : X → Tone} {s : X → State} (hd : NearlyInternalOn d D) (hs : NearlyInternalOn s D)
  (ok : ∀ i ∈ D, (d i).OK) (hp : ∀ i ∈ D, (s i).1.Pos)
include hd hs ok

lemma ni_phase : NearlyInternalOn (fun i => (d i).phase (s i)) D :=
  (hd.snd.snd.snd.div hd.fst.fst.snd (fun i hi => (ok i hi).focus.r_pos.ne')).mul
    (hs.fst.fst.snd.add (((hd.snd.fst.mul (ni_J hd.fst (fun i hi => (ok i hi).focus))).sub
      hd.fst.snd.snd).mul hs.snd))

lemma ni_amp : NearlyInternalOn (fun i => (d i).amp (s i)) D :=
  ((hs.fst.snd.mul hd.snd.fst).mul (ni_J hd.fst (fun i hi => (ok i hi).focus))).div
    (.const 2) (fun _ _ => two_ne_zero)

include hp
lemma ni_k : NearlyInternalOn (fun i => (d i).k (s i)) D :=
  hd.snd.snd.snd.mul ((ni_state_r hs hp).div hd.fst.fst.snd
    (fun i hi => (ok i hi).focus.r_pos.ne'))

lemma ni_H [Separated p] {z : X → Edge} (hz : NearlyInternalOn z D) :
    NearlyInternalOn (fun i => (d i).H (s i) (z i)) D :=
  have o := ni_off (ni_k hd hs ok hp) (fun i hi => ((ok i hi).k_pos (hp i hi)).le)
  have w := ni_phase hd hs ok
  (ni_amp hd hs ok).smul ((((NearlyInternalOn.const _).smul hz.fst).sub
    (o.smul (w.neg.wave.mul hz.snd))).prod
      ((o.smul (w.wave.mul hz.fst)).sub ((NearlyInternalOn.const _).smul hz.snd)))

end Tone

namespace Tone

lemma ni_gen [Separated p] {d : X → Tone} {s : X → 𝓡 → State} {fog : X → 𝓡 → 𝓡}
    {t : X → 𝓡} {z : X → Edge} (hd : NearlyInternalOn d D)
      (hs : NearlyInternalOn (fun i => s i (t i)) D)
    (ok : ∀ i ∈ D, (d i).OK) (hp : ∀ i ∈ D, (s i (t i)).1.Pos)
    (hf : NearlyInternalOn (fun i => fog i (t i)) D) (hz : NearlyInternalOn z D) :
    NearlyInternalOn (fun i => (d i).gen (s i) (fog i) (t i) (z i)) D :=
  have h := ni_H hd hs ok hp hz
  (((NearlyInternalOn.const _).mul h.fst).prod
    ((NearlyInternalOn.const _).mul h.snd)).sub (hf.smul hz)

variable (d : Tone) (s : 𝓡 → State) (fog : 𝓡 → 𝓡) (t : 𝓡)

lemma H_add (u : State) (x y) : d.H u (x + y) = d.H u x + d.H u y := by
  unfold H matrix
  rw [← smul_add]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add] <;> abel

lemma H_smul (u : State) (a : 𝓒) (x) : d.H u (a • x) = a • d.H u x := by
  unfold H matrix
  rw [smul_comm a]
  congr 1
  apply Prod.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    simp only [Algebra.smul_def] <;> ring

lemma gen_add (x y) :
    d.gen s fog t (x + y) = d.gen s fog t x + d.gen s fog t y := by
  unfold gen
  rw [H_add, smul_add, smul_add, add_sub_add_comm]

lemma gen_smul (a : 𝓒) (x) : d.gen s fog t (a • x) = a • d.gen s fog t x := by
  unfold gen
  rw [H_smul, smul_sub, smul_comm _ a, smul_comm (fog t) a]

lemma gen_linear (hn : NearlyInternalOn (d.gen s fog t) univ) :
    ∃ L : Edge →L[𝓡] Edge, d.gen s fog t = ⇑L :=
  let f : Edge →ₗ[𝓒] Edge := ⟨⟨_, gen_add d s fog t⟩, gen_smul d s fog t⟩
  ⟨⟨f.restrictScalars _, continuousOn_univ.mp hn.continuousOn⟩, rfl⟩

end Tone

/-! ### Pairing -/

section
omit [Params]
open Tone (pairing)

lemma pairing_sub (x y z) : pairing x (y - z) = pairing x y - pairing x z := by
  unfold pairing
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

lemma norm_pairing (x y) : ‖pairing x y‖ ≤ ‖x‖ * ‖y‖ := by unfold pairing; trop []

end

namespace Estimates
attribute [scoped trop_rule] norm_pairing
end Estimates

namespace Tone

lemma norm_launchPlus (d : Tone) (s) : ‖d.launchPlus s‖ = 1 := by
  simp [launchPlus, Prod.norm_def]

lemma norm_launchMinus (d : Tone) (s) : ‖d.launchMinus s‖ = 1 := by
  simp [launchMinus, Prod.norm_def]

omit [Params] in
private lemma null_pair (x : 𝓡) (z : 𝓒) (hz : star z * z = 1) :
    pairing (1, wave x * z) (1, wave x * z) = 0 := by
  simp only [pairing, star_one, one_mul, star_mul', star_wave]
  rw [mul_mul_mul_comm, hz, ← wave_add]; simp

lemma pairing_launchPlus (d : Tone) (s) :
    pairing (d.launchPlus s) (d.launchPlus s) = 0 := by
  exact null_pair _ _ (by simp [cI_mul_cI])

lemma pairing_launchMinus (d : Tone) (s) :
    pairing (d.launchMinus s) (d.launchMinus s) = 0 := by
  exact null_pair _ _ (by simp [cI_mul_cI])

end Tone

namespace Estimates
attribute [scoped trop_rule] Tone.norm_launchPlus Tone.norm_launchMinus
end Estimates

end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
