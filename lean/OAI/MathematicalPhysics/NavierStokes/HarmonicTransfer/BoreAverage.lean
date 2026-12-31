module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ground

/-!
# Two-corrector resonant averaging

Towards Paper II A11 and A18. Works both for K & D packets and the
slower rotations of the cap uniformizer itself.

`Studio` records a base plus high modes. Original velocity V = `old`.
New velocity base plus slip. The old-to-new coordinate change Y (`lift`)
is explicit; see below. We prove spatial-jet bounds for
`(∂_s + V·∇) Y - new ∘ Y`. This suffices for trajectories and variation /
jet estimates later. We don't need inversion of Y, or to express Y as a flow.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

/-! ## Coordinate change

Each wave has a time frequency and a slow coefficient.

* `chi`: primitive for data waves `high`; `χ i` its coefficients.
* `echo`: primitive for the oscillatory part of
  D chi · V - D base · chi (spatial differentials).
* Stationary part: its negative real part is the slip.
* Coordinate displacement δ = Re(echo - chi).
-/

/-- Multiply by the temporal carrier. -/
def play (ω : 𝓡) (v : Mode) (p : BX) := wave (-ω * p.1) • v p

/-- Fast antidifferentiation multiplier (zero at zero). -/
def μ (ω : 𝓡) : 𝓒 := cI / ω

def prim (ω : 𝓡) (v : Mode) (p : BX) := μ ω • v p

/-- Fast-time primitive with carrier. -/
def pulse (ω : 𝓡) (v : Mode) := play ω (prim ω v)

open Classical in
def stationary (ω : 𝓡) (v : Mode) : Mode := if ω = 0 then v else fun _ => 0

/-- Temporal pulsing data. All fields are in demodulated variables. -/
structure Studio (ι : Type) where
  modes : Finset ι
  ω : ι → 𝓡
  base : Flow
  v : ι → Mode

namespace Studio

variable {ι : Type} (s : Studio ι)

def high (p) := ∑ i ∈ s.modes, play (s.ω i) (s.v i) p

def old (p) := s.base p + re (s.high p)

def chi (p) := ∑ i ∈ s.modes, pulse (s.ω i) (s.v i) p

abbrev χ (i) := prim (s.ω i) (s.v i)

/-- Demodulated high/base interaction. -/
def cross (i) (p) :=
  diff (s.χ i) p (cVec (s.base p)) -
  diff (fun q => cVec (s.base q)) p (s.χ i p)

/-- Demodulated high/high interaction. -/
def pair (i j) (p) := diff (s.χ i) p (s.v j p)

/-- Assemble the second batch in three ways: source (`play`),
stationary part, primitive (`pulse`). -/
def second (f : 𝓡 → Mode → Mode) (p) :=
  ∑ i ∈ s.modes, (f (s.ω i) (s.cross i) p +
    ∑ j ∈ s.modes, f (s.ω i + s.ω j) (s.pair i j) p)

/-- Two primitives: first `chi`, second `echo`. -/
def echo := s.second pulse

def slip (p) := -re (s.second stationary p)

def new (p) := s.base p + s.slip p

def δ (p) := re (s.echo p) - re (s.chi p)

def lift (p : BX) := p.2 + s.δ p

/-- Global assumptions on the pulsing data (as opposed to the pointwise
price estimates). The realness is needed just as a condition on the total
`high` velocity, not on the primitives or specific modes. -/
structure Sound (S : Set BX) : Prop where
  isOpen : IsOpen S
  ne : ∀ i ∈ s.modes, s.ω i ≠ 0
  reg_base : RegularOn s.base S
  reg_v : ∀ i ∈ s.modes, RegularOn (s.v i) S
  real : ∀ p ∈ S, star (s.high p) = s.high p

end Studio

/-! ## The cancellation -/

variable {S : Set BX} {p : BX} {v : Mode} {ι : Type} {s : Studio ι}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_play
    (hv : RegularOn v S) (ω) :
    RegularOn (play ω v) S :=
  Asymptotic.RegOn.b_mul ((RegularOn.const _).mul RegularOn.id.fst).wave hv

theorem dirDerivWithin_play (hv : RegularAt v p) (ω) (d : BX) :
    HasRegularDerivAlongAt p d (play ω v) (wave (-ω * p.1) •
      ((-cI * ω * d.1) • v p + dirDerivWithin univ d v p)) := by
  refine (Asymptotic.CDAt.b_mul (((HasRegularDerivAlongAt.const _).mul
    HasRegularDerivAlongAt.id.fst).wave) (hv.cdat _)).of_eq ?_
  simp only [zero_mul, zero_add, map_mul, map_neg, smul_add, ← mul_smul]
  congr 2
  ring

theorem pd_play (hv : RegularAt v p) (ω) (h) :
    pd (play ω v) p h = wave (-ω * p.1) • pd v p h := by
  simpa [pd] using (dirDerivWithin_play hv ω (0, h)).eqn

theorem play_add (ω η : 𝓡) (v : Mode) (p : BX) :
    play (ω + η) v p = wave (-ω * p.1) • play η v p := by
  simp only [play, show -(ω + η) * p.1 = -ω * p.1 + -η * p.1 by ring,
    wave_add, mul_smul]

@[scoped trop_rule]
theorem norm_μ (ω : 𝓡) : ‖μ ω‖ = ‖ω‖⁻¹ := by simp [μ]

theorem μ_neg (ω : 𝓡) : μ (-ω) = -μ ω := by simp [μ, div_neg]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_prim
    (hv : RegularOn v S) (ω) :
    RegularOn (prim ω v) S :=
  Asymptotic.RegOn.b_mul (RegularOn.const _) hv

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_pulse
    (hv : RegularOn v S) (ω) :
    RegularOn (pulse ω v) S :=
  Asymptotic.RegOn.b_play (Asymptotic.RegOn.b_prim hv ω) ω

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_stationary
    (hv : RegularOn v S) (ω) :
    RegularOn (stationary ω v) S := by
  unfold stationary
  split
  · exact hv
  · exact .const _

theorem pulse_error {ω} (hv : RegularAt (prim ω v) p) :
    ds (pulse ω v) p - (play ω v p - stationary ω v p) =
      play ω (ds (prim ω v)) p := by
  unfold ds pulse
  rw [(dirDerivWithin_play hv ω (1, 0)).eqn]
  simp only [map_one, mul_one, smul_add, play, prim, ← mul_smul]
  unfold stationary
  split
  · rename_i h
    simp [h]
  · rename_i h
    have h' : (ω : 𝓒) ≠ 0 := by simpa
    have hμ : -cI * ω * μ ω = 1 := by
      unfold μ
      field_simp
      simp [cI_sq]
    rw [hμ]
    simp

namespace Studio.Sound

variable (h : s.Sound S)
include h

theorem reg_old : RegularOn s.old S :=
  h.reg_base.add ((RegularOn.sum (fun i hi => Asymptotic.RegOn.b_play (h.reg_v i hi) (s.ω i))).clm re)

theorem reg_chi : RegularOn s.chi S :=
  .sum fun i hi => Asymptotic.RegOn.b_pulse (h.reg_v i hi) _

theorem reg_χ (i) (hi : i ∈ s.modes) : RegularOn (s.χ i) S :=
  Asymptotic.RegOn.b_prim (h.reg_v i hi) _

theorem reg_second {f : 𝓡 → Mode → Mode}
    (hf : ∀ {v}, RegularOn v S → ∀ ω, RegularOn (f ω v) S) :
    RegularOn (s.second f) S := by
  have hb : RegularOn (fun q => cVec (s.base q)) S := .pi fun k => (h.reg_base.apply k).ofReal
  refine .sum fun i hi => (hf ?_ _).add (.sum fun j hj => hf ?_ _)
  · exact (Asymptotic.RegOn.b_diff (h.reg_χ i hi) h.isOpen hb).sub
      (Asymptotic.RegOn.b_diff hb h.isOpen (h.reg_χ i hi))
  · exact Asymptotic.RegOn.b_diff (h.reg_χ i hi) h.isOpen (h.reg_v j hj)

theorem reg_echo : RegularOn s.echo S := h.reg_second Asymptotic.RegOn.b_pulse

theorem reg_slip : RegularOn s.slip S := ((h.reg_second Asymptotic.RegOn.b_stationary).clm re).neg

theorem reg_new : RegularOn s.new S := h.reg_base.add h.reg_slip

theorem reg_δ : RegularOn s.δ S := (h.reg_echo.clm re).sub (h.reg_chi.clm re)

theorem reg_lift : RegularOn s.lift S := RegularOn.id.snd.add h.reg_δ

/-- The second batch has total D chi · V - D base · chi (real parts).
Uses realness of the high velocity. -/
theorem reaction (hp : p ∈ S) :
    re (s.second play p) =
      re (pd s.chi p (s.old p)) - pd s.base p (re (s.chi p)) := by
  have hn := h.isOpen.mem_nhds hp
  rw [← re_diff (h.reg_base.regAt hn), ← map_sub]
  have he : pd s.chi p (s.old p) =
      ∑ i ∈ s.modes, wave (-s.ω i * p.1) • pd (s.χ i) p (s.old p) := by
    refine (dirDerivWithin_sum (f := fun i => pulse (s.ω i) (s.v i)) (fun i hi =>
      ((Asymptotic.RegOn.b_pulse (h.reg_v i hi) _).regAt hn).cdr) (0, s.old p)).trans ?_
    exact Finset.sum_congr rfl fun i hi => pd_play ((h.reg_χ i hi).regAt hn) _ _
  rw [he, chi, map_sum, ← Finset.sum_sub_distrib]
  apply congrArg re
  exact Finset.sum_congr rfl fun i _ => by
    rw [← diff_cVec, old, map_add, cVec_re_of_star (h.real p hp)]
    simp only [play_add]
    simp only [high, cross, pair, pulse, play,
      map_add, map_sum, map_smul, smul_add, smul_sub, Finset.smul_sum]
    abel

/-- Exact formula after linearizing the field at the old coordinates.
First two terms: temporal primitive errors. Remaining terms: spatial;
each has at least two inverse-frequency factors. -/
theorem transport (hp : p ∈ S) :
    dirDerivWithin univ (1, s.old p) s.lift p - (s.new p + pd s.new p (s.δ p)) =
    re (ds s.echo p - (s.second play p - s.second stationary p)) -
    re (ds s.chi p - (s.high p - 0)) +
    re (pd s.echo p (s.old p)) -
    pd s.base p (re (s.echo p)) -
    pd s.slip p (s.δ p) := by
  have hn := h.isOpen.mem_nhds hp
  have h1 : pd s.new p (s.δ p) = pd s.base p (s.δ p) + pd s.slip p (s.δ p) :=
    (h.reg_base.regAt hn).cdr.dirDerivWithin_add (h.reg_slip.regAt hn).cdr _
  unfold lift δ
  rw [(HasRegularDerivAlongAt.id.snd.add ((((h.reg_echo.regAt hn).cdat _).clm re).sub
    (((h.reg_chi.regAt hn).cdat _).clm re))).eqn]
  unfold δ at h1
  rw [h1]
  simp only [dirDerivWithin_split, map_sub, map_add, sub_zero, h.reaction hp]
  unfold old new slip
  abel

/-- Only stationary pairs generate slip. -/
theorem slip_eq (p : BX) :
    s.slip p = -re (∑ i ∈ s.modes, ∑ j ∈ s.modes,
      stationary (s.ω i + s.ω j) (s.pair i j) p) := by
  unfold slip second
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show stationary (s.ω i) (s.cross i) p = 0 by simp [stationary, h.ne i hi], zero_add]

end Studio.Sound

/-! ## Estimating each batch: wave by wave -/

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_play
    {P M} (hv : JetBound P v p M) (ω)
    (h : ∀ d ∈ P, ‖-ω * d.1‖ ≤ 1) :
    JetBound P (play ω v) p M :=
  (Asymptotic.CJet.b_mul ((cjet_wave _).comp_linear
    (-ω • ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3)
    (fun d hd => h d hd)) hv).mono (one_mul _).le

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_prim
    {P M} (hv : JetBound P v p M) (ω) :
    JetBound P (prim ω v) p (‖μ ω‖ * M) :=
  Asymptotic.CJet.b_mul (JetBound.const _) hv

/-- Price of one batch of waves `v`, its stationary part `z`, and
the chosen temporal primitive `w` of the rest. -/
structure Beat (p : BX) (r τ M N : ℝ) (v z w : Mode) : Prop where
  src : JetBound (space r) v p M
  stationaryJet : JetBound (space r) z p M
  primitiveJet : JetBound (space r) w p N
  error : JetBound (space r) (fun q => ds w q - (v q - z q)) p (N * τ)

namespace Beat

variable {r τ M N : ℝ}

/-- `τ` is the rate in slow time after demodulation. -/
theorem single (hr : 0 < r) (ht : 0 < τ)
    (hv : JetBound (pane τ⁻¹ r) v p M) {ω} (h : ‖μ ω‖ * M ≤ N) :
    Beat p r τ M N (play ω v) (stationary ω v) (pulse ω v) := by
  have hs := space_pane r (inv_nonneg_of_nonneg ht.le)
  have hw := (Asymptotic.CJet.b_prim hv ω).mono h
  have hwave (d) (hd : d ∈ space r) : ‖-ω * d.1‖ ≤ 1 := by simp [hd.1]
  refine ⟨Asymptotic.CJet.b_play (hv.mono_set hs) ω hwave,
    ?_, Asymptotic.CJet.b_play (hw.mono_set hs) ω hwave, ?_⟩
  · unfold stationary
    split
    · exact hv.mono_set hs
    · exact .zero hv.nonneg
  · have hd := Asymptotic.CJet.pane_ds hw (inv_pos.mpr ht) hr.le
    rw [inv_inv] at hd
    refine (Asymptotic.CJet.b_play (hd.mono_set hs) ω hwave).congr ?_
    filter_upwards [hw.reg.eventually] with q hq
    exact pulse_error hq

theorem add {a b c d e f}
    (h : Beat p r τ M N a b c) (k : Beat p r τ M N d e f) :
    Beat p r τ M N
      (fun q => a q + d q) (fun q => b q + e q) (fun q => c q + f q) := by
  refine ⟨h.src.add_same k.src, h.stationaryJet.add_same k.stationaryJet,
    h.primitiveJet.add_same k.primitiveJet, (h.error.add_same k.error).congr ?_⟩
  filter_upwards [h.primitiveJet.reg.eventually, k.primitiveJet.reg.eventually]
    with q hc hf
  unfold ds
  rw [hc.cdr.dirDerivWithin_add hf.cdr]
  abel

theorem zero (ht : 0 ≤ τ) (hm : 0 ≤ M) (hn : 0 ≤ N) :
    Beat p r τ M N (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨.zero hm, .zero hm, .zero hn, ?_⟩
  simpa [ds, dirDerivWithin_const] using
    (JetBound.zero (Y := CV) (x := p) (P := space r) (mul_nonneg hn ht))

theorem sum (ht : 0 ≤ τ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    {ι : Type} {a b c : ι → Mode} {s : Finset ι}
    (h : ∀ i ∈ s, Beat p r τ M N (a i) (b i) (c i)) :
    Beat p r τ M N (fun q => ∑ i ∈ s, a i q)
      (fun q => ∑ i ∈ s, b i q) (fun q => ∑ i ∈ s, c i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero ht hm hn
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

end Beat

/-! ## Averaging estimate -/

namespace Studio

/-- Prices at one point. High velocity budget `a`, primitive budget `b`;
spatial rate `r`, temporal rate `r * b * a` after demodulation.
Sharper primitive gradient estimates are also required. -/
structure Price (s : Studio ι) (p : BX) (r a b : ℝ) : Prop where
  rate : 1 ≤ r
  amplitude : 0 < a
  primitive : 0 < b
  small : r * b ≤ 1
  base : JetBound (pane (r * b * a)⁻¹ r) s.base p (a / r)
  mode : ∀ i ∈ s.modes, JetBound (pane (r * b * a)⁻¹ r) (s.v i) p a
  dx : ∀ i ∈ s.modes, ∀ j, JetBound (pane (r * b * a)⁻¹ r) (Bore.dx j (s.χ i)) p b
  one : ∀ i ∈ s.modes, ‖μ (s.ω i)‖ * a ≤ b
  two : ∀ i ∈ s.modes, ∀ j ∈ s.modes, ‖μ (s.ω i + s.ω j)‖ * a ≤ b

variable {r a b : ℝ}

namespace Price

variable (h : s.Price p r a b)
include h

theorem facts : 1 ≤ r ∧ 0 < a ∧ 0 < b ∧ r * b ≤ 1 :=
  ⟨h.rate, h.amplitude, h.primitive, h.small⟩

theorem pos : 0 < r := zero_lt_one.trans_le h.rate

theorem tpos : 0 < r * b * a := mul_pos (mul_pos h.pos h.primitive) h.amplitude

theorem jet_χ {i} (hi : i ∈ s.modes) :
    JetBound (pane (r * b * a)⁻¹ r) (s.χ i) p b :=
  (Asymptotic.CJet.b_prim (h.mode i hi) _).mono (h.one i hi)

theorem jet_pair {i j} (hi : i ∈ s.modes) (hj : j ∈ s.modes) :
    JetBound (pane (r * b * a)⁻¹ r) (s.pair i j) p (a * b) :=
  .sum (s := Finset.univ) (mul_pos h.amplitude h.primitive).le fun k _ =>
    Asymptotic.CJet.b_mul ((h.mode j hj).apply k) (h.dx i hi k)

theorem jet_cross {i} (hi : i ∈ s.modes) :
    JetBound (pane (r * b * a)⁻¹ r) (s.cross i) p (a * b) := by
  have hn := (mul_pos h.amplitude h.primitive).le
  unfold cross
  simp only [diff_eq]
  refine .sub_same (.sum hn (fun k _ =>
    (Asymptotic.CJet.b_mul ((Asymptotic.CJet.b_cVec h.base).apply k)
      (h.dx i hi k)).mono (by trop [h.facts]))) (.sum hn ?_)
  exact fun k _ => (Asymptotic.CJet.b_mul ((h.jet_χ hi).apply k)
    (Asymptotic.CJet.pane_dx (Asymptotic.CJet.b_cVec h.base)
      (inv_nonneg_of_nonneg h.tpos.le) h.pos k)).mono (by trop [h.facts])

theorem beat₁ (hs : s.Sound S) :
    Beat p r (r * b * a) a b s.high (fun _ => 0) s.chi := by
  have hr := Beat.sum h.tpos.le h.amplitude.le h.primitive.le (s := s.modes)
    (fun i hi => Beat.single h.pos h.tpos (h.mode i hi) (h.one i hi))
  have hz : (fun q => ∑ i ∈ s.modes, stationary (s.ω i) (s.v i) q) = fun _ => 0 := by
    funext q
    exact Finset.sum_eq_zero fun i hi => by simp [stationary, hs.ne i hi]
  rw [hz] at hr
  exact hr

theorem beat₂ :
    Beat p r (r * b * a) (a * b) (b ^ 2) (s.second play) (s.second stationary) s.echo := by
  have hm := (mul_pos h.amplitude h.primitive).le
  have hn := sq_nonneg b
  have goal {x : ℝ} (hx : x * a ≤ b) : x * (a * b) ≤ b ^ 2 := by
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right hx h.primitive.le
  unfold echo second
  exact .sum h.tpos.le hm hn fun i hi =>
    (Beat.single h.pos h.tpos (h.jet_cross hi) (goal (h.one i hi))).add
      (.sum h.tpos.le hm hn fun j hj =>
        Beat.single h.pos h.tpos (h.jet_pair hi hj) (goal (h.two i hi j hj)))

theorem jet_slip : JetBound (space r) s.slip p (a * b) :=
    (Asymptotic.CJet.b_re h.beat₂.stationaryJet).neg

theorem jet_base : JetBound (space r) s.base p (a / r) :=
  h.base.mono_set (space_pane _ (inv_nonneg_of_nonneg h.tpos.le))

theorem jet_new : JetBound (space r) s.new p (a / r) :=
  h.jet_base.add_same (h.jet_slip.mono (by trop [h.facts]))

theorem jet_old (hs : s.Sound S) : JetBound (space r) s.old p a :=
  (h.jet_base.mono (by trop [h.facts])).add_same (Asymptotic.CJet.b_re (h.beat₁ hs).src)

theorem small_δ (hs : s.Sound S) : JetBound (space r) s.δ p b :=
  ((Asymptotic.CJet.b_re h.beat₂.primitiveJet).mono (by trop [h.facts])).sub_same
    (Asymptotic.CJet.b_re (h.beat₁ hs).primitiveJet)

theorem linear_estimate (hs : s.Sound S) (hp : p ∈ S) :
    JetBound (space r) (fun q =>
      dirDerivWithin univ (1, s.old q) s.lift q - (s.new q + pd s.new q (s.δ q))) p
        (r * b ^ 2 * a) := by
  have he := h.beat₂.primitiveJet
  refine JetBound.congr ?_ (by
    filter_upwards [hs.isOpen.mem_nhds hp] with q hq
    exact hs.transport hq)
  jets [h.beat₂.error, (h.beat₁ hs).error, he, h.jet_old hs, h.jet_base,
    h.jet_slip, h.small_δ hs] <;> first | exact h.pos | trop [h.facts]

end Price

/-- Transport estimate. Prices are required in the spatial displacement
window to cover the Taylor comparison. -/
theorem Sound.discrepancy_bound (hs : s.Sound S) (hp : p ∈ S)
    (h : s.Price p r a b)
    (hwin : ∀ v : AsymptoticVector3, ‖v‖ ≤ b →
      offset p v ∈ S ∧ s.Price (offset p v) r a b) :
    JetBound (space r) (discrepancy s.old s.new s.lift) p (r * b ^ 2 * a) := by
  have ht := shift_remainder h.pos h.primitive h.small (h.small_δ hs) hs.reg_δ hs.reg_new hs.isOpen
    (fun v hv => ⟨(hwin _ hv).1, (hwin _ hv).2.jet_new⟩)
  refine Asymptotic.CJet.b_eq ((h.linear_estimate hs hp).sub_same (ht.mono (by trop [h.facts]))) ?_
  intro q
  rw [sub_sub_sub_cancel_right]
  rfl

end Studio

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
