module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.Reception
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseLifts
import OAI.Analysis.AsymptoticField.Periodic

/-!
# Nondegeneracy of the spin profile

The step of Paper II A9.5 used by A10, after propagation.
First the coarse envelope and exit result on the core bank;
then an explicit local profile at each spinning station,
its nondegeneracy (including genuine detuning curvature),
and the jet comparison giving the exit result on the spin bank.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField Set Label BroadInversion.Ray
open scoped FastPack FastCol

variable [Scale]

/-!
## Exit envelope

Turn the propagation results into coarse all-orders jet estimates
for the exit function. The natural box directions come directly from
the phase lift.
-/

section

open Packet Compact

abbrev disk (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}

/-- Embed the exit coordinates into the fat chart, inserting the exit axial location. -/
def point (x : Exit) : Fat.Pt := ((((x.t, endZ), x.y), x.q), x.φ)

/-- Exit chart with phase free. -/
def frameRange : Set Exit :=
  ((timeTile.dom ×ˢ yBand.dom) ×ˢ qBand.dom) ×ˢ univ

lemma point_mem {x} (hx : x ∈ frameRange) : point x ∈ fatTile.dom :=
  ⟨⟨⟨⟨hx.1.1.1, trivial⟩, hx.1.1.2⟩, hx.1.2⟩, trivial⟩

lemma exit_reg (s : Qpkt) : RegularOn (exit s) frameRange :=
  ((lift s).reg.comp (f := point) (by unfold point Exit.t Exit.y Exit.q Exit.φ; fun_prop)
    (fun _ h => point_mem h)).cre

private lemma point_jet (x) : PositiveOrderJetBound exitCap point x (Fat.dirs 1 (point x)) := by
  have z0 : (0 : Exit) ∈ exitCap := by simp [exitCap, Real.exp_nonneg]
  have id := PositiveOrderJetBound.id (x := x) z0 (Subset.refl _)
  refine ((((id.fst.fst.fst.prod (PositiveOrderJetBound.const endZ (mem_singleton (0 : 𝓡)))).prod
    id.fst.fst.snd).prod id.fst.snd).prod id.snd).mono ?_
  rintro v ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  refine ⟨a, ?_, by rw [inv_one]; exact c, d, e⟩
  change v.1.1.1.2 = 0 at b
  change ‖v.1.1.1.2‖ ≤ _
  rw [b, norm_zero]
  unfold zSpan
  positivity

open HarmonicTransfer.Frame

/-- Exit jet bound from packet values on time-speed patches on the last leg.
Direct lift promotion. -/
private lemma exit_bound {s : Qpkt} (hc : CompactSym .narrow s) (hy : s.YRate)
    {x} (hx : x ∈ frameRange) {M}
    (h : ∀ y : Coord, Box last (t y) y.2 y →
      ‖t y - x.t‖ < ‖sig‖⁻¹ → ‖y.2 - x.q‖ < ‖B‖⁻¹ → ∀ i, ‖s i y‖ ≤ M) :
    JetBound exitCap (exit s) x M := by
  refine ((hc.lift_promote le_rfl hy (point_mem hx) ?_).comp (point_jet x)).cre
  rintro ⟨y, _⟩ hy' ⟨ht, hz, _, hq, _⟩
  have zone : z y ∈ last.range := by
    change ‖z y - endZ‖ < zSpan endZ / ‖B‖ at hz
    refine Leg.near last.hi_mem (hz.le.trans ?_)
    rw [← inv_div]
    exact inv_anti₀ (zRate_pos ..) ((zRate_le_zGain (.inl rfl)).trans (zGain_le_div _))
  exact norm_lift_apply_le hy' (h y
    ⟨hy'.1, zone, by rw [sub_self]; trop, by rw [sub_self]; trop⟩ ht hq)

variable [Capacity]

/-- On the core bank, no spin, including locally. -/
theorem Boat.Route.core_exit [KPop] [KBands] [DPop] [DPopBounds]
    {w : Boat} (hw : w.Route) (hy : w.s.YRate)
    {x} (hx : x ∈ frameRange) (ha : n0 .core x.q ≠ 0) :
    Exits .core (exit w.s) x := by
  have bound : JetBound exitCap (exit w.s) x 0 := by
    refine exit_bound hw.comp_s hy hx (fun y hbox _ hq i => ?_)
    have h := no_core (norm_of_mem_qBand hx.1.2) ha
    have hz := hw.no_spin (fun l hn => h l (hn.slide (by rw [norm_sub_rev]; exact hq.le))) hbox i
    rw [hz, norm_zero]
  exact ⟨‖sig‖, ⟨le_rfl, by trop, by rw [BroadInversion.Q_core]; trop⟩,
    bound.mono (norm_nonneg _), fun h => (h.not_ge (by trop)).elim⟩

/-- Exit coordinates at a spinning station. -/
abbrev Station.pt (p : Station) (φ y : 𝓡) : Exit := (((p.t, y), p.q), φ)

lemma Station.mem (p : Station) (φ) {y} (hy : y ∈ yBand.dom) : p.pt φ y ∈ frameRange :=
  ⟨⟨⟨p.ht, hy⟩, p.hq⟩, trivial⟩

variable [Dispersion.Data]

/-- On the spin bank: signal plus bound on the full exit jet at each station,
on its signal scale. -/
structure Broadcast (s : Qpkt) (g : Signal) : Prop extends Radio s g where
  envelope (p : Station) (φ) {y} (hy : y ∈ yBand.dom) :
    JetBound exitCap (exit s) (p.pt φ y) p.level

/-- Promote last-leg bounds over nearby stations. -/
theorem Boat.Route.broadcast [Dispersion.Law]
    {w : Boat} {g} (hw : w.Route) (hy : w.s.YRate) (hg : Sound g w.s) :
    Broadcast w.s g := by
  refine ⟨hw.radio hg, fun p φ _ hm => exit_bound hw.comp_s hy (p.mem φ hm) ?_⟩
  intro y hy' ht hq i
  have ht' := hy'.dom.1.1.1
  exact ((hw.post_transit (hw.fed (p.shift ht' hy'.dom.2 hq.le) hg)).bound hy').trans_eq
    (p.same ht' hy'.dom.2 hq.le ht)

end

/-!
## The model

Local coordinates in inverse speed, depth and phase at a spinning station.
The station knows time, speed and thus detuning,
but can be paired with any allowed depth and phase to give an exit point there.
-/

abbrev ball : Set V := {v | ‖v‖ ≤ 1}

private lemma sine {φ : 𝓡} (hc : ‖ccos φ‖ < 1) : ‖csin φ‖ = 1 := by
  trop [hc, norm_csin_le_one φ, congrArg norm (csin_sq_add_ccos_sq φ)]

private lemma jet_id : JetBound ball (fun v => v) 0 1 := .id (by simp) fun _ hv => hv

section

variable [Capacity]

namespace Station

variable (p : Station)

/-- Local resolution in detuning: central core scale `X⁻¹` or local detuning size,
whichever larger. Corresponding offset variable η is the first coordinate in `V`. -/
def width : 𝓡 := if ‖p.u‖ ≤ ‖X‖⁻¹ then X⁻¹ else p.u

/-- Inverse-speed step. -/
def stride := p.width / ω p.L

/-- Detuning at offset. -/
def freq (v : V) := p.u + p.width * v.1

/-- Actual exit spin on this chart. -/
def report (s : Qpkt) (φ y : 𝓡) (v : V) :=
  exit s ((p.pt φ y).chart p.stride v)

/-- Leading profile on a local chart of inverse speed, depth and phase,
with gain factor `p.gain` frozen. -/
def draft (g : Signal) (φ : 𝓡) (v : V) :=
  p.readout (φ + v.2.2) (g.top p.i p.t (p.freq v))

lemma omega_ne : ω p.L ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [p.label.norm_ω]; exact norm_ne_zero_iff.mpr (cpowN_pos _).ne')

lemma width_norm : ‖p.width‖ = Dispersion.scale p.u := by
  unfold width Dispersion.scale
  split
  · rw [max_eq_left ‹_›, norm_inv]
  · rw [max_eq_right (le_of_not_ge ‹_›)]

lemma width_le : ‖p.width‖ ≤ ‖rho‖ := by
  rw [p.width_norm]
  exact max_le (by trop) p.wing.zone

lemma stride_le : ‖p.stride‖ ≤ Real.exp (-0.14) := by
  unfold stride
  trop [p.width_le, p.label.norm_ω]

lemma freq_zero : p.freq 0 = p.u := by simp [freq]

lemma mode_norm : ‖(m p.L : 𝓡)‖ = 1 := norm_intCast_col p.mode

lemma readout_eq (φ a) :
    p.readout φ a = (2 * m p.L / p.q) * (csin φ * cre a + ccos φ * cim a) := by
  rw [readout, show p.gain = -cI * (m p.L / p.q : 𝓡) by
    simp only [gain, im_eq, map_div₀, map_intCast]; ring]
  simp [cre_mul, cim_mul, csin, ccos, -map_div₀]
  ring

lemma jet_readout {P : Set V} {x : V}
    {φ : V → 𝓡} (hφ : PositiveOrderJetBound P φ x (disk 1)) {a : V → 𝓒} {M}
    (ha : JetBound P a x M) :
    JetBound P (fun v => p.readout (φ v) (a v)) x M :=
  ((JetBound.const 2).mul (((cjet_wave _).comp hφ).mul
    ((JetBound.const p.gain).mul ha)).cre).mono (by simp [p.gain_norm])

/-- Chart resolves even detuning tails: unit steps see the local scale. -/
lemma freq_map {P : Set V} {x : V} (h : JetBound P (fun v => v.1) x 1) (hx : ‖x.1‖ < 1) :
    PositiveOrderJetBound P p.freq x (Dispersion.dirs (p.freq x)) := by
  refine (((JetBound.const p.width).mul h).map.const_add p.u).mono (fun w hw => ?_)
  change ‖w‖ ≤ Dispersion.scale (p.freq x)
  have hs := p.width_norm
  unfold Dispersion.scale at hs
  unfold Dispersion.scale freq
  trop [hx, hs, show ‖w‖ ≤ ‖p.width‖ * 1 from hw]

lemma freq_map_zero : PositiveOrderJetBound ball p.freq 0 (Dispersion.dirs p.u) := by
  simpa only [p.freq_zero] using p.freq_map jet_id.fst (by simp)

variable [Dispersion.Data]

/-- Signed amplitude. On its scale, `report` will agree with the model to leading order. -/
def loud : 𝓡 := (2 * m p.L / p.q) * (ResonanceTuning.amp p.t * X * Dispersion.model p.i p.u)

/-- Normalized detuning profile: a negative power of a quadratic. -/
def pulse (v : V) := Dispersion.model p.i (p.freq v) / Dispersion.model p.i p.u

/-- Model tone: profile times sinusoid. -/
def tone (φ : 𝓡) (v : V) := p.pulse v * csin (φ + v.2.2)

variable [Dispersion.Law]

lemma loud_norm : ‖p.loud‖ = p.level := by
  unfold loud
  trop [size_eq (Dispersion.Law.shape p.spin) p.t p.u, p.mode_norm, p.qnorm]

lemma loud_ne (hp : 0 < p.level) : p.loud ≠ 0 := norm_pos_iff.mp (p.loud_norm.symm ▸ hp)

private lemma model_ne : Dispersion.model p.i p.u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [(Dispersion.Law.shape p.spin).norm_model]; trop [decay_pos p.u])

private lemma readout_model (φ) (v : V) :
    p.readout (φ + v.2.2) (ResonanceTuning.amp p.t * X * Dispersion.model p.i (p.freq v) : 𝓡) =
      p.loud * p.tone φ v := by
  rw [readout_eq, cre_ofReal, cim_ofReal, mul_zero, add_zero]
  rw [show Dispersion.model p.i (p.freq v) = Dispersion.model p.i p.u * p.pulse v by
    rw [pulse, mul_div_cancel₀ _ p.model_ne], loud, tone]
  ring

lemma pulse_zero : p.pulse 0 = 1 := by rw [pulse, p.freq_zero, div_self p.model_ne]

lemma jet_pulse : JetBound ball p.pulse 0 1 := by
  have h := Dispersion.Law.shape p.spin
  have hm := h.jet_model p.u
  rw [← h.norm_model] at hm
  have j := JetBound.comp (g := Dispersion.model p.i) (by rw [p.freq_zero]; exact hm) p.freq_map_zero
  exact (j.div (JetBound.const _) p.model_ne le_rfl).mono (by trop)

lemma jet (φ : 𝓡) : JetBound ball (p.tone φ) 0 1 := by
  have hs : JetBound ball (fun v => csin (φ + v.2.2)) 0 1 := by
    -- fixed phase size unrestricted; cos/sin norms bounded
    exact JetBound.comp (cjet_csin _) (jet_id.snd.snd.map.const_add φ)
  exact (p.jet_pulse.mul hs).mono (by simp)

private lemma pulse_reg (v : V) : RegularAt p.pulse v :=
  .div (((Dispersion.Law.shape p.spin).regular_model.regAt Filter.univ_mem).comp
    (by unfold freq; fun_prop)) (.const _) p.model_ne

private lemma tone_reg (φ : 𝓡) (v : V) : RegularAt (p.tone φ) v :=
  .mul (p.pulse_reg v) (by fun_prop)

/-! ## Nondegeneracy of the model

Differentiating in detuning. The profile satisfies
`h tone' + d h' tone = 0`. Since `h` is quadratic and
`h''` has norm `‖h(0)‖`, this identity up to
two more derivatives shows that an inflection of `tone` with
`‖tone‖ = 1` must be simple, even on residue level.
-/

local notation "dη" => dirDerivWithin univ eη

/-- Polynomial h in the denominator of `pulse`; also record its two η derivatives. -/
private def poly (v : V) := Dispersion.breadth p.i ^ 2 + (X * p.freq v) ^ 2
private def lin (v : V) := 2 * (X * p.freq v) * (X * p.width)
private def quad := 2 * (X * p.width) ^ 2

private lemma h_ne (v) : p.poly v ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Dispersion.Law.shape p.spin).breadth_pos.ne')
    (sq_nonneg _)).ne'

omit [Dispersion.Law] in
private lemma d_h (v : V) : HasRegularDerivAlongAt v eη p.poly (p.lin v) := by
  unfold poly lin freq
  refine ⟨by fun_prop, ?_⟩
  chain_cd
  simp [eη]

omit [Dispersion.Data] [Dispersion.Law] in
private lemma d_lin (v : V) : HasRegularDerivAlongAt v eη p.lin p.quad := by
  unfold lin quad freq
  refine ⟨by fun_prop, ?_⟩
  chain_cd
  simp [eη]
  ring

private lemma d_eq (φ : 𝓡) :
    (fun v => p.poly v * dη (p.tone φ) v + Dispersion.d * p.lin v * p.tone φ v) =
      fun _ => 0 := by
  funext v
  -- Differentiate after clearing the denominator: the product is constant in η.
  have h := ((p.d_h v).pow Dispersion.d).mul ((p.tone_reg φ v).cdat eη)
  have g := h.eqn ▸ hasDerivAt_dirDerivWithin_line h.reg.diff eη
  have he (s : 𝓡) : p.poly (v + s • eη) ^ Dispersion.d * p.tone φ (v + s • eη) =
      Dispersion.height p.i / Dispersion.model p.i p.u * csin (φ + v.2.2) := by
    let w := v + s • eη
    change _ * (Dispersion.height p.i / p.poly w ^ Dispersion.d / _ * csin (φ + (v + s • eη).2.2)) = _
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (p.h_ne w))]
    simp [eη]
  simp only [he] at g
  have hv := g.unique (hasDerivAt_const ..)
  rw [show p.poly v ^ Dispersion.d = p.poly v ^ (Dispersion.d - 1) * p.poly v by
    rw [← pow_succ, Nat.sub_add_cancel (by have := Dispersion.Law.degree; omega)]] at hv
  apply mul_left_cancel₀ (pow_ne_zero (Dispersion.d - 1) (p.h_ne v))
  linear_combination hv

private lemma d₂_eq (φ : 𝓡) :
    (fun v =>
      p.poly v * dη (dη (p.tone φ)) v + (Dispersion.d + 1 : 𝓡) * p.lin v * dη (p.tone φ) v +
        (Dispersion.d : 𝓡) * p.quad * p.tone φ v) = fun _ => 0 := by
  funext v
  rw [← dirDerivWithin_const (S := univ) (x := v) 0 eη, ← d_eq p φ]
  symm
  have := p.d_h v
  have hd := p.d_lin v
  chain_cd [p.tone_reg φ v, (p.tone_reg φ v).cd eη]
  ring

private lemma d₃_eq (φ : 𝓡) (v : V) :
    p.poly v * dη (dη (dη (p.tone φ))) v +
        (Dispersion.d + 2 : 𝓡) * p.lin v * dη (dη (p.tone φ)) v +
        (2 * Dispersion.d + 1 : 𝓡) * p.quad * dη (p.tone φ) v = 0 := by
  rw [← dirDerivWithin_const (S := univ) (x := v) 0 eη, ← d₂_eq p φ]
  symm
  have := p.d_h v
  have hd := p.d_lin v
  have hr := p.tone_reg φ v
  chain_cd [hr, hr.cd eη, (hr.cd eη).cd eη]
  ring

/-- Scale choice: constant and quadratic coefficients of equal size,
at least that of the linear one. -/
private lemma center : ‖p.lin 0‖ ≤ ‖p.poly 0‖ ∧ ‖p.quad‖ = ‖p.poly 0‖ := by
  have hw := p.width_norm
  unfold Dispersion.scale at hw
  rw [lin, quad, poly, freq_zero, norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  constructor <;> trop [hw, (Dispersion.Law.shape p.spin).norm_breadth]

private lemma curvature {φ : 𝓡} (h : ‖p.tone φ 0‖ = 1) :
    1 ≤ max ‖dη (dη (p.tone φ)) 0‖ ‖dη (dη (dη (p.tone φ))) 0‖ := by
  obtain ⟨hlin, hq⟩ := p.center
  have hh := norm_pos_iff.mpr (p.h_ne 0)
  have hn : ‖(Dispersion.d : 𝓡)‖ = 1 := norm_natCast_col (by have := Dispersion.Law.degree; omega)
  have hn' : ‖(2 * Dispersion.d + 1 : 𝓡)‖ = 1 := by
    simpa using (norm_natCast_col (𝕜 := ℝ) (n := 2 * Dispersion.d + 1) (by omega))
  have h₂ := congrArg norm (congrFun (p.d₂_eq φ) 0)
  have h₃ := congrArg norm (p.d₃_eq φ 0)
  -- If both higher derivatives are small, h₃ shows the first derivative small,
  -- then h₂ contradicts h.
  trop

/-! Phase derivatives. -/

local notation "dφ" => dirDerivWithin univ eφ

private lemma dφ_pulse (v : V) : HasRegularDerivAlongAt v eφ p.pulse 0 := by
  refine ⟨p.pulse_reg v, ?_⟩
  apply (hasDerivAt_dirDerivWithin_line (p.pulse_reg v).diff eφ).unique
  simp only [pulse, freq, Prod.fst_add, Prod.smul_fst, eφ, smul_zero, add_zero]
  exact hasDerivAt_const _ _

private lemma dφ_tone (φ : 𝓡) :
    dφ (p.tone φ) = fun v => p.pulse v * ccos (φ + v.2.2) := by
  funext v
  unfold tone
  have := p.dφ_pulse v
  chain_cd
  simp [eφ]

private lemma dφ_tone₂ (φ : 𝓡) (v : V) : dφ (dφ (p.tone φ)) v = -p.tone φ v := by
  rw [dφ_tone]
  have := p.dφ_pulse v
  chain_cd
  simp [eφ, tone]

private lemma mixed (φ : 𝓡) (v : V) :
    dη (dφ (p.tone φ)) v = dη p.pulse v * ccos (φ + v.2.2) := by
  rw [dφ_tone]
  chain_cd [p.pulse_reg v]
  simp [eη]

/-- Closeness through order three to the model tone, plus radial derivative information
near sine extrema, gives the local jet certificate used by our ray estimate. -/
theorem spinJet {b : V → 𝓡} (hreg : RegularAt b 0) (φ : 𝓡)
    (small : ∀ ws : List V, ws.length ≤ 3 → (∀ w ∈ ws, ‖w‖ ≤ 1) →
      ‖cds univ ws b 0 - cds univ ws (p.tone φ) 0‖ < 1)
    (radial : ‖ccos φ‖ < 1 → ‖dirDerivWithin univ ey b 0‖ = ‖bend‖) :
    SpinJet b := by
  have bound (ws : List V) (hn : ws.length ≤ 3) (hw : ∀ w ∈ ws, ‖w‖ ≤ 1) :
      ‖cds univ ws b 0‖ ≤ 1 := by
    trop [small ws hn hw, (p.jet φ).bound ws hw]
  have h₁ := norm_eη.le
  have h₂ := norm_eφ.le
  refine ⟨hreg, bound, fun h => ?_⟩
  have hc : ‖ccos φ‖ < 1 := by
    have d := small [eφ] (by simp) (by simp [h₂])
    simp only [cds_singleton, dφ_tone, p.pulse_zero, Prod.snd_zero, add_zero, one_mul] at d
    trop [d, h]
  have ht : ‖p.tone φ 0‖ = 1 := by
    simp only [tone, p.pulse_zero, Prod.snd_zero, add_zero, one_mul]
    exact sine hc
  refine ⟨?_, ?_, ?_, ?_, le_antisymm ?_ ?_⟩
  · have d := small [] (by simp) (by simp)
    simp only [cds_nil] at d
    trop [ht, d]
  · trop [radial hc]
  · have d := small [eφ, eφ] (by simp) (by simp [h₂])
    simp only [cds_cons, cds_nil, dφ_tone₂] at d ⊢
    trop [ht, d]
  · have d := small [eη, eφ] (by simp) (by simp [h₁, h₂])
    have g := p.jet_pulse.bound [eη] (by simpa using h₁)
    simp only [cds_cons, cds_nil, mixed, Prod.snd_zero, add_zero] at d g ⊢
    trop [d, g, hc]
  · exact max_le (bound _ (by simp) (by simp [h₁])) (bound _ (by simp) (by simp [h₁]))
  · have c := p.curvature ht
    have d := small [eη, eη] (by simp) (by simp [h₁])
    have e := small [eη, eη, eη] (by simp) (by simp [h₁])
    simp only [cds_cons, cds_nil] at d e ⊢
    trop [c, d, e]

end Station

end

/-!
## Reading the exit jet

In adapted coordinates (angle, speed offset at current detuning
scale, vertical coordinate), split the error between the observed
spin and the explicit shape:

* From report to draft. Very small in values by signal estimates,
  can interpolate within a **smaller** speed range and afford to
  enlarge up through three derivatives.
* From draft to explicit shape. Small but wouldn't necessarily pay
  for interpolation; have full jet results directly from pulse
  Fourier analysis (`Broadcast.model`).

Also read the finer vertical derivative when near phase stationary.
-/

section

private abbrev rad := Real.exp (-Ex.b)
private abbrev dims : Set V := disk rad ×ˢ (disk 1 ×ˢ disk 1)

/-- Interpolation patch: *smaller* radius for detuning here, to fit our
speed jet control, still unit depth scale (one-sided steps). -/
private def patch (y : 𝓡) : Set V :=
  {v | v ∈ dims ∧ y + v.2.1 ∈ yBand.dom}

private lemma zero_mem {y} (hy : y ∈ yBand.dom) : 0 ∈ patch y := by
  simp [patch, dims, disk, hy, rad, Real.exp_nonneg]

private lemma patch_open (y) : IsOpen (patch y) := by
  have h (a) (ha : a ≠ 0) : IsOpen (disk a) := by
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : 𝓡) ha
  have h1 := h 1 one_ne_zero
  exact ((h _ (Real.exp_pos _).ne').prod (h1.prod h1)).inter
    (yBand.isOpen_dom.preimage (continuous_const.add continuous_snd.fst))

private lemma y_step : JetStep yBand.dom (disk 1) :=
  JetStep.of_ordConnected yBand.ordConnected fun _ hv =>
    ⟨_, zero_mem_yBand, _, one_mem_yBand, by rw [sub_zero, norm_one]; exact hv⟩

private lemma patch_step (y) : JetStep (patch y) dims := by
  rintro x ⟨dx, hx⟩ v dv r hr hr'
  obtain ⟨t, h, g⟩ := y_step _ hx _ dv.2.1 r hr hr'
  refine ⟨t, h, fun s hs => ⟨?_, ?_⟩⟩
  · have hj : JetThick dims dims := .prod (.box _) (.prod (.box _) (.box _))
    exact hj x dx v dv s ((dc_norm_step hs).trans_lt (h.trans_lt hr'))
  · change y + (x.2.1 + s • v.2.1) ∈ _
    rw [← add_assoc]
    exact g s hs

private lemma coords (v) : PositiveOrderJetBound dims (fun a => a) v dims :=
  .id (by simp [dims, disk, rad, Real.exp_nonneg]) (Subset.refl _)

private lemma first_jet {v} (hv : v ∈ dims) :
    JetBound dims (fun a => a.1) v rad := (coords v).fst.cjet hv.1

omit [Scale] in
private lemma rad_lt : rad < 1 := by trop

private def axis (y : 𝓡) : Set V := {v | v ∈ patch y ∧ v.1 = 0 ∧ v.2.2 = 0}

private lemma ey_ok : ey ∈ dims := by simp [ey, dims, disk, rad, Real.exp_nonneg]

private lemma axis_step (y) : JetStep (axis y) {ey} := by
  rintro v ⟨hv, r, s⟩ _ rfl a ha ha'
  obtain ⟨d, hd, t⟩ := patch_step y v hv _ ey_ok a ha ha'
  exact ⟨d, hd, fun u hu => ⟨t u hu, by simp [ey, r], by simp [ey, s]⟩⟩

variable [Capacity]

namespace Station

variable (p : Station) {v : V}

/-! ### Shift of station in the patch -/

private abbrev tail (p : Station) (v : V) := p.q⁻¹ + p.stride * v.1
private abbrev walk (p : Station) (v : V) := (p.tail v)⁻¹

private lemma tail_jet (hv : v ∈ dims) :
    JetBound dims (fun a => p.tail a - p.q⁻¹) v ‖B‖⁻¹ := by
  simp only [tail, add_sub_cancel_left]
  exact ((JetBound.const p.stride).mul (first_jet hv)).mono (by trop [p.stride_le])

private lemma walk_jet (hv : v ∈ dims) :
    JetBound dims (fun a => p.walk a - p.q) v ‖B‖⁻¹ := by
  have hn : ‖p.q⁻¹‖ = 1 := by simp [p.qnorm]
  simpa only [inv_inv] using
    (p.tail_jet hv).inv_sub_unit (by trop) ((JetBound.const _).mono hn.le) hn

private lemma walk_mem (hv : v ∈ dims) : p.walk v ∈ qBand.dom := by
  have n := p.near.slide (p.walk_jet hv).norm
  have h := p.label.norm_sub_one_lt (n.trans (by trop))
  obtain ⟨lo, hi⟩ := near_Icc (left_mem_Icc.mpr le_rfl) h
  exact qBand.Icc_dom ⟨le_trans (show 1 / 2 ≤ _ by norm_num) lo.le,
    hi.le.trans (show _ ≤ 4 by norm_num)⟩

/-- Station after a chart offset `v` in patch bounds. The speed `p.walk v`
remains admissible (`walk_mem`): still near resonance and therefore near 1. -/
private def there (hv : v ∈ dims) : Station :=
  p.shift p.ht (p.walk_mem hv) (p.walk_jet hv).norm

private lemma tail_ne (hv : v ∈ dims) : p.tail v ≠ 0 :=
  fun e => (p.there hv).qne (by change (p.tail v)⁻¹ = 0; simp [e])

/-- Inverse-speed offsets correspond to detuning offsets. -/
private lemma arrived (hv : v ∈ dims) : p.freq v = (p.there hv).u := by
  change (ω p.L / p.q - k p.L) + p.width * v.1 = ω p.L / (p.tail v)⁻¹ - k p.L
  rw [div_inv_eq_mul, tail, stride]
  field_simp [p.qne, p.omega_ne]
  ring

private lemma chart (φ y) (hv : v ∈ dims) :
    PositiveOrderJetBound dims ((p.pt φ y).chart p.stride) v exitCap := by
  have ht : (0 : 𝓡) ∈ disk ‖sig‖⁻¹ := by simp [disk, Real.exp_nonneg]
  have w := (p.walk_jet hv).map.add_const p.q
  simp only [sub_add_cancel] at w
  exact (((PositiveOrderJetBound.const _ ht).prod ((coords v).snd.fst.const_add y)).prod w).prod
    ((coords v).snd.snd.const_add φ)

private lemma report_reg (s φ y) :
    RegularOn (p.report s φ y) (patch y) := by
  refine (exit_reg s).comp (f := (p.pt φ y).chart p.stride) ?_ ?_
  · have ht : RegularOn p.tail (patch y) := by unfold tail; fun_prop
    exact (((RegularOn.const _).prod (by fun_prop)).prod
      (ht.inv (fun _ hv => p.tail_ne hv.1))).prod (by fun_prop)
  · exact fun _ hv => (p.there hv.1).mem _ hv.2

variable [Dispersion.Data]

private lemma level_there (hv : v ∈ dims) : (p.there hv).level = p.level :=
  p.same _ _ _ (by rw [sub_self]; trop)

private lemma draft_reg {g : Signal} (hg : g.Clear p.i p.t p.u) (φ y) :
    RegularOn (p.draft g φ) (patch y) := by
  unfold draft readout
  have hr : RegularOn p.freq (patch y) := by unfold freq; fun_prop
  refine .mul (.const _) (.cre (.mul (by fun_prop)
    (.mul (.const _) (hg.regular.comp hr ?_))))
  exact fun _ hv => (p.arrived hv.1).symm ▸ (p.there hv.1).wing.zone

end Station

variable [Dispersion.Data]

namespace Broadcast

variable {s : Qpkt} {g : Signal} (h : Broadcast s g) (p : Station)
include h

/-- Through all jets, on the smaller patch scales. -/
private lemma report_jet (φ y) {v} (hv : v ∈ patch y) :
    JetBound dims (p.report s φ y) v p.level :=
  ((h.envelope (p.there hv.1) (φ + v.2.2) hv.2).comp (x := v)
    (f := (p.pt φ y).chart p.stride) (p.chart φ y hv.1)).mono
    (p.level_there hv.1).le

/-! ### Vertical signal

The first derivative in y only requires estimates along the y-axis.
We are not using speed derivatives of the kick.
-/

private abbrev slope (p : Station) (g : Signal) (φ : 𝓡) :=
  bend * p.readout φ (g.kick p.i p.t p.u)

private lemma slope_norm {φ} (hφ : ‖ccos φ‖ < 1) :
    ‖slope p g φ‖ = ‖bend‖ * p.level := by
  rw [slope, p.readout_eq]
  trop [sine hφ, hφ, (h.clear p).kick, (h.clear p).strong,
    p.mode_norm, p.qnorm, norm_cim_le (g.kick p.i p.t p.u)]

private lemma axis_val (φ y) {v} (hv : v ∈ axis y) :
    ‖p.report s φ y v -
      (p.face s φ 0 + (y + v.2.1) * slope p g φ)‖ ≤ dechirpError * p.level := by
  have e : p.report s φ y v = p.face s φ (y + v.2.1) := by
    simp [Station.report, Exit.chart, hv.2.1, hv.2.2]
  have em : (y + v.2.1) * slope p g φ =
      p.readout φ ((bend * (y + v.2.1) : 𝓡) * g.kick p.i p.t p.u) := by
    simp only [slope, p.readout_eq, cre_mul, cim_mul, cre_ofReal, cim_ofReal]
    ring
  rw [e, em, sub_add_eq_sub_sub, map_mul]
  exact h.depth p φ hv.1.2

/-- Depth derivative in the chart; interpolate on that axis only,
using the affine approximation. -/
private lemma axis_deriv (φ) {y} (hy : y ∈ yBand.dom) :
    ‖dirDerivWithin univ ey (p.report s φ y) 0 - slope p g φ‖ ≤ dechirpError * p.level := by
  let f := fun v : V => p.face s φ 0 + (y + v.2.1) * slope p g φ
  have hf : RegularOn f (patch y) := by unfold f; fun_prop
  have df : dirDerivWithin univ ey f 0 = slope p g φ := by
    unfold f
    chain_cd
    simp [ey]
  have hm := zero_mem hy
  have p0 := (patch_open y).mem_nhds hm
  have hr := p.report_reg s φ y
  rw [← df, ← (hr.regAt p0).cdr.dirDerivWithin_sub (hf.regAt p0).cdr]
  have jf {v} (hv : v ∈ patch y) : JetBound dims f v
      (max ‖p.face s φ 0‖ (1 * ‖slope p g φ‖)) :=
    (JetBound.const _).add ((((coords v).snd.fst.const_add y).cjet
      (yBand.norm_le hv.2)).mul (JetBound.const _))
  exact (((hr.sub hf).interp (patch_open y) (fun _ hv => hv.1) (axis_step y)
    (fun _ hv => ((h.report_jet p φ y hv.1).sub (jf hv.1)).mono_set
      (singleton_subset_iff.mpr ey_ok))
    (fun _ hv => h.axis_val p φ y hv) 0 ⟨hm, rfl, rfl⟩).cd (mem_singleton ey)).norm

/-! ### Resolving the tone -/

variable [Dispersion.Law]

private lemma top_jet : JetBound (Dispersion.dirs p.u) (g.top p.i p.t) p.u p.level :=
  (h.clear p).top_jet (Dispersion.Law.shape p.spin)

private lemma draft_jet (φ) {v} (hv : v ∈ dims) :
    JetBound dims (p.draft g φ) v p.level := by
  refine p.jet_readout ((coords v).snd.snd.const_add φ)
    (JetBound.comp ?_ (p.freq_map ((first_jet hv).mono rad_lt.le) (lt_of_le_of_lt hv.1 rad_lt)))
  rw [p.arrived hv]
  exact (h.top_jet (p.there hv)).mono (p.level_there hv).le

private lemma val (φ y) {v} (hv : v ∈ patch y) :
    ‖p.report s φ y v - p.draft g φ v‖ ≤ tolerance * p.level := by
  let z := p.there hv.1
  let a := g.top z.i z.t z.u
  let ψ := φ + v.2.2
  have ha : ‖a‖ ≤ z.level := (h.top_jet z).norm
  have he : ‖z.readout ψ a - p.readout ψ a‖ ≤ tolerance * z.level := by
    -- Freeze the prefactor 2m/q. Label unchanged; inverse speed moves very little.
    rw [z.readout_eq, p.readout_eq, show z.L = p.L by rfl,
      div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← mul_sub]
    have hd : ‖z.q⁻¹ - p.q⁻¹‖ ≤ ‖B‖⁻¹ :=
      (inv_inv (p.tail v)).symm ▸ (p.tail_jet hv.1).norm
    trop [hd, p.mode_norm, norm_csin_le_one ψ, norm_ccos_le_one ψ, norm_cre_le a,
      norm_cim_le a, ha]
  rw [Station.draft, p.arrived hv.1]
  change ‖z.face s ψ (y + v.2.1) - p.readout ψ a‖ ≤ _
  rw [← sub_add_sub_cancel _ (z.readout ψ a)]
  trop [he, h.base z ψ hv.2, p.level_there hv.1, p.floor, z.floor]

/-- Report to draft: value estimate upgraded by interpolation. -/
private lemma error (φ) {y} (hy : y ∈ yBand.dom) :
    JetBound dims (fun v => p.report s φ y v - p.draft g φ v) 0 (tolerance * p.level) :=
  ((p.report_reg s φ y).sub (p.draft_reg (h.clear p) φ y)).interp (patch_open y)
    (Subset.refl _) (patch_step y)
    (fun _ hv => (h.report_jet p φ y hv).sub (h.draft_jet p φ hv.1))
    (fun _ hv => h.val p φ y hv) _ (zero_mem hy)

/-- Draft to model tone (with central signed amplitude): directly
on jets for width-scale detuning steps. -/
theorem model (φ : 𝓡) :
    JetBound ball (fun v => p.draft g φ v - p.loud * p.tone φ v) 0
      (Real.exp (-0.01 * Ex.x) * p.level) := by
  have ht := (h.clear p).top
  have he : JetBound ball (fun v => g.top p.i p.t (p.freq v) -
      (ResonanceTuning.amp p.t * X * Dispersion.model p.i (p.freq v) : 𝓡)) 0
      (Real.exp (-0.01 * Ex.x) * p.level) :=
    JetBound.comp (Q := Dispersion.dirs p.u) (by rw [p.freq_zero]; exact ht) p.freq_map_zero
  refine (p.jet_readout (jet_id.snd.snd.map.const_add φ) he).congr (Filter.Eventually.of_forall ?_)
  intro v
  simp only [Station.draft, ← p.readout_model, Station.readout, mul_sub, map_sub]

/-- The exit spin jet read from the pulse model. -/
theorem spin_jet (hp : 0 < p.level) (φ) {y} (hy : y ∈ yBand.dom) :
    SpinJet (fun v => p.report s φ y v / p.loud) := by
  have hr := (h.report_jet p φ y (zero_mem hy)).reg
  simp only [← inv_mul_eq_div]
  refine p.spinJet (.mul (.const _) hr) φ ?_ ?_
  · intro ws hlen hw
    -- Enlarge directions in first error; three powers of T^b are cheap enough.
    have a := (h.error p φ hy).scaled_bound (cpowN (-Ex.b)) ws (by
      intro v hv
      have gn : ‖cpowN (-Ex.b) • v‖ ≤ rad := by rw [norm_smul]; trop [hw v hv]
      rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at gn
      exact ⟨gn.1, gn.2.1.trans rad_lt.le, gn.2.2.trans rad_lt.le⟩)
    have b := (h.model p φ).bound ws hw
    have hd := (h.draft_jet p φ (zero_mem hy).1).reg
    have ht := p.tone_reg φ 0
    rw [hr.cdr.cds_sub hd.cdr, norm_cpowN] at a
    rw [hd.cdr.cds_sub (RegularAt.mul (.const _) ht).cdr, ht.cdr.cds_const_mul] at b
    rw [hr.cdr.cds_const_mul, ← inv_mul_cancel_left₀ (p.loud_ne hp) (cds univ ws (p.tone φ) 0),
      ← mul_sub, ← sub_add_sub_cancel _ (cds univ ws (p.draft g φ) 0)]
    have cmp := pow_le_pow_of_le_one (Real.exp_nonneg _) rad_lt.le hlen
    trop [a, b, cmp, hp, p.loud_norm]
  · intro hφ
    rw [hr.cdr.dirDerivWithin_const_mul]
    trop [h.slope_norm p hφ, h.axis_deriv p φ hy, hp, p.loud_norm]

/-! ## Conclusion -/

omit h in
/-- Signal scale is controlled by the overall spin scale; and is no more than
a factor `T^.30` below it even on the wings of the band. -/
private lemma proxy :
    p.level ≤ slack * ‖BroadInversion.Q .spin (p.t, 0)‖ ∧
    ‖BroadInversion.Q .spin (p.t, 0)‖ ≤ Real.exp 0.30 * p.level := by
  unfold Station.level size ResonanceTuning.amp ResonanceTuning.As
  rw [show BroadInversion.Q .spin (p.t, 0) = A * Time.alphaStep p.t by simp [BroadInversion.Q]]
  constructor <;> trop [Dispersion.Law.decay_one p.u, Dispersion.Law.decay_le p.wing.zone]

/-- At all exit points lying over a spinning station. -/
theorem exits (φ : 𝓡) {y} (hy : y ∈ yBand.dom) :
    Exits .spin (exit s) (p.pt φ y) := by
  have ⟨lo, hi⟩ := proxy p
  refine ⟨max ‖sig‖ p.level, ⟨le_max_left .., ?_, ?_⟩, ?_, ?_⟩
  · change _ ≤ slack * max _ ‖BroadInversion.Q .spin (p.t, 0)‖
    trop [p.floor, lo]
  · exact hi.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  · exact (h.envelope p φ hy).mono (le_max_right ..)
  · intro hp
    refine ⟨p.stride, p.loud, ⟨?_, ?_⟩, ?_, h.spin_jet p (by trop [hp, p.floor]) _ hy⟩
    · rw [Station.stride, norm_div, p.width_norm, Dispersion.scale]
      trop [p.label.norm_ω]
    · trop [p.stride_le]
    · trop [p.loud_norm, hp]

variable [KPop] [KBands] [DPop]

omit p in
/-- At all exit points with nonzero background population on the spin bank. -/
theorem spin_exit {x} (hx : x ∈ frameRange) (ha : n0 .spin x.q ≠ 0) :
    Exits .spin (exit s) x := by
  obtain ⟨p, pt, pq⟩ := station hx.1.1.1 hx.1.2 ha
  have e : p.pt x.φ x.y = x := by rw [Station.pt, pt, pq]
  rw [← e]
  exact h.exits p _ hx.1.1.2

end Broadcast
end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
