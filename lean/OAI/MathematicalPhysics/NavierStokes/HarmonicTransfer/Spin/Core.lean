module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.Interaction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Screen


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

variable [Scale]

/-!
## The signal from pressure

On a spinning primary the ideal signal is computed from the
mixed interaction cue via the dispersion multiplier.

When pressure solves the mismatch equation through higher-order
errors, we identify this signal in the combination
`pressure - absFreq * cue`. In particular we get precise spectral
decay on the pressure itself.

The signal can also be seen in the outer moment through quadratic
order. Via elastic bending this contributes to the radial dependence
of the spin.
-/

section

open Label Frozen Packet ResonanceTuning

/-- Accuracy of mismatch and torque errors at charged labels. -/
abbrev hush (t : 𝓡) : ℝ := ‖amp t‖ * Real.exp (-0.2855)

variable [Capacity] [Data] [Binding.Data]

/-- Core input on the pressure side. Here `p` is K pressure, `b` K grating;
`pa` pure active pressure used in quadratic terms. -/
structure Fit (p b pa : Skt) : Prop extends Wave p b pa where
  field : Macro .narrow p
  kpart : kp p = p
  mismatch {t} (ht : t ∈ timeTile.dom) (l) (hl : charge l ≠ 0) (hz : b l = 0) :
    SAt (disp p + quad pa b) t l (hush t)

/-- Pressure, shifted by the cue. -/
def shifted (p pa : Skt) (i : trios.Idx) : Skt :=
  p - (absFreq (trios.primary i) : 𝓒) • cue pa i

/-- Outer moment through quadratic order. -/
def shell (p pa : Skt) : Ypk := outer p + outBil pa pa

namespace Fit

variable {p b pa : Skt} (hf : Fit p b pa)
include hf

lemma shell_macro [Moves] : Macro .narrow (shell p pa) :=
  (Moves.outer_macro hf.field).add (Moves.outBil_macro hf.active.field hf.active.field)

variable {i : trios.Idx} {t u : 𝓡}

local notation "I" => trios.primary i
local notation "f" => shifted p pa i

private lemma shifted_kp (i : trios.Idx) : kp (shifted p pa i) = shifted p pa i := by
  rw [shifted, map_sub, hf.kpart, map_smul, cue, Coupling.kp_cue]

private lemma shifted_macro : Macro .narrow f :=
  hf.field.sub ((cue_macro hf.active.field i).csmul _)

variable [Coupling.Theory]

/-- The pressure equation simplifies considerably in the shifted variable. -/
private lemma balance (ht : t ∈ timeTile.dom) (hi : trios.Spin i) :
    SAt (disp f + cue pa i) t I (faint t) := by
  intro z
  have hm : ‖disp p I (t, z) + quad pa b I (t, z)‖ ≤ hush t :=
    hf.mismatch ht I (by simp) (hf.dark hi.resonant.selected) z
  have he := interaction_quad (i := i) hf.toWave ht z
  rw [shifted, map_sub, map_smul, Pack.add_apply, Pack.sub_apply, Pack.smul_apply,
    TrigonometricField.add_apply, TrigonometricField.sub_apply,
      TrigonometricField.smul_apply, smul_eq_mul]
  have e (a b c d : 𝓒) : a - b + c = a + d - (d - (c - b)) := by abel
  rw [e _ _ _ (quad pa b I (t, z))]
  trop [hm, he]

variable [Dispersion.Data] [Dispersion.Law] [Dispersion.Exact]

local notation "ξ" => (k I + u)
local notation "Z" => prediction pa i t u
local notation "S" => size t u

lemma shifted_signal (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (hu : u ∈ Dispersion.zone) :
    ‖sProbe t I ξ f - Z‖ ≤ Real.exp (-0.4 * Ex.D) * S := by
  have hs := Dispersion.Law.shape hi
  have e : sProbe t I ξ f - Z =
      sProbe t I ξ (disp f + cue pa i) / Dispersion.crit i u := by
    have hx := Dispersion.Exact.record hf.shifted_macro (hf.shifted_kp i) (primary_k i) ht
      (Dispersion.band_k_add.mpr (Dispersion.zone_margin hu))
    rw [map_add, hx.disp,
      ← Dispersion.crit, add_div, mul_div_cancel_left₀ _ (crit_ne hs hu), prediction,
      neg_div, sub_neg_eq_add, primaryProbe]
  rw [e, size]
  trop [sProbe_bound ht (hf.balance ht hi) ξ, hs.norm_crit hu, decay_pos u]

variable [Binding.Frequency] [Binding.Law]

private lemma shifted_bound (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (hu : u ∈ Dispersion.zone) :
    ‖sProbe t I ξ f‖ ≤ S := by
  trop [hf.shifted_signal ht hi hu, prediction_bound hf.toWave ht hi hu]

/-- Spectral decay of primary pressure. -/
lemma pressure_bound (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (hu : u ∈ Dispersion.zone) :
    ‖sProbe t I ξ p‖ ≤ S := by
  have h := hf.shifted_bound ht hi hu
  rw [shifted, map_sub, map_smul, smul_eq_mul] at h
  have hc : ‖sProbe t I ξ (cue pa i)‖ ≤ S := by
    refine (probe_cue_bound hf.toWave ht hi u).trans ?_
    rw [size]
    trop [Dispersion.Law.decay_le hu, decay_pos u]
  trop [h, hc, norm_absFreq_le I]

variable [Model] [Moves]

omit [Binding.Frequency] [Binding.Law] in
private lemma shell_error (ht : t ∈ timeTile.dom) :
    YAt (shell p pa - (outer f + liftY (cue pa i))) t I (faint t) := by
  intro z y hy
  rw [shell, shifted, map_sub, map_smul]
  simp only [Pack.add_apply, Pack.sub_apply, Pack.smul_apply,
    TrigonometricField.add_apply, TrigonometricField.sub_apply,
    TrigonometricField.smul_apply, smul_eq_mul, liftY_apply _ _
      (show ((t, z), y) ∈ ySlab.dom from ⟨⟨ht, trivial⟩, hy⟩)]
  rw [show ∀ a b c d : 𝓒, a + b - (a - c + d) = b - (d - c) by intros; abel]
  exact interaction_outer hf.toWave ht z hy

/-- At the probed frequency, outer moment given by ideal signal.
Note we're using the shift here too, for both the dispersion
shortcut to the moment multiplier and the mixed interaction. -/
lemma shell_signal (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (hu : u ∈ Dispersion.zone)
    {y} (hy : y ∈ yBand.dom) :
    ‖yProbe t I ξ y (shell p pa) + vacuum I * Z‖ ≤ tolerance * S := by
  have hb := Dispersion.band_k_add (l := I) |>.mpr (Dispersion.zone_margin hu)
  have hm := sProbe_bound ht (hf.balance ht hi) ξ
  have he := yProbe_bound ht hy (hf.shell_error (i := i) ht) ξ
  have ho := probe_outer_approx hf.shifted_macro (hf.shifted_kp i) (primary_k i) ht hb hy
  have hz := hf.shifted_signal ht hi hu
  rw [map_add] at hm
  rw [map_sub, map_add, yProbe_lift] at he
  have h : Real.exp (2 * Ex.b) * faint t ≤ tolerance * S := by
    unfold size
    trop [Dispersion.Law.decay_le hu, decay_pos u]
  have e (a o d c x : 𝓒) :
      a + vacuum I * Z = (a - (o + c)) + (o + vacuum I * x - d) + (d + c) - vacuum I * (x - Z) := by
    ring
  rw [e _ (yProbe t I ξ y (outer f)) (sProbe t I ξ (disp f))
    (sProbe t I ξ (cue pa i)) (sProbe t I ξ f)]
  trop [hm.trans h, he.trans h, ho, hz, hf.shifted_bound ht hi hu, norm_vacuum_le I]

end Fit
end

/-!
## Probing the turning response
-/

section

open Label Frozen Packet ResonanceTuning

open Compact (Left)

variable {t y q : 𝓡}

private lemma slabAt_lift (f : Ypk) (l y) (hq : q ∈ qBand.dom) :
    slabAt l y q (liftQ f) = TrigonometricField.slice y (f l) := by
  have e : TrigonometricField.slice q (liftQ f l) = f l := by
    ext x hx
    rw [TrigonometricField.slice_apply _ hq hx,
      liftQ_apply _ _ (show (x, q) ∈ qSlab.dom from ⟨hx, hq⟩)]
  exact congrArg (TrigonometricField.slice y) e

lemma dechirp_add (f g l t z y q) :
    dechirp (f + g) l t z y q = dechirp f l t z y q + dechirp g l t z y q := mul_add ..

lemma dechirp_turn {f : Qpkt} (hf : Left f) (l) (ht : t ∈ timeTile.dom)
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    dechirp (turn f) l t edge y q =
      (-im l / q) * probe t l (ω l / q) (slabAt l y q f) := by
  have hx (z) : (((t, z), y), q) ∈ qSlab.dom := ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩
  rw [← smul_eq_mul (-im l / q), ← map_smul, probe_apply ht]
  unfold dechirp
  rw [intervalIntegral_eq_sub
    ((regular_dechirp ht hy hq (ω l * t) (turn f) l).ni.mono (Set.subset_univ _))]
  · rw [Frozen.dechirp, Frozen.dechirp, hf.turn l _ (hx upstream) upstream_neg edge_upstream,
      mul_zero, sub_zero]
  intro z hz
  have hm : (((t, z), y), q) ∈ Frozen.zone := by
    rcases left_or_core hz with h | h
    · exact Or.inr h
    · exact Or.inl h.1
  convert! (hasDerivAt_dechirp ht hy hq (ω l * t) (turn f) l z).hasDerivWithinAt using 1
  rw [TrigonometricField.smul_apply, smul_eq_mul, slabAt_apply _ _ hy hq ht,
    ← stream_at _ _ (hx z),
    stream_turn hf l _ (hx z) hm, Pack.neg_apply, da_apply, TrigonometricField.neg_apply,
    TrigonometricField.smul_apply, smul_eq_mul]
  ring

lemma dechirp_turn_lift {g : Ypk} (hg : Macro .narrow g) (hk : kp g = g)
    (l) (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    dechirp (turn (liftQ g)) l t edge y q = (-im l / q) * yProbe t l (ω l / q) y g := by
  rw [dechirp_turn (lift_left hg hk) l ht hy hq, slabAt_lift _ _ _ hq]
  rfl

variable [Data]

/-- Frozen approximation to angular momentum, with
active-only quadratic interaction. -/
def twist (p pa : Skt) : Qpkt :=
  turn (liftQ (level p)) + spinKick pa pa

variable [Capacity] [Binding.Data] [Moves] {p pa b : Skt}
variable [KPop] [GratingSpectrum] [Formula]

lemma Fit.left_energy (hf : Fit p b pa) : Left (energy pa pa) := by
  rw [Formula.energy_eq]
  have ha := hf.active
  exact (lift_left (Moves.level_macro ha.field) (Moves.level_kp ha.kpart)).kick _

/-- The torque measurement in terms of pressure, outer moment through
elasticity, and kinetic energy. -/
lemma Fit.dechirp_twist [Model] (hf : Fit p b pa)
    (l) (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
    {ξ} (he : ω l / q = ξ) :
    dechirp (twist p pa) l t edge y q =
      (-im l / q) * (sProbe t l ξ p + yProbe t l ξ y (Elastic.pad (shell p pa)) +
        probe t l ξ (slabAt l y q (energy pa pa))) := by
  have ha := hf.active.field
  rw [twist, Formula.spinKick_eq, map_add, dechirp_add, dechirp_add,
    dechirp_turn_lift (Moves.level_macro hf.field) (Moves.level_kp hf.kpart) _ ht hy hq,
    dechirp_turn_lift (Elastic.macro_pad (Moves.outBil_macro ha ha))
      (by rw [← Elastic.pad_kp, Moves.outBil_kp]) _ ht hy hq,
    dechirp_turn hf.left_energy _ ht hy hq, he,
    Model.level_eq, shell, map_add, map_add, map_add, yProbe_lift]
  ring

end


namespace Harmonic

open Label Frozen Packet

variable [Capacity]

abbrev Pure := Coupling.ActiveField trios .narrow

variable {p p' b : Skt}

/-- Primary spectral bound with decay: at that time, in-band, even after paying
for `N` envelope derivatives scaled by `X`. Can take these derivatives by the
single `Decays.axial` step. -/
structure Decays (s : Station) (p : Skt) (N : ℕ) (M : ℝ) : Prop extends toPure : Pure p where
  bound (ξ) (hξ : ‖ξ - k s.L‖ ≤ ‖rho‖) :
    (max 1 ‖X * (ξ - k s.L)‖) ^ N * ‖sProbe s.t s.L ξ p‖ ≤ M

variable {N : ℕ} {M : ℝ}

section
variable {s : Station}

private lemma Decays.shrink (h : Decays s p (N + 1) M) : Decays s p N M :=
  ⟨h.toPure, fun ξ hξ => (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_max_left ..) (Nat.le_succ _)) (norm_nonneg _)).trans (h.bound ξ hξ)⟩

private lemma Decays.base (h : Decays s p 0 M) :
    SAt p s.t s.L M := by
  have kt := h.field.kTest s.label s.ht
  refine kt.inv fun ξ hξ => ?_
  simpa [sProbe_apply, probe_eq s.ht _ _ kt] using h.bound ξ hξ

private def axial (L : Label) (p : Skt) : Skt :=
  (X : 𝓒) • (dz p - (cI * k L) • p)

private lemma Decays.axial (h : Decays s p (N + 1) M) : Decays s (axial s.L p) N M := by
  refine ⟨⟨(h.field.dz.sub (h.field.csmul _)).csmul _, fun l hl => ?_⟩, fun ξ hξ => ?_⟩
  · exact h.waves l fun hz => hl (by simp [Harmonic.axial, dz, Packet.pd_apply, hz])
  -- The envelope derivative multiplies by scaled detuning.
  have e : sProbe s.t s.L ξ (dz p) = cI * ξ * sProbe s.t s.L ξ p :=
    probe_dz s.ht _ ξ (h.field.kTest s.label s.ht)
  rw [Harmonic.axial, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, e,
    ← sub_mul, ← mul_sub, ← map_sub]
  have g := h.bound ξ hξ
  rw [pow_succ] at g
  trop [g, show 0 ≤ max 1 ‖X * (ξ - k s.L)‖ ^ N by positivity]

end

/-- Location of a higher harmonic measurement. -/
structure Site extends Station where
  n : ℤ
  high : 2 ≤ n
  y : 𝓡
  hy : y ∈ yBand.dom

namespace Site

variable (s : Site)

abbrev l := s.n • s.L
abbrev ξ := ω s.l / s.q
abbrev pt := (((s.t, edge), s.y), s.q)

lemma klabel : isK s.l := s.high_k (ne_of_gt (lt_of_lt_of_le (by decide) s.high))

private lemma mem : s.pt ∈ qSlab.dom := ⟨⟨⟨s.ht, trivial⟩, s.hy⟩, s.hq⟩
private lemma here : ‖Frame.z s.pt‖ ≤ Real.exp Ex.b := show ‖edge‖ ≤ _ from by tfast

/-- Frequency gap: derivative multiplier with two carriers subtracted. -/
private def gap : 𝓒 := X * (cI * s.ξ - 2 * (cI * k s.L))

/-- For n=2 it's (essentially) twice scaled detuning. For n>2 it's actually
much larger. (In this case the interaction is zero anyway, but the decay
estimate is uniform.) -/
private lemma gap_ge : ‖X * s.u‖ ≤ ‖s.gap‖ := by
  let d : 𝓡 := ω s.L / s.q
  let m := s.n - 2
  have e : s.ξ - 2 * k s.L = m * d + 2 * s.u := by
    rw [ξ, l, map_zsmul, zsmul_eq_mul, mul_div_assoc]
    change s.n * d - _ = _ + 2 * (d - k s.L)
    rw [show s.n = m + 2 by unfold m; omega, Int.cast_add, Int.cast_ofNat]
    ring
  rw [gap, mul_left_comm 2, ← mul_sub, ← map_ofNat (algebraMap 𝓡 𝓒) 2, ← map_mul,
    ← map_sub, e]
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, zero_mul, zero_add]
    trop
  have hd : ‖d‖ = ‖K‖ := by unfold d; rw [norm_div, s.label.norm_ω, s.qnorm, div_one]
  trop [norm_intCast_col (𝕜 := ℝ) hm, hd, show ‖s.u‖ ≤ ‖rho‖ from s.wing.zone]

/-- Integration by parts trade, common to all three measurements.
If on the measured bilinear output the two differentiated inputs act
as axial frequency multiplication (with source term), then on taking
*envelope* derivatives at input we get the above gap instead. -/
private lemma trade {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓒 E]
    (B : Bilin Skt Skt E) (m : E →ₗ[𝓒] 𝓒) (err : 𝓒)
    (h : cI * s.ξ * m (B p p') = m (B (dz p) p') + m (B p (dz p')) + err) :
    s.gap * m (B p p') =
      m (B (axial s.L p) p') + m (B p (axial s.L p')) + X * err := by
  rw [gap, mul_assoc, sub_mul, h]
  simp only [axial, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  ring

/-- Trade at a point, using the frozen outgoing equation to substitute
for axial derivative. -/
private lemma outgoing (B : Bilin Skt Skt Qpkt) (err : 𝓒)
    (hd : dz (B p p') s.l s.pt = B (dz p) p' s.l s.pt + B p (dz p') s.l s.pt)
    (ho : s.q * dz (B p p') s.l s.pt - cI * ω s.l * B p p' s.l s.pt = -err) :
    s.gap * B p p' s.l s.pt =
      B (axial s.L p) p' s.l s.pt + B p (axial s.L p') s.l s.pt +
      X * (err / s.q) := by
  refine s.trade B ((TrigonometricField.evL s.pt).comp (Pack.proj 𝓒 s.l)).toLinearMap _ ?_
  change (cI * s.ξ) * B p p' s.l s.pt =
    B (dz p) p' s.l s.pt + B p (dz p') s.l s.pt + err / s.q
  rw [ξ, map_div₀]
  have hq : (s.q : 𝓒) ≠ 0 := norm_ne_zero_iff.mp (by simp [s.qnorm])
  rw [← hd]
  field_simp
  linear_combination -ho

variable [Data]

private def pressure (p p' : Skt) := sProbe s.t s.l s.ξ (bil (p, 0) p')
private def source (p p' : Skt) := X * energy p p' s.l s.pt
private def turn (p p' : Skt) := spinKick p p' s.l s.pt

/-- Joint output budget, scaling energy with `X` for its contribution
when taking a scaled derivative of the kick. -/
private def cost (p p' : Skt) : ℝ :=
  max ‖s.pressure p p'‖ (max ‖s.source p p'‖ ‖s.turn p p'‖)

/-- Pressure measured by Fourier probe: derivative relation here by
integration by parts. -/
private lemma step_pressure [Moves] (hp : Pure p) (hp' : Pure p')
    (h : EdgePair p p') :
    s.gap * s.pressure p p' =
      s.pressure (axial s.L p) p' + s.pressure p (axial s.L p') := by
  rw [← add_zero (_ + _), ← mul_zero (X : 𝓒)]
  refine s.trade (bil.comp (ContinuousLinearMap.inl 𝓒 Skt Skt)) (sProbe ..) _ ?_
  rw [add_zero, ← map_add]
  change _ = sProbe _ _ _ (bil (dz p, 0) p' + bil (p, 0) (dz p'))
  rw [← h.bil_dz]
  have hm := Moves.bil_macro hp.field .zero (map_zero _) hp'.field
  exact (probe_dz s.ht _ _ (hm.kTest s.klabel s.ht)).symm

private lemma step_source (h : EdgePair p p') :
    s.gap * s.source p p' =
      s.source (axial s.L p) p' + s.source p (axial s.L p') := by
  have ho := s.outgoing energy 0 (h.energy_dz _ s.mem s.here)
    ((h.energy_out _ s.mem s.here short_edge).trans (neg_zero.symm))
  rw [zero_div, mul_zero, add_zero] at ho
  unfold source
  rw [mul_left_comm, ho, mul_add]

private lemma step_turn (h : EdgePair p p') :
    s.gap * s.turn p p' =
      s.turn (axial s.L p) p' + s.turn p (axial s.L p') + im s.l / s.q * s.source p p' := by
  unfold turn source
  rw [s.outgoing spinKick _ (h.spinKick_dz _ s.mem s.here)
    (h.spinKick_out _ s.mem s.here short_edge)]
  ring

/-- Thus we can trade a frequency gap factor against this output budget if
`R` also works when we spend an input envelope derivative. -/
private lemma step [Moves] [Tail] (hp : Pure p) (hp' : Pure p') {R : ℝ}
    (hc : s.cost p p' ≤ R)
    (hl : s.cost (axial s.L p) p' ≤ R)
    (hr : s.cost p (axial s.L p') ≤ R) :
    max 1 ‖s.gap‖ * s.cost p p' ≤ R := by
  have h := Tail.edge hp.field hp.kpart hp'.field hp'.kpart
  unfold cost at hc hl hr ⊢
  trop [hc, hl, hr, congrArg norm (s.step_pressure hp hp' h),
    congrArg norm (s.step_source h), congrArg norm (s.step_turn h), norm_im_le s.l, s.qnorm]

variable [Sizes]

omit [Data] [Sizes] in
/-- Only fundamental-fundamental interactions can contribute. -/
private lemma pair (hp : Pure p) (hp' : Pure p') (hM : 0 ≤ M)
    (ha : ∀ z z', ‖p s.L (s.t, z)‖ * ‖p' s.L (s.t, z')‖ ≤ M) : PairAt p p' s.t s.l M := by
  intro j k he z z'
  by_cases hj : p j = 0
  · simpa [hj]
  by_cases hk : p' k = 0
  · simpa [hk]
  obtain ⟨_, rfl, rfl⟩ := s.spin.high (hp.waves j hj) (hp'.waves k hk) s.high he
  exact ha z z'

private lemma initial (hp : Pure p) (hp' : Pure p')
    (ha : SAt p s.t s.L M) (ha' : SAt p' s.t s.L M) :
    s.cost p p' ≤ Real.exp 0.281 * M ^ 2 := by
  have h := s.pair hp hp' (sq_nonneg M) (fun z z' => by trop [ha z, ha' z'])
  have hb := Sizes.bil_at (p := p) (p' := p') (i := s.l) (M := M ^ 2)
    (w := .narrow) .zero (map_zero _) s.ht
    (fun j k he z z' => by simpa using h j k he z z')
  unfold cost pressure source turn pt
  trop [sProbe_bound s.ht hb s.ξ, Sizes.energy_at s.ht h edge _ s.hy _ s.hq,
    Sizes.spinKick_at s.ht h edge _ s.hy _ s.hq, ha edge]

private lemma induction_bound [Moves] [Tail]
    (h : Decays s.toStation p N M) (h' : Decays s.toStation p' N M) :
    s.cost p p' ≤ Real.exp 0.281 * M ^ 2 / max 1 ‖s.gap‖ ^ N := by
  induction N generalizing p p' with
  | zero =>
    rw [pow_zero, div_one]
    exact s.initial h.toPure h'.toPure h.base h'.base
  | succ N ih =>
    rw [pow_succ _ N, ← div_div, le_div_iff₀' (by positivity)]
    exact s.step h.toPure h'.toPure
      (ih h.shrink h'.shrink) (ih h.axial h'.shrink) (ih h.shrink h'.axial)

/-- Grating doesn't contribute to the quadratic here. -/
private lemma pressure_quad (hp : Pure p) (hb : Pure b) (hz : b s.L = 0) :
    sProbe s.t s.l s.ξ (quad p b) = s.pressure p p := by
  have h := s.pair hb hp (le_refl 0) (by simp [hz])
  have e := sProbe_bound s.ht (Sizes.bil_at (p := 0) (p' := p) (i := s.l) (M := 0)
    hb.field hb.kpart s.ht (fun j k he z z' => by
      simp only [Pack.zero_apply, TrigonometricField.zero_apply, norm_zero]
      trop [h j k he z z'])) s.ξ
  simp only [mul_zero, norm_le_zero_iff] at e
  rw [quad, show (p, b) = (p, 0) + (0, b) by simp, map_add, add_apply, map_add,
    e, add_zero, pressure]

/-- Spectral decay passed to the quadratic interaction on any higher
harmonic. The same envelope weight as on the primary applies. -/
theorem high_decay [Moves] [Tail]
    (h : Decays s.toStation p N M) (hb : Pure b) (hz : b s.L = 0) :
    max ‖sProbe s.t s.l s.ξ (quad p b)‖ ‖spinKick p p s.l s.pt‖ ≤
      Real.exp 0.281 * M ^ 2 / (max 1 ‖X * s.u‖) ^ N := by
  rw [s.pressure_quad h.toPure hb hz]
  have le : max ‖s.pressure p p‖ ‖s.turn p p‖ ≤ s.cost p p :=
    max_le_max_left _ (le_max_right ..)
  refine (le.trans (s.induction_bound h h)).trans ?_
  gcongr
  exact s.gap_ge

end Site

end Harmonic

/-!
## Spin signal at the core section

Here we put together:

* The spectral shape of the predicted signal (`signal_clear`).
* Identification from the pressure and mismatch
  (`Fit.shifted_signal` etc.) and from the kinetic energy
  (via the mixed interaction estimate).
* The torque identity and decay of higher harmonics.

The theorem is `Sound` at the core section, for spin under
`Played` hypotheses.
-/

section

open Label Frozen Packet ResonanceTuning

variable [Capacity]

namespace Station

variable (x : Station)

private abbrev atEdge (s : Qpkt) (l : Label) (y : 𝓡) := dechirp s l x.t edge y x.q

private lemma resonating :
    ‖x.q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖ := by
  have hn : ‖k x.L * x.q - ω x.L‖ ≤ 1 := le_of_lt x.near
  exact (Width.closeK (w := .narrow) x.label (hn.trans (by trop))).trans (by trop)

variable [Dispersion.Data]

private abbrev limit := dechirpError * x.level

private lemma hush_limit [Dispersion.Law] :
    Real.exp (2 * Ex.b) * hush x.t ≤ x.limit := by
  unfold limit level size
  trop [Dispersion.Law.decay_le x.wing.zone, decay_pos x.u]

end Station

variable [Data] [Binding.Data]

/-- The inputs of our core computation: pressure/grating data
including mismatch bound, plus torque approximation. -/
structure Played (p b pa : Skt) (s : Qpkt) : Prop extends Fit p b pa where
  torque {t : 𝓡} (ht : t ∈ timeTile.dom) (l) (hl : charge l ≠ 0)
    {y : 𝓡} (hy : y ∈ yBand.dom) {q : 𝓡} (hq : q ∈ qBand.dom)
    (hr : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) :
    ‖(s - twist p pa) l (((t, edge), y), q)‖ ≤ hush t

variable [Dispersion.Data] [Dispersion.Law]

lemma Fit.decays [Coupling.Theory] [Dispersion.Exact] [Binding.Frequency] [Binding.Law]
    {p b pa} (hf : Fit p b pa) (x : Station) :
    Harmonic.Decays x pa Dispersion.n (‖amp x.t‖ * ‖X‖) := by
  refine ⟨hf.active, fun ξ' hξ => ?_⟩
  have h := hf.pressure_bound x.ht x.spin (u := ξ' - k x.L) hξ
  rw [add_sub_cancel, size, le_div_iff₀' (decay_pos _)] at h
  rw [sProbe_apply, ← hf.exact x.spin.resonant]
  exact h

namespace Played

variable {p b pa : Skt} {s : Qpkt} {y : 𝓡}
variable (hp : Played p b pa s) (x : Station)
include hp

private lemma dechirp_error {l} (hl : charge l ≠ 0) (hy : y ∈ yBand.dom) :
    ‖x.atEdge s l y - x.atEdge (twist p pa) l y‖ ≤ x.limit := by
  unfold Station.atEdge dechirp Frozen.dechirp
  rw [← mul_sub, norm_mul, norm_wave, one_mul]
  exact (hp.torque x.ht l hl hy x.hq x.resonating).trans
    (by trop [x.hush_limit])

variable [Coupling.Theory] [Moves] [Dispersion.Exact]

/-- Higher harmonics: the dispersion has unit size, and the
self-interaction inherits the necessary spectral decay. -/
private lemma high [Binding.Law] [Binding.Frequency] [Sizes] [Tail]
    (v : Harmonic.Site) : ‖v.atEdge s v.l v.y‖ ≤ v.limit := by
  have hc : 2 ≤ charge v.l := by simpa [Harmonic.Site.l, v.charge] using v.high
  have hz : charge v.l ≠ 0 := by omega
  have ha : ¬trios.Active v.l := by
    intro h
    have := abs_le.mp h.charge_le
    omega
  have hb : ‖v.ξ - k v.l‖ ≤ ‖rho‖ := by
    simp only [Harmonic.Site.ξ, Harmonic.Site.l, map_zsmul, zsmul_eq_mul,
      mul_div_assoc, ← mul_sub]
    trop [show ‖ω v.L / v.q - k v.L‖ ≤ ‖rho‖ from v.wing.zone]
  have he : max ‖sProbe v.t v.l v.ξ (quad pa b)‖ ‖spinKick pa pa v.l v.pt‖ ≤ v.limit := by
    refine (v.high_decay (hp.toFit.decays _) hp.grating
      (hp.dark v.spin.resonant.selected)).trans ?_
    unfold Station.limit Station.level size
    rw [← Dispersion.decay]
    unfold amp As
    trop [decay_pos v.u, Time.alphaStep_norm v.t]
  have hx := Dispersion.Exact.record hp.field hp.kpart v.klabel v.ht
    (Dispersion.band_k.mpr (Dispersion.zone_margin hb))
  have hh : ‖sProbe v.t v.l v.ξ p‖ ≤ v.limit := by
    have hd := (Dispersion.Law.bounds v.klabel).narrow hb (fun h => ha h.pureWave.active)
    have hm := hp.mismatch v.ht v.l hz (hp.grating.off v.l ha)
    have hm' := (sProbe_bound v.ht hm v.ξ).trans v.hush_limit
    rw [map_add, hx.disp] at hm'
    trop [he, hm', hd]
  have htw : ‖v.atEdge (twist p pa) v.l v.y‖ ≤ v.limit := by
    rw [Station.atEdge, twist, dechirp_add, dechirp_turn_lift (Moves.level_macro hp.field)
      (Moves.level_kp hp.kpart) _ v.ht v.hy v.hq, dechirp, Frozen.dechirp]
    trop [he, hh, hx.level v.hy, norm_im_le v.l, v.qnorm]
  trop [htw, hp.dechirp_error v.toStation hz v.hy]

variable [Model] [KPop] [GratingSpectrum] [Formula]

private lemma residue_probe (ξ : 𝓡) (hy : y ∈ yBand.dom) :
    ‖probe x.t x.L ξ (residue pa x.i 0 x.q)‖ ≤ tolerance * x.level ∧
    ‖probe x.t x.L ξ (residue pa x.i y x.q) -
      probe x.t x.L ξ (residue pa x.i 0 x.q)‖ ≤ x.limit := by
  have h z (hz : z ∈ Set.uIcc upstream edge) :
      ‖residue pa x.i 0 x.q (x.t, z)‖ ≤ faint x.t ∧
      ‖residue pa x.i y x.q (x.t, z) - residue pa x.i 0 x.q (x.t, z)‖ ≤ ‖bend‖ * faint x.t := by
    rcases left_or_core hz with hz | hz
    · have h' {r} := interaction_energy hp.toFit.toWave x.ht hz x.hq (le_of_lt x.near) (y := r)
      exact ⟨(h' zero_mem_yBand).1, (h' hy).2⟩
    have hz' : ‖B‖ / ‖K‖ < ‖z‖ := by trop [hz.2]
    have ha := hp.active.field
    have e (r) (hr : r ∈ yBand.dom) : residue pa x.i r x.q (x.t, z) = 0 := by
      have hc : cue pa x.i x.L (x.t, z) = 0 :=
        ((cue_macro ha x.i).kTest x.label x.ht).short hz'
      have hd : color pa x.i x.L (x.t, z) = 0 :=
        ((color_macro ha x.i).kTest x.label x.ht).short hz'
      have hx : (((x.t, z), r), x.q) ∈ qSlab.dom := ⟨⟨⟨x.ht, trivial⟩, hr⟩, x.hq⟩
      simp [residue, slabAt_apply _ _ hr x.hq x.ht, hp.toFit.left_energy x.L _ hx hz.1 hz.2, hc, hd]
    rw [e 0 zero_mem_yBand, e y hy, sub_zero, norm_zero]
    unfold faint
    constructor <;> positivity
  have hf : Real.exp (2 * Ex.b) * faint x.t ≤ tolerance * x.level := by
    unfold Station.level size
    trop [decay_pos x.u, Dispersion.Law.decay_le x.wing.zone]
  constructor
  · refine (probe_bound x.ht x.L ξ ?_).trans hf
    intro z hz
    exact (h z hz).1
  · rw [← map_sub]
    refine (probe_bound x.ht x.L ξ (M := ‖bend‖ * faint x.t) ?_).trans
      (by trop [hf, size_nonneg x.t x.u])
    intro z hz
    exact (h z hz).2

variable [Binding.Law] [Binding.Frequency]

/-- Finer identification of the fundamental. Put depth-independent
errors into a constant; depth variation is identified much more accurately. -/
private lemma shape :
    let Z := prediction pa x.i x.t x.u
    let V := (signal pa).kick x.i x.t x.u
    ∃ c : 𝓒, ‖c - x.gain * Z‖ ≤ tolerance * x.level ∧
    ∀ y ∈ yBand.dom, ‖x.atEdge s x.L y - c - x.gain * (bend * y * V)‖ ≤ x.limit := by
  intro Z V
  let ξ := k x.L + x.u
  let p₀ := sProbe x.t x.L ξ (shifted p pa x.i)
  let R y := probe x.t x.L ξ (residue pa x.i y x.q)
  refine ⟨x.gain * (p₀ + R 0), ?_, ?_⟩
  · rw [← mul_sub, add_sub_right_comm]
    trop [x.gain_norm, hp.toFit.shifted_signal x.ht x.spin x.wing.zone,
      (hp.residue_probe x ξ zero_mem_yBand).1, x.floor]
  intro y hy
  -- Elastic effect of full moment.
  let g := yProbe x.t x.L ξ y (Elastic.pad (shell p pa)) - bend * y * absFreq x.L * Z
  have hg : ‖g‖ ≤ ‖bend‖ * (tolerance * x.level) := by
    refine probe_pad hp.toFit.shell_macro x.label x.ht
      (Dispersion.band_k_add.mpr (Dispersion.zone_margin x.wing.zone))
      (fun _ => hp.toFit.shell_signal x.ht x.spin x.wing.zone) ?_ hy
    trop [prediction_bound hp.toFit.toWave x.ht x.spin x.wing.zone, x.floor]
  have e : x.atEdge (twist p pa) x.L y =
      x.gain * (p₀ + g + R y + bend * y * V) := by
    have hz : ω x.L / x.q = ξ := (add_sub_cancel ..).symm
    rw [Station.atEdge, hp.toFit.dechirp_twist x.L x.ht hy x.hq hz]
    simp only [R, residue, g, p₀, shifted, V, signal, map_sub, map_smul, map_add, smul_eq_mul]
    simp only [primaryProbe, sProbe_apply]
    ring
  rw [show x.atEdge s x.L y - x.gain * (p₀ + R 0) - x.gain * (bend * y * V) =
    (x.atEdge s x.L y - x.atEdge (twist p pa) x.L y) + x.gain * (g + (R y - R 0))
    by rw [e]; ring]
  trop [x.floor, x.gain_norm, hg, (hp.residue_probe x ξ hy).2,
    hp.dechirp_error x (l := x.L) (by rw [x.charge]; decide) hy]

/-- Signal at the cut. -/
theorem sound [Sizes] [Tail] : Sound (signal pa) s := by
  intro x
  obtain ⟨c, hc, he⟩ := hp.shape x
  have clear := signal_clear hp.toFit.toWave x.ht x.spin x.wing
  refine ⟨clear, fun y hy => ?_, fun y hy => ?_, fun n hn y hy => hp.high ⟨x, n, hn, y, hy⟩⟩
  · change ‖_ - x.gain * prediction _ _ _ _‖ ≤ _
    rw [← sub_add_sub_cancel _ c]
    trop [hc, he y hy, clear.kick, x.gain_norm, yBand.norm_le hy]
  · rw [← sub_sub_sub_cancel_right (_ : 𝓒) (dechirp s _ _ _ 0 _) c, sub_right_comm]
    have h := he 0 zero_mem_yBand
    rw [map_zero, mul_zero, zero_mul, mul_zero, sub_zero] at h
    trop [he y hy, h]

end Played

end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
