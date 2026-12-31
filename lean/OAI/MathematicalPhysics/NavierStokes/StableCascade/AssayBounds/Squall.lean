module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Bills
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paying for k

In the k-column the pane seen by Main decomposes **exactly**, using
GX offset subtraction. In particular the dilation change vanishes at
late times (would otherwise taint the residual). In narrow aperture
the field is the resized sum of

* faded-in field h from registration, on the right overlap and through
  the tail (`apron`);
* amplified late cancellation field (spray);
* amplified early cancellation field (foam);
* dark piece: a faded-out portion of y on the left overlap, plus
  amplified dark error.

The wide entry of course contains only h on its active range.

We treat both ordinary and weighted columns. For the ordinary column,
the first charge carries the compensating primitive; the spray
charge uses the compact-primitives profile supplied by smoothing.
For the weighted column we estimate only through the test,
so both of these terms just need Wash, while even the *amplified*
dark charge can still use Ash.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.AssayBounds

section
variable {K V : Type} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

private lemma split_fee (L : V →L[K] V) (a b : K) (x y z c d e f : V)
    (h : a • L z + c = b • L (d + e + f)) :
    L (x + y + a • z) + c = L (x + b • (e + f)) + L (y + b • d) := by
  rw [map_add, map_smul, add_assoc, h, ← map_smul, ← map_add, ← map_add,
    add_assoc d, smul_add, add_comm (b • d), add_add_add_comm]

end

open Analysis.AsymptoticField RegularStages Ball FrameRegistration Tests Set
open PressureLaw (cost peak)
open scoped FastCol DelayedFeedback.FastGL

variable [Scale] [pr : Params]

section Construction
wvariable Registry

/-- Dark narrow term. Written pre-resize. -/
def dark (k d : Fields) :=
  hem (Registry.y k) + boostK • d

lemma dark_apply (k d t) :
    dark k d t =
      (if t ∈ Ico 0.13 cut then (1 - φ t) • Registry.y k t else 0)
      + boostK • d t := by
  rw [dark, MCad.add_apply, fade_apply, MCad.smul_apply]

abbrev shadowEnd : Tm := 0.1465

section
wvariable Cuts Instrument

lemma dark_off {g k d e l} (p : Pass g k d e l) :
    EqOn (dark k d) 0 (Ico 0.13 shadowEnd)ᶜ := by
  intro t ht
  have dv : d t = 0 := by
    by_cases h : t ∈ I
    · have lo : 0.13 ≤ t := le_trans (by unfold left; norm_num) h.1
      apply p.dark_off
      exact lt_of_lt_of_le (by unfold darkEnd shadowEnd; norm_num)
        (not_lt.mp fun b => ht ⟨lo, b⟩)
    · exact p.dark.off t h
  have a : t ∉ Ico 0.13 cut :=
    fun h => ht ⟨h.1, h.2.trans (by unfold cut shadowEnd; norm_num)⟩
  rw [dark_apply, ite_eq_right a, dv, smul_zero, add_zero, Pi.zero_apply]

end

wvariable Beacon

/-- Whole regular field on wide channel. -/
def gale (k e a : Fields) :=
  apron (Registry.h k) + boostK • (e + a)

lemma gale_apply (k e a t) :
    gale k e a t = apron (Registry.h k) t + boostK • (e t + a t) := by
  rw [gale, MCad.add_apply, MCad.smul_apply, MCad.add_apply]

abbrev dusk (k d : Fields) := resizeH (dark k d)
abbrev pre (k : Fields) := -2 * (Beacon.beat k).sigma

wvariable Width.Poly

/-- Probe carrying a k bill. -/
public structure Storm (c : Row) : Prop where
  x : c.x = 0
  u : c.u = 0
  j : c.j = 0
  d : c.d = 0

wvariable Score Insertion Tests.Offer

section Factor

variable {g : Tm → ℝ} {c : Row} (s : Storm c)
  {d e a : Fields} (p : Pass g c.k d e a)

include s p

/-- Allocate the airing field + the two cancellation fields to wide,
and only the dark field to narrow. -/
lemma feed_k {f} (look : ∀ t, lookFeed f t = pane c t) :
    f = wide (gale c.k e a) + narrow (dusk c.k d) (pre c.k) := by
  have scalar : (Beacon.beat c.k).sigma + c.offset.1 = 0 := by
    rw [Case.scalar, s.x, map_zero]
    rfl
  have patch : Registry.y c.k - c.offset.1 • Registry.specimen = Registry.h c.k := by
    rw [eq_neg_of_add_eq_zero_right scalar, neg_smul, sub_neg_eq_add]
    rfl
  rw [feed_split (a := gale c.k e a) (b := dusk c.k d) look s.d s.j, scalar, dilation_zero]
  rw [patch]
  constructor
  · intro t
    rw [dusk, resizeH_apply, dark, MCad.add_apply, MCad.smul_apply, gale_apply]
    apply split_fee
    rw [Case.offset, s.x, zero_sub, map_neg, Prod.snd_neg, MCad.neg_apply]
    exact p.eq t
  · intro t ht
    have i : t ∉ I := fun j => j.2.not_ge ht
    rw [gale_apply, p.early.off t i, p.late.off t i, add_zero, smul_zero, add_zero]

end Factor

wvariable Sea Anchor
variable {T : Response} {m : (ControllerOperation.Meter Width.panel).X} {c : Row}
  {v : (CascadeTransport.Direct .pass).X} {f : Feed.X} {B b' : PortObservation.Tape}

/-- Exact factorization at the fee-bearing probes. -/
lemma Slip.storm {g d e a}
    (r : Slip T m c v f B b') (s : Storm c)
    (p : Pass g c.k d e a) :
    B = drift T (wide (apron (Registry.h c.k))) +
      (boostK • (drift T (wide e) + drift T (wide a))
       + T (v, narrow (dusk c.k d) (pre c.k), 0)) := by
  rw [← r.out, s.u, map_zero, feed_k s p r.look, drift_out, gale,
    wide_add, drift_add, add_assoc, wide_smul, drift_smul, wide_add, drift_add]

end Construction

/-! ## Ordinary column -/

lemma Debt.apron [PortObservation.Reads] {Y k z} (h : Debt Y (apron k) z) : Debt Y k z := by
  have e : PortObservation.down (AssayBounds.apron k) = PortObservation.down k := MCad.ext fun t => by
    by_cases ht : t ∈ PortObservation.cavity
    · have i : t ∉ I := fun i => (I_epoch i).2.not_ge ht.1
      rw [PortObservation.Reads.down_at _ ht, PortObservation.Reads.down_at _ ht,
        fade_apply, ite_eq_left ⟨le_trans (by unfold cut; norm_num) ht.1, ht.2⟩,
        φ_off i, sub_zero, one_smul]
    · rw [PortObservation.Reads.down_zero _ ht, PortObservation.Reads.down_zero _ ht]
  rwa [Debt, e] at h

section
wvariable Registry.Law Width.Poly HarmonicTransfer.FarApart
variable [HarmCol]

lemma wing {c : Row} (h : Column purse c .K) : Wing (apron (Registry.h c.k)) where
  off := apron_off _
  bound t := by
    rw [fade_apply]
    split
    case isTrue ht =>
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (taper_norm t)).trans
        (h.pinned (field_stamp ⟨cut_in.1.trans ht.1, ht.2⟩)).2
    case isFalse =>
      rw [norm_zero]
      exact zero_le_one.trans (kHeight_one _)
  anchor t ht := by
    rw [fade_apply]
    split
    · unfold evalWide HarmonicTransfer.Slot.regField
      have eq := Registry.Law.h_anchor c.k t ht
      unfold evalWide HarmonicTransfer.Slot.regField at eq
      rw [VJet.ceval_smul, eq, smul_zero]
    · exact VJet.ceval_zero _ _

end

section Ash

/- Exact amplitude variant of Ash for weighted assays. -/
wvariable HarmonicTransfer.FarApart Registry Beacon Cuts Instrument
variable [HarmColShift]

/-- Also qualify on amplifying by z, of cost equal to g on the early plateau. -/
lemma ash_amp {g k d e l} (z : 𝓡) (p : Pass g k d e l)
    (amp : ∀ t < shadowEnd, g t = ‖z‖)
    (hy : ∀ t ∈ Ico 0.13 cut, g t * ‖Registry.y k t‖ ≤ PressureLaw.cost 691)
    (hs : ‖z‖ * ‖(Beacon.beat k).sigma‖ ≤ PressureLaw.cost 691) :
    Ash (z • dusk k d) (z * pre k) where
  off _ ht := by
    rw [MCad.smul_apply, dusk, resizeH_apply, dark_off p ht,
      Pi.zero_apply, map_zero, smul_zero]
  norm := MCad.norm_le fun t => by
    rw [MCad.smul_apply, dusk, resizeH_apply, norm_smul]
    apply (mul_le_mul_of_nonneg_left (norm_resize_apply_le _) (norm_nonneg _)).trans
    by_cases ht : t ∈ Ico 0.13 shadowEnd
    · rw [dark_apply]
      have dt := p.dark.small t
      rw [amp t ht.2] at dt
      split
      · have y := hy t ‹_›
        rw [amp t ht.2] at y
        trop [dt, y, taper_norm t, kHeight_le t]
      · trop [dt, kHeight_le t]
    · rw [dark_off p ht, Pi.zero_apply, norm_zero, mul_zero]; exact (Real.exp_pos _).le
  visc := by unfold pre; trop [hs]

wvariable Registry.Law Beacon.Price Width.Poly Cuts Instrument

lemma ash_dim {c : Row} (h : Column purse c .K)
    {d e l} (p : Pass 1 c.k d e l) :
    Ash (dusk c.k d) (pre c.k) := by
  rw [← one_smul 𝓡 (dusk _ _), ← one_mul (pre _)]
  refine ash_amp 1 p (fun _ _ => norm_one.symm) (fun t ht => ?_) ?_
  · rw [Pi.one_apply, one_mul]
    have stamp := field_stamp ⟨ht.1, ht.2.trans_le cut_in.2⟩
    exact (h.pinned stamp).1.trans ((kHeight_le t).trans (by trop []))
  · rw [norm_one, one_mul]
    exact sigma_cost h

end Ash

section Ordinary

wvariable HarmonicTransfer.FarApart Deck Registry.Law
  Beacon.Price Insertion Tests.Offer Width.Poly Sea
  PortObservation.Reads PortObservation.Sharp
variable [HarmCol] [HarmColShift]

public lemma Slip.pay_k {T m c v f B b'} (r : Slip T m c v f B b')
    (h : Column purse c .K) :
    Take (fare .K) B ∧ Debt B (Registry.h c.k) collected.inner := by
  obtain ⟨d, e, l, p⟩ := ordinary_pass h
  have s : Storm c :=
    ⟨h.x0 (by simp), h.u0 (by simp), h.j0 (by simp), h.d0 (by simp)⟩
  rw [r.storm s p]

  obtain ⟨_, spray⟩ := Deck.spray p.late_witness (holds_plain p.late)

  -- Everything except Air pays standard Take; add these bills first.
  have rear :=
    ((r.wet.foam p.foam_witness).add (r.wet.spray spray)).collect_smul.add
      (r.wet.ash (r.parcel h) (ash_dim h p)).1.collect

  obtain ⟨_, air⟩ := Deck.air (wing h)
  obtain ⟨front, ahead⟩ := r.wet.air air
  refine ⟨?_, (ahead.actual air.ticket).apron.add_take rear⟩
  change Take {collected with inner := Ball.gain} _
  apply Take.add
  · apply front.mono <;> trop []
  · exact rear.mono le_rfl (by trop []) le_rfl le_rfl

end Ordinary

/-! ## Weighted column -/

section

wvariable Weight.OK
/-- Initial dark amplitude. -/
abbrev flash := cpowN (Expo.visc + 6 * Expo.memSpec)

lemma flash_eq {t} (ht : t < shadowEnd) : G t = ‖flash‖ :=
  (Weight.OK.spec (ht.trans (by unfold shadowEnd; norm_num))).trans (norm_cpowN _).symm

lemma flash_top {t} (ht : t ∈ I) : G t ≤ ‖flash‖ :=
  (Weight.OK.anti ht.1).trans_eq (flash_eq (by unfold left shadowEnd; norm_num))

wvariable HarmonicTransfer.FarApart
wvariable Registry.Law

lemma ash_G [Beacon.Price] [HarmColShift] [Width] [Instrument] {k} (h : Ball.Sun k)
    {d e l} (p : Pass G k d e l) :
    Ash (flash • dusk k d) (flash * pre k) := by
  refine ash_amp _ p (fun _ => flash_eq) (fun t ht => ?_) ?_
  · rcases lt_or_ge t left with a | a
    · rw [(zeros h.1 a (le_trans (by norm_num) ht.1)).1, norm_zero, mul_zero]
      exact (Real.exp_pos _).le
    · exact (h.pinnedG ⟨a, ht.2.trans_le cut_right⟩).trans
        (by trop [kHeight_le t])

  · rw [beat_quiet h.1]
    change _ * ‖(0 : 𝓡)‖ ≤ _
    rw [norm_zero, mul_zero]
    exact (Real.exp_pos _).le

wvariable Cuts.OK

lemma apron_swell {k} (h : Ball.Sun k) :
    Swell (boostK⁻¹ • apron (Registry.h k)) where
  off t ht := by
    have time := tv_fall.le
    have : t ∉ Ico fall Age.last :=
      fun j => ht ⟨time.trans j.1, j.2⟩
    rw [MCad.smul_apply, apron_off _ this, Pi.zero_apply, smul_zero]
  bound t ht := by
    rw [MCad.smul_apply, fade_apply]
    split
    · trop [taper_norm t, kHeight_one t, h.2 t ht, (h.pin ht).h, G_pos t]
    · rw [smul_zero, norm_zero, mul_zero]
      exact zero_le_one.trans (kHeight_one _)
end

section Spray

wvariable Cuts.OK Weight Instrument Registry

lemma late_swell {k d e a} (p : Pass G k d e a) :
    Swell a where
  off t ht := by
    have i : t ∉ Icc lateStart lateEnd := by
      intro h
      have lo : tb ≤ lateStart := by unfold lateStart; linarith [margin_pos]
      have hi : lateEnd < (1 : Tm) := by unfold lateEnd; linarith [margin_pos]
      exact ht ⟨tv_lt_tb.le.trans (lo.trans h.1),
        h.2.trans_lt (hi.trans Age.good.one_lt_last)⟩
    exact p.late_witness.support i
  bound t _ := p.late.small t
end Spray

lemma narrow_smul (z) (a) (ρ) : narrow (z • a) (z * ρ) = z • narrow a ρ := by
  unfold narrow
  refine Prod.ext (Prod.ext rfl (smul_zero z).symm)
    (Prod.ext (Prod.ext (smul_zero z).symm (Prod.ext rfl (smul_zero z).symm))
     (smul_zero z).symm)

wvariable Weight HarmonicTransfer.FarApart

lemma Glow.award {Y} (h : Glow G Y posted.outer) :
    Glow G (boostK • Y) collected.outer :=
  (h.smul _).mono (by trop [])

wvariable Sea Instrument Anchor Weight.OK

lemma glow_amp {a ρ T m} (mo : Moored T m)
    (h : Ash (flash • a) (flash * ρ)) :
    Glow G (T (0, narrow a ρ, 0)) collected.outer := by
  intro t ht
  have take := (mo.ash (v := 0) (by trop []) h).2 t ht
  change _ * ‖(PortObservation.outside (drift T (narrow _ _))) t‖ ≤ _ at take
  rw [narrow_smul, drift_smul, Pi.one_apply, one_mul, map_smul, MCad.smul_apply, norm_smul] at take
  exact (mul_le_mul_of_nonneg_right (flash_top ht) (norm_nonneg _)).trans (take.trans (by trop []))

wvariable Deck Registry.Law Beacon.Price Insertion Tests.Offer Width.Poly Cuts.OK
variable [HarmColShift]

public lemma Slip.glow_k {T m c v f B b'} (r : Slip T m c v f B b')
    (s : Storm c) (h : Ball.Sun c.k) (hb : c.b = 0) :
    Glow G B collected.outer := by
  obtain ⟨d, e, l, p⟩ := weighted_pass h
  rw [r.storm s p, r.hush h.1 hb]

  -- Prices for the four terms in order.
  have ga := r.wet.wash (Deck.wash (apron_swell h))
  have ge := r.wet.foam_glow p.foam_witness
  have gs := r.wet.wash (Deck.wash (late_swell p))
  have gd := glow_amp r.wet (ash_G h p)
  have pos t := (G_pos t).le

  refine Glow.add ?_ ((ge.add gs pos).award.add gd pos) pos
  have ga := ga.award
  rwa [wide_smul, drift_smul, smul_inv_smul₀ boost_ne] at ga

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
