module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.BoardingSupplies
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Spectrum
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# The dial actuator

Paper III `RM.s2`, actuator launch `eq:RM2`, used in `RF.s2` (`m_e`).
We already work with the potential amplitude (`SeedResponse` uses `.plus.m`)
in final-wavelength units, rather than doing the curl-to-potential
conversion here.

* `mix` before wavelength: seed scale × drive × carrier. Equivalently,
  plus ray launch with actuator coefficient drive/2, scaled by gain
  and seed, exciting the probe harmonic and its conjugate. Like in
  the paper, despite gain the carrier has cheap cost (input `Spinning`).
  `tiny` checks the cancellation budget (with `Spinning.limit` this
  reduces to ordinary price arithmetic; we use the relatively generous
  cap `exp(B850 - B900/2)` in Col throughout `FinalInsertion.Pulse`).
* Then scale by wavelength and extend by zero to get `knob`. Keep
  track both for Echo (`fires`) and K (`voice`, `sponsor`); the drive is
  independent of both final-slot angles, so the tape/conjugation formula
  is literal.
* We extend even with unestimated inputs (where drive needn't be
  supported on the live aperture) to track near-internality and
  linearity. The extension uses compactness of the carrier in labels.
  For actual plays we do have live support; `quiet` translates this to
  the deck lanes. `symbol` retains even vertical cheap rates (`RR.v`
  slow actuator).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol
open FinalInsertion NonlinearStack LocalProgram Relay
open Modes

namespace Turntable

variable [Scale] [p : Params]

open Antenna (drive)
variable [FinalInsertion.Room] [Stage] [Gates] [Antenna] [Broadcast]
variable {β : Ports.Line} {d : ℝ}

/-! ## Forming a voice -/

section mixing

/-- Spark before wavelength. -/
def mix (β : Ports.Line) (z : Position) :=
  SeedResponse.scale * drive β z * carrier z

section nice

lemma compact [Spinning] : (flag false).Seal (mix β) := by
  intro z hz off
  rw [mix, Spinning.compact z hz off, mul_zero]

variable [Loud] [Spinning] (h : Play β d)
include h

lemma nice : (flag false).Nice (mix β) where
  reg := ((.const _ : RegularOn _ _).mul (Loud.drive h).nice.reg).mul Spinning.nice.reg
  loops k z hz := by simp only [mix, (Loud.drive h).nice.loops k _ hz, Spinning.nice.loops k _ hz]
  jet := by
    obtain ⟨_, h₁⟩ := (Loud.drive h).nice.jet
    obtain ⟨_, h₂⟩ := Spinning.nice.jet
    exact ⟨_, fun _ hz => ((JetBound.const _).mul (h₁ _ hz)).mul (h₂ _ hz)⟩

variable [Marker] [Recipe] [Keeper]

lemma gated : (flag false).Gated (mix β) := by
  intro z hz i a hgate
  simp only [mix, (Loud.drive h).gated z hz i a hgate]
  by_cases hi : i = 16
  · subst i
    by_cases hv : drive β z = 0
    · simp only [hv, mul_zero, zero_mul]
    rw [Keeper.probe z hz ((Loud.drive h).live z hz hv) a hgate, add_zero]
  rw [Spinning.gate z hz i a hi hgate]

end nice

/-! Along the probe -/

variable [Loud] (h : Play β d)
include h

omit [Broadcast] in
lemma unset_drive {z : Position} (hz : z ∈ (flag false).S) :
    drive β (filmSeat.base z) = drive β z := by
  exact (Loud.drive h).early z.1 hz.1 _ _ (place_early z 0 0)

omit [Broadcast] in
lemma shift_drive {z : Position} (hz : z ∈ (flag false).S) (ξ : 𝓡) :
    drive β (z.1, z.2 + Pi.single 18 ξ) = drive β z := by
  refine (Loud.drive h).early z.1 hz.1 (z.2 + Pi.single 18 ξ) z.2 fun k hk => ?_
  have h18 : k ≠ 18 := by rintro rfl; exact (lt_irrefl _ hk)
  simp [h18]

lemma monochrome [Spinning] {z : Position} (hz : z ∈ (flag false).S) :
    Asymptotic.Monochrome 1 (FinalInsertion.vary (mix β) z) := by
  obtain ⟨a, ha⟩ := Spinning.mono z hz
  refine ⟨(SeedResponse.scale * drive β z) • a, fun ξ => ?_⟩
  rw [map_smul, smul_eq_mul, ← ha, FinalInsertion.vary, mix, shift_drive h hz]
  rfl

lemma fires (z : Position) : FinalInsertion.spark (mix β) z = Master.ell 16 * (tape β).spark z := by
  let u := (flag false).S.indicator (drive β) (filmSeat.base z)
  have ht : (tape β).spark z = SeedResponse.scale * u * carrier z := by
    let m := (Broadcast.duo (filmSeat.base z)).plus.m (z.2 17)
    change SeedResponse.scale * harmonic 1 (z.2 18) ((ShearAmplifier.gain * (u * 2⁻¹) : 𝓡) * m) = _
    have e : ShearAmplifier.gain * (u * 2⁻¹) = u *
      (ShearAmplifier.gain / 2) := by rw [mul_left_comm, div_eq_mul_inv]
    rw [← Algebra.smul_def, e, mul_smul, map_smul, smul_eq_mul, ← mul_assoc]
    rfl
  rw [ht, FinalInsertion.spark]
  dsimp only [u]
  by_cases hz : z ∈ (flag false).S
  · rw [indicator_of_mem hz,
      indicator_of_mem (show filmSeat.base z ∈ (flag false).S from ⟨hz.1, trivial⟩),
      unset_drive h hz]
    rfl
  · rw [indicator_of_notMem hz,
      indicator_of_notMem (show filmSeat.base z ∉ (flag false).S from fun hm => hz ⟨hm.1, trivial⟩),
      mul_zero, zero_mul, mul_zero]

/-! Voice; mean-zero in the two-angle slot via probe spectrum. -/

variable [Spinning]
open SymbolAlgebra
variable (fits : (flag false).Fits Room.world)
include fits

lemma avg_zero : A.avg 18 (Room.world.printZ (mix β)) = 0 := by
  refine fits.world.ext fun p hp => ?_
  rw [fits.world.avg _ _ hp]
  trans intervalIntegral 0 1 (FinalInsertion.vary (mix β) p.2)
  · congr 1
    funext t
    have hx : p + t • ea 18 ∈ Room.world.S := by simpa [ea] using hp
    rw [fits.printZ (nice h) hx]
    rcases p with ⟨_, _, _⟩
    simp [FinalInsertion.vary, ea, ← Pi.single_smul]
  obtain ⟨a, ha⟩ := monochrome h (fits.mem hp)
  rw [funext ha]
  exact intervalIntegral_harmonic_zero (natCast_mem _ _) (by simp) _

lemma voice [Marker] [Recipe] [Keeper] : (flag false).Voice 16 (mix β) where
  toNice := nice h
  compact := compact
  gated := gated h
  early x _ θ η he := by
    rw [show θ = η from funext fun k => he k ((flag false).slot k).isLt]
  mean := by
    refine (fits.mean 1 (nice h)).mp ?_
    let s := (flag false).score Room.world 1
    let y := Room.world.printZ (mix β)
    change (s.cell 16).avg y = 0
    have hi : A.avg 18 ((s.cell 16).avg y) = (s.cell 16).avg y :=
      Score.indep_avg (show s.slot 18 = 16 from rfl) y
    rw [← hi, Score.commute_avg (F := A.avg 18) (fun k _ => A.avg_comm _ _),
      show A.avg 18 y = 0 from avg_zero h fits, map_zero]

end mixing

/-! ## Zero extension -/

section extension

def knob (β : Ports.Line) := FinalInsertion.spark (mix β)

lemma on {z} (hz : z ∈ (flag false).S) : knob β z = Master.ell 16 * mix β z := by
  rw [knob, FinalInsertion.spark, indicator_of_mem hz]

lemma off {z} (hz : z ∉ (flag false).S) : knob β z = 0 := by
  rw [knob, FinalInsertion.spark, indicator_of_notMem hz]

lemma loops [Loud] [Spinning] (h : Play β d) (k) (z) : knob β (z + Banner.e k) = knob β z := by
  have he : z + Banner.e k ∈ (flag false).S ↔ z ∈ (flag false).S := by simp [Banner.e, Banner.S]
  by_cases hz : z ∈ (flag false).S
  · rw [on (he.mpr hz), on hz, (nice h).loops k z hz]
  rw [off (mt he.mp hz), off hz]

variable [Spinning] [Strung] (ins : MovingDomain.Inset (flag false).W (flag false).core)
include ins

lemma cover :
    OpenRep (flag false).S ∧ ∃ V : Set Position, OpenRep V ∧
      (∀ z, z ∈ (flag false).S ∨ z ∈ V) ∧ ∀ β, EqOn (knob β) 0 V := by
  obtain ⟨R, hv, h₁, h₂⟩ := ins.gap
  refine ⟨Strung.space.prod .univ, R ×ˢ univ, hv.prod .univ, fun z => ?_, ?_⟩
  · by_cases hz : z.1 ∈ (flag false).W
    · exact .inl ⟨hz, trivial⟩
    · exact .inr ⟨h₁ hz, trivial⟩
  · intro β z hz
    change knob β z = 0
    by_cases hm : z ∈ (flag false).S
    · rw [on hm, compact z hm (h₂ hz.1), mul_zero]
    · exact off hm

variable [Loud]

lemma global (h : Play β d) :
    Regular (knob β) ∧ ∃ C, ∀ z, JetBound (flag false).dirs (knob β) z C := by
  obtain ⟨hu, V, hv, c, e⟩ := cover ins
  constructor
  · change RegularOn _ univ
    rw [show univ = (flag false).S ∪ V from Set.ext fun z => ⟨fun _ => c z, fun _ => trivial⟩]
    exact RegularOn.union
      (((RegularOn.const _).mul (nice h).reg).congr (fun _ hz => on hz))
      ((RegularOn.const _).congr (e _)) hu hv
  · obtain ⟨a, ha⟩ := (nice h).jet
    refine ⟨max (‖Master.ell 16‖ * a) ‖(0 : 𝓡)‖, fun z => ?_⟩
    rcases c z with hm | hm
    · apply JetBound.congr (((JetBound.const _).mul (ha z hm)).mono (le_max_left _ _))
      exact Filter.eventually_of_mem (hu.isOpen.mem_nhds hm) fun _ hz => on hz
    · apply JetBound.congr ((JetBound.const _).mono (le_max_right _ _))
      exact Filter.eventually_of_mem (hv.isOpen.mem_nhds hm) fun _ hz => e _ hz

lemma near_internal {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Ports.Line}
    (h : NearlyInternal (Function.uncurry β)) : NearlyInternal (Function.uncurry (knob ∘ β)) := by
  obtain ⟨hu, V, hv, c, e⟩ := cover ins
  apply niOn_of_pull_cover₂ NearlyInternalOn.id.snd hu hv (fun _ _ => c _)
  · have hc : NearlyInternalOn (fun z : X × Position => carrier z.2) (univ ×ˢ (flag false).S) :=
      Spinning.nice.reg.ni.comp NearlyInternalOn.id.snd (fun _ hz => hz.2)
    exact ((NearlyInternalOn.const (Master.ell 16)).mul
      (((NearlyInternalOn.const SeedResponse.scale).mul (Loud.drive_ni h)).mul hc)).congr
        (fun _ hz => on hz.2)
  · exact (NearlyInternalOn.const 0).congr fun _ hz => e _ hz.2

variable [Sponsor]

abbrev panel : Panelist where
  native := Sponsor.native
  knob := knob

lemma law : letI := panel; KnobLaw := by
  let := panel
  refine ⟨?_, ?_, near_internal ins⟩
  · intro β γ hb hg
    funext z
    change knob _ z = knob β z + knob γ z
    by_cases hz : z ∈ (flag false).S
    · simp only [on hz, mix, Loud.drive_add hb hg hz, Pi.add_apply]
      ring
    · simp only [off hz, add_zero]
  · intro a β hb
    funext z
    change knob _ z = a * knob β z
    by_cases hz : z ∈ (flag false).S
    · simp only [on hz, mix, Loud.drive_smul a hb hz, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [off hz, mul_zero]

end extension

/-! ## Sponsor and vertical rates -/

section
wvariable Issued BandLaw Strung
omit [Antenna] [Broadcast] in
lemma estimate : RoomQuote (flag false) :=
  Strung.room Issued.ready (BandLaw.gates _)
end

section
variable [Loud] [Spinning] [HarmonicTransfer.FarApart]

lemma tiny (h : Play β (cap 548)) (z) (hz : z ∈ (flag false).S) :
    ‖mix β z‖ ≤ exp (p.B 850 - p.B 900 / 2) := by
  rw [mix, norm_mul, norm_mul, SeedResponse.scale,
    norm_cpowN, FirstVariation.logSeed, pitch, Master.toll,
    Master.gap, show Relay.last.castSucc.val = 16 from rfl]
  norm_num only [Nat.cast_ofNat]
  trop [(Loud.drive h).bound z hz, Spinning.limit z hz]

variable [Marker] [Recipe] [Keeper] [Sponsor]

lemma sponsor (fits : (flag false).Fits Room.world) : letI := panel; Sponsored := by
  let := panel
  refine ⟨rfl, fun {β} h => ⟨mix β, ?_, rfl⟩⟩
  exact ⟨voice h fits, fun _ hz => monochrome h hz, tiny h⟩
end

section
wvariable Location Zoned Helm.Aligned Loud Keeper

lemma quiet (h : Play β d) {z} (hz : z.1 ∉ Helm.deck.lanes) : knob β z = 0 := by
  by_cases hm : z ∈ (flag false).S
  swap; · exact off hm
  suffices hv : drive β z = 0 by rw [on hm, mix, hv, mul_zero, zero_mul, mul_zero]
  by_contra hne
  apply hz
  rw [Helm.Aligned.lanes]
  exact Sharp.live_lane hm ((Loud.drive h).live z hm hne)

end

section
wvariable HarmonicTransfer.FarApart Location Cadence.GridOK

omit [Antenna] [Broadcast] in
lemma projection (fits : (flag false).Fits Room.world) (z : Relay.Pt) :
    PositiveOrderJetBound (Deck.cap 0 Ship.boom) Prod.snd z (flag false).dirs := by
  have hz : (0 : Relay.Pt) ∈ Deck.cap 0 Ship.boom := by simp [Deck.cap, dirs, Real.exp_nonneg]
  apply (PositiveOrderJetBound.id hz Subset.rfl).clm (ContinuousLinearMap.snd 𝓡 _ _)
  intro v hv
  change max ‖(flag false).dx * v.2.1‖ ‖(flag false).da * v.2.2‖ ≤ 1
  have help {x y : 𝓡} {r : ℝ} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp (-r)) :
      ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    apply (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply max_le <;> refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  · refine help (((fits.rates i).trans (Helm.Registry.dx i)).trans ?_) (hv.1.2 i)
    split <;> trop []
  · exact help (Helm.Registry.da i) (hv.2 i)

wvariable Strung Loud Spinning Helm.Aligned Keeper Zoned

lemma symbol (fits : (flag false).Fits Room.world)
    (ins : MovingDomain.Inset (flag false).W (flag false).core) (h : Play β d) :
    Helm.deck.Symbol 0 Ship.boom (fun z => knob β z.2 • asymptoticUnitVec (2 : Fin 3)) := by
  obtain ⟨hr, C, hj⟩ := global ins h
  refine ⟨(hr.after RegularOn.id.snd).smul (.const _),
    ⟨_, fun z _ => ((hj z.2).comp (projection fits z)).smul (.const _)⟩, ?_, ?_⟩
  · intro k z _
    change knob β (z.2 + Banner.e k) • _ = _
    rw [loops h k z.2]
  · intro t _ x hx θ φ
    change knob β (x, θ) • _ = knob β (x, φ) • _
    rw [quiet h (z := (x, θ)) hx.2, quiet h (z := (x, φ)) hx.2]

end
end Turntable

public theorem actuator : WStep
    (HarmonicTransfer.FarApart Cadence.GridOK Strung Opened Issued BandLaw Location Zoned
     Helm.Aligned Loud Keeper Spinning Sponsor)
    (Panelist KnobLaw Sponsored : Actuates) := by
  filter_upwards
  intros
  let := Turntable.panel
  have ins := Turntable.estimate.inset
  have fits := Turntable.estimate.fits Opened.ok
  exact ⟨Turntable.panel, Turntable.law ins, Turntable.sponsor fits,
    ⟨Turntable.fires, fun h => ⟨_, _, Turntable.symbol fits ins h, fun _ _ => rfl⟩⟩⟩

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
