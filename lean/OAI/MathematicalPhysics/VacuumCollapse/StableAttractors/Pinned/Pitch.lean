module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedAxial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedTesting -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.BoxBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# From a resolved outer expansion to the WKB coefficient hypotheses

For both variable (world) and fixed (deck) backgrounds; see
`Ride.Pass.pitch` and `Ride.Pass.scored` at the end. A ride is
short-passage geometry supporting a WKB launch. The band is its
domain data in spacetime plus launch time. We localize coefficient
estimates to it; the two cases are a dry band away from the axis
(`cross = false`) and a damp band for a crossing.

The crucial additional datum beyond resolution and phase separation
is *skew alignment* on the axis, even of the slow regular part. This
gives the hinge estimate on inverse metric components by comoving
shell geometry from [V] H.

* `Silent` constructs empty geometry, trivial image to subsume
  the fixed deck case using a common hypothesis bundle `Input`.
* We compare two sets of estimates. The image comes with job costs;
  for the score we need slightly different band costs. On the tail
  these parameters are comparable in the ordinary gauge
  (`compare`, `affordable`): on a dry band, `ρ` is nonsmall
  by compactness off the axis; on a damp one it equals band radius.
  The regular/rough splits supplied by wedge smoothness and resolution
  transfer into band splits on either kind of band (`split_parts`).
  We upgrade the gauge on the image terms just by relaxing their powers
  of frequency (`Sym.bank`), independently of cusp depth.
* For the hinge estimate, we need the spatial-spatial entries at
  order `weight(i) + weight(j) − 1`. On a damp band the strip width
  gives bounded positions in comoving shell coordinates; using
  `com_fits`, `uncom_drift` there is no loss between estimates with cost 1 in
  that frame and estimates with band costs in the aligned frame.
  For this we gain the skew alignment of the regular extension in
  `aligned`. Then `shell_pass` verifies the hypotheses of the shell
  estimates, and `sharp` reads out the bound.
* Source of alignment: strictly below the low
  barrier near the axis our regular part (from regular base plus
  regular slow difference) equals the actual field; thus their
  necessary spatial jets coincide on axis by continuity. Transfer
  skew from the actual field (`axial_tracks`; see also `Axial`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

-- begin internal

noncomputable section
namespace Pitch

open Focus Aug Wedge Set ER Cyl Filter Topology Gauge
open scoped Accelerate

variable {c : Source.Config} {K : Scale} {R : Ride} {j : Job c}
    {p : ℋ (Play c)} {f : ℋ Image} {H : Halo}
    {r : Burst} {area : Set (X 4)} {cross transpose : Bool}
    {y : ℋ Base}

local notation "ε" => (K.val ^ (-(1/8 : ℝ)))
local notation "α" => (j.drift K.val)
local notation "base" => (j.base.pull)
local notation "δ" => (f.slow - base)

structure Input (j : Job c) (K : Scale) (R : Ride) (p : ℋ (Play c))
    (f : ℋ Image) (H : Halo) (r : Burst) (area : Set (X 4))
    (cross : Bool) : Prop extends Resolves j K p f where
  order : 1 ≤ j.order
  deck : j.root.Deck j.D
  solved : Ev (p.Solves ∧ p.D = j.D.wedge ∧ p.rates = j.D.b)
  pass : R.Pass K j.base j.D r area cross
  halo : ∀ y : ℋ Base, Ev (y ∈ R.core) → H.At j f cross y.2 (R.dψ y)
  calm : Ev (R.diag ⊆ f.dark)
  ice {x : ℋ (X 4)} {z} : Cv x z → z ∈ tube 1 →
    ordinary.Sym ⊤ p.ice.data x 1 1
  /-- Strengthening of `split`: regular part also captures the change in the
  actual field near-axis strictly below the low barrier. -/
  extra : ∃ a : ℋ TenF,
    Tail.CoveSplit K.g j.D univ (fun _ => j.drift K.val) j.m (f.slow - j.base.pull) a ∧
    Tail.Axial j.D (p.pull - j.base.pull) a

namespace Input
open scoped Dominance EvRW Price Source.Config

variable (h : Input j K R p f H r area cross)

include h

/-! ## Costs -/

theorem arena (hc : Ev (y ∈ R.core)) : Ev (y.2 ∈ j.D.wedge ∩ j.D.punct) := by
  evt [hc, h.pass.arena] with hc ha
  exact ⟨interior_subset (ha _ hc).1, (ha _ hc).2⟩

omit h in
theorem compact {S : ℋ (Set Base)} (hy : Ev (y ∈ S))
    (hb : ∃ C : ℝ, Ev (∀ y ∈ S, ‖y‖ ≤ C)) : ∃ z, Cv y.2 z := by
  obtain ⟨C, hC⟩ := hb
  have dom : ordinary.Dom y 1 :=
    ⟨C, (hy.and hC).mono fun h => by simpa using h.2 _ h.1⟩
  obtain ⟨_, cv⟩ := dom.exists_cv
  exact ⟨_, cv.snd_nhds⟩

theorem bounded (hc : Ev (y ∈ R.core)) : ∃ z ∈ j.D.wedge, Cv y.2 z := by
  obtain ⟨z, cv⟩ := compact hc h.pass.bounded
  exact ⟨z, cv.mem_closed h.deck.sound.isClosed_wedge ((h.arena hc).mono (·.1)), cv⟩

theorem dry_point (hc : Ev (y ∈ R.core)) (hd : cross = false) :
    ∃ z ∈ j.D.wedge ∩ j.D.punct, Cv y.2 z := by
  obtain ⟨z, hz, cv⟩ := h.bounded hc
  obtain ⟨a, ha, hb⟩ := (h.pass.dry hd).apart
  refine ⟨z, ⟨hz, ?_⟩, cv⟩
  have hl : a ≤ ‖j.D.rel z‖ := ge_of_tendsto
    (cv.post j.D.rel_reg.continuous.continuousAt).norm ((hc.and hb).mono fun h => h.2 y h.1)
  exact fun he => ha.not_ge (by simpa [Drum.rel, he] using hl)

omit h in
def toll (R : Ride) [Cur] (y : Base) (i : Fin 4) := R.rad y ^ (-R.wt i)

variable (hy : Ev (y ∈ R.tail))
include hy

omit h in
theorem on : Ev (y ∈ R.core) := hy.mono (fun h => h.1)

theorem dry_rad (hd : cross = false) : Ev (R.rad y = 1) :=
  ((h.pass.dry hd).rad.and (on hy)).mono fun h => h.1 _ h.2

theorem wet (hd : cross = true) : Ev (y.2 ∈ j.D.strip ∧ R.rad y = j.D.ρ y.2) :=
  ((h.pass.damp hd).tail.and hy).mono fun h => h.1 _ h.2

theorem radial : Ev (0 < R.rad y) ∧ Ev (R.rad y ≤ 1) :=
  Ev.and_iff.mp ((h.pass.rad.and hy).mono fun h => h.1 _ h.2)

theorem compare : Ev (0 < j.ρ y.2) ∧ ordinary.Dom (j.ρ y.2) (R.rad y) ∧
    ordinary.Dom (R.rad y) (j.ρ y.2) := by
  cases cross
  case true =>
    have he : Ev (R.rad y = j.ρ y.2) := by
      evt [h.wet hy rfl] with hr
      simpa [Job.ρ, hr.1] using hr.2
    have hp : Ev (0 < j.ρ y.2) := by
      evt [he, (h.radial hy).1] with he hp
      rwa [← he]
    exact ⟨hp, by dominance only [he], by dominance only [he]⟩
  case false =>
    obtain ⟨z, hz, cv⟩ := h.dry_point (on hy) rfl
    obtain ⟨a, ha, ca⟩ := j.ρ_cv h.deck.sound hz.2 cv
    have hb : ordinary.Dom (1 : ℋ ℝ) ‖j.ρ y.2‖ := by
      by_contra hn
      exact ha.ne' (tendsto_nhds_unique ca (cv_zero_iff.mpr hn))
    refine ⟨ca (lt_mem_nhds ha), ?_, ?_⟩ <;>
      dominance only [ca.dom, hb, h.dry_rad hy rfl]

theorem pays (i) : ordinary.Dom (1 : ℋ ℝ) (toll R y i) := by
  unfold toll
  dominance only [(h.radial hy).1, (h.radial hy).2, (h.pass.wt i).1]

theorem wet_toll (hd : cross = true) : Ev (toll R y = j.D.cost y.2) := by
  evt [h.wet hy hd] with hr
  funext i
  rw [toll, (h.pass.damp hd).wt, j.D.cost_rpow, hr.2]

theorem affordable (i) : ordinary.Dom (j.cost y.2 i) (toll R y i) := by
  simp only [j.cost_rpow]
  unfold toll
  obtain ⟨hp, h₁, h₂⟩ := h.compare hy
  cases cross
  · dominance only [hp, h₁, h₂, h.dry_rad hy rfl]
  · rw [(h.pass.damp rfl).wt]
    dominance only [hp, h₁, h₂, (h.radial hy).1]

omit hy h
variable [c.Ready]

theorem high (c : Source.Config) [c.Ready] : 100 ≤ depth c := by
  budget c [] [Pinned.depth]

include h

theorem deep : depth c + 20 ≤ j.m := by
  have hf := h.deck.host.feed
  have hr : Source.Good c j.root.v := hf.rates
  have hs : |j.root.v.s - (c.r + 1/2 : ℝ)| < 1/10 := hf.near
  budget c [hr.m_bounds.1, abs_lt.mp hs] [Job.m, Pinned.depth]

omit [c.Ready] in
theorem gain : ¬ K.g.Dom ε α := by dominance only [drift_mag K j, h.order]

/-! ## Splits

To the band we transfer splits from the cove (used when damp) and
total estimates (suffice when dry). -/

local notation:max "Pair " F:arg A:arg s:arg =>
  (Tail.CoveSplit ordinary j.D univ (fun _ => s) j.m F A)

theorem baseParts : ∃ A : TenF, Pair base A 1 := h.deck.pull.split

omit [c.Ready] in
theorem slowParts {a : ℋ TenF}
    (ha : Tail.CoveSplit K.g j.D univ (fun _ => α) j.m δ a) : Pair δ a ε := by
  refine ⟨fun x hx => (ha.regular x hx).bank h.gain,
    ha.pure.below, ha.pure.local_uc, fun x hx => (ha.pure.band x hx).bank ?_⟩
  change ¬ K.g.Dom (ε * _) (α * _)
  have hp : Ev (0 < j.D.ρ x) := hx.mono fun hx => h.deck.sound.band_ρ_pos hx.2.1 hx.2.2
  dominance only [hp, h.gain]

omit [c.Ready] in
theorem part_cove (hd : cross = true) (hc : Ev (y ∈ R.core)) :
    Ev (y.2 ∈ j.D.cove j.D.tail) := by
  evt [hc, h.pass.sub, (h.pass.damp hd).cove] with hc hs hv
  exact hv _ (hs hc)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F A : ℋ (X 4 → E)} {s : ℋ ℝ}

omit [c.Ready] in
theorem part_wet (hf : Pair F A s) (hd : cross = true) (ht : Ev (y ∈ R.tail)) :
    ordinary.Sym ⊤ (F - A) y.2 (toll R y) (s * R.rad y ^ j.m) := by
  have hw := h.wet ht hd
  have he := hw.mono fun h => h.2
  evrw [he, h.wet_toll ht hd]
  exact hf.pure.band _ ((hw.and (h.arena (on ht))).mono fun h => ⟨trivial, h.1.1, h.2.2⟩)

-- The accompanying scale-1 estimates on the whole (wet or dry) ride tail.

theorem base_total (ht : Ev (y ∈ R.tail)) : ordinary.Sym ⊤ base y.2 (toll R y) 1 := by
  cases cross
  · obtain ⟨z, hz, cv⟩ := h.dry_point (on ht) rfl
    exact (CvJet.fixed (h.deck.pull_smooth z hz) cv).sym.cost (h.pays ht)
  obtain ⟨_, hb⟩ := h.baseParts
  have e : ordinary.Dom (1 * R.rad y ^ j.m) 1 := by
    dominance only [h.deep, high c, (h.radial ht).1, (h.radial ht).2]
  have hg := hb.regular _ (Ev.and (Ev.all trivial) (h.part_cove rfl (on ht)))
  simpa using ((h.part_wet hb rfl ht).mono e).add (hg.cost (h.pays ht))

omit [c.Ready] in
theorem diff_total (ht : Ev (y ∈ R.tail)) : ordinary.Sym ⊤ δ y.2 (toll R y) ε :=
  ((h.slow y.2 (h.halo y (on ht)).outer).bank h.gain).cost (h.affordable ht)

section
omit h [c.Ready]

theorem pull_tail (hf : ordinary.Sym ⊤ F y.2 (toll R y) s) :
    ordinary.Sym ⊤ (F ∘ Prod.snd) y (R.costs y) s :=
  (hf.comp (Fits.snd_proj (c := 1) (z := y))).cost (by rintro (_|_) <;> exact Dom.refl)

theorem pull_reg (hf : ordinary.Sym ⊤ F y.2 1 s) :
    ordinary.Sym ⊤ (F ∘ Prod.snd) y 1 s :=
  (hf.comp (Fits.snd_proj (c := 1) (z := y))).cost (by rintro (_|_) <;> exact Dom.refl)

include h

theorem split_dry (hd : cross = false)
    (hf : ∀ y : ℋ Base, Ev (y ∈ R.tail) → ordinary.Sym ⊤ F y.2 (toll R y) s) :
    R.Split ordinary s (depth c + 4) (F ∘ Prod.snd) := by
  refine ⟨0, fun _ _ => Sym.zero, (h.pass.dry hd).low.mono
    (fun hl _ hz => (hl _ hz.1 hz.2).elim), fun y hy => ?_⟩
  simp only [sub_zero]
  evrw [h.dry_rad hy hd]
  simpa using pull_tail (hf y hy)

end

theorem split_parts (hf : Pair F A s)
    (total : ∀ y : ℋ Base, Ev (y ∈ R.tail) → ordinary.Sym ⊤ F y.2 (toll R y) s) :
    R.Split ordinary s (depth c + 4) (F ∘ Prod.snd) := by
  cases cross
  · exact h.split_dry rfl total
  refine ⟨A ∘ Prod.snd, fun y hy => pull_reg (hf.regular _ (Ev.and (Ev.all trivial)
    ((hy.and (h.pass.damp rfl).cove).mono fun hy => hy.2 _ hy.1))), ?_, fun y hy => ?_⟩
  · evt [h.pass.sub, h.pass.arena, (h.pass.damp rfl).cove, (h.pass.damp rfl).low, hf.pure.below]
      with hs ha hv hl he
    exact fun y hy => sub_eq_zero.mp (he _ trivial (hv _ (hs hy.1)) (ha _ hy.1).2 (hl _ hy.1 hy.2))
  · exact (pull_tail (h.part_wet hf rfl hy)).mono (by
      dominance only [h.deep, (h.radial hy).1, (h.radial hy).2])

omit [c.Ready] in
theorem ice_split : R.Split ordinary 1 (depth c + 4) (p.ice.data ∘ Prod.snd) := by
  cases cross
  · refine h.split_dry rfl fun y hy => ?_
    obtain ⟨z, hz, cv⟩ := h.bounded (on hy)
    exact (h.ice cv hz.1.1).cost (h.pays hy)
  refine ⟨p.ice.data ∘ Prod.snd, ?_, Ev.all (fun _ => rfl),
    fun _ _ => by simp only [sub_self]; exact Sym.zero⟩
  intro y hy
  obtain ⟨z, cv⟩ := compact hy (h.pass.damp rfl).bounded
  apply pull_reg (h.ice cv _)
  apply cv.mem_closed (tube_closed _)
  evt [(h.pass.damp rfl).cove, hy] with hc hy
  have hd := h.deck.sound
  exact (interior_subset (hd.cove_full (hd.cove_mono (by price only [hd.tail_pos])
    (hc _ hy)))).1

-- Now the full slow field is both bounded (with band costs) and
-- quantitatively temporal (formulated by convergence).

theorem temporal (hc : Ev (y ∈ R.core)) : ∃ g, Cv (base y.2) g ∧ Temporal (unpack g) := by
  obtain ⟨z, hz, cv⟩ := h.bounded hc
  refine ⟨_, cv.post ?_, h.deck.temporal hz⟩
  have hc : ContinuousAt (tensor base) z :=
    (h.deck.good.glass_temporal hz.1.1).smooth.continuousAt
  have e : packCLM ∘ tensor base = base := funext fun _ => pack_unpack _
  exact e ▸ (packCLM.continuous.continuousAt.comp hc)

theorem temporal_slow (ht : Ev (y ∈ R.tail)) :
    ∃ g, Cv (f.slow y.2) g ∧ Temporal (unpack g) := by
  obtain ⟨g, cg, hg⟩ := h.temporal (on ht)
  have he : Cv (δ y.2) 0 := cv_zero_iff.mpr (by dominance only [(h.diff_total ht).val])
  exact ⟨g, by simpa using he.add cg, hg⟩

theorem slow_total (ht : Ev (y ∈ R.tail)) :
    ordinary.Sym ⊤ f.slow y.2 (toll R y) 1 := by
  have he : ordinary.Dom ε 1 := by dominance only
  simpa using ((h.diff_total ht).mono he).add (h.base_total ht)

theorem ell_total (ht : Ev (y ∈ R.tail)) :
    ordinary.Sym ⊤ (fun x => (wp (f.slow x)).ell) y.2 (toll R y) 1 := by
  obtain ⟨g, cg, hg⟩ := h.temporal_slow ht
  have q := (CvJet.fixed ((Wave.WP.cAt_ell _).comp g (wp_cAt hg)) cg).sym
  exact q.comp (h.slow_total ht).drift.fits_one

/-! ## Alignment of regular part -/

omit [c.Ready] in
theorem cove (t : ℝ) : j.D.cove j.D.tail ∈ 𝓝 (X.cons t focus) := by
  have g := h.deck.sound
  rw [← g.center, ← Drum.axis]
  exact PBH.cove_near g t g.tail_pos

def Tracks (j : Job c) (G : ℋ GField) : Prop :=
  Ev (∀ t : ℝ, skew c j.D.b (fun z => G (X.cons t z)) = 0)

theorem axial_tracks {A : ℋ TenF} (ha : Tail.Axial j.D p.pull A) : Tracks j (tensor A) := by
  have hd := h.deck.sound
  evt [h.solved, ha.jets hd (c.N+1)] with hs eq
  obtain ⟨hs, he, hb⟩ := hs
  intro t
  have ax : j.D.axis t = X.cons t focus := by rw [Drum.axis, hd.center]
  have hx := hd.axis_mem_wedge t
  have hg := hs.pull_reg (j.D.axis t) (he.symm ▸ hx)
  have jg : JEq (j.D.axis t) ↑(c.N+1 : ℕ) p.aligned (tensor A) := by
    rw [← Play.tensor_pull]
    exact (eq t (hg.lower (by budget c []))).post unpackCLM.contDiff.contDiffAt
  rw [ax] at jg hx
  have jm := jg.pre (p := X.cons t)
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have sl := hs.slice_test hd he hb t
  exact (skew_eq_tape jm.left jm.right (jm.tape le_rfl) (sl.temporal _ hx)).symm.trans sl.tracks

theorem aligned {B : TenF} (hb : Pair base B 1) :
    ∃ a : ℋ TenF, Pair δ a ε ∧ Tracks j (tensor (a+B)) := by
  obtain ⟨a, ha, he⟩ := h.extra
  exact ⟨a, h.slowParts ha, h.axial_tracks (he.trans (hb.axial h.deck.sound))⟩

/-! ## Comoving shell hinge -/

theorem rates : Source.Good c j.D.b :=
  h.deck.nest.rates.symm ▸ h.deck.host.feed.rates

section

variable (τ : ℋ ℝ)
local notation "d" => (Wedge.depth j.D.b τ (Prod.snd y 0))
local notation "U" => (uncom focus j.D.b τ)

omit h in
def shell (j : Job c) (y : ℋ Base) (τ : ℋ ℝ) : Shell 0 where
  G := ordinary
  k := ⊤
  c := c
  b := j.D.b
  τc := τ
  p := 0
  x := uncom focus j.D.b τ y.2
  pc := 1
  R := 1
  cap := 1

variable (hd : cross = true)
include hy hd

-- We use a comoving shell centered in time so its depth matches the radius.

omit hd [c.Ready] in
theorem stamp : ∃ τ : ℋ ℝ, Ev (Wedge.depth j.D.b τ (y.2 0) = R.rad y) := by
  refine ⟨y.2 0 - Real.log (R.rad y) / j.D.b.κ, ?_⟩
  exact (h.radial hy).1.mono fun hp => h.deck.sound.depth_shift hp _

variable (ht : Ev (Wedge.depth j.D.b τ (y.2 0) = R.rad y))
include ht
local notation "T" => (shell j y τ)

section
omit [c.Ready]

theorem depth_eq : Ev (d = j.D.ρ y.2) :=
  (ht.and (h.wet hy hd)).mono fun he => he.1.trans he.2.2

theorem price_eq : Ev (toll R y = X.cons 1 (fun i => d ^ (-wt j.D.b i))) := by
  evt [h.wet_toll hy hd, h.depth_eq hy τ hd ht] with e ht
  rw [ht]; exact e

theorem position (i : Fin 3) : ordinary.Dom (U y.2 i.succ) 1 := by
  have hg := h.deck.sound
  have hv : ordinary.Dom (j.D.v y.2) (j.D.ρ y.2) :=
    hg.v_band ((h.wet hy hd).mono fun hx => ⟨(hg.strip_ρ_lt hx.1).le, hx.1.2⟩)
  have hp := (Drum.box_bounds (Ev.all hg) ⟨j.D.b, Ev.all rfl⟩ (h.depth_eq hy τ hd ht) hv).1
  rw [← hg.center]
  exact hp.clm (ContinuousLinearMap.proj i)

end

theorem ok : (T).Ok :=
  ⟨h.rates, show ordinary.Dom d 1 from by
    dominance only [ht, (h.radial hy).1, (h.radial hy).2],
    Dom.pi (h.position hy τ hd ht), Dom.refl, fun _ => Dom.refl⟩

omit h hy hd ht [c.Ready] in
theorem place [Cur] : (T).map (U y.2) = y.2 := com_uncom ..

omit [c.Ready] in
theorem fine {G : ℋ GField} (hg : ordinary.Sym ⊤ G y.2 (toll R y) s) :
    (T).Fine 0 (fun _ => G) s := by
  apply Shell.fine_zero
  have hg' : ordinary.Sym ⊤ G ((T).map (U y.2)) (toll R y) s := by
    simpa only [place]
  evrw [h.price_eq hy τ hd ht] at hg'
  have q := com_fits focus j.D.b τ (h.position hy τ hd ht)
  simp only [time_uncom] at q
  exact Shell.sym_lift (hg'.comp q)

omit h hy hd ht [c.Ready] in
theorem near_temporal {F : ℋ TenF} {z : ℋ (X 4)} (hu : UCAt ⊤ (tensor F) z)
    {g} (cg : Cv (F z) g) (hg : Temporal (unpack g)) :
    Ev (∀ᶠ x in 𝓝 z, Temporal (tensor F x)) ∧
      ordinary.Dom (temporalSize (tensor F z)) 1 := by
  have ci := cg.post unpackCLM.continuous.continuousAt
  constructor
  · evt [ci.ev hg.eventually, hu 0 le_top] with ht hc
    have hv : Temporal (tensor F z) := ht (tensor_symm _ _)
    exact (hc.continuousAt.eventually hv.eventually).mono
      fun _ h => h (tensor_symm _ _)
  · exact (ci.post hg.temporalSize_cont).dom

section

variable {B : TenF} {a : ℋ TenF}
local notation "unpacked" => (tensor (a + B))

theorem joint_error (hb : Pair base B 1) (ha : Pair δ a ε) :
    ordinary.Sym ⊤ (f.slow - (a + B)) y.2 (toll R y) (d ^ 2) := by
  have e₁ := h.part_wet hb hd hy
  have e₂ := h.part_wet ha hd hy
  simp only [one_mul] at e₁
  have dom : ordinary.Dom (ε * R.rad y ^ j.m) (R.rad y ^ j.m) := by dominance only
  have sym : ordinary.Sym ⊤ (δ - a + (base - B)) y.2 (toll R y) (R.rad y ^ j.m) :=
    (e₂.mono dom).add e₁
  simp only [sub_add_sub_comm, sub_add_cancel] at sym
  apply sym.mono
  evrw [ht]
  dominance only [h.deep, high c, (h.radial hy).1, (h.radial hy).2]

omit hy hd ht [c.Ready] in
theorem axis_limit (hb : Pair base B 1) (ha : Pair δ a ε)
    {z : ℋ (X 4)} {t} (cz : Cv z (X.cons t focus)) :
    ordinary.Sym ⊤ unpacked z 1 1 ∧ Cv ((a+B) z) (B (X.cons t focus)) := by
  have sa := ha.regular _ (Ev.and (Ev.all trivial) (cz.ev (h.cove t)))
  have sb := hb.regular _ (Ev.and (Ev.all trivial) (cz.ev (h.cove t)))
  have e : ordinary.Dom ε 1 := by dominance only
  refine ⟨((sa.mono e).add sb).clm unpackCLM, ?_⟩
  have hu := hb.regular _ (Ev.and (Ev.all trivial) (Ev.all (mem_of_mem_nhds (h.cove t))))
  have cb := cz.post (show CAt 0 B (X.cons t focus) from
    Ev.const_iff.mp (hu.uc 0 le_top)).continuousAt
  have ca : Cv (a z) 0 := cv_zero_iff.mpr (by dominance only [sa.val])
  simpa using ca.add cb

-- On a cold (infinitesimal depth) shell, the entire chord converges to the
-- axis. Our regular part then tends to the fixed B there and the slow field
-- (at the shell's marked point) tends to the same value by joint_error.
-- This ensures quantitative temporality on the chord.

theorem main (hb : Pair base B 1) (ha : Pair δ a ε) (tracks : Tracks j unpacked)
    (cold : ¬ (T).Warm) : (T).Main (fun _ => unpacked) := by
  have ok := h.ok hy τ hd ht
  obtain ⟨u, -, cu⟩ := h.bounded (on hy)
  have root : Cv (T).root (X.cons (u 0) focus) :=
    Cv.post ((cu.post (continuous_apply _).continuousAt).prodMk_nhds
      tendsto_const_nhds) X.continuous_cons.continuousAt
  have close (z) (hz : (T).On z) : Cv z (X.cons (u 0) focus) := by
    have hk : ¬ ordinary.Dom (1 : ℋ ℝ) (dist z (T).root) := ok.cold hz cold
    have he : Cv (z - (T).root) 0 := cv_zero_iff.mpr (by simpa [dist_eq_norm] using hk)
    simpa using he.add root
  have here : Cv y.2 (X.cons (u 0) focus) := (close _ (T).on_y).congr_ev (Ev.all (place τ))
  have ct := (h.axis_limit hb ha here).2
  obtain ⟨g, cg, hg⟩ := h.temporal_slow hy
  have ce : Cv (f.slow y.2 - (a+B) y.2) 0 := by
    change ¬ ordinary.Dom (1 : ℋ ℝ) d at cold
    have hv : ordinary.Dom (f.slow y.2 - (a+B) y.2) (d ^ 2) :=
      (h.joint_error hy τ hd ht hb ha).val
    exact cv_zero_iff.mpr (by dominance only [hv, cold])
  have eg := tendsto_nhds_unique cg (show Cv (f.slow y.2) (B (X.cons (u 0) focus)) by
    simpa using ce.add ct)
  refine Shell.plainMain ok (fun z hz => ?_) (tracks.mono fun h => Eventually.of_forall h)
  obtain ⟨hs, cb⟩ := h.axis_limit hb ha (close z hz)
  exact ⟨hs.lower le_top, near_temporal hs.uc cb (eg ▸ hg)⟩

end

theorem shell_pass : (T).Pass 0 (fun _ => tensor f.slow) := by
  have hs : ordinary.Sym ⊤ (tensor f.slow) y.2 (toll R y) 1 :=
    (h.slow_total hy).clm unpackCLM
  have tame : (T).Tame (fun _ => tensor f.slow) (T).y := by
    obtain ⟨g, cg, hg⟩ := h.temporal_slow hy
    obtain ⟨he, hb⟩ := near_temporal hs.uc cg hg
    have ey : ∀ _ : Cur, (T).y = y.2 := fun _ => place τ
    simp only [ey]
    exact ⟨he.mono (fun he => (continuous_snd.continuousAt (x := ((T).p, y.2))).eventually he), hb⟩
  refine ⟨tame, h.fine hy τ hd ht hs, fun cold => ?_⟩
  obtain ⟨B, hb⟩ := h.baseParts
  obtain ⟨a, ha, tracks⟩ := h.aligned hb
  refine ⟨_, h.main hy τ hd ht hb ha tracks cold, ?_, tame⟩
  apply h.fine hy τ hd ht
  exact ((h.joint_error hy τ hd ht hb ha).clm unpackCLM).congr
    (Ev.all (Eventually.of_forall fun _ => (map_sub unpackCLM _ _).symm))

theorem sharp (i l : Fin 3) :
    ordinary.Sym ⊤ (fun x => (wp (f.slow x)).ell i.succ l.succ) y.2 (toll R y)
      (R.rad y ^ (R.wt i.succ + R.wt l.succ - 1)) := by
  have e := ((h.shell_pass hy τ hd ht).raw_ell (h.ok hy τ hd ht) i l).at_param
  change ordinary.Sym ⊤ _ (U y.2) 1 (d ^ (wt j.D.b i + wt j.D.b l - 1)) at e
  evrw [h.price_eq hy τ hd ht, ← ht]
  rw [(h.pass.damp hd).wt, X.cons_succ, X.cons_succ]
  have back := (uncom_drift focus j.D.b τ (h.position hy τ hd ht)).fits_one
  exact (e.comp back).congr (Ev.all (Eventually.of_forall fun x => by
    change _ = (wp (f.slow (com focus j.D.b τ (U x)))).ell i.succ l.succ
    rw [com_uncom]))

end

theorem hinge (hy : Ev (y ∈ R.tail)) (i l : Fin 4) :
    ordinary.Sym ⊤ (fun x => (wp (f.slow x)).ell i l) y.2 (toll R y)
      (R.rad y ^ (R.wt i + R.wt l - 1)) := by
  have e := ((h.ell_total hy).apply i).apply l
  cases cross
  · evrw [h.dry_rad hy rfl]
    simpa only [Real.one_rpow] using e
  by_cases hw : R.wt i + R.wt l ≤ 1
  · exact e.mono (by dominance only [hw, (h.radial hy).1, (h.radial hy).2])
  have h0 : R.wt 0 = 0 := by simp [(h.pass.damp rfl).wt]
  induction i using Fin.cases
  · exact (hw (by rw [h0, zero_add]; exact (h.pass.wt _).2)).elim
  induction l using Fin.cases
  · exact (hw (by rw [h0, add_zero]; exact (h.pass.wt _).2)).elim
  obtain ⟨τ, ht⟩ := h.stamp hy
  exact h.sharp hy τ rfl ht _ _

/-! ## The score -/

-- keep the parameter explicit

def score (h : Input j K R p f H r area cross) : Score where
  toBand := R.toBand
  dark := R.dark
  ψ := R.ψ
  g₀ := base
  f := f
  ice := p.ice
  Φ := H.Φ
  χ := H.χ
  K := K
  level := depth c
  high := high c
  valid := h.pass.toValid
  still := Prod.snd ⁻¹' f.dark
  open_still := Ev.all (isOpen_interior.preimage continuous_snd)

theorem flat (hd : cross = false) : h.score.Flat :=
  (h.pass.dry hd).rad.mono fun hd y hy => hd y hy.1

omit [c.Ready] in
theorem low : Ev (∀ y ∈ R.core ∩ R.low, y.2 ∈ f.dark ∧ H.Φ y.2 = 0 ∧ H.χ y.2 = 0) := by
  cases cross
  · exact (h.pass.dry rfl).low.mono fun hl y hy => (hl _ hy.1 hy.2).elim
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have hc := hy.mono fun hy => hy.1
  have ha := h.halo y hc
  evt [h.part_cove rfl hc, (h.pass.damp rfl).low, hy, ha.low rfl, ha.one]
    with hv hl hy he h1
  have hz := he hv (hl _ hy.1 hy.2)
  exact ⟨by_contra fun hn => zero_ne_one (hz.2.symm.trans (h1 hn)), hz⟩

include hy

theorem fees (i) : ordinary.Dom (j.fees y.2 i) (h.score.fees y i) := by
  cases i
  · exact h.affordable hy _
  · exact Dom.refl

theorem wave (θ : ℋ ℝ) : ordinary.Sym ⊤ f.V (y.2, θ) (h.score.fees y)
    (ε * R.rad y ^ (depth c+4)) := by
  refine ((h.fast y.2 θ (h.halo y (on hy)).outer).bank ?_).cost (h.fees hy)
  unfold Focus.a
  obtain ⟨hp, h₁, _⟩ := h.compare hy
  dominance only [hp, h₁, h.order, h.deep, high c, (h.radial hy).1, (h.radial hy).2]

theorem beam (hs : Ev (y.2 ∈ tsupport H.χ)) :
    Ev (H.Φ =ᶠ[𝓝 y.2] f.Φ) ∧
    ordinary.Dom (1 : ℋ ℝ)
      (R.rad y * (principal j.base y.2).bil (grad4 H.Φ y.2) (R.dψ y)) ∧
    ordinary.Sym ⊤ f.eik y.2 (toll R y) (K.val ^ (-(1 : ℝ)) / R.rad y) ∧
    ∀ θ : ℋ ℝ, ordinary.Sym ⊤ (f.defect K.val p.ice)
      (y.2, θ) (h.score.fees y) (K.val ^ (-(2 : ℝ)) * R.rad y ^ depth c) := by
  obtain ⟨hp, h₁, h₂⟩ := h.compare hy
  obtain ⟨ho, he, g⟩ := (h.halo y (on hy)).tube hs
  refine ⟨he, g.trans (h₁.mul_right _),
    ((h.eik _ ho (-2)).bank ?_).cost (h.affordable hy),
    fun θ => ((h.residual _ ho θ (-3)).bank ?_).cost (h.fees hy)⟩
  · dominance only [hp, h₂, (h.radial hy).1]
  · dominance only [hp, h₁, h.deep, high c, (h.radial hy).1, (h.radial hy).2]

omit hy

theorem level_ok : h.score.Flat ∨
    ∃ n : ℕ, level c cross ≤ n ∧ (n : ℝ)+3 ≤ depth c := by
  cases cross
  · exact Or.inl (h.flat rfl)
  refine Or.inr ⟨c.r/4, le_rfl, ?_⟩
  have hdiv : (↑(c.r/4 : ℕ) : ℝ)*4 ≤ c.r := by exact_mod_cast Nat.div_mul_le_self c.r 4
  budget c [hdiv] [Pinned.depth]

theorem scored (ht : transpose = true → cross = false) :
    R.Scored K area (Prod.snd ⁻¹' f.dark) (eqn p) r transpose (level c cross) := by
  obtain ⟨_, hb⟩ := h.baseParts
  obtain ⟨_, ha⟩ := h.split
  refine ⟨h.score, rfl, rfl, fun _ => rfl, h.pass.toGeometry, h.calm,
    fun e => h.flat (ht e), h.level_ok, ?_, fun _ => h.temporal,
    h.split_parts hb (fun _ => h.base_total),
    h.split_parts (h.slowParts ha) (fun _ => h.diff_total),
    h.ice_split, fun _ => h.hinge, h.periodic,
    Ev.all (fun _ _ => .rfl), h.low, ?_, fun _ hy => h.wave hy, ?_, ?_⟩
  · exact h.eval.mono fun he => congrArg p.ice.eWave he.symm
  · exact Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (h.halo y hy).one
  · intro y hy
    have a := h.halo y (on hy)
    exact ⟨a.phase.cost (h.affordable hy), a.cutoff.cost (h.affordable hy)⟩
  · intro y hy
    obtain ⟨hy, hs⟩ := Ev.and_iff.mp hy
    exact h.beam hy hs

end Input

/-! ## The trivial resolution -/

namespace Silent

def zeroJob (s : Station c) (D : Drum) : Job c :=
  ⟨s, D, ∅, 1, 0, Fin.elim0, 1⟩

def still (j : Job c) : Image :=
  ⟨j.base.pull, 0, 0⟩

def quiet : Halo := ⟨0, 0⟩

theorem dark : (still j).dark = univ := by
  simp [Image.dark, still]

variable (hn : j.count = 0)
include hn

theorem void (i : j.Id) : False := by have := i.isLt; omega

theorem halo {x : ℋ (X 4)} (hx : Ev (x ∈ j.arena)) (d) :
    quiet.At j (still j) cross x d := by
  refine ⟨⟨hx, 1, one_pos, Ev.all ?_⟩, Sym.zero, Sym.zero, ?_, fun _ =>
    Ev.all (fun _ _ => ⟨rfl, rfl⟩), ?_⟩
  · rintro _ _ ⟨i, _⟩
    exact void hn i |>.elim
  · simp [dark, Ev.const_iff]
  · simp [quiet, Ev.const_iff]

omit hn in
theorem split : Tail.CoveSplit K.g j.D univ (fun _ => α) j.m ((still j).slow - base) 0 := by
  simp only [still, sub_self]
  refine ⟨fun _ _ => Sym.zero, ?_⟩
  simp only [sub_zero]
  exact ⟨Ev.all (fun _ _ _ _ _ => rfl), fun _ _ _ _ => Ev.all contDiffAt_const, fun _ _ => Sym.zero⟩

theorem resolve : Resolves j K j.base (still j) := by
  have no {x} (h : j.Optic x) : False := by
    apply Ev.const_iff.mp
    exact h.2.2.mono (by rintro _ ⟨i, _⟩; exact void hn i)
  refine ⟨Ev.all ?_, Ev.all (fun _ _ => rfl), fun _ _ => ?_, ⟨0, split⟩, ?_,
    fun _ _ _ => Sym.zero, fun _ h => (no h).elim, fun _ h => (no h).elim,
    fun _ h => (no h).elim⟩
  · intro _
    funext x
    simp [still, Image.wave]
  · simp only [still, sub_self]
    exact Sym.zero
  · simp [dark, Ev.const_iff]

variable [c.Ready]

theorem start (pass : R.Pass K j.base j.D r area cross)
    (hd : j.root.Deck j.D) (ho : 1 ≤ j.order)
    (ht : transpose = true → cross = false) :
    R.Scored K area univ (eqn j.base) r transpose (level c cross) := by
  have hi : Input j K R j.base (still j) quiet r area cross := by
    refine ⟨resolve hn, ho, hd, Ev.all ⟨hd.host.solves, rfl, hd.nest.rates.symm⟩, pass,
      fun y hy => halo hn ?_ _, Ev.all ?_, fun cv hz => ?_, 0, split, ?_⟩
    · evt [pass.arena, hy] with ha hy
      exact ⟨interior_subset (ha _ hy).1, (ha _ hy).2⟩
    · simp [dark]
    · exact (CvJet.fixed (hd.full_ice _ hz) cv).sym
    · simp [Tail.Axial.zero]
  simpa [dark] using hi.scored ht

end Silent

end Pitch
end

-- end internal

open Focus Aug Wedge Set

variable {c : Source.Config} [c.Ready]
    {K : Scale} {R : Ride} {r : Burst} {area : Set (X 4)} {cross transpose : Bool}

/-- A passage on a deck is scored, even with the whole band "still". -/
public theorem Ride.Pass.scored {s : Station c} {D : Drum}
    (h : R.Pass K (s.deckPlay D) D r area cross)
    (hd : s.Deck D) (ht : transpose = true → cross = false) :
    R.Scored K area univ (eqn (s.deckPlay D)) r transpose (level c cross) := /-impl-/
  Pitch.Silent.start (j := Pitch.Silent.zeroJob s D) rfl h hd le_rfl ht

/-- A passage is also scored on a resolved world, given the localized
phase separation and dark launch diagonal. -/
public theorem Ride.Pass.pitch {j : Job c} {v : j.Venue}
    {p : ℋ (Play c)} {f : ℋ Image} {H : Halo}
    (h : R.Pass K j.base j.D r area cross)
    (hw : World v K p) (hf : Resolves j K p f)
    (ha : ∀ y : ℋ Base, Ev (y ∈ R.core) → H.At j f cross y.2 (R.dψ y))
    (hd : Ev (R.diag ⊆ f.dark))
    (ht : transpose = true → cross = false) :
    R.Scored K area (Prod.snd ⁻¹' f.dark) (eqn p) r transpose (level c cross) := /-impl-/ by
  obtain ⟨a, hs⟩ := hf.split
  refine Pitch.Input.scored (H := H) ⟨hf, by have := hw.order; omega,
    hw.deck, ?_, h, ha, hd, fun cv hz => ?_, a, hs, hw.axial hf hs⟩ ht
  · evt [hw.approx.fixed, hw.approx.solves] with he hp
    exact ⟨hp, by rw [he.1]; rfl, he.2.trans hw.deck.nest.rates.symm⟩
  · exact (hw.cv_ice cv hz).sym

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
