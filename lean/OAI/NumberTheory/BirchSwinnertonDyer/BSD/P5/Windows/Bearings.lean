module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Sums
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Measures
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open P3 Jensen Potential Germ MeasureTheory Metric
open P4 Relative Paired SharedCat CategoryTheory.Limits

variable {P : Probe.{0}} [P.Saturated]

/-- Pivots modeled as entire series satisfying Sector. -/
structure ModelOf (Q : Pair (EntCat (Ban ℂ P)) ℤ) {Z : ℤ → Entire (Ban ℂ P)}
    (f : ∀ n, Z n ⟶ Z n) : Prop where
  sector : Sector f
  compares (i : Precision.Index) (B : Disk) (n : ℤ) :
    SameDefect ((O i B).map (f n)) ((diskRealization i B).map (Q.blocks.p n))

variable {Q : Pair (EntCat (Ban ℂ P)) ℤ}
  {Z Z' : ℤ → Entire (Ban ℂ P)}
  {f : ∀ n, Z n ⟶ Z n} {g : ∀ n, Z' n ⟶ Z' n}

namespace ModelOf

lemma lengths (h : ModelOf Q f) (i : Precision.Index) (B : Disk) (n : ℤ) :
    Mono ((diskRealization i B).map (Q.blocks.p n)) ∧
    elen (cokernel ((diskRealization i B).map (Q.blocks.p n))) =
      riesz (ld (f n)) B.set := by
  have hn := h.sector.nuc n
  have hu := h.sector.exists_ld_ne_bot n
  obtain ⟨hm,he⟩ := (h.compares i B n).transfer (mono_O i B hn hu)
  exact ⟨hm,he.trans (elen_cokernel_O i B hn hu)⟩

lemma same (hf : ModelOf Q f) (hg : ModelOf Q g) (n : ℤ) :
    ld (f n) = ld (g n) := by
  have he : (fun z => (ld (f n) z).toReal) =ᵐ[volume] (fun z => (ld (g n) z).toReal) := by
    refine (hf.sector.normalized_ld n).unique (hg.sector.normalized_ld n)
      (hf.sector.curvature_ld n) (hg.sector.curvature_ld n) fun z r hr => ?_
    rw [Mass.eval_ofMeasure, Mass.eval_ofMeasure]
    exact congrArg ENNReal.toReal ((hf.lengths default ⟨z,r,hr.le⟩ n).2.symm.trans
      (hg.lengths default ⟨z,r,hr.le⟩ n).2)
  have ha : ld (f n) =ᵐ[volume] ld (g n) := by
    filter_upwards [he, hf.sector.ae_regular, hg.sector.ae_regular] with z he hz hz'
    rw [← EReal.coe_toReal (ld_ne_top _ _) (hz.ne_bot n), he,
      EReal.coe_toReal (ld_ne_top _ _) (hz'.ne_bot n)]
  funext z
  exact tendsto_nhds_unique (((hf.sector.subharmonic n).tendsto_ap z).congr'
    (ap_le_ae z ha)) ((hg.sector.subharmonic n).tendsto_ap z)

end ModelOf

structure Both (a : ℝ) (τ : Timing) (T : ℝ) (f : ∀ n, Z n ⟶ Z n) : Prop where
  move (u : ℝ) (hu : T ≤ u) :
    ∫⁻ z in closedBall (u : ℂ) (u/4), absSum f z ≤ ENNReal.ofReal (Real.exp (-a*T))
  area (y r : ℝ) (hr : τ.start T y ≤ r) :
    ∫⁻ z in closedBall (Complex.I * y) r, absSum f z ≤
      ENNReal.ofReal (τ.C T * r^3 * (r + tenor y))
  mass (y r : ℝ) (hr : τ.start T y ≤ r) :
    ∑' n, riesz (ld (f n)) (closedBall (Complex.I * y) r) ≤
      ENNReal.ofReal (τ.C T * r * (r + tenor y))

namespace Both

variable {a T : ℝ} {τ : Timing}

private lemma area_lift (hs : Sector f) {z : ℂ} {r x : ℝ} (hx : 0 ≤ x)
    (ha : (∫⁻ z' in closedBall z r, absSum f z') ≤ ENNReal.ofReal x) :
    (∫ z' in closedBall z r, |pot f z'|) ≤ x := by
  simp only [← Real.norm_eq_abs]
  have hi := hs.hasCurvature.univ_locallyIntegrable
  rw [← ENNReal.ofReal_le_ofReal_iff hx, ofReal_integral_norm_eq_lintegral_enorm
    (hi.integrableOn_isCompact (isCompact_closedBall z r))]
  exact (lintegral_mono (pot_le f)).trans ha

lemma measured (h : Both a τ T f) (hs : Sector f) :
    Measured a τ T (pot f) (potMass f) where
  geom := hs.hasCurvature
  move u hu := area_lift hs (by positivity) (h.move u hu)
  area y r hr := by
    have := (τ.P.nonneg _).trans hr
    have := τ.nonneg T
    have := zero_le_one.trans (one_le_tenor y)
    exact area_lift hs (by positivity) (h.area y r hr)
  mass y r hr := by
    have := (τ.P.nonneg _).trans hr
    have := τ.nonneg T
    have := zero_le_one.trans (one_le_tenor y)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [Mass.total, Measure.add_apply, potMass_total f measurableSet_closedBall]
    exact h.mass y r hr

end Both

/-- Report on a model of the masked pivots. -/
structure Report (a : ℝ) (τ : Timing) (T : ℝ) (b : Q ⟶ Q) (hb : b ≫ b = b)
    (f : ∀ n, Z n ⟶ Z n) : Prop where
  model : ModelOf (Q.mask b hb) f
  both : Both a τ T f

namespace Report

variable {a T : ℝ} {τ : Timing} {b : Q ⟶ Q} {hb : b ≫ b = b}

lemma measured (h : Report a τ T b hb f) : Measured a τ T (pot f) (potMass f) :=
  h.both.measured h.model.sector

lemma plots (h : Report a τ T b hb f) (i : Precision.Index) : Plots i b (pot f) where
  -- Use the two disk estimates to normalize this side
  normalized := h.measured.normalized
  mass := by
    have hs := h.model.sector
    exact ⟨_, hs.hasCurvature, fun B =>
      Tracks.of_pivot (F := diskRealization i B) hb _
        (hs.mass_lt_top B.compact) (hs.eval B.compact).symm
        (h.model.lengths i B)⟩

/-- Alternating sum identity via agreement of curvature on disks. -/
theorem original (h : Report a τ T b hb f) {i : Precision.Index} {φ : ℂ → ℝ}
    (hφ : Plots i b φ) :
    φ =ᵐ[volume] pot f ∧ Measured a τ T φ (potMass f) := by
  have eqn := hφ.unique (h.plots i)
  exact ⟨eqn,h.measured.congr eqn.symm⟩

end Report

/-! ### Obtaining both estimates, via different models -/

/-- Given tariff d and desired decay rate a, choose a yardstick
and Jensen bound once for the family. -/
structure Sextant (d : Tariff) where
  yard : d.Yardstick
  C : ℝ
  bounds : Bounds.{0,0} C

namespace Sextant

variable {d : Tariff} (s : Sextant d)

lemma available (d : Tariff) : Nonempty (Sextant d) :=
  let ⟨C,hC⟩ := Jensen.bounds.{0,0}
  ⟨d.yardstick.some,C,hC⟩

def start : ℝ := max 2 (s.C * d.geo)

def timing (a : ℝ) : Timing where
  P := s.yard.poly
  C := d.large s.C (a+1)
  nonneg _ := (d.large_pos s.bounds.pos _ _).le

/-- For all sufficiently large T: given printed models at all heights,
we have both estimates for their common vₙ; thus a Report for the family f
at ground among these. -/
theorem report {a T : ℝ} (ht : s.start ≤ T) {b : Q ⟶ Q} (hb : b ≫ b = b)
    {Y : Loft → ℤ → Entire (Ban ℂ P)} {F : ∀ p n, Y p n ⟶ Y p n}
    (hp : ∀ p, Printed (a+1) d T p (F p))
    (hc : ∀ p i B n, SameDefect ((O i B).map (F p n))
      ((diskRealization i B).map ((Q.mask b hb).blocks.p n))) :
    Report a (s.timing a) T b hb (F .ground) := by
  obtain ⟨ht₀,ht₁⟩ := max_le_iff.mp ht
  have model p : ModelOf (Q.mask b hb) (F p) := ⟨(hp p).sector,hc p⟩
  have eqn (y : ℝ) := (model .ground).same (model (.air y))
  have disk (y r : ℝ) (hr : (s.timing a).start T y ≤ r) :=
    (hp (.air y)).disk (by linarith) s.bounds s.yard hr
  refine ⟨model .ground, fun _ hu => (hp _).move ht₀ s.bounds ht₁ hu,
    fun y r hr => ?_, fun y r hr => ?_⟩
  · simp only [absSum, eqn y]
    exact (disk y r hr).1
  · simp only [eqn y]
    exact (disk y r hr).2

end Sextant

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
