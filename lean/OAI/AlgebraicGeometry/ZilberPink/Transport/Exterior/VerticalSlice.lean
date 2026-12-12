module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.Jensen
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SingleBand
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalData
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.ModeBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExperimentVertices
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeanCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ProbeProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.IdealProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTestsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.ThreeVolumesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLawProofs

/-!
Vertical slice diagonal estimate: combine Exterior.echo with
ideal estimate (*Arithmetic estimates*; cf Tail.SeedControl, Amber).
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.Analysis.Harmonic

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison Rect DiagramBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open scoped Alphabet Matrix.Norms.L2Operator Grid
open Filter _root_.Topology Real Matrix Equiv

namespace TensorBand

open Exterior

variable (L : TensorBand)

abbrev MetricVelocity := ∀ l i d, Matrix (L.box l i d) (L.box l i d) ℂ
abbrev Signal := Torus → L.MetricVelocity

variable {L} (g : L.Signal)

structure SliceFrame (B : BlaschkeData) (x : Circle) (D P : ℕ) where
  cp : ∀ l i d, GL (L.box l i d) ℂ
  pick : Perm L.X
  ideal : Bool → Perm (L.X × L.X)
  ready (r) : AnnularComparison.Ready L.R (L.rack.tabulate pick)
    L.rack.flat.toEquiv (ideal r) P
  W : ℕ
  sky (l i d) : Sky B (L.row l i) (L.row l i) (Bool × Fin d) (D*d + W)
    (cp l i d).val (fun θ => g (pair x θ) l i d)
  sharp : ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, ∀ l i d,
    ‖(cp l i d).val - (pm ℂ (pageSector l (Fin d) ideal i)).val‖ ≤ exp (A - d/c)

variable {k : ℝ} (L) (c : GateScale k) (η : ℝ) (b : ℕ)

abbrev page := c.fuel.page b L.X
abbrev slot := ModeEstimates.reg c.fuel k η b
abbrev axis := ax (L.page c b) (L.page c b) (slot c η b)

/-- The moved vertex through the sample torus. Must agree
through nonconstant angles in the cloud. -/
abbrev lampAt (J J' : ℝ) := TorchScene.edge c.fuel b (slot c η b) L.cut J J'

abbrev amp (J J' : ℝ) := TorchScene.amp c.fuel b L.cut J J' / uMac k b

variable {L}

structure Track (J J' : ℝ) (v : Torus → Hall c.fuel.C (L.axis c η b)) : Prop where
  cont : Continuous v
  follow (θ : c.fuel.ι → Torus) z : Tendsto θ c.fuel.b.U (𝓝 z) →
    ∃ h : L.axis c η b ⇝ L.axis c η b,
      (∀ i, h.mat i = g (θ i) (span b) i (tone k η b i)) ∧
      run h (L.lampAt c η b J J') = v z

def tintLoss (L : TensorBand) (B : BlaschkeData) (D P : ℕ) (k η J' : ℝ) :=
  J' * idealFrac L.rank P k + 8 * ((D:ℝ) + 1) * (η / k) * B.dark

variable {g c η b}

lemma SliceFrame.trace {B x D P} (T : SliceFrame g B x D P)
    {J J' v} (track : Track g c η b J J' v) (hl : FlagTests.FlagTemplateLaws c.fuel.C)
    (η0 : 0 < η) (j : 0 ≤ J) (j' : J ≤ J') :
    √2 * L.amp c b J J' ≤
      √(inflation B.cp *
        ∫ z, (dist (L.lampAt c η b J J') (v (pair x z)) / uMac k b)^2 ∂OAI.Analysis.Harmonic.circleMeasure)
      + L.tintLoss B D P k η J' := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stave.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Guarded.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slides.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideals.holds
  have hk := one_lt_two.trans_le c.large
  let n := tone k η b
  let cp : ∀ i, GL (L.axis c η b i) ℂ :=
    fun i => T.cp (span b) i (n i)
  let perm : ∀ i, Perm (L.axis c η b i) :=
    fun i => pageSector (span b) (Fin (n i)) T.ideal i
  have acc : Accurate c.fuel (L.axis c η b) (fun i => (cp i).val) perm := by
    obtain ⟨s,pos,A,err⟩ := T.sharp
    obtain ⟨q,pos,dec⟩ := Stave.fuelDecay hk η0 b c.fuel A pos
    exact ⟨q,pos,dec.mono fun i hi =>
      (err (span b) i (n i)).trans (exp_le_exp.mpr hi)⟩
  let m := fun i => D * n i + T.W
  let R := ModeEstimates.rad 1 D k η b

  obtain ⟨τ,hτ,t⟩ : ∃ τ ∈ Set.Icc 0 R, Tendsto (fun i => c.fuel.b.t i * m i)
      c.fuel.b.U (𝓝 τ) := by
    refine isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (c.fuel.b.U.map
      (fun i => c.fuel.b.t i * m i)) (le_principal_iff.mpr ?_)
    change ∀ᶠ i in (c.pod.b.U : Filter ℕ), c.pod.b.t i * m i ∈ _
    filter_upwards [c.free (Stave.tickGrowth hk η0 b T.W (Nat.cast_nonneg D))]
      with i hi
    refine ⟨mul_nonneg (c.pod.b.t_pos i).le (Nat.cast_nonneg _), ?_⟩
    simp only [c.tick, m, Nat.cast_add, Nat.cast_mul]
    exact hi
  have paint : Paint c.fuel b (slot c η b) perm (fun r => Made false L.R
      (L.rack.tabulate T.pick) L.rack.flat.toEquiv r P) :=
    paint_sector b ((ModeEstimates.single k η b Nat.succ).safe c.fuel.C.mood) T.ideal
      (fun r => (T.ready r).made)
  have pc : Continuous (pair x) :=
    continuous_pair.comp (continuous_const.prodMk continuous_id')
  have hf := Slides.step hl b L.cut J J'
  have e := echo OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.Laws.holds hf B cp perm
    (fun i z => g (pair x z) (span b) i (n i)) (v ∘ pair x) (track.cont.comp pc)
    (fun θ z hz => track.follow _ _ ((pc.tendsto z).comp hz)) m
    (fun i => T.sky ..) acc t
  have s := Ideals.lowerShift hl hk paint 0 j j' (by simp)

  have pos := uMac_pos hk b
  simp_rw [div_pow, MeasureTheory.integral_div]
  rw [amp, ← mul_div_assoc, div_le_iff₀ pos, ← mul_div_assoc, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq pos.le, add_mul, div_mul_cancel₀ _ pos.ne']
  apply s.trans
  rw [tintLoss, add_comm (J' * _), add_mul, ← add_assoc, ← idealErr_eq]
  refine add_le_add (e.trans (add_le_add le_rfl ?_)) le_rfl
  exact (mul_le_mul_of_nonneg_right hτ.2 B.dark_nonneg).trans_eq
    (by unfold R ModeEstimates.rad; ring)

end TensorBand
end OAI.AlgebraicGeometry.ZilberPink.Transport
