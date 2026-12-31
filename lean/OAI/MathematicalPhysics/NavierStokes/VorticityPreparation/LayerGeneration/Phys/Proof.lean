module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Statement
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Fast
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Pole
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.Projection
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Gains
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TinyChamberStability


open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Filter
open scoped ContDiff Analysis.VectorCalculus.FastVector Analysis.Calculus.JetBounds.FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open VortexLayer
open Chamber LP

variable {d : Rigging} {k : ℕ}

namespace Tour
/-! ## Viscous trial -/
variable (w : Tour d k)

/-- Viscous outputs use two continuing charts: both static Fast,
both with longitude correction in slow. -/
def tape : Tape :=
  ⟨w.pool, (Pane.outer d true).snap w.pool, (Pane.central d true).snap w.pool,
    (Pane.outer d false).plot d.g w.pool, (Pane.central d false).plot d.g w.pool⟩

/-- Joint choice of purification and subsequent evolution. -/
def trial : Trial := ⟨w.tape, w.party⟩

lemma driven : w.tape.Driven d w.s :=
  ⟨w.ν_real, fun _ => by rw [← w.q_real]; rfl⟩

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

variable [SmoothingLaw d.p (tier k 120)] in
lemma tape_early (h : Head w) : w.tape.Early d w.s k (w.r.u d) :=
  have u := Pane.shuttle_outer w.ok
  have t := Pane.shuttle_central w.ok
  ⟨w.driven, h.cruise.book.flows (zoom (by norm_num)), h.shuttle u,
    h.shuttle t, h.slow.1, h.slow.2, h.light⟩

variable [SmoothingLaw d.p (tier k 4)] in
lemma tape_late (h : Full w) : w.tape.Late d w.s k :=
  ⟨w.driven, h.endplay.book.flows (zoom (by norm_num)), h.slow.1, h.slow.2, h.light,
    fun _ t _ u => h.ends t u, h.endplay.viscous (by norm_num),
    h.moments false, h.moments true⟩

lemma trial_good [SmoothingLaw d.p (tier k 120)] [SmoothingLaw d.p (tier k 4)] :
    w.trial.Good d w.r w.K w.z k w.D w.s :=
  ⟨⟨w.play, w.first_paid⟩, fun u _ => w.loaded u.2,
    fun h => Released.ghost h w.pool
      (fun _ hu => (Released.chord h hu).tied_m le_rfl)
      (fun _ hu => (Released.chord h hu).tied_w le_rfl),
    fun h => w.tape_early (Released.head h),
    fun h e => w.tape_late (Released.full h e)⟩

end Tour

/-! ## Final funding -/

lemma Stock.eventually [Chamber.TameTheory] [ImpulseTheory] (k : ℕ) (K : Type) [RCLike K] :
    ∀ᶠ p in funded, Stock p k K := by
  filter_upwards [Oven.eventually K (high k), Bleaching.Law.eventually K]
  exact fun _ ho hl => ⟨ho, hl⟩

lemma Fare.eventually [ImpulseTheory] [Chamber.ViscousTheory] :
    ∀ᶠ p in funded, Fare p := by
  filter_upwards [TinyLaw.eventually, SonarLaw.eventually ℝ,
    Fast.Fees.eventually, Fall.Tax.eventually] with _ a b c d
  exact ⟨a, b, c, d⟩

public theorem proof [ImpulseTheory]
    [Chamber.ViscousTheory] [Chamber.RealTheory]
      [Chamber.HolTheory] [Chamber.TameTheory] : Theory := by
  constructor
  intro k
  filter_upwards [Weight.eventually (high k), Fare.eventually,
    Stock.eventually k ℝ, Stock.eventually k ℂ, Bleaching.RealLaw.eventually,
    SmoothingLaw.eventually (tier k 120), SmoothingLaw.eventually (tier k 4),
    Race.Keys.eventually k, Race.Screen.eventually k]
    with p cost fare re im law s t keys screen
  constructor
  · rintro d r K z Λ D s' rfl hd h
    let w : Tour d k := ⟨r, K, z, Λ, D, s', hd, h, cost, law⟩
    exact ⟨_, w.trial_good⟩
  · rintro d q s' Λ rfl hd h entry
    let r : Race d k := ⟨q, s', Λ, h, entry, hd, cost⟩
    exact ⟨_, r.good⟩
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
