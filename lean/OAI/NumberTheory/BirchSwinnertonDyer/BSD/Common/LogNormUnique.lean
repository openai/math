module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BiextTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped Analytic

variable {R F ι : Type} [CommRing R] [NormedField F] [ProperSpace F] {f : R →+* F}

namespace Sch

/-- Over a proper field a bounded family is contained in a compact set. -/
theorem array_in_compact (X : Sch R) (x : X.pt ((bddArrays.const ι F).comp f)) :
    ∃ s : Set (X.pt f), IsCompact s ∧ ∀ i, X.map (bddArrays.evalRingHom i) rfl x ∈ s := by
  choose b hb using fun z : bddArrays ι F => z.property
  let a := (bddArrays.const ι F).comp f
  let t := {p : (spec a).pt f | ∀ z, p.val z ∈ Metric.closedBall (0:F) (b z)}
  have ht : IsCompact t := isClosedEmbedding_spec.isCompact_preimage
    (isCompact_pi_infinite fun z => isCompact_closedBall _ (b z))
  refine ⟨_, ht.image (continuous_family x (fun p => p.val) (fun p => p.property)
    continuous_spec), fun i => ⟨⟨_,rfl⟩, fun z => ?_, rfl⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb z i

end Sch

variable {G H : GS R}

theorem Biext.isLogNorm_of_continuous (P : Biext G H)
    {v : (P.obj f).E → ℝ} (h : Continuous v)
    (smul : ∀ (a : Fˣ) x, v (a • x) = Real.log ‖(a : F)‖ + v x)
    (horiz : ∀ {x y}, (P.obj f).snd x = (P.obj f).snd y →
      v ((P.obj f).h.add x y) = v x + v y)
    (vert : ∀ {x y}, (P.obj f).fst x = (P.obj f).fst y →
      v ((P.obj f).v.add x y) = v x + v y) :
    (P.bc f).IsLogNorm v := by
  refine ⟨smul,horiz,vert,?_⟩
  intro α x
  obtain ⟨s,k,b⟩ := P.space.array_in_compact (f := f) x
  obtain ⟨c,e⟩ := k.bddAbove_image h.abs.continuousOn
  exact ⟨c, fun i => e ⟨_, b i, rfl⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
