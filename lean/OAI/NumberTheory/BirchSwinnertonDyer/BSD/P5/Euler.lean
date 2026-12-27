module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Adjustment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Integrated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Local


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative
open scoped TensorProduct Topology

variable (B : Basin) {S : Finset Nat.Primes}

section

theorem enlarge_geo {Y : GS ℚ} [Y.IsSplitSemiAV] {σ : ℝ} {b : ℂ ⊗[ℤ] End Y}
    (hb : IsIdempotentElem b) (hs : Guarded S) (hy : Entry S Y.primary)
    (he : Y.EulerCompatible σ) (hc : ∀ p ∉ S, Y.CrisCompatible p) :
    Enlarge S (Y.projEuler b) (primary B Y b) :=
  fun _ hT _ hp =>
    Joint.geo_increment B (hs.subset hT) hp (hy.subset hT) he
      (hc _ (fun h => hp (hT h))) hb
      ((primary_result B _ _ hb).2 default) ((primary_result B _ _ hb).2 default)

variable (A : AV ℚ) {b : ℂ ⊗[ℤ] End A.toGS}

/-- Opening another prime, projected variant. -/
theorem enlarge_projected (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Enlarge S (A.projEuler b) (primary B A.toGS b) :=
  enlarge_geo B hb hs ha A.eulerCompatible
    fun p hp => A.crisCompatible p ((Entry.av_iff _ _).mp ha p hp)

end

lemma integrated_geo {E : Euler Nat.Primes} {σ : ℝ} {Y : GS ℚ}
    [Y.IsSplitSemiAV] {b : ℂ ⊗[ℤ] End Y}
    (hb : IsIdempotentElem b) (hs : Guarded S) (hy : Entry S Y.primary)
    (hE : E.Good σ) (he : Enlarge S E (primary B Y b)) :
    Integrated E (primary B Y b) (σ + 1) S := by
  have hd := Windows.primary_decay B hb
  obtain ⟨ha,hf⟩ := P6.primary_sparse B S hs hy hb
  exact .of_inputs hE he (hd.rapid S) (primary_result B hs hy hb).1.normalized
    ha hf.chart ⟨hf.discrete,hf.cubic⟩ hd.growth

/-- Euler comparison on the projected summand. -/
theorem euler_projected (A : AV ℚ) (b : ℂ ⊗[ℤ] End A.toGS)
    (hb : IsIdempotentElem b) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Integrated (A.projEuler b) (primary B A.toGS b) (1/2) S := by
  rw [show (1:ℝ)/2 = -1/2 + 1 by norm_num]
  exact integrated_geo _ hb hs ha (A.eulerCompatible.proj_good hb)
    (enlarge_projected B A hb hs ha)

theorem euler_av (A : AV ℚ) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Integrated A.euler (primary B A.toGS 1) (1/2) S := by
  rw [← A.eulerCompatible.proj_one]
  exact euler_projected _ _ _ .one hs ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
