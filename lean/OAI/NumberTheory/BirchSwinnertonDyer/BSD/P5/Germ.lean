module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankTerm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology

/-- Locally a log term plus a harmonic function, at zero. -/
structure CentralGerm (P : ℂ → ℝ) (r v : ℝ) : Prop where
  atomic : AtomicAt P 0
  order : residue P 0 = r
  value : regular P 0 = v

lemma CentralGerm.model {P r v} (h : CentralGerm P r v) :
    ∃ g, HarmonicAt g 0 ∧ g 0 = v ∧
      P =ᶠ[𝓝 0 ⊓ ae volume] fun w => r * log ‖w‖ + g w := by
  rw [← h.order, ← h.value]
  simpa using h.atomic.exists_model

lemma CentralGerm.of_ap {P r v} (ha : AtomicAt P 0)
    (ht : Tendsto (fun w => P w - r * log ‖w‖) (ap 0) (𝓝 v)) :
    CentralGerm P r v :=
  let ⟨ho,hv⟩ := ha.eq_of_tendsto (le_inf (ap_le_nhds _) (ap_le_ae _))
    (a := r) (b := v) (by simpa)
  ⟨ha,ho,hv⟩

variable {B : Basin} (h : Calibrated B) {S : Finset Nat.Primes}
include h

theorem gamma_ap (hs : Guarded S) :
    Tendsto (fun z => gamma B S z - log ‖z‖) (ap 0)
      (𝓝 (-B.degree (GS.Gm ℚ))) := by
  have ht := (show Tendsto _ _ _ from h hs).sub_const (B.degree (GS.Gm ℚ))
  rw [zero_sub] at ht
  exact ht.congr fun z => by rw [sub_right_comm, rankTerm, add_sub_cancel_right]

theorem germ_gamma (hs : Guarded S) :
    CentralGerm (gamma B S) 1 (-B.degree (GS.Gm ℚ)) := by
  have ha := (P6.primary_sparse B S hs (Entry.gm _) .one).1
  refine .of_ap (((atomic_restore ha _ _).at_point _).neg) ?_
  simpa using gamma_ap h hs

theorem germ_av (A : AV ℚ) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    CentralGerm (R B A S) A.rank (log A.B + B.degree A.toGS) := by
  have ht := (rank_germ B A hs ha).add
    ((show Tendsto _ _ _ from h hs).const_mul (A.rank : ℝ))
  rw [mul_zero, add_zero] at ht
  exact .of_ap
    ((atomic_restore (P6.primary_sparse B S hs ha .one).1 _ _).at_point _)
    (ht.congr fun _ => by ring)


omit h in
theorem germ_of_expansion {A : AV ℚ} {b : ℂ ⊗[ℤ] End A.toGS} {c}
    (hb : IsIdempotentElem b) (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (ht : Tendsto (fun z => gamma B S z - log ‖z‖) (ap 0) (𝓝 0))
    (he : Expansion B A b S c) :
    CentralGerm (restored B A b S) (A.projRank b) c := by
  have ht := (show Tendsto _ _ _ from he).add
    (ht.const_mul (A.projRank b : ℝ))
  rw [mul_zero, add_zero] at ht
  exact .of_ap
    ((atomic_restore (P6.primary_sparse B S hs ha hb).1 _ _).at_point _)
    (ht.congr fun _ => by ring)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
