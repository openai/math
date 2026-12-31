module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous
import OAI.NumberTheory.Langlands.BlochKato.RayRead
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-! # Bounded temperatures -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}


section

variable {Ω : Type} [MeasurableSpace Ω]

/-- A bounded measurable tone profile. -/
structure Wash (f : Ω → Tone A) : Prop where
  meas : Measurable f
  good z : (f z).Good
  bounded : ∃ C, ∀ z a b, |f z a b| ≤ C

variable {f : Ω → Tone A}

lemma Wash.state (h : Wash f) (X) : ∃ C, ∀ z, dist ((f z).state X) 0 ≤ C :=
  let ⟨_,hb⟩ := h.bounded
  ⟨_,fun z => Tone.dist_state_zero_le _ (hb z)⟩

lemma Wash.read (h : Wash f) {X} {e : Eye X Ω} {μ} (he : e.Basic μ) (x) :
    MemLp (fun z => e.J x (f z) z) ⊤ μ := by
  obtain ⟨C,hb⟩ := h.state X
  refine memLp_top_of_bound (he.meas x _ h.meas.aemeasurable).aestronglyMeasurable
    (dist x 0 * C) ?_
  filter_upwards [he.lip x 0] with z hz
  have k := hz _ (h.good z)
  rw [he.zero_left, sub_zero] at k
  exact k.trans (mul_le_mul_of_nonneg_left (hb z) dist_nonneg)

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

lemma Script.Valid.rel_wash (h : s.Valid) : Wash s.rel :=
  ⟨s.measurable_rel,h.rel_good,s.rel_bounded⟩

lemma Script.Valid.axis_wash (h : s.Valid) (i p) : Wash (s.axis i p) :=
  ⟨s.measurable_axis i p,h.axis_good i p,s.axis_bounded i p⟩

/-- Bend target, set to zero on inactive region. -/
def Bend.chosen (t : Bend G M p A) (j) := t.active.indicator (t.target j)

lemma Bend.Valid.wash {t : Bend G M p A} {r} (h : t.Valid r s) (j) :
    Wash (t.chosen j) where
  meas := (h.meas j).indicator h.active
  good z := by
    by_cases hz : z ∈ t.active
    · rw [chosen, Set.indicator_of_mem hz]
      exact (h.can z hz).tones_good j
    · rw [chosen, Set.indicator_of_notMem hz]
      exact Tone.good_zero
  bounded := by
    obtain ⟨C,hc⟩ := h.bounded
    refine ⟨max C 0,fun z a b => ?_⟩
    by_cases hz : z ∈ t.active
    · rw [chosen, Set.indicator_of_mem hz]
      exact (hc j z a b).trans (le_max_left ..)
    · rw [chosen, Set.indicator_of_notMem hz]
      exact (abs_zero).trans_le (le_max_right ..)


namespace Engine

/-- Discrepancy extended to inactive cells with zero target. -/
def leak (E : Engine B) (s : Script B.D A) (t : Bend G M p A)
    (x : State E.X A) (j : M.Index) (z : PhasePair G p) : ℝ :=
  (E.ray p j).J x (t.chosen j z) z - E.pull s x p j z

lemma signal_leak {F : Fan} {P : Plan E.remote A} {t : Tilts G F P.both A}
    {v : Pickup G F P.both} (hv : v.Valid B t) (x) :
    E.signal P t v x =
      E.spectral P.rel v.f x + v.read (fun k p => E.leak (P.cell k).s (t k p) x) := by
  unfold signal Pickup.read
  refine congrArg (_ + ·) (congrArg _ (funext fun k => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => integral_congr_ae (.of_forall fun z => ?_)))
  dsimp only
  by_cases hz : z ∈ (t k p).active
  · rw [leak, Bend.chosen, Set.indicator_of_mem hz, discrepancy]
  · rw [hv.supported _ _ _ hz, show (0 : Curve F.mesh).curv j = 0 by rfl, mul_zero, mul_zero]

end Engine
end OAI.NumberTheory.Langlands.BlochKato
