module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
import OAI.NumberTheory.Langlands.BlochKato.Float

/-! # Sensor readouts and limits -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Pickup

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}


variable {F : Fan} {L : Lottery} {t : Tilts G F L A} {v : Pickup G F L}

lemma Valid.weight (hv : v.Valid B t) (k q j) :
    MemLp (fun z => (v.curve k q z).curv j) ⊤ (legMeasure G q) :=
  let ⟨_,hb⟩ := hv.bounded
  memLp_top_of_bound (hv.meas k q j).aestronglyMeasurable _
    (.of_forall fun z => hb k q z j)

lemma read_add (hv : v.Valid B t)
    {f g : L → (p : F.primes) → F.mesh.Index → PhasePair G p → ℝ}
    (hf : ∀ k p j, Integrable (f k p j) (legMeasure G p))
    (hg : ∀ k p j, Integrable (g k p j) (legMeasure G p)) :
    v.read (fun k p j z => f k p j z + g k p j z) = v.read f + v.read g := by
  rw [read, read, read, ← Lottery.avg_add]
  simp only [← Finset.sum_add_distrib, add_mul]
  exact L.avg_congr fun k => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    integral_add (int_mul_top (hf k p j) (hv.weight k p j))
      (int_mul_top (hg k p j) (hv.weight k p j))


lemma read_tendsto (hv : v.Valid B t)
    {I : Type} {l : Filter I} {s : I → ℝ}
    {f : I → L → (p : F.primes) → F.mesh.Index → PhasePair G p → ℝ}
    {g : L → (p : F.primes) → F.mesh.Index → PhasePair G p → ℝ}
    (h : ∀ k (p : F.primes) j w, MemLp w ⊤ (legMeasure G p) →
      Tendsto (fun i => s i * ∫ z, w z * f i k p j z ∂legMeasure G p)
        l (𝓝 (∫ z, w z * g k p j z ∂legMeasure G p))) :
    Tendsto (fun i => s i * v.read (f i)) l (𝓝 (v.read g)) := by
  simp only [read, ← Lottery.avg_mul_left, Finset.mul_sum]
  unfold Lottery.avg
  refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ (tendsto_finsetSum _ fun p _ =>
    tendsto_finsetSum _ fun j _ => ?_)
  simpa only [mul_comm ((v.curve _ _ _).curv _)] using h k p j _ (hv.weight k p j)

end OAI.NumberTheory.Langlands.BlochKato.Pickup
